"""Single-output Sway observer. Each call waits for one fresh screencopy."""
import socket
import subprocess
import sys
import time
from contextlib import contextmanager
from pathlib import Path

from PIL import Image

TIMEOUT = 3


def region(scale, box):
    x, y, w, h = box
    if (scale not in (120, 192) or not all(type(v) is int for v in box)
            or min(x, y) < 0 or min(w, h) <= 0 or max(x+w, y+h) > 4096):
        raise ValueError("invalid observer geometry")
    left, top = x//5*5, y//5*5
    width, height = (x+w+4)//5*5-left, (y+h+4)//5*5-top
    edges = x-left, y-top, x+w-left, y+h-top
    return (left, top, width, height), tuple((v*scale+60)//120 for v in edges)


@contextmanager
def capture_client(env, binary, scale, box):
    area, crop = region(scale, box)
    size = tuple(v*scale//120 for v in area[2:])
    if not env.get("WAYLAND_DISPLAY") or "WAYLAND_SOCKET" in env:
        raise ValueError("explicit isolated Wayland display required")
    cmd = [Path(binary).with_name("typing-capture"), *map(str, area), str(scale)]
    parent, child = socket.socketpair()
    with parent:
        with child:
            proc = subprocess.Popen(cmd, stdin=child, stdout=child, env=env)

        def read(n, deadline):
            data = bytearray()
            while len(data) < n:
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    raise TimeoutError("screencopy timeout")
                parent.settimeout(remaining)
                chunk = parent.recv(n-len(data))
                if not chunk:
                    raise RuntimeError("screencopy disconnected")
                data.extend(chunk)
            return bytes(data)

        def observe():
            start = time.monotonic_ns()
            parent.settimeout(TIMEOUT)
            parent.sendall(b"C")
            packet = read(8 + size[0]*size[1], start/1e9 + TIMEOUT)
            stamp = int.from_bytes(packet[:8], sys.byteorder)
            if not start <= stamp <= time.monotonic_ns():
                raise RuntimeError("invalid screencopy timestamp")
            return stamp, Image.frombytes("L", size, packet[8:]).crop(crop)

        try:
            if read(1, time.monotonic()+TIMEOUT) != b"R":
                raise RuntimeError("screencopy startup failed")
            yield observe
        finally:
            parent.close()
            try:
                proc.wait(timeout=.25)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()
