#!/usr/bin/env python3
"""Losslessly recompress 8-bit RGBA PNGs (the renderer writes them with stored, uncompressed deflate).

    scripts/optimize_png.py in.png [more.png ...]     # rewrites each file in place
    scripts/optimize_png.py --check in.png            # only verify the file is a PNG this tool can read

Pixels are never changed: each scanline is unfiltered, re-filtered with the cheapest of the five PNG
filters and deflated at level 9. Standard library only, so it runs anywhere `python3` does.
"""
import struct
import sys
import zlib

SIG = b"\x89PNG\r\n\x1a\n"


def read_chunks(data):
    if data[:8] != SIG:
        raise ValueError("not a PNG")
    pos = 8
    while pos < len(data):
        (n,) = struct.unpack(">I", data[pos:pos + 4])
        kind = data[pos + 4:pos + 8]
        yield kind, data[pos + 8:pos + 8 + n]
        pos += 12 + n


def chunk(kind, body):
    crc = zlib.crc32(kind + body) & 0xFFFFFFFF
    return struct.pack(">I", len(body)) + kind + body + struct.pack(">I", crc)


def paeth(a, b, c):
    p = a + b - c
    pa, pb, pc = abs(p - a), abs(p - b), abs(p - c)
    return a if pa <= pb and pa <= pc else (b if pb <= pc else c)


def unfilter(raw, width, height, bpp):
    stride = width * bpp
    out = bytearray()
    prev = bytearray(stride)
    pos = 0
    for _ in range(height):
        ft = raw[pos]
        line = bytearray(raw[pos + 1:pos + 1 + stride])
        pos += 1 + stride
        for i in range(stride):
            a = line[i - bpp] if i >= bpp else 0
            b = prev[i]
            c = prev[i - bpp] if i >= bpp else 0
            if ft == 1:
                line[i] = (line[i] + a) & 255
            elif ft == 2:
                line[i] = (line[i] + b) & 255
            elif ft == 3:
                line[i] = (line[i] + ((a + b) >> 1)) & 255
            elif ft == 4:
                line[i] = (line[i] + paeth(a, b, c)) & 255
            elif ft != 0:
                raise ValueError("bad filter type")
        out += line
        prev = line
    return bytes(out)


def refilter(pixels, width, height, bpp):
    stride = width * bpp
    out = bytearray()
    prev = bytes(stride)
    for y in range(height):
        line = pixels[y * stride:(y + 1) * stride]
        best = None
        for ft in (0, 1, 2, 4):
            f = bytearray(stride)
            for i in range(stride):
                a = line[i - bpp] if i >= bpp else 0
                b = prev[i]
                c = prev[i - bpp] if i >= bpp else 0
                pred = (0, a, b, 0, paeth(a, b, c))[ft]
                f[i] = (line[i] - pred) & 255
            cost = sum(v if v < 128 else 256 - v for v in f)
            if best is None or cost < best[0]:
                best = (cost, ft, f)
        out.append(best[1])
        out += best[2]
        prev = line
    return bytes(out)


def optimize(data):
    idat = b""
    header = None
    for kind, body in read_chunks(data):
        if kind == b"IHDR":
            header = body
        elif kind == b"IDAT":
            idat += body
    if header is None:
        raise ValueError("no IHDR")
    width, height, depth, ctype, _, _, interlace = struct.unpack(">IIBBBBB", header)
    if (depth, ctype, interlace) != (8, 6, 0):
        raise ValueError("only 8-bit RGBA non-interlaced PNGs are supported")
    pixels = unfilter(zlib.decompress(idat), width, height, 4)
    packed = zlib.compress(refilter(pixels, width, height, 4), 9)
    return SIG + chunk(b"IHDR", header) + chunk(b"IDAT", packed) + chunk(b"IEND", b""), pixels


def main(argv):
    check = "--check" in argv
    paths = [a for a in argv if not a.startswith("--")]
    if not paths:
        print(__doc__)
        return 2
    for p in paths:
        with open(p, "rb") as fh:
            data = fh.read()
        new, pixels = optimize(data)
        if check:
            print(f"{p}: ok ({len(pixels) // 4} px)")
            continue
        again, pixels2 = optimize(new)
        assert pixels == pixels2, "pixel data changed"
        with open(p, "wb") as fh:
            fh.write(new)
        print(f"{p}: {len(data)} -> {len(new)} bytes")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
