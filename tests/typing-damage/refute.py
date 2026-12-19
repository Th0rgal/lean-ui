def paint(draws, pixels=(0,0,0)):
 p=list(pixels)
 for x,c in draws:p[x]=c
 return tuple(p)
ab=[(0,1),(0,2)]
for kind,bad,good in [
 ('reordered',paint(ab),paint(ab[::-1])),('same bounds',paint(ab),paint([(0,3)])),
 ('stale image',paint([(1,2)]),paint([(0,1),(1,2)])),
 ('missing damage',paint([]),paint(ab)),('atlas/image texel',paint([(1,7)]),paint([(1,5)])),
 ('resize',paint([]),paint([],(0,0,0,0))),('blur neighbor',(3,0,0),tuple(sum((9,0,0)[max(i-1,0):i+2])//3 for i in range(3))),
 ('removed without clear',paint([],paint(ab)),paint([]))]:
 assert bad!=good
 print(kind,bad,good)
