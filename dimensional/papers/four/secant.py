from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from pathlib import Path
import numpy as np
import math
path=Path(__file__).resolve().parent
file=path/'secant.pdf'
d=np.array([.12,.15,.18])
O=np.ones(3)/3
A=np.diag(O)+np.outer(d,d)-np.array([[0,d[2],d[1]],[d[2],0,d[0]],[d[1],d[0],0]])
def pt(a,b):
    return np.array([-a-b,a,b])
def radius(w):
    z,V=np.linalg.eigh(A)
    L=V@np.diag(1/np.sqrt(z))@V.T
    return -1.0/np.linalg.eigvalsh(L@np.diag(w)@L)[0]
def adj(t):
    D=A+np.diag(pt(t,-t))
    return D[0,0]*D[2,2]-D[0,2]**2, D[0,0]*D[1,1]-D[0,1]**2, D[0,1]*D[0,2]-D[0,0]*D[1,2]
t0=-radius(pt(-1,1));t1=radius(pt(1,-1))
print(t0,t1,adj(t0),adj(t1))
assert np.allclose(adj(t0),np.array(adj(t1))[[1,0,2]])
assert min(adj(t0))>0 and np.allclose(np.prod(adj(t0)[:2]),adj(t0)[2]**2)
c=canvas.Canvas(str(file),pagesize=(442,157),invariant=1)
navy='#183146';teal='#007572';orange='#ad4c26'
def lab(x,y,s,font='Times-Roman',fs=10,col=navy):
    c.setFillColor(HexColor(col));c.setFont(font,fs);c.drawCentredString(x,y,s)
def line(a,b,col,w=1):
    c.setStrokeColor(HexColor(col));c.setLineWidth(w);c.line(*a,*b)
def circle(p,col,r=2.45):
    c.setFillColor(HexColor(col));c.circle(*p,r,fill=1,stroke=0)
boundary=[]
for i in range(501):
    t=i*2*math.pi/500
    w=pt(math.cos(t),math.sin(t))
    boundary.append(w*radius(w))
lo=min(w[0] for w in boundary)
hi=max(w[0] for w in boundary)
def pos(w):
    return 100+137*(w[1]-w[2]),26+124*(w[0]-lo)/(hi-lo)
path1=c.beginPath()
for i,w in enumerate(boundary):
    (path1.moveTo if not i else path1.lineTo)(*pos(w))
path1.close()
c.setFillColor(HexColor('#E5F2F0'));c.setStrokeColor(HexColor(teal));c.setLineWidth(1.2);c.drawPath(path1,stroke=1,fill=1)
a,b=pos(pt(t0,-t0)),pos(pt(t1,-t1))
line(a,b,navy)
for s,h in zip([a,(100,a[1]),b],['t-','0','t+']):
    circle(s,navy);lab(s[0]+(10 if s==a else -10 if s==b else 0),s[1]-14,h,'Times-Italic')
lab(100,92,'det M > 0','Times-Italic',11,teal)
lab(101,7,'(a)   z1 = 1/3','Helvetica',9)
def graph(t,k):return 246+164*(t-t0)/(t1-t0),28+565*adj(t)[k]
for t in (t0,t1):
    line((graph(t,0)[0],23),(graph(t,0)[0],143),'#b3c4d0',.5)
    for k,col in enumerate([teal,orange,navy]):
        line(graph(t0,k),graph(t1,k),col,1.2)
        circle(graph(t,k),col)
    lab(graph(t,0)[0],10,'t-' if t==t0 else 't+','Times-Italic')
for i,lab1 in enumerate(['H22','H33','H23']):
    lab(225,graph(t0,i)[1]-3,lab1,'Helvetica',9,[teal,orange,navy][i])
lab(328,7,'(b)   adj M(t)','Helvetica',9)
c.save()
