"""Run with Python 3 and SymPy. The p087 table must accompany this script."""
from fractions import Fraction as F
from pathlib import Path
from itertools import permutations,combinations
import sympy as s
import re
a,b,c,d,x,y,z,k,t=s.symbols('a b c d x y z k t')
def cyc(expr):
 return expr+expr.xreplace({a:b,b:c,c:a})+expr.xreplace({a:c,b:a,c:b})
def eq(label,u,v):
 h=s.cancel(u-v)
 if h!=0:raise ValueError(label,s.factor(h))
 print('PASS',label)
def ok(label,condition):
 if not condition:raise ValueError(label)
 print('PASS',label)
P=a*b+b*c+c*a
D=(a+b)*(b+c)*(c+a)
X=cyc(a*a*b);Y=cyc(a*b*b);R=cyc(a*a);S=a+b+c
U=cyc(a*a*b*b);V=cyc(a**3*b)
T=(c-a)*(c-b);Q=(a-b)**2
eq('term 9',a*(x-y)*(x-z)+b*(y-z)*(y-x)+c*(z-x)*(z-y),(a-b)*(x-y)*(x-z)+b*(x-y)**2+c*(x-z)*(y-z))
eq('1.2.1a',cyc(a/b)-3,cyc((3/(a*b)+1/(b*c)-1/(a*c))*Q)/6)
eq('1.2.1b',cyc(a**4)+a*b*c*S-cyc(a**3*(b+c)),cyc((a*a+b*b-c*c)*Q)/2)
eq('1.2.4',cyc(a*b/(a*a+b*b+k*c*c))-3/(k+2),
   cyc((-(k+2)/(R+(k-1)*c*c)+k*(k-1)*(a+b)**2/((R+(k-1)*a*a)*(R+(k-1)*b*b)))*Q)/(2*(k+2)))
ok('1.9 original',F(8,5)**2+F(6,5)**2==4 and F(8,5)**3+F(6,5)**3==F(728,125)<8)
ok('1.13 original',F(1,5)+F(1,2)*2>F(4,5)*(F(2,3)+F(1,2)))
ok('1.22 original',3*(F(1,2)+F(1,2))**2<12*3*F(1,2)**2/F(3,2))
ok('2.2.5 counter to sign',F(19,10)**2>3)
eq('2.5.1 endpoint',(s.sqrt(6)+s.sqrt(2))**2/4-1,s.sqrt(2)*(s.sqrt(6)+s.sqrt(2))/2)
# Read the actual 18x6 table. Recreate both coefficient arrays by symbolic differentiation.
table=(Path(__file__).parent/'p087.tex').read_text('utf8')
printed={}
for row in table.splitlines():
 if not re.match(r'^\d&\d&',row):continue
 j,i,*cells=row.split('\\')[0].split('&')
 for ell,v in enumerate(cells):
  pair=[int(q)for q in v.split(',')]
  printed[int(j),int(i),ell]=pair[0],pair[-1]
assert len(printed)==108
for side,(u,v) in enumerate([(x+y+z,y+z),(y+z,x+y+z)]):
 p=t+2
 A=p*a+b;B=p*b+c;C=p*c+a
 h=cyc((A**3+(p+1)**2*P*A)*(B-C)**2)-2*(4*p-p*p-1)*(R-P)*A*B*C
 h=s.Poly(h.xreplace({a:u,b:v,c:z}),z,x,y,t)
 assert h.degree(z)<=3 and h.degree(t)<=5
 for (j,i,l),values in printed.items():
  coeff=h.coeff_monomial(z**j*x**(5-j-i)*y**i*t**l)
  assert coeff==values[side] and coeff>=0,(j,i,l,side,coeff,values)
 print('PASS 2.5 p87',side,108)
ok('2.32 original',16<F(63,2)/(1+F(47,256)))
ok('3.1.4 original',3/(2+F(1,3))==F(9,7)>1)
ok('4.3.1 original',3*F(33,25)**4+F(1,25)**4-4<F(37,21)*(3*F(33,25)**3+F(1,25)**3-4))
w1,w2,w3=F(19,16),F(22,16),F(24,16)
ok('exercise 3.1 original p112',w1**2+w2**2+w3**2+w1*w2*w3==8 and w1+w2+w3==F(65,16)>4)
m=(a+b+c+d)/4
eq('exercise 3.1 cubic correction',3*(cyc(a**3)+d**3+a*b*c+d*P)-24*m**3,sum((4*i+2*m)*(i-m)**2 for i in (a,b,c,d)))
g=(s.sqrt(273)-13)/2
eq('4.3.1 n=4',3*a**4+(4-3*a)**4-4-g*(3*a**3+(4-3*a)**3-4),s.Rational(12,7)*(a-1)**2*(7*a-11+g)**2)
ok('4.13 original',F(1,4)+F(3,7)+F(6,19)==F(529,532)<1)
ok('exercise 4.11 original',9+F(128,6)==F(91,3)<35)
n=s.symbols('n')
eq('exercise 4.11 after Bernoulli',n+(n+5)*(x-n)+(n+1)**2*(n+5)/(1+x)-n*n-7*n-5,(n+5)*(x-n)**2/(1+x))
eq('1.3.9 bound',2*(a*a+b*b)**3-(a+b)**3*(a**3+b**3),(a-b)**4*(a*a+a*b+b*b))
eq('5.1.3 weighted Cauchy',(a+2*b)*(b+2*c)*(c+2*a)-2*cyc(a*a*(b+2*c)),9*a*b*c)
eq('5.1.1',2*(cyc(a**6)-3*a*a*b*b*c*c)-Q*(b-c)**2*(c-a)**2,cyc((a*(c*c-a*a)-b*(b*b-c*c))**2))
l=sum(F(i,i*i+j*h) for i,j,h in [(3,2,1),(2,1,3),(1,3,2)])
ok('5.1.7 original',l==F(54,77)<F(1,5)+F(1,3)+F(1,4)==F(47,60))
def six(f):
 v=[a,b,c,d]
 return sum(f(v[i],v[j],*(v[h]for h in range(4)if h not in (i,j)))for i,j in combinations(range(4),2))
eq('5.1.10',(R+d*d)**3-(cyc(a**3)+d**3+a*b*c+d*P)**2,
 six(lambda u,v,m,n:(u-v)**2*(m**4+n**4+u*u*v*v-2*a*b*c*d/3)+s.Rational(5,3)*u*u*v*v*(m-n)**2))
eq('5.2.5',4*(R**2-a*(a**3+(b+c)**3)),(b+c)**2*(2*a-b-c)**2+(b-c)**2*(4*a*a+3*b*b+2*b*c+3*c*c))
eq('5.2.7 correction',4*(x**4+k*x*y**3-(k+1)*x**3*y)-(1-2*k)*(x**4-y**4),(x-y)**2*((2*k+3)*x*x+2*x*y+(1-2*k)*y*y))
ok('5.2.7 original',17-3*8==-7<-4)
eq('exercise 1.20',4*(x+y)**2*(x*x+2*y*y)-3*(x*x+x*y+2*y*y)**2,(x-y)*(x**3+3*x*x*y+4*y**3))
eq('5.3.7',4*cyc(a*(a+b)**5),cyc(((b+c)**2+(c+a)**2)*((b+c)**2-(b+c)*(c+a)-(c+a)**2)**2))
eq('5.3.9',(a*a+k)*(b*b+k)*(c*c+k),(k*S-a*b*c)**2+k*(P-k)**2)
eq('5.3.10',cyc((a*a-2*b*b+c*c+k*b*c-k*c*a)**2),6*cyc(a**4)+(2*k*k-6)*U+(6*k-2*k*k)*a*b*c*S-6*k*V)
eq('5.3.11',4*(cyc(a**4)-U)*(U-a*b*c*S)-(cyc(a**3*(b+c))-2*a*b*c*S)**2,3*Q*(b-c)**2*(c-a)**2*S**2)
eq('5.3.12',six(lambda a,b,c,d:(a+b)**4+(a-b)**4),6*(R+d*d)**2)
eq('5.4.4',2*(1+a*a)*(1+b*b)*(1+c*c)-(S+P-1-a*b*c)**2,(P+a*b*c-1-S)**2)
u,v,w=F(1,7090104736),F(545392672,13),F(1,13)
val=sum(i/(1+i*j)**2 for i,j in ((u,v),(v,w),(w,u)))-F(3,13)/(1+F(1,169))**2
ok('5.4.8 original',u*v*w==F(1,13)**3 and F(-1511351784,10**10)<val<F(-1511351783,10**10))
eq('5.4.9',(1+a*a)*(1+b*b)*(1+c*c)*(1+d*d),(S+d-a*b*c-d*P)**2+(1+a*b*c*d-P-d*S)**2)
eq('5.4.12',a*a+b+8*a*b*b-6*a*b,(a-b*(3-4*b))**2+b*(1-b)*(1-4*b)**2)
eq('7.7.8',cyc(a*a/b)-S,(a+b)*Q/(a*b)+(b+c)*T/(a*c))
eq('7.8.1',cyc(a*a*b*(a-b)),c*(a+b-c)*Q+a*(a+c-b)*T)
eq('7.8.2',cyc(a/b)-3,Q/(a*b)+T/(a*c))
eq('7.8.3',cyc(2*a/(b+c))-3,2*Q/((a+c)*(b+c))+(a+b+2*c)*T/D)
eq('7.8.4',6*R/S**2+8*a*b*c/D-3,(4/S**2-2*c/D)*Q+(4/S**2-1/((a+c)*(b+c)))*T)
eq('7.8.5',U+3*a*b*P-(4*a*b+7*a*c+7*b*c)*T,c*c*(Q+7*a*a+7*b*b+12*a*b-7*a*c-7*b*c))
eq('7.8.6',cyc((a+b)/(b+c))-3,Q/((a+c)*(b+c))+T/((a+b)*(b+c)))
eq('7.8.6 note',V*Y-X*U,a*b*c*(cyc(a**4)-cyc(a*b**3)))
eq('7.8.7',(a+b)*Y-(a*b+b*b+5*c*a)*T,c*(a**3+b**3-3*a*a*b+2*a*b*b)+5*a*c*c*(b-c)+5*a*a*c*c)
eq('7.8.8',(b+c)*Y-k*b*X+(a*b+b*b+4*b*c)*Q,b*(a**3+b**3-(k+1)*a*a*b)+c*c*(a*a+b*b+b*c-k*a*b)+b*c*(5*a*a+(4-k)*b*b-7*a*b))
eq('7.8.9',D+2*(a-b)*R+2*(a+b)*Q,4*a**3+a*b*b-3*a*a*b+(a+b)*c*c+c*(a+b)**2+2*a*c*c-2*b*c*c)
f=cyc(a**3)/X-1+k*(cyc(a/(a+b))-s.Rational(3,2))
eq('7.8.9 counter',f.subs({a:s.Rational(312841,500000),b:1,c:0,k:s.Rational(1893660543,10**8)}),-s.Rational(179353273168099,5303489010822621400000000))
g=s.together(f.subs(k,s.Rational(1893660542,10**8))).as_numer_denom()[0]
assert min(s.Poly(g.xreplace({a:x+y+z,b:y+z,c:z}),x,y,z).coeffs())>=0
p=g.xreplace({a:y+z,b:x+y+z,c:z})
for l,r in [(0,59825),(59825,59826),(59826,100000),(100000,None)]:
 q=p.xreplace({x:l*x+(r or 1)*y,y:100000*x+(100000 if r else 0)*y})
 assert min(s.Poly(q,x,y,z).coeffs())>=0
print('PASS 7.8.9 corrected bound, all five cones')
eq('7.8.10',X*(a-b)+2*k*a*D+2*k*c*(a+b)*Q,(2*k-1)*(a*a*b*b+a*b*c*c+b**3*c)+(2*k+1)*(a**3*b+a*a*c*c)+2*k*a*a*b*c+4*k*a**3*c+a*b*b*c)
eq('7.8.11',(a*b+a*c-b*b)*D+2*(b-a)*U+(a+b)*(a+2*c)*(b+2*c)*Q,a*a*b*Q+c*((2*a*a-b*b)**2+b*(a+b)*(2*a-b)**2+a*b**3)/2+c*c*(2*a**3+2*b**3+(a+3*b)*Q)+c**3*a*(a+b))
eq('7.8.12',(a+b)*P-k*X-((1-k)*a+b+2*c)*T,(2-k)*(a*a+b*b+a*b)*c+(a+b-2*c)*c*c)
ok('7.9.5(3)',(F(4**5,3)+3**4+F(3**5,4))**2<3*(4**8+2*3**8))
eq('appendix',1/x**2-x**2+4*x-4,(x-1)**2*(1+s.sqrt(2)-x)*(x+s.sqrt(2)-1)/x**2)
p,u=s.symbols('p u',positive=True)
def H0(v):return p**2*v**3+(2*p-p**2-p**3)*v**2+(1+p-2*p**2)*v-p
eq('2.5.11 cubic',H0(u),(u-p)*(p*u+1)**2+p*u*(1-p*u))
eq('2.5.11 lower',H0(p),p**2*(1-p**2))
eq('2.5.11 upper',H0(p+1),3*p**2+3*p+1)
eq('2.5.11 counterexample',H0(s.Rational(7,2)).subs(p,3),-s.Rational(269,8))
for L,C0 in [(1,0),(2,1)]:
 Z=(u**p+u+C0)/(u+L)**(p+1)
 J=L*p*u**(p-1)-u**p-p*u+L-(p+1)*C0
 ok('2.2.7 derivative '+str(L),s.simplify(s.diff(Z,u)*(u+L)**(p+2)-J)==0)
 ok('2.2.7 second derivative '+str(L),s.simplify(s.diff(J,u,2)-p*(p-1)*u**(p-3)*(L*(p-2)-u))==0)
eq('exercise 4.13',1/(1+p*x)+1/(1+p*y),1-(p**2*x*y-1)/((1+p*x)*(1+p*y)))
t=s.Symbol('t')
diff=(2*b*c*(a*a+d*d)-(a*a+b*b)*(c*c+d*d)).xreplace({a:x+y+z+t,b:y+z+t,c:z+t,d:t})
ok('exercise 4.14 sorted differences',min(s.Poly(diff,x,y,z,t).coeffs())>=0)
print("All checks passed.")
