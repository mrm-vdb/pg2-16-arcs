# Why 146 is optimal in PG(2,16)


**Claim.** The largest set of points of the Desarguesian projective plane over $\mathbb F_{16}$ meeting every line in at most ten points has size **146**.

The [existing example](arc146_spec_points.txt) proves the lower bound. On it, [the checker](source_audit.py) finds 10 lines of size 2, 42 of size 6 and 221 of size 10. The argument below proves the upper bound without assuming that three-size pattern or any symmetry.

## 1. What 147 points would force

From any larger example discard points until exactly 147 remain. Its complement $B$ has $273-147=126$ points. Every line contains at least seven points of $B$. Write
$$ e_L=|B\cap L|-7,\qquad \Delta=\sum_L e_L(e_L-4).$$
The 17 lines through a point $P$ form its *pencil*. Since they cover every other point once,
$$\sum_{L\ni P}e_L=126+16\,{\bf1}_B(P)-17\cdot7
=\begin{cases}23&P\in B,\\7&P\notin B.\end{cases}$$
Thus any line not wholly in $B$ has excess at most seven. A whole line would have excess ten. At most two such lines can pass through any point.

Counting incidences gives $\sum_L |B\cap L|=17\cdot126$. Counting ordered pairs of distinct points gives $\sum_L |B\cap L|(|B\cap L|-1)=126\cdot125$. Consequently
$$\sum_L e_L=231,\qquad \sum_L e_L^2=1281,\qquad \boxed{\Delta=357}.$$

## 2. A gap in a polynomial

Fix $P\in B$. Its pencil is a projective line. Form a homogeneous polynomial $F(X,Y)$ of degree 23 by multiplying linear factors for these 17 directions, each repeated $e_L$ times. A finite parameter $a$ contributes $(X+aY)^{e_L}$ and infinity contributes $Y^{e_L}$. Only the roots and their multiplicities matter, so a change of coordinates can introduce a nonzero scalar.

**We show that the coefficients of $X^{23-i}Y^i$ vanish for $8\le i\le15$ in every projective coordinate system.**

First choose any non-whole line $H$ through $P$ as the line at infinity of the plane. Put $e=e_H\le7$. Take affine coordinates with $P$ the vertical direction. The $119-e$ affine points of $B$ give
$$R(T;U,V)=\prod_{(x,y)\in B\setminus H}(T+Ux+Vy)
=\sum_i h_i(U,V)T^{119-e-i}.$$
There are $10-e$ points of $H$ outside $B$. Each gives a different normal $(U:V)$ for which all sixteen lines $Ux+Vy=a$ have at least seven affine points of $B$. Therefore
$$\prod_{a\in\mathbb F_{16}}(T+a)^7=(T^{16}+T)^7$$
divides this specialization of $R$. The quotient has degree $7-e$. The next possible power below the leading term of the divisor is 15 degrees lower. Hence $h_{8-e}$ vanishes at all $10-e$ normals. A homogeneous binary polynomial of degree $8-e$ cannot have that many distinct projective zeros unless it is identically zero.

Use this identity at $(1:0)$. Each vertical line already has $P$ in $B$ at infinity, so
$$R(T;1,0)=(T^{16}+T)^6\prod_{a\in\mathbb F_{16}}(T+a)^{e_{\{x=a\}}}.$$
Again the 15-degree gap means the coefficient at index $8-e$ from the leading term of the final product is zero. Homogenizing and restoring the factor $Y^e$ at infinity gives $[X^{15}Y^8]F=0$. This works for every projective parametrization with $H$ at infinity, because the parameter $x$ may undergo any invertible affine change.

Now fix arbitrary pencil coordinates and write $F=\sum c_iX^{23-i}Y^i$. Apply the result to $F(X,Y+uX)$. At least 14 of the 16 values of $u$ give a non-whole line as infinity. In characteristic two, the coefficient of degree eight in $(1+z)^i$ is one precisely when the binary expansion of $i$ has the 8-bit set. In the range $0\le i\le23$ these indices are $8,\ldots,15$. Thus
$$0=\sum_{i=8}^{15} c_i u^{i-8}$$
for at least 14 values. This polynomial has degree at most seven, so all eight coefficients vanish.

## 3. Five coefficients suffice

A whole line is impossible. Moving it to infinity would make the first nonzero coefficient have index ten, inside the gap.

Call a line **large** if its excess is at least five. Suppose three large lines through $P$ include one of excess at least six. Send the latter to infinity and the other two to zero and one. The polynomial $f(x)=F(x,1)$ has degree at most 17, is divisible by $x^5$, and has no powers from 8 to 15. Therefore
$$f(x)=a x^{17}+b x^{16}+c x^7+d x^6+g x^5.$$
It must be divisible by $(x+1)^5$. Substitute $x=1+z$. The coefficients at degrees $3,2,4$ respectively are $c,\ c+d,\ c+d+g$. Hence $c=d=g=0$. The coefficients at degrees one and zero now give $a=0$ and $a+b=0$, a contradiction.

## 4. The incompatible count

Any two large lines meet in $B$ since their combined excess exceeds the outside pencil sum seven. If a line of excess six or seven exists, it has at most 14 points of $B$. By Section 3, at each of those points it meets at most one other large line. There are at most 15 large lines in total. Only large lines contribute positively to $\Delta$, each by at most $7(7-4)=21$. Hence $\Delta\le315$.

Otherwise every large line has excess five. A fixed such line has 12 points of $B$. At each, at most four large lines can pass since the pencil sum is 23. Thus at most $1+12\cdot3=37$ large lines exist, giving $\Delta\le185$. If none exists then $\Delta\le0$.

All cases contradict $\Delta=357$. This excludes 147 and every larger size. Together with the example it gives $m_{10}(2,16)=146$.
