# Upper bounds for large arcs in the projective plane of order 16

Working proof for review, 20 December 2026. **No computer search or classification theorem is needed.** 

## Statement

In $\mathrm{PG}(2,16)$ every triple blocking set has at least 60 points, and every fourfold blocking set has at least 77 points. Equivalently,
$$
m_{14}(2,16)\le 213,\qquad m_{13}(2,16)\le 196 .
$$
Here a $t$-fold blocking set meets every line in at least $t$ points, and an $(n,r)$-arc is a set of $n$ points meeting every line in at most $r$ points. The equivalence follows by complementation in the plane with 273 points and 17 points on each line. By adjoining points to a smaller blocking set it suffices to exclude a set $B$ of size $17t+8$ for $t=3,4$.

## 1. A gap in every pencil polynomial

Write $d_L=|L\cap B|-t$ for the excess. At a point $P$ the sum of excesses on its pencil of lines equals $8+16\,1_B(P)$, by incidence counting. Thus every line not contained in $B$ has excess at most 8. Every point lies on at most one line contained in $B$, as $2(17-t)>24$.

Fix $P\in B$. Identify the pencil through $P$ with a projective line by any projective coordinates. Let $F(X,Y)$ be the binary form of degree 24 whose roots on that line have multiplicities $d_L$. Explicitly take the product, over the pencil, of homogeneous linear forms vanishing at $L$, raised to $d_L$. The overall nonzero scalar is immaterial.

**Claim.** $F=X^{16}A(X,Y)+Y^{16}C(X,Y)$, with $A,C$ homogeneous of degree 8.

Choose as line at infinity any $H$ through $P$ not contained in $B$. Set $e=d_H\le8$. Choose affine coordinates so $P$ is the direction of the vertical lines. There are $N=16t+8-e$ affine points of $B$. Form the polynomial
$$
R(T;U,V)=\prod_{(x,y)\in B\setminus H}(T+Ux+Vy)
=\sum_{i=0}^N h_i(U,V)T^{N-i}.
$$
Each $h_i$ is homogeneous of degree $i$. There are $17-t-e$ directions at infinity outside $B$. For each of their corresponding normals $(U:V)$ all 16 parallel lines contain at least $t$ affine points of $B$. Thus $(T^{16}+T)^t$ divides $R$ at this normal. The monic quotient has degree $8-e$, and the first lower term of $(T^{16}+T)^t$ has degree at most $16t-15$. Consequently $h_i$ vanishes for $9-e\le i\le12-e$ at all these normals. As $12-e<17-t-e$ each such $h_i$ vanishes identically over the field.

Now use $(U:V)=(1:0)$, the direction $P$ itself. Factoring out $(T^{16}+T)^{t-1}$ leaves exactly
$$
\prod_{a\in\mathbb F_{16}} (T+a)^{d_{\{x=a\}}}
$$
of degree $24-e$. Its coefficients at indices $9-e,\ldots,12-e$ from the leading term still vanish, because $12-e<15$. Homogenizing and including the root of multiplicity $e$ at infinity shows that the coefficients $c_j$ of $X^{24-j}Y^j$ in $F$ vanish for $j=9,10,11,12$ in these coordinates. Every projective coordinate on the pencil with $H$ as infinity is obtained by an affine reparametrization $x\mapsto ax+b$, $a\ne0$, which can be implemented in the choice of affine coordinates. Thus this conclusion holds in every such coordinate.

Returning to arbitrary fixed pencil coordinates, apply this conclusion to $F(X,Y+uX)$ for all $u\in\mathbb F_{16}$ except possibly the single value giving a line contained in $B$ as infinity. For $j=9,10,12$ we obtain
$$
0=\sum_{i=j}^{24}\binom{i}{j} c_i u^{i-j}.
$$
The indices $i$ with odd binomial coefficients are respectively $\{9,11,13,15\}$, $\{10,11,14,15\}$ and $\{12,13,14,15\}$, directly from binary expansion in characteristic two. These polynomials have degree at most 6 and vanish at at least 15 values. This kills every coefficient from 9 to 15 and proves the claim.

The displayed shape of $F$ is invariant under every invertible linear change of variables, since sixteenth powers preserve sums. At a root moved to infinity the order is either at most 8 or at least 16. Hence no whole line occurs (it would have excess 13 or 14). Evaluating on rational directions, $F$ agrees with the degree-nine form $XA+YC$. If this is nonzero, at most nine directions have positive excess. If it vanishes identically, every direction has positive excess. In the latter case there can be at most one entry of size at least 5 in the partition of 24, and an entry of size 8 forces all 16 other entries to be 1.

## 2. Short list of restrictions on the large excesses

Write partitions of the positive excesses on a pencil in descending order, using exponents for repetitions. At every point of $B$ the following implications hold.

1. With an 8 the only possibilities are $(8,1^{16}),(8,2^8),(8,4^4),(8,6,2^5),(8,8,8)$.
2. With a 7 at most one other entry is at least 5. Two 7's require at least five 2's. A 7 and a 6 require at least four 2's.
3. If all entries are at most 6, at most two are 6. With two 6's there is no 5. With a single 6 there are at most two 5's. At most four 5's ever occur.

Here is a self-contained verification. The all-positive case was handled above. Remove $G=\gcd(A,C)$ and write
$$
 F=G(X^{16}A_0^v+Y^{16}C_0^v)
$$
where $A_0,C_0$ are coprime homogeneous polynomials of degree $k$, $v$ is the largest common power of two that can be extracted, and $d=vk=8-\deg G$. If $d=0$ the primitive part would have a root of multiplicity 16, which is impossible. Thus $k\ge1$ and $v\in\{1,2,4,8\}$. Writing
$$
H=X^{16/v} A_0+Y^{16/v} C_0,
$$
let the distinct roots of $H$ have multiplicities $n_1,\ldots,n_s$. All are rational, the sum is $16/v+k$, and $n_i\le 8/v$. On rational points $H^v$ agrees with $X A_0^v+Y C_0^v$, a form of degree $d+1$ which cannot vanish identically in the case under consideration. Therefore $s\le d+1$.

The derivative bound is
$$
\sum_i(n_i-1+[2\mid n_i])\le2k-2.
$$
Indeed in a finite chart write $a=A_0(x,1),c=C_0(x,1)$. The polynomial $ac'+a'c$ is nonzero. Otherwise coprimality forces both derivatives to vanish, making the forms common squares (if $k$ were odd, both forms would have a factor $Y$). Its degree is at most $2k-2$ by leading-term cancellation. At a root of $H$ the denominator $a$ is nonzero. The derivative of $x^{16/v}+c/a$ has order at least $n_i-1$ and at least $n_i$ if $n_i$ is even. This is the order of the Wronskian there. Swapping the two coordinates gives the same conclusion at infinity because the Wronskian in the other chart is its reversal to degree $2k-2$. This proves the bound, including any root at infinity.

Consequently $16/v+k\le vk+1+2k-2$.
- $v=1$ is impossible.
- $v=8$ gives $(8,8,8)$.
- $v=4$ and $k=1$ give five 4's, with four additional units from $G$ distributed arbitrarily. For $k=2$ the derivative bound allows at most one $n_i=2$, giving $(8,4^4)$ or $(4^6)$.
- $v=2$ gives $k=3$ or $4$. For $k=3$ the bound is sharp, forcing seven roots with odd multiplicities summing to 11, each at most 4. Thus the base is $(6,6,2^5)$ with two units left to distribute from $G$.
- For $v=2,k=4$ the cost $n_i-1+[2\mid n_i]$ at indices $n_i=1,2,3,4$ is $0,2,2,4$, with budget 6. A root giving an 8 therefore allows at most one other entry greater than 2. Three 6's force all others to be 2. All entries are even.

Only two potential exceptions to the restrictions remain, both with $v=2,k=4$. Here $H$ has degree 12 and zero coefficients at indices 5, 6, 7, invariant under linear changes by its shape.
- For $(6,6,6,2,2,2)$ put the triple roots of $H$ at infinity, zero and one. After scaling the affine polynomial is $x^9+a x^8+b x^4+c x^3$, with $c\ne0$. At $x=1$ the coefficient of $(x+1)^2$ is $c$, a contradiction.
- For $(8,4,2^6)$ put the roots of $H$ of orders 4 and 2 at zero and infinity, respectively. The affine polynomial has degree 10, is divisible by $x^4$, and has vanishing coefficients at $x^5,x^6,x^7$. It is therefore $x^4h(x)$ after scaling, with $h=x^6+a x^5+b x^4+c$, $c\ne0$. Each of its six distinct nonzero roots satisfies $x^2+a x+b+c/x^4=0$. Taking fourth powers and multiplying by $x$ gives $x^9+a^4 x^5+b^4 x+c^4=0$ since $x^{16}=x$. The latter polynomial must be divisible by $h$. Multiplying $h$ by any monic cubic yields coefficient $c$ at $x^3$, a contradiction.

The three restrictions now follow by distributing the indicated extra units. In particular with two 6's, the only way they could come from five 4's uses up all four extra units.


## 3. Global counting forces divisibility by four

Let $l_i$ count lines of excess $i$. Incidences and ordered pairs of distinct points of $B$ give
$$
 M_1=\sum i l_i=16t+136,\qquad
 M_2=\sum i^2l_i=192+272t-16t^2.
$$
Indeed, the first two moments of the original line sizes are $17|B|$ and $|B|(|B|+16)$. Set $\Delta=M_2-4M_1$, which is 128 for $t=3$ and 224 for $t=4$. Lines whose excesses sum to more than 8 must meet in $B$.

Write $x=l_8,y=l_6,z=l_7,w=l_5$. Suppose first $x=0$.
- If $z>0$, any particular 7-line (meaning a line of excess 7) meets the other $y+z+w-1$ large lines at different points of $B$, by restriction 2. Thus $y+z+w\le t+8$. At these intersections it meets at least $5(z-1)+4y$ distinct 2-lines. Hence
$$
\Delta\le21z+12y+5w-4l_2\le 5(t+8)+20-4z-9y,
$$
which is impossible.
- If $z=0$ and $y>0$, on a fixed 6-line the other $y-1$ such lines occupy distinct points in $B$, with no 5-lines there. Each remaining point in $B$ meets at most two 5-lines. Thus $w\le2(t+7-y)$ and $\Delta\le12y+5w\le12(t+7)$, again impossible.
- If $y=z=0$, a 5-line meets at most three others at each of its $t+5$ points in $B$. Hence $\Delta\le5w\le5(1+3(t+5))$, still too small.

So $x>0$. Any 8-line meets every other positive-excess line in $B$, ruling out 3, 5 and 7. On a fixed 8-line let $j,u,b$ be the counts of points in $B$ of types $(8,1^{16}),(8,2^8),(8,4^4)$ respectively. The other types $(8,6,2^5),(8,8,8)$ occur $y,(x-1)/2$ times respectively. Hence
$$
j+u+b+y+(x-1)/2=t+8,\qquad
l_1=16j,\quad l_2=8u+5y,\quad l_4=4b .
$$
Also $x$ is odd and $3\mid\binom{x}{2}$ because all pairs of distinct 8-lines occur in triples. Substitution in $M_2$ yields
$$
4x-y-4u-6j=
\begin{cases}16&t=3,\\28&t=4.\end{cases}
$$
If $j>0$, a 1-line must meet the $x$ lines of excess 8 at distinct points of $B$, giving $x\le t+1$, impossible. Now $y$ is a multiple of 4. If $y>0$, a 6-line meets the 8-lines and the other 6-lines at distinct points in $B$ by restrictions 1 and 3. Thus $x+y\le t+7$. With $y\ge4$ this is impossible at $t=4$. At $t=3$ it forces $x=5$ or 6, contrary to the pair and parity conditions. Finally if $u>0$ then a 2-line meets all 8-lines at distinct points of $B$, so $x\le t+2$. Again only $x=5$ at $t=3$ could work, already excluded.

Thus $j=y=u=0$. Every excess is 0, 4 or 8. There are exactly $x=4$ or $7$ lines of excess 8 for $t=3,4$ respectively. Since $x$ is odd, this already excludes $t=3$.

## 4. The Fano obstruction for fourfold blocking

Now $t=4$. Dualize, putting multiplicity $d_L/4$ at the point representing $L$. This gives a multiset $M$ of size $M_1/4=50$, with seven double points $D$ and 36 single points $S$. Its line loads are 2 and 6 by the pencil sums. A line through two doubles has exactly three doubles by restriction 1. Thus the doubles form a Fano subplane. To see the coordinates explicitly, take a quadrangle among them and send its vertices to the three coordinate points and $(1:1:1)$. The three diagonal points also belong to $D$, since every two lines of the seven-point triple system meet within that system. This realizes $D=\mathrm{PG}(2,2)$. No line of this subplane carries a single point.

Take $Q=\mathrm{PG}(2,4)$ containing $D$ in these coordinates. Every point in $Q\setminus D$ lies on one of the seven extended Fano lines, as each line supplies two distinct new points and there are 14 such points. Dually each of the 14 other $Q$-lines contains exactly one double. Each point of $S$ is outside $Q$ and belongs to precisely one extended $Q$-line, by counting $21(17-5)=252=273-21$ and observing that distinct $Q$-lines intersect inside $Q$. Each of the 14 non-Fano $Q$-lines contains zero or four singles, so precisely five have none. Call these five lines empty.

Every $R\in Q\setminus D$ is on exactly four lines of load 6, since its 17 lines have total load 50. One is its Fano line. Thus at least one of the four other $Q$-lines through $R$ is empty.

**Four of the five empty lines concur in some $R\in Q\setminus D$.** Indeed let $a$ be the number of pairs of empty lines meeting in $D$. They are disjoint conjugate pairs under squaring over $\mathbb F_2$, since at a Fano point just two $Q$-lines are non-Fano. Thus $a\le2$. If no four concur, let $c_i$ count the points of $Q\setminus D$ on $i$ empty lines for $i=1,2,3$. There are 14 such points, all covered, and 20 incidences. Counting surplus incidences and pairs gives
$$
c_2+2c_3=6,\qquad c_2+3c_3=10-a.
$$
Thus $c_3=4-a$. Three different concurrent triples among five lines are impossible, since each two triples share at most one line and their union would have size at least six. Therefore $a=2,c_3=2$. Each triple uses the fifth line and one member of each conjugate pair. The two triples must make opposite choices. Their two points of concurrence are conjugate, so the joining fifth line is fixed by conjugation and is Fano, a contradiction.

Take the Fano line through $R$ as infinity and choose affine coordinates with $R$ the vertical direction. For $s\in\mathbb F_{16}$ set
$$
u(s)=\sum_{(s,y)\in M}y
$$
with multiplicity. On each of the four empty lines through $R$ the only point of $M$ is a double, so $u$ vanishes at those four distinct arguments.

**The function $u^4$ is represented by a polynomial of degree at most three.** To prove this take
$$
E(z;U,V)=\prod_{(x,y)\in M_{\rm aff}}(1+(Ux+Vy)z).
$$
For each nonzero pair $(U,V)$ the 16 affine loads in the corresponding parallel class are all 0 modulo 4 or all 2 modulo 4, since the point at infinity contributes either 2 or 0. Thus the specialization is a fourth power times either 1 or $(1+z^{15})^2$, using $\prod_{s\in\mathbb F_{16}}(1+sz)=1+z^{15}$. For $1\le i\le16$ with $4\nmid i$, the coefficient of $z^i$ vanishes at all 17 projective directions. Being homogeneous of degree $i$, it vanishes identically.

Differentiate formally in $V$, specialize at $(1,0)$ and divide by $E(z;1,0)$. Through degree 16 the resulting power series also has only multiples of 4 as exponents. But the series is
$$
\sum_{s\in\mathbb F_{16}}\frac{u(s)z}{1+sz}.
$$
Hence $\sum_s u(s)s^j=0$ for $0\le j\le15$ with $j\not\equiv3\pmod4$. Write the interpolating polynomial of $u$ in degree at most 15. For $0\le j\le14$ the sum extracts its coefficient of $s^{15-j}$, using field power sums. Consequently $u$ has only powers $0,4,8,12$. Raising to the fourth power gives the claim since $s^{16}=s$.

Four zeros force $u$ to vanish identically. Yet among the 13 load-2 lines through $R$ at most seven can carry doubles. On any remaining one there are two distinct singles and their $y$-coordinates have nonzero sum. This contradiction proves the assertion.

## Context and scope

The Rédei/lacunary method has substantial precedents, in particular S. Ball, [On the size of a triple blocking set in PG(2,q)](https://web.mat.upc.edu/simeon.michael.ball/triple.pdf), section 4, which gives the lower bound 59 for a triple blocking set over the field of order 16. The exact novelty of either bound requires a separate literature check. The argument here is for the Desarguesian projective plane and concerns sets. It asserts no classification of all linear codes with repeated columns.

