# Two exact arc numbers in the plane of order 16

Proof candidate, pending independent review.

**Theorem.** In the Desarguesian projective plane $\mathrm{PG}(2,16)$,
$$m_{10}(2,16)=146,\qquad m_9(2,16)=129.$$
Here $m_r$ is the largest size of a set meeting each line in at most $r$ points. The upper bounds below are purely mathematical. The lower bounds are explicit examples. [Simeon Ball's November 2019 table](https://web.mat.upc.edu/simeon.michael.ball/codebounds.html) lists 144 to 148 and 129 to 130 respectively. See the companion [146-point proof and construction](https://github.com/mrm-vdb/pg2-16-arcs) for that separate parameter.

## The reduction

There are 273 points and 273 lines, with 17 points on each line and 17 lines through each point. To prove the upper bounds it suffices to rule out, for $t=7,8$, a set $B$ of size $17t+7$ meeting every line at least $t$ times. Indeed the complement of an arc with one more point than claimed would be exactly such a set, and one can always discard points of a larger arc.

Set $e_L=|L\cap B|-t$. At a point $P$ the sum of $e_L$ over the lines through $P$ is
$$7+16\,{\bf1}_B(P).$$
Thus any line that is not wholly in $B$ has excess at most 7. A whole line would have excess 9 or 10, so each point of $B$ belongs to at most two such lines.

## A missing coefficient

Fix $P\in B$. Regard the lines through it as a projective line and let $F(X,Y)$ be the homogeneous polynomial of degree 23 with those lines as roots of multiplicities $e_L$. It is a product of the corresponding linear factors, defined up to scalar.

Choose a line $H$ through $P$ that is not wholly in $B$, and put $e=e_H$. Use $H$ as the line at infinity and $P$ as the vertical direction. The $16t+7-e$ affine points of $B$ define the polynomial
$$\prod_{(x,y)\in B\setminus H}(T+Ux+Vy)=\sum_i h_i(U,V)T^{16t+7-e-i}.$$
There are $17-t-e$ directions on $H$ outside $B$. For each of the corresponding normals $(U:V)$ this product is divisible by $(T^{16}+T)^t$ since all 16 parallel lines contain at least $t$ affine points. The quotient has degree $7-e$. As the gap to the first possible lower term of $(T^{16}+T)^t$ is at least 15, it follows that $h_{8-e}$ vanishes on all those normals. It is homogeneous of degree $8-e<17-t-e$ and must therefore vanish identically.

Now take the normal $(1:0)$ for the vertical lines. On removing $(T^{16}+T)^{t-1}$ we obtain the polynomial of degree $23-e$ with finite roots of multiplicities $e_{\{x=a\}}$ at $a\in\mathbb F_{16}$. Its coefficient at index $8-e$ from the leading term is zero by the same gap. Homogenizing and including the root at infinity gives $[X^{15}Y^8]F=0$. This applies to any projective coordinates with that infinity, since every projectivity of the pencil fixing infinity is an affine change of the parameter $x$.

In any fixed coordinates write $F=\sum c_i X^{23-i}Y^i$. Apply the previous conclusion to $F(X,Y+uX)$ for all $u$ except at most two corresponding to whole lines. In characteristic two $\binom{i}{8}$ is odd precisely at $8\le i\le15$ in the range $0\le i\le23$ (expand in binary). Thus
$$\sum_{i=8}^{15} c_i u^{i-8}=0$$
at at least 14 field elements. This kills all eight coefficients. We have proved
$$F=X^{16}A+Y^{16}C,\qquad \deg A=\deg C=7$$
with binary forms of degree 7, allowing a zero form. This shape is invariant under invertible linear substitutions. A root taken to infinity can have multiplicity at most 7 or at least 16, ruling out whole lines.

## Pencils containing large excesses

If every line through $P$ has positive excess, the 17 positive integers sum to 23, allowing at most one entry of size at least 5. Otherwise remove the common factor $G=\gcd(A,C)$ and extract the largest common power of two $v$ over the perfect field, writing
$$F=G H^v,\qquad H=X^{16/v}A_0+Y^{16/v}C_0,$$
with $A_0,C_0$ coprime of degree $k$ and $vk=7-\deg G$. Proportional or vanishing original forms would force a root of order at least 16, so $k\ge1$ and $v=1,2$ or 4.

Let $n_1,\ldots,n_s$ be the multiplicities of the distinct roots of $H$, all rational. They are at most $7/v$ and sum to $16/v+k$. On rational points $H^v$ agrees with $X A_0^v+Y C_0^v$, a form of degree $vk+1$ which cannot be identically zero because the pencil has a zero excess. Thus $s\le vk+1$.

We also have
$$\sum_i(n_i-1+{\bf1}_{2\mid n_i})\le2k-2.$$
In an affine chart put $a=A_0(x,1),c=C_0(x,1)$. The polynomial $ac'+a'c$ is nonzero. Otherwise coprimality forces both derivatives to vanish, making the two forms squares (odd $k$ would give a common factor $Y$). Its degree is at most $2k-2$ by leading coefficient cancellation. At each finite root $a\ne0$, and differentiating $x^{16/v}+c/a$ shows that the order of the polynomial there is at least $n_i-1$, or at least $n_i$ for an even multiplicity. Interchange $X,Y$ for infinity. The new polynomial is the reversal through degree $2k-2$, so the bound includes infinity.

It follows that $16/v+k\le vk+1+2k-2$, or $16/v+1\le(v+1)k$.
* For $v=1$ this contradicts $k\le7$.
* For $v=2$ one needs $k=3$ with equality. There are seven odd multiplicities at most three, summing to eleven. Thus before including $G$ the excesses are $6,6,2,2,2,2,2$, with one unit still to distribute.
* For $v=4$ one has $k=1$ and five simple roots. The starting excesses are $4,4,4,4,4$, with three more units to distribute.

In particular no two 7-lines (meaning lines of excess 7) meet in $B$. At any point of $B$ on a 6-line or 7-line there is at most one other line of excess at least 5. At any point of $B$ there are at most three lines of excess at least 5.

## Counting

Two lines of excess at least 5 necessarily meet in $B$, since the pencil sum outside $B$ is 7. Write $\Delta=\sum_L e_L(e_L-4)$. If $N=17t+7$, the incidence and ordered-pair identities give
$$\Delta=N(N+16)-(2t+4)17N+273(t^2+4t).$$
This equals 357 for $t=7$ and 325 for $t=8$.

If a 6-line or a 7-line occurs, all other lines of excess at least 5 meet it at distinct points of $B$. There are at most $t+8$ such large lines in total and at most one 7-line. Thus $\Delta\le21+12(t+7)\le201$. Otherwise if a 5-line exists it meets at most two others at each of its $t+5$ points of $B$, so $\Delta\le5(1+2(t+5))\le135$. With no large lines $\Delta\le0$. Every case is impossible. This proves the upper bounds.

In the 146-point case these two upper estimates are 189 and 125 respectively. The same proof also excludes $17\cdot6+7=109$ points for a sixfold blocking set. There $\Delta=357$ and the corresponding estimates are 177 and 115.

The 129-point witness is in [witness129/points.txt](witness129/points.txt); its checker counts 9 lines meeting the set once, 48 meeting it five times and 216 meeting it nine times.
