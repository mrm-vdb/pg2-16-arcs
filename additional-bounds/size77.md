# Strengthening the fourfold result to 78

Working proof for review, 20 December 2026. This argument continues **hand-proof.md**. Together they imply $m_{13}(2,16)\le 195$. The existence of a $(195,13)$-arc, if confirmed separately, would give equality.

Suppose $B$ is a fourfold blocking set of size $77=17\cdot4+9$ in $\mathrm{PG}(2,16)$. By the exclusion at 76, deleting any point destroys the blocking property. Thus at every point of $B$ at least one incident line has zero excess, where $d_L=|L\cap B|-4$.

## 1. The updated pencil lemma

The sum of excesses on a pencil equals 25 in $B$ and 9 outside $B$. Each line that is not wholly in $B$ has excess at most 9, and there is at most one whole line per pencil since $2\cdot13>25$.

At any point of $B$ the pencil form has degree 25 and shape
$$
 F=X^{16}A+Y^{16}C,\qquad \deg A=\deg C=9.
$$
Indeed, in section 1 of **hand-proof.md** replace the affine point count by $16t+9-e$, with $t=4$ and $0\le e\le 9$ for any non-whole choice of infinity. The monic quotient in a good direction has degree $9-e$. The homogeneous coefficient indices $10-e,\ldots,12-e$ are smaller than the $13-e$ good direction count and less than 15, so vanish identically. Thus $c_{10},c_{11},c_{12}$ vanish for every such choice of infinity. Translating $Y\mapsto Y+uX$ at indices 10 and 12 kills all coefficients at indices 10 through 15. The respective sets of contributing indices are $\{10,11,14,15\}$ and $\{12,13,14,15\}$ even at degree 25. This gives the displayed shape and excludes a whole line, since a root order would have to be at most 9 or at least 16.

Use the primitive decomposition from section 2 there, with $d=vk=9-\deg G$. The form $XA+YC$ is nonzero by minimality. The primitive multiplicities thus satisfy
$$
 s\le d+1,\qquad \sum n_i=16/v+k,\qquad
 n_i\le \lfloor9/v\rfloor,\qquad
 \sum_i(n_i-1+[2\mid n_i])\le2k-2.
$$
We record the consequences. Additional units from $G$ may always be distributed to existing entries or new entries.

- $v=8$ gives $(8,8,8)$ with one extra unit.
- $v=4$ gives $(4^5)$ with five extra units, or $(8,4^4)$ or $(4^6)$ with one extra unit.
- $v=2$ gives $(6,6,2^5)$ with three extra units, or an even pattern of total 24 with at most two 6's and one extra unit. For the latter, three 6's would force $(6,6,6,2,2,2)$ by the derivative bound, already excluded in section 2 of **hand-proof.md** for this same primitive form.
- $v=1$ forces $d=k=9$, with $G$ constant. Here at most ten distinct roots occur, and the number of roots of odd multiplicity is at least $25-(2\cdot9-2)=9$. Its parity is odd, so it equals nine.

## 2. In the last case no excess can be 8 or 9

Suppose $v=1$. Factor $F=DQ^2$ over the field, where $D$ is the product of the nine distinct linear factors of odd multiplicity and $\deg Q=8$. On rational points $F$ agrees with $XA+YC$. This latter form has degree ten and is divisible by $D$, so equals $DL$ with $L$ a nonzero linear form. At the eight rational points outside the roots of $D$ we have $Q^2=L$, hence $Q=L^8$. Thus
$$
 Q+L^8=cN,
$$
where $N$ is the product of the eight distinct linear forms for these remaining points. Here $c\ne0$, as $Q=L^8$ would give a root of order at least 16 in $F$. Every root of $F$ of even order is outside $D$, hence a common zero of $Q,L,N$. Its order in $Q$ is exactly one, by the simplicity of the root of $N$. Therefore its order in $F$ is exactly two.

If a root of $F$ has order 9, then it belongs to $D$ and has order 4 in $Q$. It is not a root of $L$, by the same identity and $N\ne0$ there. Place it at infinity and place the root of $L$ at zero. In affine coordinates the monic $N$ is a split polynomial of degree 8 with distinct roots, and $Q$ has affine degree 4. After scaling $Q$ it follows that
$$
 Q(x)=N(x)+x^8,\qquad
 N(x)=x^8+a x^4+b x^3+c_2 x^2+d_1 x+e,\quad a\ne0.
$$
Reduce $N(x)^2+a^2N(x)$ modulo $x^{16}+x$. The remainder has degree at most six and all eight roots of $N$, hence is identically zero. The coefficients at degrees 6 and 1 imply $b=0$ and $1+a^2d_1=0$. In particular $Q$ is a separable quartic, and since $F$ splits it has four distinct roots in the field. But $N$ takes only the values $0,a^2$ on the field. The map $x\mapsto x^8$ is bijective, so $Q$ has at most two roots. This contradiction proves the assertion.

## 3. There must be a line of excess at least 8

The two moments of the excesses are $\sum d_L=217$ and $\sum d_L^2=1057$ by counting incident points and ordered pairs. Define $w(i)=i(i-4)$. Then
$$
 \sum_L w(d_L)=189.
$$
In particular the maximum excess $m$ is at least 5. Fix a line $L$ of maximum excess. At a point of $L$ count the sum of $w$ over the other 16 lines there. Each line different from $L$ contributes once in total. Outside $B$ the other entries sum to $9-m$. Inside $B$ they sum to $25-m$. The following upper bounds at a point will suffice.
$$
\begin{array}{c|c|c|c}
m & P\in B & P\notin B & w(m)+(4+m)\cdot\text{inside}+(13-m)\cdot\text{outside}\\
\hline
5 & 20 & 0 & 185\\
6 & 17 & -3 & 161\\
7 & 12 & -4 & 129
\end{array}
$$
The outside bounds use $w(i)+w(j)\le w(i+j)$ for nonnegative integers. For the inside bounds:
- $m=5$ gives $w(i)\le i$ for each entry.
- $m=6$ excludes $v=1$ by section 2. At most two 6's occur and if two occur there is at most one 5. Indeed, the base $(4^5)$ needs four of its five extra units to make two 6's. The base $(6,6,2^5)$ has only three extra units. An even base with one extra unit can have at most one 5. Thus the remaining entries either include a 6 and at most one 5, or have no 6 and at most three 5's. This gives $\max(12+5,3\cdot5)=17$.
- $m=7$ and $v=1$ leave eight odd entries among the remaining entries of total 18. Keeping at least eight positive entries and capping their size by 7 maximizes the sum of squares at $(7,5,1^6)$, which gives score 8. From $(4^5)$, making a 7 leaves only two extra units, so the remaining score is at most 12. From $(6,6,2^5)$, making a 7 also leaves two units. A second 7 leaves at least four 2's, giving score at most $21-16$ since the other entries are at most 3. Without a second 7, no 5 can be created, so the score is at most 12. From an even base with one extra unit, creating a 7 uses the unit on a 6, leaving at most one other 6 and no 5.

Since all totals in the last column are less than 189, $m$ is 8 or 9.

## 4. Odd excess lines yield a contradiction

At every point of *any* line of excess at least 8 exactly one incident line has odd excess. This follows outside $B$ from the sum 9. Inside $B$, section 2 rules out $v=1$. Every other pattern is an even base with one, three or five extra units. For the latter two, the maximum base entry is 6 or 4 respectively, so reaching at least 8 uses all but at most one extra unit on a single entry. The assertion follows by parity.

As the pencil sum at every point is odd, the odd-excess lines cover the plane. If $m=9$, the maximum line is odd and no other odd line can meet it, impossible. If $m=8$, each of its 17 points lies on just one odd line, so exactly 17 odd lines cover the plane. A cover by 17 lines is a pencil. Indeed outside one chosen line, the other 16 must cover 256 points with 16 each and therefore be pairwise disjoint there. Consequently they all meet the chosen line at one point. At this common point the pencil has 17 positive excesses, impossible outside $B$ by the sum 9 and inside $B$ by minimality.

This proves that a fourfold blocking set in $\mathrm{PG}(2,16)$ has at least 78 points.

