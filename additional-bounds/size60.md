# A small certificate excluding triple blocking sets of size 60

This extends the two hand arguments in **hand-proof.md** and **size77.md**. The resulting bound is $m_{14}(2,16)\le 212$. This step includes a finite integer check, **verify60.py**, reproducible in standard Python without any packages, separate input files or optimization solvers.

Suppose $|B|=60=17\cdot3+9$ and every line meets $B$ at least three times. It is a minimal triple blocking set by the exclusion at 59. Write $d_L=|L\cap B|-3$. Pencil sums in and outside $B$ are again 25 and 9. Sections 1 and 2 of **size77.md** apply verbatim with $t=3$ in the affine count. There is one extra good direction, so the gap argument still works. A whole line would have excess 14, excluded by the gap. The proof in section 4 there excludes every line of excess 8 or 9. More generally the lines with odd excess must cover the plane and cannot form a full pencil, so there are more than 17 of them.

Now $\sum_L d_L=201$ and $\sum_L d_L^2=897$ by the incidence and pair identities. Thus
$$\sum_L d_L(d_L-4)=93,$$
and the maximum $m$ belongs to $\{5,6,7\}$.

## Finite reduction

The routine **pencils** constructs supersets of the possible partitions of the positive excesses on pencils in and outside $B$. Outside, take every partition of 9 with entries at most $m$. Inside, use the primitive decomposition from **size77.md**. For each allowed common power $v$ and degree $k$, enumerate the partitions $(n_i)$ of $16/v+k$ with $vn_i\le m$, retaining only
$$
 \#\{i\}\le vk+1,\qquad
 \sum_i(n_i-1+[2\mid n_i])\le2k-2.
$$
The shortcut $k(v+1)\ge16/v+1$ follows by adding these inequalities. In the case $v=2,k=4$ discard $(3,3,3,1,1,1)$ as proved impossible in **hand-proof.md**. Take $(vn_i)$ and distribute the remaining $9-vk$ units in every way, allowing new parts and retaining the cap $m$. No all-positive pencil can occur by minimality.

For a pattern $q$, let $r_i(q)$ count its entries equal to $i$ for $1\le i\le7$. The procedure **spectra** chooses a line $L$ of excess $m$. At each of its $3+m$ points in $B$ and $14-m$ points outside $B$, take an allowed pattern containing $m$ and remove one copy of $m$. Summing the resulting seven-entry count vectors, together with a single $m$ for $L$ itself, gives a candidate line spectrum $l=(l_1,\ldots,l_7)$ because each other line meets $L$ exactly once. Deduplicate after each addition. Retain $\sum i(i-4)l_i=93$ and $\sum_{i\text{ odd}}l_i>17$. The interval pruning in the implementation only skips partial sums whose remaining slots cannot reach 93 even using the smallest or largest weight independently each time.

## Certificate

For a seven-entry vector $r$ define its vector $P(r)$ of 28 unordered pair counts in lexicographic order of indices $(i,j)$ with $1\le i\le j\le7$. Each entry is $r_i r_j$ for $i<j$ or $\binom{r_i}{2}$ for $i=j$. For a pencil in $B$ assign the 44-entry vector $(1,0,r,0_7,P(r))$. Outside $B$ assign $(0,1,0_7,r,P(r))$. Summing over the plane necessarily gives
$$
 Z(l)=\bigl(60,213,((3+i)l_i)_{i=1}^7,((14-i)l_i)_{i=1}^7,P(l)\bigr),
$$
since a line of excess $i$ contains $3+i$ points in $B$ and every unordered pair of distinct lines meets once.

The three explicit rows in **SCORE**, one per maximum excess, are integer linear functionals. Each evaluates nonnegatively on every individual pencil vector, but negatively on $Z(l)$ for every candidate spectrum. This is the contradiction. The verifier checks every evaluation exactly. The rows were discovered using optimization, which is not involved in checking them.

Run the following command from this directory with Python 3 (assertions enabled).

    python -I verify60.py

| Maximum | Inside patterns | Outside patterns | Spectra | After odd test | Minimum local score | Maximum global score |
|---|---|---|---|---|---|---|
| 5 | 34 | 23 | 136 | 136 | 0 | −7 |
| 6 | 61 | 26 | 336 | 297 | 0 | −6 |
| 7 | 89 | 28 | 91 | 42 | 0 | −1 |

