# Four equally spaced fans of rays on a circle

## Theorem

Let the four starting points be $A=1$, $B=i$, $C=-1$, $D=-i$ in the complex plane. From each point draw $n$ rays, equally spaced in angle, the first pointing radially outward. Stop a ray if it reaches another starting point. A segment drawn twice counts once. Close the picture by taking a circle centered at the origin containing all the finite intersections strictly inside it, and joining consecutive exit points on that circle by straight segments. Count the regions inside this polygon.

Write $F,V,E$ for its numbers of regions, vertices and edges, respectively, including the polygon's vertices and edges. This is the convention in the illustrations of [OEIS A338421](https://oeis.org/A338421), with the vertex and edge counts in [A338422](https://oeis.org/A338422) and [A338423](https://oeis.org/A338423). The entries state conjectural formulas for $3\le n\le642$. The formulas hold for **every integer $n\ge3$**.

The table gives twice each count. In rows with modulus 48, the residue is taken modulo 48. All other rows use modulus 8.

| Residues | $2F$ | $2V$ | $2E$ |
|---|---|---|---|
| $1\bmod 8$ | $3n^2+7n-8$ | $3n^2+6n+7$ | $6n^2+13n-3$ |
| $2,6\bmod 8$ | $3n^2-4n+4$ | $3n^2-6n+18$ | $6n^2-10n+20$ |
| $3\bmod 8$ | $3n^2+7n-6$ | $3n^2+6n+3$ | $6n^2+13n-5$ |
| $4\bmod 8$ | $3n^2-8n+16$ | $3n^2-10n+34$ | $6n^2-18n+48$ |
| $5\bmod 8$ | $3n^2+7n+4$ | $3n^2+6n+23$ | $6n^2+13n+25$ |
| $7\bmod 8$ | $3n^2+7n-10$ | $3n^2+6n+3$ | $6n^2+13n-9$ |
| $0\bmod 48$ | $3n^2-31n-32$ | $3n^2-39n-110$ | $6n^2-70n-144$ |
| $8,40\bmod 48$ | $3n^2-31n+128$ | $3n^2-39n+194$ | $6n^2-70n+320$ |
| $16,32\bmod 48$ | $3n^2-31n+144$ | $3n^2-39n+226$ | $6n^2-70n+368$ |
| $24\bmod 48$ | $3n^2-31n+80$ | $3n^2-39n+114$ | $6n^2-70n+192$ |

## 1. Basic counting

The four outward rays reach the closing circle at the vertices of a larger concentric copy of the square. Hence the closing polygon contains the original square in its interior. Every finite intersection is either inside the original square or lies on a ray strictly between its starting point and its exit. It is therefore inside the closing polygon. All exits are distinct because all intersections are inside the circle and no two unbounded rays overlap. The graph is connected through the outer polygon. Euler's formula gives

$$F=E-V+1.$$

A ray can reach the opposite corner exactly when $2\mid n$. It can reach an adjacent corner exactly when $8\mid n$, since the directions to the adjacent corners have offsets $3\pi/4$ and $5\pi/4$ from the outward direction. Whenever two corners are joined, the two rays pointing toward one another give a single segment.

Away from the four corners and the closing polygon, at most four distinct lines pass through any point in this arrangement. Indeed, each such line must pass through a corner, and a given corner supplies at most one line through the point.

## 2. When $8\nmid n$

### 2.1. Every triple crossing is on an axis

Put $h=n/\gcd(n,2)$ and $K=\mathbb Q(\zeta_h)$, where $\zeta_h=e^{2\pi i/h}$. Then $4\nmid h$, so $i\notin K$. In fact $K(i)=\mathbb Q(\zeta_{\mathrm{lcm}(h,4)})$ has twice the degree of $K$ by the cyclotomic degree formula.

The line of a ray at the corner $u$ with angular offset $\theta$ from the outward direction has the equation

$$z-u^2X\overline z=u(1-X),\qquad X=e^{2i\theta}\in K.$$

This follows by requiring $(z-u)/(u e^{i\theta})$ to be real. At any noncorner triple crossing we can choose three distinct corners, one for each line. After a rotation they are $A,B,C$. The distinct lines from $A$ and $C$ meet, so the two linear equations for $z,\overline z$ are independent, with coefficients in $K$. Consequently $z,\overline z$ belong to $K$. The equation from $B$ reads $z+Y\overline z=i(1-Y)$, with $Y\in K$. It forces $Y=1$, so this is the vertical axis. A fourth distinct line from $D$ at such a point is impossible. The same reasoning for $D$ would force it to be the very same axis.

For odd $n$, the ray from $B$ on this axis points upward. Each ray from $A$ at angle strictly between $\pi/2$ and $3\pi/4$ meets it above $B$. Reflection in the axis supplies the ray from $C$. There are no other crossings of three lines with this choice of corners. Rotating by quarter turns gives exactly

$$T=4\left(\left\lfloor\frac{3n}{8}\right\rfloor-\left\lfloor\frac n4\right\rfloor\right)$$

triple crossings.

For even $n$, the whole axis is present, drawn as one segment and two outward rays. The intersections on the positive vertical axis away from the corners and center are obtained from angles strictly between $\pi/2$ and $\pi$ from $A$. None points to $B$, since $8\nmid n$. The same reflection and rotation count gives

$$T=4\left(\frac n2-1-\left\lfloor\frac n4\right\rfloor\right).$$

The center itself is an ordinary crossing of the two axes. Every other noncorner crossing involving an axis is a triple crossing, by reflection.

### 2.2. Counting pairs of rays

For this step only, extend all rays indefinitely. We count intersections of nonparallel pairs from distinct corners strictly forward on both rays. If $n$ is even, two rays then cover each noncorner point of an axis along the axis. We will correct for this multiplicity.

For the opposite pair of corners $A,C$, two rays in the upper half-plane have angles $2\pi k/n$ and $\pi-2\pi j/n$ with $1\le k,j<n/2$. At height $y>0$, the horizontal coordinates on them are $1+y\cot(2\pi k/n)$ and $-1+y\cot(\pi-2\pi j/n)$. Thus they meet there precisely if $k+j>n/2$. For $n=2m+1$, there are $m(m+1)/2$ such pairs. For $n=2m$, there are $(m-1)(m-2)/2$. Doubling for the lower half-plane gives the following count per pair of opposite corners.

$$H=\begin{cases}
m(m+1),&n=2m+1,\\
(m-1)(m-2),&n=2m.
\end{cases}$$

For the adjacent pair $A,B$, measure the two interior base angles of a triangle with base $AB$ in units of $2\pi/n$. The direction of $AB$ has angle $3\pi/4$. Reflection in the line $y=x$ exchanges the corners and preserves each side of the line $AB$, so the two base angles on a chosen side have exactly the same possible values. Put $r=\{3n/8\}$, where braces denote fractional part. On one side the angles are $r+k,r+j$, and on the other $1-r+k,1-r+j$, for nonnegative integers $k,j$. The necessary and sufficient condition is that the sum be strictly less than $n/2$. Thus the count per adjacent pair is

$$J=\binom{\lceil n/2-2r\rceil+1}{2}+\binom{\lceil n/2-2(1-r)\rceil+1}{2}.$$

This uses the elementary count of nonnegative pairs with $k+j<x$, and includes the case of a zero count. Altogether the pair count is $P=2H+4J$.

### 2.3. Correcting multiplicities

For odd $n$, each triple is counted three times in $P$. It creates one vertex and cuts three rays. Every other intersection counted in $P$ cuts two rays and creates one vertex. Adding the four corners, the original $4n$ rays, and the $4n$ closing vertices and edges gives

$$V=4+4n+P-2T,\qquad E=8n+2P-3T.$$

For even $n$, the axis multiplicity in the extended-ray count makes each triple contribute five pairs, one between the two nonaxial rays and four involving the axis. The center contributes four pairs. All remaining $P-5T-4$ pairs correspond to distinct ordinary crossings. In the actual drawing there are $4n-4$ unbounded rays and two diameter segments before cutting at the crossings. Thus

$$
\begin{aligned}
V&=4+(4n-4)+(P-5T-4)+T+1=4n+P-4T-3,\\
E&=(4n-2)+(4n-4)+2(P-5T-4)+3T+2=8n+2P-7T-12.
\end{aligned}
$$

To check the arithmetic, for $n=8q+s$ the ordered pair of ceilings in $J$ has the following offsets from $(4q,4q)$.

| $s$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| Offsets | $(0,0)$ | $(0,1)$ | $(2,0)$ | $(1,1)$ | $(1,3)$ | $(3,2)$ | $(3,3)$ |

Substitution gives all the asserted rows for $8\nmid n$.

## 3. When $8\mid n$

Put $M=n/2$, so that $4\mid M$. In this case the drawing consists of full lines, clipped at the polygon. From each corner we have all $M$ line directions in $(\pi/M)\mathbb Z$ modulo $\pi$. For a line joining two corners, the segment between them and the two outward rays together give the full line.

There are $L=4M-6$ distinct lines because each of the six lines joining two corners has been listed twice. Two directions (horizontal and vertical) have three lines each, two directions (the sides of the square) have two each, and the other $M-4$ directions have four each. Exactly $M$ distinct lines meet at each corner. Hence the number of nonparallel pairs meeting away from the corners is

$$P=\binom L2-2\binom32-2\binom22-(M-4)\binom42-4\binom M2=6M^2-30M+37.$$

Write $T,Q$ for the numbers of noncorner intersections of exactly three and exactly four lines. At a triple, three pairs give one vertex and three line cuts. At a quadruple, six pairs give one vertex and four cuts. The outer polygon has $2L$ vertices and edges. Counting also the four corners and the $4M$ cuts at them gives

$$
\begin{aligned}
V&=4+2L+P-2T-5Q,\\
E&=3L+4M+2P-3T-8Q.
\end{aligned}
$$

We will show that, writing $[d\mid M]$ for $1$ if $d$ divides $M$ and $0$ otherwise,

$$
\begin{aligned}
T&=6M-24-8[8\mid M]+64[24\mid M],\\
Q&=M-4+8[3\mid M].
\end{aligned}
\tag{1}
$$

### 3.1. The equation for three concurrent lines

Choose three distinct lines through a noncorner point. They come from three distinct corners, which after rotation we may call $A,B,C$. Let their line directions be $a,\pi/2+b,c$, respectively, where all offsets are multiples of $\pi/M$ modulo $\pi$. The first and third directions are distinct. Put $\delta=a-c$ and $s=a+c$. Intersecting the lines from $A,C$ gives

$$x=\frac{\sin s}{\sin\delta},\qquad
y=\frac{\cos\delta-\cos s}{\sin\delta}.$$

The line from $B$ requires $x\cos b+(y-1)\sin b=0$. Substitution gives

$$\sin(s-b)+\sqrt2\sin b\sin(\delta+3\pi/4)=0.\tag{2}$$

Define
$$u=s-b,\qquad w=\delta+3\pi/4,\qquad
\lambda(t)=(1-e^{2it})(1-e^{-2it})=4\sin^2t.$$

Squaring (2) gives the necessary relation
$$\lambda(b)\lambda(w)=2\lambda(u).\tag{3}$$

All angle congruences below are modulo $\pi$ unless indicated otherwise. Equation (2) is evaluated with the specified representatives for $a,b,c$. Changing any one of these by $\pi$ merely changes the overall sign.

### 3.2. Three geometric families

**Axis.** If $b=0$, the line from $B$ is the vertical axis. Of the $M$ lines from $A$, exclude the vertical line, the horizontal one through the center, and the two through $B,D$. The remaining $M-4$ intersections with the axis are triples by reflection, each with the same line from $B$ and $D$. The horizontal axis contributes the same number, so these give $2(M-4)$ distinct triples in the whole arrangement.

For the remaining cases exclude the axes. In particular $b\ne0$. Also $b\ne\pi/4,3\pi/4$ because then the line from $B$ goes through $A$ or $C$, and a noncorner meeting with its line from that same corner would make two chosen lines coincide.

**Unit circle.** If $e^{2iw}$ has order four, then $\delta=0$ or $\delta=\pi/2$. The first is impossible. In the second case the lines from $A,C$ are perpendicular, so their intersection lies on the original unit circle. Conversely, the direction of the chord joining points with arguments $\alpha,\beta$ is $(\alpha+\beta)/2+\pi/2$ modulo $\pi$. Thus the possible noncorner points on the circle are exactly the $M$-th roots of unity other than the four corners. Each has distinct chords from all four corners. They contribute $M-4$ quadruples.

**The case $w=0$.** Here $\delta=\pi/4$, and equation (2) says that $b=s$. Hence
$$c=a-\pi/4,\qquad b=2a-\pi/4.$$
Among the $M$ choices of $a$, exclude $0,\pi/4,\pi/2,3\pi/4$. The first two give a corner because $a=0$ or $c=0$. The other two give a line through $B$ from $C$ or $A$, respectively. Every remaining choice has two distinct lines from $A,C$ meeting away from all corners. Neither passes through $D$, as the directions to $D$ would be $a=\pi/4$ or $c=3\pi/4$. Their intersection determines the prescribed line from $B$ by (2). Exclude also the solutions of $b=0$ already handled on the axis, namely $\pi/8$ and $5\pi/8$ for $a$, present exactly when $8\mid M$. Consequently this family gives

$$M-4-2[8\mid M]\tag{4}$$

concurrences for the fixed choice $A,B,C$. Some of these will be quadruples.

### 3.3. Bounding the remaining orders by field norms

For any offset $t$ let $d(t)$ be the multiplicative order of $e^{2it}$. If $d(t)=d>1$, in $K=\mathbb Q(\zeta_M)$ we have

$$
\nu(\lambda(t))=
\frac{v_2(|N_{K/\mathbb Q}(\lambda(t))|)}{[K:\mathbb Q]}
=\begin{cases}
2/\varphi(d),&d\text{ is a power of }2,\\
0,&\text{otherwise}.
\end{cases}
\tag{5}
$$

Here $v_2$ is the exponent of $2$ in a positive integer. Indeed, the norm of $1-e^{2it}$ in $\mathbb Q(\zeta_d)$ is the cyclotomic value $\Phi_d(1)$, and the inverse root gives the same norm. Passing to $K$ raises each norm to the power $[K:\mathbb Q(\zeta_d)]$. The identity $\prod_{e\mid d,\ e>1}\Phi_e(1)=d$ follows by evaluating $(X^d-1)/(X-1)$ at $1$. By induction $\Phi_d(1)=p$ when $d$ is a positive power of a prime $p$, and equals $1$ otherwise. This proves (5).

We have excluded zero factors and order four on the left of (3). By multiplicativity of the norm,

$$\nu(\lambda(b))+\nu(\lambda(w))=1+\nu(\lambda(u)).$$

If a left factor has order two, its value is $4$. Thus $\lambda(u)$ is twice the other factor and has valuation at least $1$. Its order is two or four. Order two would make the other left factor equal $2$, of order four, already excluded. Order four makes the other factor equal $1$, of order six.

If neither left factor has order two, each valuation is at most $1/2$. Both must equal $1/2$, so both orders are eight. The possible values of each factor are $2\pm\sqrt2$. Equal signs would give $\lambda(u)=3\pm2\sqrt2$. This is impossible because one conjugate is greater than $4$, whereas every conjugate of $\lambda(u)$ lies in $[0,4]$. Opposite signs give $\lambda(u)=1$, of order six.

Thus the remaining possibilities for $(d(b),d(w),d(u))$ are exactly the three rows considered next.

### 3.4. Counting the exceptional triples while keeping the sign

Take $b,w,u$ in $[0,\pi)$. For chosen representatives of $a,c$, write $a+c-b=u+k\pi$ and $a-c+3\pi/4=w+\ell\pi$. The three sines of $b,w,u$ are positive. Consequently (2) holds after (3) exactly when $k-\ell$ is odd. Equivalently the unique required offsets $a,c$ modulo $\pi$ satisfy

$$
\begin{aligned}
2a&\equiv b+u+w+\pi/4\pmod{2\pi},\\
2c&\equiv b+u-w-\pi/4\pmod{2\pi}.
\end{aligned}
\tag{6}
$$

Use units of $\pi/24$ in the following table. All choices within a row are independent, subject in the last row to one of $b,w$ lying in $\{3,21\}$ and the other in $\{9,15\}$. This is exactly the opposite-sign condition above.

| Orders $(d(b),d(w),d(u))$ | $b$ | $w$ | $u$ | Number for $A,B,C$ |
|---|---|---|---|---|
| $(2,6,4)$ | $12$ | $4,20$ | $6,18$ | $4[3\mid M]$ |
| $(6,2,4)$ | $4,20$ | $12$ | $6,18$ | $4[3\mid M]$ |
| $(8,8,6)$ | $3,9,15,21$ | $3,9,15,21$ | $4,20$ | $16[24\mid M]$ |

To check the table, compute $a,c$ by taking the least nonnegative residues of $b+u+w+6$ and $b+u-w-6$ modulo $48$ and then dividing by two. For each of the first two rows the possible $a$ values are $\{4,14,20,22\}$ and the possible $c$ values are $\{2,4,10,20\}$. These are even, so all exist when $12\mid M$, equivalent here to $3\mid M$. In the last row the sets are $\{4,7,11,14,19,20,22,23\}$ and $\{1,2,4,5,10,13,17,20\}$, respectively. The orders require $24\mid M$, which also suffices. None of these sets contains a multiple of six. Thus neither line from $A,C$ goes through another corner. They are nonparallel because $\delta=w-3\pi/4$ is nonzero. Equation (6) ensures the distinct third line from $B$ meets them. Each resulting point determines the three offsets, hence also its row and parameters, uniquely.

### 3.5. Deciding which of these points have a fourth line

We are now off both axes and off the unit circle. The preceding lists also show that no line in any remaining concurrence goes through two corners. A line from $D$, if present, must be a fourth distinct line. A half turn exchanges the roles of $A,C$ and sends $D$ to $B$. In the test for this fourth line, the parameter replacing $w$ is

$$w'=c-a+3\pi/4\equiv \pi/2-w.$$

Write $d$ for the offset of the line from $D$ relative to its outward direction, so $u'=a+c-d$ replaces $u$. Applying the complete list again gives the following.

* If $w=0$, the fourth line requires $w'=\pi/2$, which is the second exceptional row. Conversely, in that row $w=\pi/2$, so $w'=0$ and the line with offset $d=a+c$ from $D$ satisfies (2) after the half turn. It is present because $a+c$ is a multiple of $\pi/M$. Hence the second row gives four quadruples when $3\mid M$, and its half turn gives four more in the $w=0$ family. The two groups are disjoint because their $w$ values differ.
* In the first row $w'$ has order three, which is excluded by the list.
* In the last row $w'$ has order eight. The only possible fourth line must again use the last row. We would have $u',u\equiv\pm\pi/6$. Equality $u'=u$ gives $d=b$, making the two distinct lines from $B,D$ parallel. Otherwise $d-b\equiv u-u'\equiv\pm\pi/3$, impossible since $b,d$ must both be odd multiples of $\pi/8$.

There are therefore $8[3\mid M]$ off-circle quadruples. Including the circle gives the asserted $Q$ in (1).

For the fixed choice $A,B,C$ the nonaxial, off-circle count before removing quadruples is

$$M-4-2[8\mid M]+8[3\mid M]+16[24\mid M].$$

Subtract the $8[3\mid M]$ quadruples. Every remaining triple uses exactly one choice of three corners since none of its lines joins two corners. There are four such choices, with identical counts by rotation. Adding the axis triples proves

$$T=2(M-4)+4\big(M-4-2[8\mid M]+16[24\mid M]\big),$$

which is (1).

### 3.6. Substitution

With $M=n/2$ the counting formulas reduce to

$$
\begin{aligned}
V&=6M^2-39M+97+16[8\mid M]-40[3\mid M]-128[24\mid M],\\
E&=12M^2-70M+160+24[8\mid M]-64[3\mid M]-192[24\mid M].
\end{aligned}
$$

The divisibility tests on $M$ distinguish precisely the last four rows of the theorem. Finally $F=E-V+1$ gives the region counts in every case. This completes the proof.

## Source and scope

Lars Blomberg proposed the three formulas in [A338421](https://oeis.org/A338421), [A338422](https://oeis.org/A338422) and [A338423](https://oeis.org/A338423). The closing polygon is described in the comments of A338421.

The [Left to Solve result for the edges](https://lefttosolve.com/p/oeis-a338423) credits cdev9 with a Lean proof of the finite-range statement on December 10, 2026. The [Lean source](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a338423.lean) also contains results beyond that range. Its lemmas DD_iff and DD_iff_fs give a concurrence identity and a classification by a different argument. Its lemma edge_T gives a counting algorithm for edges for every positive integer $n$. As a cross-check, the 24 exceptional triples $(a,b,c)$ from Section 3.4 agree exactly with the entries of its list SL after each index $x$ is converted to $(x/2)\bmod24$ in units of $\pi/24$. The final comparison with the proposed edge formula uses $3\le n\le642$.

The argument above uses cyclotomic norms to restrict the possible orders and counts triple and quadruple crossings explicitly. It gives all three closed forms for every $n\ge3$ without relying on a computational extrapolation. This document is a mathematical proof written for human review. It makes no claim of priority.
