# A change of minimizer for five integers with square pair sums

Which five distinct integers make all ten pair sums perfect squares while keeping those sums as small as possible? The answer depends on how much weight we give the largest sums.

## Power sums

Write $X=(x_1,\ldots,x_5)$ in strictly increasing order. An admissible set has $x_i\in\mathbb Z$ and $x_i+x_j$ a square for every $i<j$. Zero counts as a square. For a positive integer $p$, define

$$
E_p(X)=\sum_{1\le i<j\le 5}(x_i+x_j)^p.
$$

**There is exactly one change of minimizer.** The unique minimum is attained by $A$ for $1\le p\le 11$ and by $B$ for every $p\ge 12$.

| Set | Entries | Signed total | Largest pair sum |
|:---|:---|---:|---:|
| $A$ | −4878, 4978, 6903, 12978, 31122 | 51,103 | 44,100 |
| $B$ | −5998, 7847, 9842, 11474, 30962 | 54,127 | 42,436 |
| $C$ | −2158, 2258, 4967, 19058, 33842 | 57,967 | 52,900 |

At $p=1$, each entry occurs in four pairs, so minimizing $E_1$ amounts to minimizing the signed total. Large powers put more weight on the largest pair sum. The table suggests why the minimum changes. Proving that no other set can win at an intermediate exponent is the main step.

## Upper partial sums

Let $T_k(X)$ be the sum of the $k$ largest entries. The theorem [`SquareFive.frontier`](SquareFive/Frontier.lean) verifies admissibility of $A,B,C$ and proves that every other admissible set **strictly exceeds the last row in every column**.

| Set | $T_1$ | $T_2$ | $T_3$ | $T_4$ | $T_5$ |
|:---|---:|---:|---:|---:|---:|
| $A$ | 31,122 | 44,100 | 51,003 | 55,981 | 51,103 |
| $B$ | 30,962 | 42,436 | 52,278 | 60,125 | 54,127 |
| $C$ | 33,842 | 52,900 | 57,867 | 60,125 | 57,967 |

Thus $A$ and $B$ are incomparable in the weak majorization order. Together they give its entire set of minimal elements. For example, $B$ uniquely minimizes both the largest entry and the largest pair sum, while $A$ uniquely minimizes each of $T_3,T_4,T_5$.

### Why a finite search suffices

For $S=T_5(X)>169210=5\cdot33842$, the mean of the largest $k$ entries is at least the overall mean. Consequently $T_k(X)>33842k\ge T_k(C)$ for every $k$. Only the case $S\le169210$ needs enumeration.

Write the entries as $u<v<w<x<y$. Set $d=v-u$ and let $Z,P,Q,R$ denote the squares $u+v,u+w,u+x,u+y$, respectively. Then $0\le Z<P<Q<R$ and

$$
V=2S=2(P+Q+R)+3d-Z\le338420.
$$

The other six squares are $P+d,Q+d,R+d,P+Q+d-Z,P+R+d-Z,Q+R+d-Z$. In particular $K=P+Q+d$ has three representations as a sum of two squares,

$$
K=Z+(K-Z)=P+(Q+d)=Q+(P+d).
$$

Their smaller summands satisfy $Z<P<\min(Q,P+d)$. Moreover

$$
2V-5K=(R-P)+(R-Q)+2(R-Z)+d>0.
$$

The [search](SquareFive/Search.lean) therefore uses $K<135369$. It keeps integers with at least three representations, tries both orientations of the third pair, and intersects four shifted square masks to find $R$. Parity discards tuples that would give half-integers. The five entries follow from $2u=Z-d$.

The [coverage proof](SquareFive/Soundness.lean) and [reduction](SquareFive/Bridge.lean) show that this procedure visits every admissible tuple within the bound. Lean checks [67 blocks](SquareFive/Blocks.lean) of 2,048 keys using `decide +kernel`. The eight possible parameter tuples in `accept` are an upper bound certified by the proof. Substitution gives the partial sum bounds. A separate [Python enumeration](crosscheck.py) groups differences of squares by $d$ and recovers all eight sets.

## Convex costs

For $f,g:\mathbb Z\to\mathbb Z$ with nonnegative, nondecreasing first differences, let

$$
F(X)=\sum_i f(x_i)+\sum_{i<j}g(x_i+x_j).
$$

[`SquareFive.convexFrontier`](SquareFive/Comparison.lean) proves that for every admissible $X$ other than $A,B$,

$$
\max\{F(A),F(B)\}\le F(C)\le F(X).
$$

The bound is sharp because $C$ itself is eligible. Ties are possible, for instance for constant costs.

To see how the partial sums apply, fix an increasing reference tuple $r$. Write $\Delta f(t)=f(t+1)-f(t)$ and use the supporting line inequality $f(s)-f(t)\ge\Delta f(t)(s-t)$, and likewise for $g$. The coefficient of $x_i-r_i$ in the combined lower bound is

$$
w_i=\Delta f(r_i)+\sum_{j\ne i}\Delta g(r_i+r_j).
$$

These weights are nonnegative and nondecreasing. When comparing adjacent entries, their common pair contributes equally to both weights. Every other term is ordered by monotonicity of the differences. Thus, with $D_k=T_k(X)-T_k(r)$,

$$
F(X)-F(r)\ge w_1D_5+\sum_{i=2}^5(w_i-w_{i-1})D_{6-i}.
$$

Applying this inequality to the comparisons in the table proves the claim.

### Why the switch is permanent

Take $f=0$ and $g(t)=\max(t,0)^p$. This extension is discretely convex on all integers and agrees with $t^p$ on every pair sum. The convex bound means that any strict winner between $A$ and $B$ also beats every other set.

[`SquareFive.powerSwitch`](SquareFive/Solution.lean) uses exact integer comparisons for $p=1,\ldots,15$. At $p=16$, a single pair from $A$ already satisfies $44100^{16}>E_{16}(B)$. Every pair sum of $B$ is at most $42436$, so

$$
E_{p+1}(B)\le42436\,E_p(B)<44100^{p+1}
$$

whenever $E_p(B)<44100^p$. Induction proves the strict comparison for all remaining exponents.

## Historical scope

Jean Lagrange's [1970–71 paper](https://www.numdam.org/item/SDPP_1970-1971__12__A14_0/) in §6(c) credits Jean-Louis Nicolas's computations and lists $A,B,C$ first in the table of primitive solutions on p. 20-08. Allan J. MacLeod's [Table 3](https://arxiv.org/abs/0909.1666v1) orders by the sum of absolute values, giving $A,C,B$. [Erich Friedman's problem](https://erich-friedman.github.io/mathmagic/1010.html) gives related context.

The examples and the signed minimum were known. This project independently verifies the ordering for all solutions, including nonprimitive ones, and studies upper partial sums, convex costs and the switch in powers. Priority for these extensions is unknown. The results concern five signed integers and positive integer exponents. Real exponents and the six-element problem lie outside the scope of the proof.

## Reproduce the checks

With Lean 4.35.0 and Lake on the path, run from the repository root.

```sh
lake build SquareFive.Solution
python3 crosscheck.py
```

The project uses Lean and Std with no external packages. Python is optional. To check the three statements against the independent [Challenge](SquareFive/Challenge.lean) on Linux with `bwrap` available, run `lake comparator`. The three deliberate `sorry` placeholders occur only in that statement file. The proof imports no Challenge declarations. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`. No proof uses `native_decide`.

For a separate check of the proof export with the bundled tools, run

```sh
lake env leanexport SquareFive.Solution -- SquareFive.frontier SquareFive.convexFrontier SquareFive.powerSwitch > solution.ndjson
lake env con-ron --verified --jobs=3 solution.ndjson
```

The search adapts an earlier local Lean development on five integers. [Project metadata](formalization.yaml) records its provenance, automation and review status. The repository uses the [Apache 2.0 license](LICENSE).
