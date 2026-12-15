# Vojta Conjecture

> **Verification status:** Lean `v4.34.1` (`Mathlib d13f23b7`) · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project: `project-06`

## 1. What the Theorem Asserts

How much of the height of an algebraic point can be explained by the *distinct* primes at which it meets a divisor?
Vojta's conjecture predicts that, outside a proper closed exceptional set, counting those primes without their full intersection multiplicities suffices to control the combined canonical and boundary heights, up to a discriminant term and an arbitrarily small multiple of a big-divisor height.

### The height inequality

Let $k$ be a number field, $V$ a variety over $k$ in the formalized scheme setting, and $K,D,A$ divisors on $V$, with $K$ canonical, $D$ normal crossings, and $A$ big.
These [divisor conditions](../deobfuscated/Arithmetic/project-06/src/Statements/VojtaConjecture.lean#L142-L165) have concrete geometric content: $K$ is the divisor of a nonzero rational top differential form, normal crossings are tested at closed points, and bigness requires at least $cm^{\dim V}$ independent sections of $mA$ for some $c>0$ and arbitrarily large $m$.

Fix Weil local heights $\lambda_K,\lambda_D,\lambda_A$, a finite set $S$ of places of $k$, and $\varepsilon>0$.
For a finite extension $F/k$ and a point $P\in V(F)$, write $n=[k:\mathbb Q]$, $d=[F:\mathbb Q]$, and define the [relative height and truncated counting function](../deobfuscated/Arithmetic/project-06/src/Statements/VojtaConjecture.lean#L170-L186) by

$$
h_\lambda(P)=\frac{1}{[F:k]}\sum_w\lambda(P,w),
\qquad
N^{(1)}_{\lambda,S}(P)=
\frac{1}{[F:k]}\sum_{w\nmid S}
\min\{\lambda(P,w),\log\operatorname{Norm}(w)\}.
$$

Here $w\nmid S$ means that $w$ lies over no place in $S$, and the [logarithmic norm](../deobfuscated/Arithmetic/project-06/src/Statements/VojtaConjecture.lean#L69-L86) is zero at infinite places.
At a finite place where the local height is $m\log\operatorname{Norm}(w)$ with $m\ge1$, truncation retains exactly one copy of $\log\operatorname{Norm}(w)$, however large $m$ is.

Dividing the relative heights by $n$ gives the absolute normalization used in the [formal inequality](../deobfuscated/Arithmetic/project-06/src/Statements/VojtaConjecture.lean#L322-L325):

$$
\frac{h_{\lambda_K}(P)+h_{\lambda_D}(P)}{n}
\le
\frac{N^{(1)}_{\lambda_D,S}(P)}{n}
+\varepsilon\frac{h_{\lambda_A}(P)}{n}
+\mathrm{err}.
$$

The theorem gives two forms of this inequality, each covering both bounded and unrestricted extension degree.
Their common arithmetic invariant is the [logarithmic root discriminant](../deobfuscated/Arithmetic/project-06/src/Statements/VojtaConjecture.lean#L332),

$$
\delta(F)=\frac{\log|\operatorname{discr}(F)|}{d}.
$$

### The qualitative form

For every choice of the data above, the [both-degrees assertion](../deobfuscated/Arithmetic/project-06/src/Statements/VojtaConjecture.lean#L347-L359) gives the following conclusions:

- **Bounded degree.** For every $r\in\mathbb N$, there exist a proper closed set $Z\subsetneq V$ and a constant $C$ such that the inequality holds with $\mathrm{err}=\delta(F)+C$ whenever $[F:k]\le r$ and $P\notin Z$.
- **Arbitrary degree.** There exist a proper closed set $Z\subsetneq V$, an exponent $B\in\mathbb N$, and a constant $C$ such that the inequality holds with $\mathrm{err}=C(\log(2d))^B(1+\delta(F))$ for **all** finite extensions $F/k$ and all $P\notin Z$.

In both cases $Z$ contains the supports of $K,D,A$.
The distinction is uniformity: the bounded-degree assertion retains coefficient one on $\delta(F)$, whereas the unrestricted assertion permits a logarithmic loss in $d$ but chooses $Z,B,C$ independently of $F$.

### The explicit form

The [effective assertion](../deobfuscated/Arithmetic/project-06/src/Statements/VojtaConjecture.lean#L334-L345) makes that trade-off quantitative.
Given presentation data $\Delta$ of size $g\in\mathbb N$, put $j=\lfloor\varepsilon^{-1}\rfloor$.
Define the [base-2 tower](../deobfuscated/Arithmetic/project-06/src/Statements/VojtaConjecture.lean#L12-L14) by $T_0(x)=x$ and $T_{h+1}(x)=2^{T_h(x)}$.
The two [explicit complexity bounds](../deobfuscated/Arithmetic/project-06/src/Statements/VojtaConjecture.lean#L252-L262) are

$$
G(b)=T_5\!\left(10^{16}(b+1)^5\right),
\qquad
T(b,j)=T_3\!\left((j+2)^{2^{\,2\cdot10^{15}(b+1)^5}}\right).
$$

For a positive integer $N$ satisfying the prescribed [Weil modulus conditions](../deobfuscated/Arithmetic/project-06/src/Statements/VojtaConjecture.lean#L274-L319), the [local-height contribution](../deobfuscated/Arithmetic/project-06/src/Statements/VojtaConjecture.lean#L327-L328) is

$$
W=(8+\varepsilon)\log N+
2\left(\log 2+\sum_{v\in S}\log\operatorname{Norm}(v)\right).
$$

In each regime the inequality holds outside the explicit set $\Delta.\mathrm{exceptional}(\max\{G(g),B\})$, with the following parameters:

| Degree regime | Index bound $B$ | Error $\mathrm{err}$ |
|---|---|---|
| $[F:k]\le r$ | $T(g+rn,j)$ | $\delta(F)+B+W$ |
| All finite $F/k$ | $T(g,j)$ | $2^B(B+W)(\log(2d))^B(1+\delta(F))$ |

The unrestricted bound is particularly revealing: the field degree enters the error, but **not** the complexity of the exceptional set.

## 2. The Core Mathematical Strategy

The difficulty is precisely what truncation discards.
A point may meet $D$ to very high order at a single prime, yet that prime contributes only once to the counting function.
Summing the untruncated local heights therefore cannot by itself prove the inequality.
The proof needs both a geometric criterion for excluding exceptional points and an arithmetic estimate that controls the remaining loss uniformly over extensions.

### Turn exceptional behavior into bounded polynomial relations

The geometric presentation supplies affine coordinates and a distinguished tuple $\tau$ of length $\dim V$.
Its [size conditions](../deobfuscated/Arithmetic/project-06/src/Statements/VojtaConjecture.lean#L218-L238) control the algebraic relations of chart coordinates and local divisor equations over $\tau$.
Bigness has a concrete witness as well: sections $\sigma_0,\ldots,\sigma_{\dim V}$ of some $mA$, with $\sigma_0\ne0$ and the ratios $\sigma_i/\sigma_0$ for $i>0$ algebraically independent over $k$.

For an integer polynomial $H=\sum_\alpha c_\alpha X^\alpha$, the [level-$e$ complexity condition](../deobfuscated/Arithmetic/project-06/src/Statements/VojtaConjecture.lean#L22-L29) is

$$
\deg H\le e,\qquad \sum_\alpha |c_\alpha|\le 2^e.
$$

These two constraints work together: the degree bounds the possible monomials, and the coefficient sum bounds every integer coefficient.
Consequently only finitely many such polynomials occur in a fixed number of variables.
Their non-unit loci can therefore be added to the divisor supports, chart complements, and non-unit locus of $\sigma_0$ without losing closedness.

Properness requires a separate argument.
At the generic point, every nonzero rational function is a unit, and algebraic independence prevents a nonzero polynomial in the distinguished coordinates from vanishing identically.
Thus the [exceptional set misses the generic point](../deobfuscated/Arithmetic/project-06/src/P/PolynomialBoundedMono_M11458.lean#L127-L150), even at the enormous levels required by the tower bounds.

### Separate the field-degree loss from the discriminant loss

Outside that set, the proof can compare local divisor equations across the chosen charts.
The arithmetic inputs include a basis of adapted derivations, valuation centers, approximation on the scheme, and finite-set reduction using valuative independence and a trace polynomial.
Together they supply the [valuation and height reduction](../deobfuscated/Arithmetic/project-06/src/P/PolynomialBoundedMono_M11458.lean#L257-L286) with the compatibility needed to pass from place estimates to global heights.

For unrestricted degree, the [uniform place estimate](../deobfuscated/Arithmetic/project-06/src/P/UniformErrorVojtaIndexLogPow_M45611.lean#L7-L9) has error

$$
B\bigl(d(1+\log d)^B+L\bigr),
$$

where $L$ is the logarithmic error parameter of the place estimate.
The crucial feature is the **additive** separation of $L$ from the degree-dependent term.
After normalization, the final [real-variable comparison](../deobfuscated/Arithmetic/project-06/src/P/PolynomialBoundedMono_M11458.lean#L237-L256) gives, for $d\ge1$ and $x,c\ge0$,

$$
B\bigl((1+\log d)^B+x\bigr)+c
\le
2^B(B+c)(\log(2d))^B(1+x).
$$

Taking $x=\delta(F)$ and $c=W$ explains the exact shape of the unrestricted error.
The bounded-degree argument instead uses a separate additive estimate, absorbing the degree bound into $B$ while preserving coefficient one on the discriminant.

## 3. Step-by-Step Proof Spine

1. **Construct the geometric and arithmetic inputs.**  
   The [height-induction and duality results](../deobfuscated/Arithmetic/project-06/src/P/HeightInductionHypotheses_M80866.lean#L46-L69) bring together bihomogeneous height bounds from a differential-matrix model, finite-place bounds, scheme valuation approximation, and a field-matrix estimate.
   The resulting `absolute_value_duality_laws.dual` supplies the adapted derivation basis used in the final reduction.

2. **Choose a presentation and isolate its exceptional locus.**  
   The [presentation existence theorem](../deobfuscated/Arithmetic/project-06/src/P/PolynomialBoundedMono_M11458.lean#L77-L94) produces data of some finite size $g$.
   The [finite coefficient-box argument](../deobfuscated/Arithmetic/project-06/src/P/PolynomialBoundedMono_M11458.lean#L14-L38) then makes the polynomial exclusions finite.
   The [geometric lemmas](../deobfuscated/Arithmetic/project-06/src/P/PolynomialBoundedMono_M11458.lean#L127-L164) prove closedness, properness, and monotonicity in the complexity level, and show that every remaining point lies in every chart and avoids all three divisor supports.

3. **Put the local heights on a common scale.**  
   The [integer norm construction](../deobfuscated/Arithmetic/project-06/src/P/PolynomialBoundedMono_M11458.lean#L95-L126) produces $R\in\mathbb N_{>0}$ whose norm differs from one at every place in $S$ and whose logarithm is exactly $\log 2+\sum_{v\in S}\log\operatorname{Norm}(v)$.
   This identifies the finite-set contribution to $W$; the [logarithmic scale and local-to-global estimate](../deobfuscated/Arithmetic/project-06/src/P/PolynomialBoundedMono_M11458.lean#L165-L236) connect the local models to the desired height inequality.

4. **Supply both uniform error estimates.**  
   For unrestricted degree, `uniform_error_vojta_index_log_pow` combines `field_bound_of_vojta` with `logarithmic_inequality` to obtain the [explicit logarithmic place error](../deobfuscated/Arithmetic/project-06/src/P/UniformErrorVojtaIndexLogPow_M45611.lean#L7-L9).
   The [final quantitative argument](../deobfuscated/Arithmetic/project-06/src/P/PolynomialBoundedMono_M11458.lean#L301-L315) pairs it with `uniform_error_add_vojta_index` for bounded degree and proves that the tower index is monotone in both arguments.
   This permits enlargement of the complexity bound without invalidating earlier estimates.

5. **Close the explicit theorem and deduce the qualitative one.**  
   The [theorem `vojta_index_estimate`](../deobfuscated/Arithmetic/project-06/src/P/PolynomialBoundedMono_M11458.lean#L309-L315) supplies every input to `valuation_bound_of_vojta_and_height`, including the finite-set reduction, valuation centers, and approximation.
   The [qualitative reduction](../deobfuscated/Arithmetic/project-06/src/P/PolynomialBoundedMono_M11458.lean#L287-L300) then retains the proper exceptional sets and absorbs the explicit constants into existential bounds, yielding [`vojta_conjecture_holds_1`](../deobfuscated/Arithmetic/project-06/src/P/PolynomialBoundedMono_M11458.lean#L317).

6. **Recover the public statement.**  
   The [proved wrapper](../deobfuscated/Arithmetic/project-06/src/Statements/VojtaConjectureProved.lean#L1-L5) applies `VojtaConjectureDefinitions_2.iff.mpr` to the pair of results.
   Both the explicit and qualitative assertions are therefore proved together, with **no outstanding conjectural hypotheses**.

## 4. Verification & Reproducibility

| Project | Proved target | Axiom receipt |
|---|---|---|
| `project-06` | [`Statements.VojtaConjectureProved`](../deobfuscated/Arithmetic/project-06/src/Statements/VojtaConjectureProved.lean#L1-L5) | [Verified dependencies](../receipts/axioms/project-06__VojtaConjectureProved.txt) |

The single public theorem `VojtaConjectureProof.statement_proved_2` proves `VojtaConjecture.Statement`, covering [both the explicit and qualitative forms](../deobfuscated/Arithmetic/project-06/src/Statements/VojtaConjecture.lean#L373-L388).
Its only axiomatic dependencies are `propext`, `Classical.choice`, and `Quot.sound`.

To rebuild from the `project-06` root:

```sh
lake build Statements.VojtaConjectureProved
```
