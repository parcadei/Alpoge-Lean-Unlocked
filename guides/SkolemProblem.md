# Skolem Problem

> **Verification status:** Lean `v4.34.1` (`Mathlib d13f23b7`) · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project: `project-03`

## 1. What the Theorem Asserts

Given an integer linear recurrence and its initial values, **an algorithm decides whether the sequence ever vanishes, and a second algorithm computes its entire zero set**. The theorem also gives an explicit search cutoff, a period depending only on the recurrence order, and separate positivity bounds for simple recurrences.

These results form the seven conjuncts of [`SkolemProblem.Statement`](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemProblem.lean#L172-L179).

### The recurrence and its zero-search bound

Let $N,M\in\mathbb N$, and let $c,u_0:\operatorname{Fin}N\to\mathbb Z$ satisfy $|c_i|\le M$ and $|u_0(i)|\le M$ for every $i$. For $N>0$, the sequence has initial values $u_i=u_0(i)$ for $0\le i<N$ and satisfies

$$
u_{m+N}=\sum_{i=0}^{N-1}c_i\,u_{m+N-1-i}
\qquad(m\in\mathbb N).
$$

Thus $c_0$ multiplies the most recent term. For $N=0$, the sequence is identically zero by definition. See the [sliding-window recurrence and bound predicate](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemProblem.lean#L20-L28).

For every such choice of data, the theorem gives the equivalence

$$
\exists m\in\mathbb N,\ u_m=0
\quad\Longleftrightarrow\quad
\exists m\le B(N,M),\ u_m=0.
$$

The substantive direction is from left to right: **if a zero exists, the first zero occurs no later than $B(N,M)$**.

### The exact cutoff and period

Write $E_0(x)=x$ and $E_{h+1}(x)=2^{E_h(x)}$, following the [formal tower definition](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemProblem.lean#L12-L14). Set

$$
F=N!,\qquad P=P(N)=\bigl((2F)^{F+1}\bigr)!.
$$

The following auxiliary quantities separate the dependence on the input height $M$ from the sixfold exponential tower:

$$
\begin{aligned}
R&=N^2(M+1)^P(2P)^N F\bigl(N^N(M+1)^N\bigr)^N,\\
W&=E_6(2N+F+440),\\
S&=1+P(M+1)+NR+2(N+1)(F+1)F^3(M+2),\\
T&=(N+1)(F+1)WS+R+1.
\end{aligned}
$$

Then the explicit search cutoff is

$$
\boxed{B(N,M)=(N+1)P(T+1)+N+P.}
$$

This is the [closed-form expression `skolemExplicit_1`](../deobfuscated/Arithmetic/project-03/src/P/NatPowLePowOfLe_M74068.lean#L8-L14), identified with the [public definition `skolemExplicit`](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemProblem.lean#L94-L102) by [definitional equality](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemProblemProved.lean#L20-L24). The theorem proves that $B$ is computable in both arguments; in fact, the proof establishes primitive recursiveness.

### The complete zero set

The same cutoff marks the beginning of a periodic **zero pattern**. For all $m,m'>B(N,M)$,

$$
m\equiv m'\pmod{P(N)}
\quad\Longrightarrow\quad
(u_m=0\ \Longleftrightarrow\ u_{m'}=0).
$$

Only vanishing is periodic, not necessarily the sequence itself. Moreover, $P(N)$ is a guaranteed period, not necessarily the least one. Its definition takes the factorial of the [torsion bound](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemProblem.lean#L57) evaluated at $N!$; the [periodicity predicate](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemProblem.lean#L69-L72) uses a **strict** lower cutoff.

For arbitrary input lists of integers, a computable function returns a finite list $L$ of indices and a finite list $D$ of pairs of natural numbers such that, for every $m\in\mathbb N$,

$$
u_m=0
\quad\Longleftrightarrow\quad
m\in L\ \lor\
\exists(a,d)\in D,\quad a\le m\ \land\ m\bmod d=a\bmod d.
$$

The [list-based specification](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemProblem.lean#L30-L37) takes the coefficient-list length as the order, pads missing initial entries with zero, and ignores excess initial entries. Both the zero-existence decision and the complete zero-set computation therefore apply to every pair of integer lists.

### Positivity for simple recurrences

For this separate assertion, the coefficients are indexed in the opposite order. Given $k,H\in\mathbb N$, $a:\operatorname{Fin}k\to\mathbb Z$ and $u:\mathbb N\to\mathbb Z$, consider

$$
u_{m+k}=\sum_{i=0}^{k-1}a_i u_{m+i},
\qquad
\chi_a(X)=X^k-\sum_{i=0}^{k-1}a_iX^i.
$$

The [simplicity condition](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemProblem.lean#L47-L55) requires $\chi_a\in\mathbb Q[X]$ to be separable with nonzero constant term, with coefficients and initial values bounded in absolute value by $H$.

Here **positivity means nonnegativity**. The theorem supplies a [computable Boolean decision procedure on simple inputs](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemProblem.lean#L142-L158) and two uniform bounds with the [same explicit threshold](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemProblem.lean#L166-L168):

$$
\boxed{Q(k,H)=E_7(k!+H+490).}
$$

- **Eventual nonnegativity:** If $u_m\ge0$ for all sufficiently large $m$, then $u_m\ge0$ for every $m\ge Q(k,H)$.
- **Finite verification:** If $u_m\ge0$ for every $m\le Q(k,H)$, then $u_m\ge0$ for every $m\in\mathbb N$.

The second assertion rules out a first negative term beyond the cutoff; the first bounds the last possible negative term whenever negativity eventually ceases.

## 2. The Core Mathematical Strategy

A search for zeros terminates as soon as it finds one. The difficulty is certifying that a search which has found nothing **can safely stop**. Classical Skolem–Mahler–Lech periodicity describes the shape of the zero set, but the existence of an unspecified periodic tail does not tell us where to stop searching.

The proof addresses two distinct quantitative questions: how late a first zero can occur, and how late two indices in the same residue class can disagree about vanishing. The distinction matters because a bound on the first zero alone says nothing about subsequent zeros.

The arithmetic reduction uses an exponential-polynomial vanishing criterion together with integer-field and finite-ring principles, logarithmic height estimates, and polynomial bounds for extensions and intermediate fields. A key input, [`exp_polynomial_coeffs_zero_of_initial_zeros`](../deobfuscated/Arithmetic/project-03/src/P/SkolemParameterBound_M85133.lean#L27-L38), turns initial vanishing into a conclusion about the coefficients of an exponential polynomial. This is the algebraic distinction between encountering individual zeros and certifying an identity.

The reduction accepts two numerical inputs: a three-argument arithmetic bound and a two-argument uniform polynomial bound. The proof supplies both, first in a form suited to computability and separately in a form suited to explicit estimation. **Neither arithmetic estimate remains an open hypothesis.**

Once the periodicity threshold is effective, the complete zero set has a concrete finite description. Record the zeros through $B$, then inspect the next $P$ terms. For each zero $a$ in that block, include the progression $a+P\mathbb N$. Every later index has exactly one representative in the block, so periodicity proves both that no zero is missed and that no nonzero term is included.

The explicit formula explains the cost of making this argument uniform. The factorial in $P$ supplies a common multiple of every positive integer up to $(2N!)^{N!+1}$; the sixfold tower bounds a combinatorial exponent count; and finite sums over smaller orders are bounded by their lengths times uniform upper bounds. These estimates produce a stopping rule, not a claim of practical efficiency.

## 3. Step-by-Step Proof Spine

1. **Prove the arithmetic inputs.**  
   The extension-degree estimate [`abc_bound_extension_degree_budget_1`](../deobfuscated/Arithmetic/project-03/src/P/CoreDegreeBoundSpec_M21545.lean#L52-L53) follows from `abc_bound_of_linear_independence_bound` applied to `fueter_polya_classification`. The second input, [`core_degree_bound_spec_1`](../deobfuscated/Arithmetic/project-03/src/P/CoreDegreeBoundSpec_M21545.lean#L62-L69), certifies the uniform polynomial bound. Its [computability proof](../deobfuscated/Arithmetic/project-03/src/P/ComputableExtensionDegreeBudget_M59839.lean#L14-L17) identifies the numerical function as $C(n,d)=2d^3$.

2. **Transfer the estimates to recurrences.**  
   The two [general reduction theorems](../deobfuscated/Arithmetic/project-03/src/P/SkolemParameterBound_M85133.lean#L27-L38) combine the exponential-polynomial criterion with field, height and recurrence estimates. Their roles are clearest from their [concrete applications](../deobfuscated/Arithmetic/project-03/src/P/ComputableExtensionDegreeBudget_M59839.lean#L19-L25): `skolem_parameter_bound` yields periodicity beyond a combined parameter bound, while `skolem_period_condition_holds` yields a bounded zero witness whenever a zero exists.

3. **Obtain the two algorithms.**  
   The [computability argument](../deobfuscated/Arithmetic/project-03/src/P/ComputableExtensionDegreeBudget_M59839.lean#L6-L28) combines the computable extension-degree budget and polynomial bound into `primitive_recursion_bound`. Its zero-witness property makes bounded search decisive. For the complete zero set, the proof instead uses computability of the period and tail threshold together with the periodicity theorem. These give [`skolem_decidable` and `skolem_zero_set`](../deobfuscated/Arithmetic/project-03/src/P/ComputableExtensionDegreeBudget_M59839.lean#L30-L38).

4. **Replace the arithmetic parameters with explicit majorants.**  
   For the closed-form result, the reduction is instantiated with `exponent_count` and `core_degree_bound`, using `abc_bound_exponent_count` and `core_degree_bound_spec_1`. The [monotonicity estimates](../deobfuscated/Arithmetic/project-03/src/P/NatPowLePowOfLe_M74068.lean#L18-L57) allow each smaller order $N'\le N$ to be estimated uniformly. The [factorial-sum estimates](../deobfuscated/Arithmetic/project-03/src/P/NatPowLePowOfLe_M74068.lean#L65-L88) then contribute the factors $(N+1)(F+1)W$ and $2(N+1)(F+1)F^3$. Together they yield [`skolem_core_le_explicit` and `skolem_bound_explicit`](../deobfuscated/Arithmetic/project-03/src/P/NatPowLePowOfLe_M74068.lean#L100-L118).

5. **Prove that the displayed formula is computable.**  
   The proof constructs [primitive-recursive exponentiation, factorial and fixed-height towers](../deobfuscated/Arithmetic/project-03/src/P/Tower_M72402.lean#L9-L40). Composing these operations in the order $F,P,R,W,S,T,B$ gives [`primrec_skolem_explicit`](../deobfuscated/Arithmetic/project-03/src/P/Tower_M72402.lean#L44-L61), from which [`computable_skolem_explicit`](../deobfuscated/Arithmetic/project-03/src/P/Tower_M72402.lean#L63-L64) follows immediately.

6. **Use the same cutoff for the periodic tail.**  
   The combined parameter bound is no larger than the combined degree bound, which Step 4 places below $B$. Consequently, both indices in any comparison strictly beyond $B$ already satisfy the earlier periodicity threshold. This is precisely the argument in [`skolem_zeros_periodic`](../deobfuscated/Arithmetic/project-03/src/P/SkolemZerosPeriodic_M44661.lean#L5-L12).

7. **Assemble the seven conclusions.**  
   The wrapper establishes [21 definitional equalities](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemProblemProved.lean#L8-L31) and identifies the [seven public conjuncts with their internal theorem types](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemProblemProved.lean#L33-L41). The separate positivity results `positivitySimple_1` and `explicit_positivity_bounds` join the five zero-set and computability results in [`SkolemProblemProof.statement_proved_2`](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemProblemProved.lean#L43-L50), with no remaining hypotheses.

## 4. Verification & Reproducibility

| Project | Proved target | Axiom receipt |
|---|---|---|
| `project-03` | [`Statements.SkolemProblemProved`](../deobfuscated/Arithmetic/project-03/src/Statements/SkolemProblemProved.lean#L43-L50) | [View receipt](../receipts/axioms/project-03__SkolemProblemProved.txt) |

Rebuild from the `project-03` project root:

```bash
lake build Statements.SkolemProblemProved
```

The axiom receipt confirms that all three wrapper declarations—`SkolemProblemProof.definitions_eq_2`, `SkolemProblemProof.sta_101`, and `SkolemProblemProof.statement_proved_2`—depend only on `propext`, `Classical.choice`, and `Quot.sound`. No additional arithmetic conjecture is assumed.
