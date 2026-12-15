module

public import P.SiegelValueLeOfPolynomialMap_M86327

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {B Z W V Z' W' V' A M P : Type} {X X' : V → Type}

@[reducible] def transformed_pair_mem (X : V → Type) (Y : A → Type) : V ⊕ A → Type
  | .inl v => X v
  | .inr a => Y a

instance (X : V → Type) (Y : A → Type) [∀ v, Fintype (X v)] [∀ a, Fintype (Y a)] : ∀ p, Fintype (transformed_pair_mem X Y p)
  | .inl v => inferInstanceAs (Fintype (X v))
  | .inr a => inferInstanceAs (Fintype (Y a))

abbrev Inv_100 (B Z W V : Type) (X : V → Type) : Type := (B → Z) → (B → W) → (∀ v, X v) → ℚ

namespace Inv_100

def siegel_family_of_rat_function (B : Type) (T : (∀ v, X v) → ℚ) : Inv_100 B Unit Unit V X := fun _ _ => T

def exists_bounded_integer_kernel_generators (S : Inv_100 B Z W V X) (T : Inv_100 B Z' W' V X') : Inv_100 B (Z × Z') (W × W') V fun v => X v × X' v := fun z w =>
  Ari_102.exists_bounded_integer_kernel_generators (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

def exists_uniform_valuation_bound_of_is_algebraic (n : ℕ) (T : Inv_100 B Z W V X) : Inv_100 B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x =>
  ∏ i, T (fun b => z b i) (fun b => w b i) fun v => x v i

def push (h : V → V') (T : Inv_100 B Z W V X) : Inv_100 B Z W V' fun _ => ∀ v, X v :=
  fun z w => Ari_102.push h (T z w)

def BasedComparisonFamily [Fintype V] [DecidableEq V] [∀ v, Fintype (X' v)] (S : Inv_100 B Z W V X) (T : Inv_100 B Z W V X') : Prop :=
  ∃ L : ∀ v, X v → X' v → ℚ, ∀ z w x, S z w x = map_sum_bilinear_columns L (T z w) x

def SiegelGeneratorStep [Fintype B] [DecidableEq B] [Fintype Z] (S : Inv_100 B Z' W' V X) (T : Inv_100 B Z W V X) : Prop :=
  ∃ (f : B → Z → Z') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ), ∀ z' w' x, S z' w' x = open Classical in
    ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
      (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

def differential_family_estimate [Fintype B] [DecidableEq B] [Fintype Z] (T : Inv_100 B Z W V X) (u : B → Z → W) (θ : B → Z → ℚ)
    (x : ∀ v, X v) : ℚ :=
  ∑ z : B → Z, (∏ b, θ b (z b)) * T z (fun b => u b (z b)) x

def siegel_node_weight [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] (T : Inv_100 B Z W V X) (node : A → B)
    (x : ∀ p, transformed_pair_mem X (fun _ : A => Z × W) p) : ℚ :=
  open Classical in
  ∑ z : B → Z, ∑ w : B → W,
    if ∀ a, x (.inr a) = (z (node a), w (node a)) then T z w fun v => x (.inl v) else 0

def constant_siegel_family (b : B) (A : Type) : Inv_100 B Bool Unit A fun _ => Bool := fun z _ x =>
  open Classical in if (∀ b', b' ≠ b → z b' = false) ∧ ∀ a, x a = z b then 1 else 0

def extend_siegel_family (T : Inv_100 B Z W V X) (node : A → B) (analytic_polynomial_bound_3 : B → Finset M) :
    Inv_100 B (Z × M) W (V ⊕ A) (transformed_pair_mem X fun _ => M) :=
  fun z w x => open Classical in
    if (∀ b, (z b).2 ∈ analytic_polynomial_bound_3 b) ∧ ∀ a, x (.inr a) = (z (node a)).2 then
      T (fun b => (z b).1) w fun v => x (.inl v) else 0

end Inv_100

def weighted_configuration_value {P₀ J : Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype J] (y : V → P₀ ⊕ J)
    (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) (x : ∀ v, X v) : ℚ :=
  open Classical in
  ∑ x' : ∀ v, X v, if ∀ v, (y v).isLeft → x' v = x v then (∏ j, φ j x') * S x' else 0

def rational_label_condition {P₀ J : Type} (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) : Prop :=
  ∀ j x x', (∀ v, y v = .inr j → x v = x' v) → φ j x = φ j x'

structure LabelledConfigurationFunctional (P B : Type) [Fintype B] [DecidableEq B] (G : ℝ) where
  val : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)],
    Inv_100 B Z W V X → (V → P) → ℝ
  zero : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (y : V → P),
    val (0 : Inv_100 B Z W V X) y = 0
  res : ∀ {Z W V : Type} {X X' : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
    {S : Inv_100 B Z W V X} {T : Inv_100 B Z W V X'} (y : V → P), S.BasedComparisonFamily T → S ≠ 0 → val S y ≤ val T y
  step : ∀ {Z W Z' W' V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V]
    [DecidableEq V] [∀ v, Fintype (X v)]
    {S : Inv_100 B Z' W' V X} {T : Inv_100 B Z W V X} (y : V → P), S.SiegelGeneratorStep T → S ≠ 0 → val S y ≤ val T y
  mul : ∀ {Z W Z' W' V : Type} {X X' : V → Type} [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V]
    [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
    {S : Inv_100 B Z W V X} {T : Inv_100 B Z' W' V X'} (y : V → P), S ≠ 0 → T ≠ 0 →
    val (S.exists_bounded_integer_kernel_generators T) y = val S y + val T y
  push : ∀ {Z W V V' : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [Fintype V']
    [DecidableEq V'] [∀ v, Fintype (X v)]
    (h : V → V') {T : Inv_100 B Z W V X} (y : V' → P), T ≠ 0 → val (T.push h) y = val T (y ∘ h)
  number_field_polynomial_of_local_data : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (y : V → P), (∀ u v, y u = y v) → val (Inv_100.siegel_family_of_rat_function B T) y = 0
  add : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)]
    {S T : Inv_100 B Z W V X} (y : V → P), S ≠ 0 → T ≠ 0 → S + T ≠ 0 →
    Real.exp (val (S + T) y / G) ≤ Real.exp (val S y / G) + Real.exp (val T y / G)

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G : ℝ}

namespace LabelledConfigurationFunctional
variable (ψ : LabelledConfigurationFunctional P B G)

def I (b : B) (pos : A → P) : ℝ := ψ.val (Inv_100.constant_siegel_family b A) pos / Real.log 2

def edge_embedding_compatible {P₀ Q : Type} (F : MonotoneTensorFunctional Q) (ι : P₀ → Q) (e : P₀ → P) : Prop :=
  ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (y : V → P₀),
    ψ.val (Inv_100.siegel_family_of_rat_function B T) (e ∘ y) = F.val (is_term_eval_section T (ι ∘ y))

def exi_108 {P' : Type} (f : P' → P) : LabelledConfigurationFunctional P' B G where
  val T y := ψ.val T (f ∘ y)
  zero _ := ψ.zero _
  res _ := ψ.res _
  step _ := ψ.step _
  mul _ := ψ.mul _
  push h _ _ := ψ.push h _
  number_field_polynomial_of_local_data T _ h := ψ.number_field_polynomial_of_local_data T _ fun u v => congrArg f (h u v)
  add _ := ψ.add _

end LabelledConfigurationFunctional

def tensor_family_condition {Q : Type} (F : MonotoneTensorFunctional Q) (T : Inv_100 B Z W V X) (y : V → Q) (node : A → B) (pos : A → Q) (s : ℝ)
    (r : B → ℝ) : Prop :=
  ∀ (M : Type) [Fintype M] (analytic_polynomial_bound_3 : B → Finset M) (u : B → Z × M → W) (θ : B → Z × M → ℚ),
    (T.extend_siegel_family node analytic_polynomial_bound_3).differential_family_estimate u θ ≠ 0 →
    F.val (is_term_eval_section ((T.extend_siegel_family node analytic_polynomial_bound_3).differential_family_estimate u θ) (Sum.elim y pos)) ≤ s + ∑ b, r b * Real.log (analytic_polynomial_bound_3 b).card

end Ari_102.FiniteConfigurations
