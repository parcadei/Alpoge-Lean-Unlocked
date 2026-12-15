module

public import Mathlib

@[expose] public section

open Finset Filter Topology

namespace Ari_102

variable {V V' : Type} {X Y : V → Type}

def map_sum_bilinear_columns [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (A : ∀ v, X v → Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ :=
  ∑ y : ∀ v, Y v, (∏ v, A v (x v) (y v)) * T y

def BasedComparisonFamily [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ)
    (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ A : ∀ v, X v → Y v → ℚ, ∀ x, S x = map_sum_bilinear_columns A T x

def tensor_comparison [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ)
    (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ A : ∀ v, X v → Y v → ℤ, ∀ x, S x = map_sum_bilinear_columns (fun v a b => (A v a b : ℚ)) T x

def exists_bounded_integer_kernel_generators (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, X v × Y v) : ℚ :=
  S (fun v => (z v).1) * T fun v => (z v).2

def family_comparison_of_pointwise {ι : Type} [Fintype ι] {X : ι → V → Type} (T : ∀ i, (∀ v, X i v) → ℚ)
    (z : ∀ v, ∀ i, X i v) : ℚ :=
  ∏ i, T i fun v => z v i

def exists_uniform_valuation_bound_of_is_algebraic (n : ℕ) (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin n → X v) : ℚ :=
  ∏ i, T fun v => z v i

def push (h : V → V') (T : (∀ v, X v) → ℚ) (z : V' → ∀ v, X v) : ℚ :=
  T fun v => z (h v) v

def finite_product_integrality {A : Type} [DecidableEq A] (S : Finset V) (z : V → A) : ℚ :=
  if ∀ u ∈ S, ∀ v ∈ S, z u = z v then 1 else 0

def etale_solution_iff {A : Type} (u : V) (G : A → (∀ v, X v) → ℚ) (z : ∀ v, X v × A) : ℚ :=
  G (z u).2 fun v => (z v).1

def Integral (T : (∀ v, X v) → ℚ) : Prop := ∀ x, ∃ n : ℤ, T x = n

def signed_transform_bound [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)]
    (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) : (∀ v, X v) → ℚ :=
  map_sum_bilinear_columns (fun v a b => (A v a b : ℚ)) T

def finite_assignment_approximation [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (θ acc : ℝ) (J : ℕ)
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (A : Fin J → ∀ v, X v → Y v → SignType) (h : Fin J → ℕ) (Z : (∀ v, X v) → ℤ),
    ∀ x, |θ * S x - ∑ j, (signed_transform_bound (A j) T x : ℝ) / 2 ^ h j - Z x| ≤ acc

structure GrowthScale where
  mem : Set (ℝ → ℝ)
  const : ∀ n₀ : ℝ, (fun _ => n₀) ∈ mem
  max : ∀ f ∈ mem, ∀ g ∈ mem, ∃ h ∈ mem, ∀ C ≥ 1, f C ≤ h C ∧ g C ≤ h C
  lin : ∀ f ∈ mem, ∀ K ≥ (1 : ℝ), ∃ h ∈ mem, ∀ C ≥ 1,
    K * f (K * C) + K * C ≤ h C

def GrowthScale.finite_bound_of_height_and_encoding : GrowthScale where
  mem := Set.univ
  const _ := trivial
  max f _ g _ :=
    ⟨fun C => Max.max (f C) (g C), trivial, fun _ _ => ⟨le_max_left .., le_max_right ..⟩⟩
  lin f _ K _ := ⟨fun C => K * f (K * C) + K * C, trivial, fun _ _ => le_rfl⟩

def GrowthScale.power_growth_scale (A : ℕ) (hA : 1 ≤ A) : GrowthScale where
  mem := {f | ∃ n₀ : ℝ, ∀ C ≥ 1, f C ≤ n₀ * C ^ A}
  const n₀ := ⟨|n₀|, fun C hC =>
    (le_abs_self n₀).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hC))⟩
  max := by
    rintro f ⟨a, ha⟩ g ⟨b, hb⟩
    refine ⟨fun C => Max.max a b * C ^ A, ⟨_, fun _ _ => le_rfl⟩, fun C hC => ?_⟩
    have hp : 0 ≤ C ^ A := by positivity
    exact ⟨(ha C hC).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp),
      (hb C hC).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp)⟩
  lin := by
    rintro f ⟨a, ha⟩ K hK
    refine ⟨fun C => (K * (a * K ^ A) + K) * C ^ A, ⟨_, fun _ _ => le_rfl⟩, fun C hC => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left
      (ha (K * C) (one_le_mul_of_one_le_of_one_le hK hC)) (zero_le_one.trans hK)
    have h2 := mul_le_mul_of_nonneg_left
      (le_self_pow₀ hC (by omega : A ≠ 0)) (zero_le_one.trans hK)
    rw [mul_pow] at h1
    show _ ≤ (K * (a * K ^ A) + K) * C ^ A
    linarith

def tensor_growth_comparison (O : GrowthScale) [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ)
    (T : (∀ v, Y v) → ℚ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ,
    ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧
      finite_assignment_approximation θ (Real.exp (-C * n)) J (exists_uniform_valuation_bound_of_is_algebraic n S) (exists_uniform_valuation_bound_of_is_algebraic n T)

def polynomial_kernel_relation [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)]
    (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    Prop :=
  ∀ x, ∀ i ≤ e, (∑ z : ∀ v, Y v, (∏ v, A v (x v) (z v)) * Polynomial.C (T z)).coeff i =
    if i = e then S x else 0

structure IsCompatibleSplitIndex (P : Type) : Type 1 where
  V : Type
  X : V → Type
  [vertex_fintype : Fintype V]
  [vertex_decidable_eq : DecidableEq V]
  [sum_index_eq : ∀ v, Fintype (X v)]
  T : (∀ v, X v) → ℚ
  y : V → P

attribute [instance] IsCompatibleSplitIndex.vertex_fintype IsCompatibleSplitIndex.vertex_decidable_eq IsCompatibleSplitIndex.sum_index_eq

abbrev is_term_eval_section {P : Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (y : V → P) : IsCompatibleSplitIndex P :=
  ⟨V, X, T, y⟩

noncomputable def IsCompatibleSplitIndex.compatible_split_index_weight {P : Type} (x : IsCompatibleSplitIndex P) : ℝ :=
  ∑ v, Real.log (Fintype.card (x.X v))

def IsCompatibleSplitIndex.has_real_bound {P : Type} (x : IsCompatibleSplitIndex P) (N : ℝ) : Prop :=
  ∃ A : ∀ v, Finset (x.X v), (∀ z, x.T z ≠ 0 → ∀ v, z v ∈ A v) ∧
    ∑ v, Real.log (A v).card ≤ N

structure MonotoneTensorFunctional (P : Type) where
  val : IsCompatibleSplitIndex P → ℝ
  zero : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (y : V → P), val (is_term_eval_section (0 : (∀ v, X v) → ℚ) y) = 0
  mono : ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P), BasedComparisonFamily S T →
    S ≠ 0 → val (is_term_eval_section S y) ≤ val (is_term_eval_section T y)
  mul : ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P), S ≠ 0 → T ≠ 0 →
    val (is_term_eval_section (exists_bounded_integer_kernel_generators S T) y) = val (is_term_eval_section S y) + val (is_term_eval_section T y)
  push : ∀ {V V' : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Fintype V']
    [DecidableEq V'] [∀ v, Fintype (X v)] (h : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P),
    T ≠ 0 → val (is_term_eval_section (push h T) y) = val (is_term_eval_section T (y ∘ h))
  add : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (S T : (∀ v, X v) → ℚ) (y : V → P), S ≠ 0 → T ≠ 0 → S + T ≠ 0 →
    val (is_term_eval_section (S + T) y) ≤ max (val (is_term_eval_section S y)) (val (is_term_eval_section T y)) +
      val (is_term_eval_section (finite_product_integrality (A := Bool) (univ : Finset V)) y)
  number_field_polynomial_of_local_data : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (y : V → P), (∀ u v, y u = y v) → val (is_term_eval_section T y) = 0

namespace MonotoneTensorFunctional
variable {P : Type} (F : MonotoneTensorFunctional P)

noncomputable def g [Fintype V] [DecidableEq V] (y : V → P) : ℝ :=
  F.val (is_term_eval_section (finite_product_integrality (A := Bool) (univ : Finset V)) y) / Real.log 2

noncomputable def d (p q : P) : ℝ := F.g ![p, q]

def dist_le_of_observable_family_close (O : GrowthScale) : Prop :=
  ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P), Integral S →
    Integral T → S ≠ 0 → T ≠ 0 → tensor_growth_comparison O S T → F.val (is_term_eval_section S y) ≤ F.val (is_term_eval_section T y)

abbrev integral_growth_condition_1 : Prop := F.dist_le_of_observable_family_close GrowthScale.finite_bound_of_height_and_encoding

def rooted_direction_relation (F G : MonotoneTensorFunctional P) : Prop := ∀ x, F.val x ≤ G.val x

end MonotoneTensorFunctional

structure GeodesicTensorFunctional (P : Type) extends MonotoneTensorFunctional P where
  exists_iterate_stable_prime_subset : P → P → ℝ → P
  dist_interpolate_2 : ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1, toMonotoneTensorFunctional.d p (exists_iterate_stable_prime_subset p q r) = r * toMonotoneTensorFunctional.d p q ∧
    toMonotoneTensorFunctional.d (exists_iterate_stable_prime_subset p q r) q = (1 - r) * toMonotoneTensorFunctional.d p q

def growth_scale_condition (O : GrowthScale) : Prop :=
  ∃ F : MonotoneTensorFunctional (Fin 4), F.dist_le_of_observable_family_close O ∧
    max (F.d 0 1 + F.d 2 3) (F.d 0 3 + F.d 1 2) < F.d 0 2 + F.d 1 3

end Ari_102
