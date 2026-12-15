module
public import P.BoundedParameterSetZero_M18810
public import P.UniformPrimeResidueBound_M38783

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}

inductive BoxSumClosure (G : Set W.M.F) : W.M.F → Prop
  | pt {x : W.M.F} : x ∈ G → BoxSumClosure G x
  | box {x y : W.M.F} : BoxSumClosure G x → BoxSumClosure G y → BoxSumClosure G (x ⊞₂ y)

def sign_order_condition {r : ℕ} (I : Set ℝ) (t : SignOrderData r) : Prop := ∀ i j μ, μ ∉ I → t i j μ = 0

def theta_interval_set {r : ℕ} (S : DerivationEmbeddingInvariance D) (n : ℕ) (Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)) (I : Set ℝ) : Set W.M.F :=
  {x | ∃ (t : SignOrderData r) (u : marked_geometric_fiber), sign_order_condition_1 n t ∧ sign_order_condition I t ∧ x = optional_residue_weight S n t Z u}

structure Non_100 (p n : ℕ) where
  a : ℝ≥0
  lo : ℝ
  Gen_100 : ℕ
  b : ℕ → ℝ → ℝ≥0
  c : ℕ → ℝ → ℝ≥0
  a_pos : 0 < a
  two_le_lower_cutoff : 2 ≤ lo
  three_mul_le_prime_mul_lo : 3 * (a : ℝ) ≤ p * lo
  generation_degree_le : Gen_100 ≤ n
  nonnegative_family_bound_at_b : com_125.nonnegative_function_family_bound Gen_100 b
  nonnegative_family_bound_at_c : com_125.nonnegative_function_family_bound Gen_100 c
  weight_le_one : ∀ j μ, b j μ ≤ 1
  coeff_support : ∀ j μ, b j μ ≠ 0 → lo < μ ∧ μ ∈ ima_100 p
  support_above_lo : ∀ j μ, c j μ ≠ 0 → lo < μ ∧ μ ∈ ima_100 p
  cost_add_tail_le : ∀ j μ, b j μ + c (j + 1) μ ≤ c j μ

def real_parameter_region (a : ℝ) : Set ℝ := {μ | 0.76 * a ≤ μ}

def prime_weight_term (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : ℝ :=
  max 0 (6 * min (a * b j μ) μ - 3 * a * b j μ - 2 * μ)

def sign_order_data_of_two_families (r : ℕ) (a : ℝ) (b c : ℕ → ℝ → ℝ≥0) : SignOrderData r := fun i j =>
  (real_parameter_region a).indicator fun μ => (3 * a * ((c j μ : ℝ) + r * (b j μ : ℝ) / 2) + prime_weight_term a b j μ * lie_representation_of_adjoint_generation r i).toNNReal

def bou_104 (a : ℝ) (B : Set ℝ) (e : ℕ) : Set ℝ := (B \ real_parameter_region a) ∩ {μ | |a - e * μ| < μ / 3}

def growth_coordinate_locus (a : ℝ) (e : ℕ) (μ : ℝ) : ℝ := max 0 (μ - 3 * |a - e * μ|)

def sign_order_data_of_real_set (r : ℕ) (a : ℝ) (c : ℕ → ℝ → ℝ≥0) (Gen_100 : ℕ) (B : Set ℝ) (e : ℕ) : SignOrderData r := fun i j =>
  (bou_104 a B e).indicator fun μ =>
    if j < Gen_100 then (3 * a * ((c j μ : ℝ) + r / 2) + growth_coordinate_locus a e μ * lie_representation_of_adjoint_generation r i).toNNReal else 0

def sca_112 (a lo : ℝ) : Finset ℕ := (Finset.range (⌊3 * a / lo⌋₊ + 1)).filter Odd

def scale_set_transform (a lo : ℝ) (B : Set ℝ) : Set ℝ := (real_parameter_region a ∪ ⋃ e ∈ sca_112 a lo, bou_104 a B e)ᶜ

def sign_order_data_of_bound_families (r : ℕ) (a lo : ℝ) (b c : ℕ → ℝ → ℝ≥0) (B : Set ℝ) : SignOrderData r := fun _ j =>
  (scale_set_transform a lo B).indicator fun μ => (3 * a * ((c j μ : ℝ) + r * (b j μ : ℝ) / 2)).toNNReal

open Classical in
def profile_set_condition {n : ℕ} (L : Non_100 p n) (B : Set ℝ) : Prop :=
  MeasurableSet B ∧ ∀ j μ, μ ∉ real_parameter_region L.a → L.b j μ = if j < L.Gen_100 ∧ μ ∈ B then 1 else 0

def marked_projective_value (S : DerivationEmbeddingInvariance D) {n : ℕ} (L : Non_100 p n) (r : ℕ) (N : Finset (OnePoint (ZMod p)))
    (ℓ : OnePoint (ZMod p) → marked_geometric_fiber) (y : OnePoint (ZMod p) → W.M.F) (Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n))
    (s : marked_geometric_fiber) : W.M.F :=
  real_place_factor p N (fun v => optional_residue_weight S n (L.a • sign_order_of_bounds r L.b L.c) Z (ℓ v) ⊞₂ y v) (s.exists_multiple_of_eigenvalue_mem p)

def prime_measure_bound_2 (p r n : ℕ) : ℝ := (r + 1) * r ^ 2 * n * Real.log p

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure
