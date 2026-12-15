module

public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.AdjointRelationOfTraceSqEq_M13756

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.IsSaturated_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}

structure SupportedCountingFunction (p n : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) : Prop where
  measurable : Measurable f
  le : ∀ μ, f μ ≤ n
  index_compatibility : ∀ μ, μ ∉ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) → f μ = 0
  icc_subset_admissible : Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) ⊆ ima_100 p

def algebraic_independent_of_adjoin_eq_top (f : ℝ → ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ => if j < f μ then 1 else 0

def sign_order_data_of_coefficients {m : ℕ} (c : Fin (m + 1) → ℕ) (f : ℝ → ℕ) : SignOrderData m := fun i => c i • algebraic_independent_of_adjoin_eq_top f

def projective_residue_finset (p : ℕ) : Finset (OnePoint (ZMod p)) := by
  classical
  exact {marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-1)), marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2)), marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p none}

def theta_triple_profile (S : DerivationEmbeddingInvariance D) (n : ℕ) {q : ℕ} (t₁ t₂ t₃ : SignOrderData q) (Z : characteristic_locus → Fin (q + 1) → ZMod (p ^ n)) :
    OnePoint (ZMod p) → W.M.F := by
  classical
  exact fun v => if v = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p none then optional_residue_weight S n t₃ Z none
    else if v = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2)) then optional_residue_weight S n t₂ Z (some (-2)) else optional_residue_weight S n t₁ Z (some (-1))

def exists_congruent_factor (S : DerivationEmbeddingInvariance D) (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (f : ℝ → ℕ) (Z : characteristic_locus → Fin (m + 1) → ZMod (p ^ n)) : W.M.F :=
  ϖ⁻¹ • real_place_factor p (projective_residue_finset p)
    (theta_triple_profile S n (ϖ • sign_order_data_of_coefficients (fun i => 3 * (m - i)) f) (ϖ • sign_order_data_of_coefficients (fun i => 3 * (m - i)) f)
      (ϖ • sign_order_data_of_coefficients (fun i => 4 * (m - i + k)) f) Z) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0))

def CoordinateComplexityBounds (r m k : ℕ) (f : ℝ → ℕ) : SignOrderData m :=
  fun i j μ => if (i : ℕ) + j < f μ then ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0

def WeightedColumnData (r : ℕ) (f : ℝ → ℕ) : SignOrderData r :=
  fun i j μ => if j < f μ then ((5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - f μ) : ℕ) : ℝ≥0) else 0

def finite_relation_data_of_height_bound (r k : ℕ) {m : ℕ} (a : SignOrderData m) : SignOrderData r :=
  fun i j μ => if h : k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m then a ⟨(i : ℕ) - k, by omega⟩ j μ else 0

def sign_order_data_sup_range (r k : ℕ) (f : ℝ → ℕ) : SignOrderData r :=
  fun i j μ => (Finset.range (k + 1)).sup fun k' => finite_relation_data_of_height_bound r k' (CoordinateComplexityBounds r (r - k') k' f) i j μ

def fg_adjoin_and_is_transcendence_basis (r k m : ℕ) {R : Type*} [CommRing R] (Z : Fin (r + 1) → R) : Fin (m + 1) → R :=
  fun l => if h : (l : ℕ) + k ≤ r then ((((l : ℕ) + k).choose k : ℕ) : R) * Z ⟨(l : ℕ) + k, by omega⟩ else 0

end ExtendedRiemannHypothesis_1.IsSaturated_1
