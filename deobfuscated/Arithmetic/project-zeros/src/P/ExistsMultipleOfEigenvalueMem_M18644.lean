module
public import P.ProjectiveScalarExtension_M37276
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

abbrev SignOrderData (r : ℕ) : Type := Fin (r + 1) → ℕ → ℝ → ℝ≥0

def scalar_step_matrix {R : Type*} [CommRing R] (r : ℕ) (s : R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => ((l : ℕ).choose i : R) * s ^ ((l : ℕ) - i)

def exists_unique_power_series_lift {R : Type*} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) : Fin (r + 1) → R :=
  (scalar_step_matrix r s).mulVec Z

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}

def theta_signed_value {r : ℕ} (S : DerivationEmbeddingInvariance D) (n : ℕ) (a : SignOrderData r) (Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)) (v : ℤ) : W.M.F :=
  com_125.Cone.homogeneous_mem_span_of_degree_gt S n a fun ω => exists_unique_power_series_lift (v : ZMod (p ^ n)) (Z ω)

def signed_theta_value {r : ℕ} (S : DerivationEmbeddingInvariance D) (n : ℕ) (a : SignOrderData r) (Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)) : W.M.F :=
  com_125.Cone.homogeneous_mem_span_of_degree_gt S n (a ∘ Fin.rev) Z

abbrev marked_geometric_fiber : Type := Option ℤ

def marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (p : ℕ) : marked_geometric_fiber → OnePoint (ZMod p)
  | none => OnePoint.infty
  | some v => OnePoint.some (v : ZMod p)

def optional_residue_weight {r : ℕ} (S : DerivationEmbeddingInvariance D) (n : ℕ) (a : SignOrderData r) (Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)) : marked_geometric_fiber → W.M.F
  | none => signed_theta_value S n a Z
  | some v => theta_signed_value S n a Z v

def sign_order_condition_1 {r : ℕ} (n : ℕ) (a : SignOrderData r) : Prop := ∀ i, com_125.nonnegative_function_family_bound n (a i)

def denominator_growth_condition (p : ℕ) {r : ℕ} (a : SignOrderData r) : Prop :=
  ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ ima_100 p, a i.succ j μ ≤ a i.castSucc j μ

def sign_order_condition_2 (p : ℕ) {r : ℕ} (a : SignOrderData r) : Prop :=
  ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ ima_100 p, a i.castSucc j μ ≤ a i.succ j μ

def prime_sign_condition (p : ℕ) {r : ℕ} (a : SignOrderData r) : Prop :=
  denominator_growth_condition p a ∧ ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ ima_100 p, a i.castSucc (j + 1) μ ≤ a i.succ j μ

def sign_order_weight_condition (p : ℕ) {r : ℕ} (g : ℝ → ℝ≥0) (a : SignOrderData r) : Prop :=
  ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ ima_100 p, a i.castSucc j μ ≤ a i.succ j μ + g μ

def sign_order_distance (p n : ℕ) [Fact p.Prime] {r : ℕ} (a b : SignOrderData r) : ℝ := ∑ i, com_125.Cone.sum_100 p n (a i) (b i)

def sign_order_pairing (p n : ℕ) [Fact p.Prime] {r : ℕ} (a b : SignOrderData r) : ℝ := sign_order_distance p n a (b ∘ Fin.rev)

def sign_weight (p n : ℕ) [Fact p.Prime] {r : ℕ} (a : SignOrderData r) : ℝ := ∑ i, com_125.Cone.paired_integrals_eq_diagonal p n (a i)

def lie_representation_of_adjoint_generation (r : ℕ) (i : Fin (r + 1)) : ℝ := (r : ℝ) / 2 - i

def sign_order_measure (p n : ℕ) [Fact p.Prime] {r : ℕ} (a : SignOrderData r) : ℝ :=
  2 * ∑ i, lie_representation_of_adjoint_generation r i * ∑ j ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a i j)) (com_125.mat_100 p fun μ => μ.toNNReal)

def sign_order_data (r n : ℕ) (γ : ℝ → ℝ≥0) : SignOrderData r := fun i => (r - (i : ℕ)) • com_125.Cone.pri_103 n γ

def bounded_evaluation_span (r n : ℕ) (γ : ℝ → ℝ≥0) : SignOrderData r := fun _ => r • com_125.Cone.pri_103 n γ

def coefficient_level_condition {r : ℕ} (n : ℕ) (c : Fin (r + 1) → ℕ → ℝ≥0) : Prop :=
  (∀ i, Antitone (c i)) ∧ ∀ i j, n ≤ j → c i j = 0

def eq_zero_of_forall_lie_eq_zero {r : ℕ} (c : Fin (r + 1) → ℕ → ℝ≥0) (U : Set ℝ) : SignOrderData r := fun i j => c i j • Ari_102.Pri_101.recursive_weight_bound U

def exi_102 {r : ℕ} (n : ℕ) (c : Fin (r + 1) → ℕ → ℝ≥0) : Fin (r + 1) × Fin n → ℝ≥0 :=
  fun q => c q.1 q.2 - c q.1 (q.2 + 1)

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory

