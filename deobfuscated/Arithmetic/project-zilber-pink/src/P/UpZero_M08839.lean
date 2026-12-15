module
public import P.FiniteFiberMapEqModification_M81457

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125.Field.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem frobenius_scaling_estimate (a b : ℕ) (s : OnePoint K) :
    (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up (a + b) s = (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up a ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up b s) := by
  unfold ThresholdIndexedPath.up
  rw [Function.iterate_add, OnePoint.map_comp]
  rfl

@[simp] theorem up_zero (s : OnePoint K) : (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up 0 s = s := by
  simp [ThresholdIndexedPath.up]

theorem backward_orbit_frobenius_prime : (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).q = p := by
  rfl

variable (j : ℕ)

theorem parameter_frobenius_scaling_apply (ξ : scalar_extension_condition_1 p M) :
    ((TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (Λ := ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (M := M))^[j] ξ).ideal_tuple_condition = ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).q : ENNReal) ^ j * ξ.ideal_tuple_condition := by
  induction j generalizing ξ with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, (TranscendentalParameter.depth_weight_frobenius_scaling ξ ξ OnePoint.infty 0).2.1, pow_succ, mul_assoc]

theorem frobenius_scaling_transcendental {ξ : scalar_extension_condition_1 p M} (hξ : ξ.transcendental_parameter_condition) : ((TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (Λ := ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (M := M))^[j] ξ).transcendental_parameter_condition := by
  simp only [TranscendentalParameter.transcendental_parameter_condition] at hξ ⊢
  rw [parameter_frobenius_scaling_apply]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) hξ

theorem pull_invariants_and_degree {ξ : scalar_extension_condition_1 p M} (hξ : ξ.transcendental_parameter_condition) : ((TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (Λ := ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (M := M))^[j] ξ).coefficient_bound_of_algebraic_independence = ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).q : ℝ) ^ j * ξ.coefficient_bound_of_algebraic_independence := by
  simp only [TranscendentalParameter.coefficient_bound_of_algebraic_independence]
  rw [parameter_frobenius_scaling_apply, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast]

theorem period_pair_map_eq (ξ : scalar_extension_condition_1 p M) (s : OnePoint K) : ((TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (Λ := ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (M := M))^[j] ξ).exi_113 s = ξ.exi_113 ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up j s) := by
  induction j generalizing ξ with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, TranscendentalParameter.finite_fiber_shift_eq, ← frobenius_scaling_estimate, show 1 + j = j + 1 from add_comm 1 j]

theorem frobenius_iterate_smul_pairing (ξ : scalar_extension_condition_1 p M) (s : OnePoint K) (z : M.F) :
    TranscendentalParameter.estimate_of_single_depth_weight s ((((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).q ^ j : ℕ) : ℝ≥0) • z) ((TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (Λ := ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (M := M))^[j] ξ) =
      ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).q : ℝ) ^ j * TranscendentalParameter.estimate_of_single_depth_weight ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up j s) z ξ := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    have hz : (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).q ^ (j + 1) : ℕ) : ℝ≥0) • z =
        ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).q : ℝ≥0) • ((((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).q ^ j : ℕ) : ℝ≥0) • z) := by
      rw [smul_smul]
      congr 1
      push_cast
      ring
    have h := (TranscendentalParameter.depth_weight_frobenius_scaling ((TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (Λ := ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (M := M))^[j] ξ) ξ s
      ((((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).q ^ j : ℕ) : ℝ≥0) • z)).2.2
    rw [Function.iterate_succ_apply', hz, h, ih, ← frobenius_scaling_estimate]
    ring

theorem frobenius_specialization_relation (y : M.F) : TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) y) = TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) y := by
  apply TranscendentalParameter.ext_of_fiber_eq
  intro s
  rw [TranscendentalParameter.finite_fiber_shift_eq, TranscendentalParameter.recover_lattice_coordinate, TranscendentalParameter.recover_lattice_coordinate]

theorem frobenius_bilinear_form (ξ : scalar_extension_condition_1 p M) (y : M.F) : matrix_family_bilinear_form ((TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (Λ := ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (M := M))^[j] ξ) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ y) = matrix_family_bilinear_form ξ (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := (TranscendentalParameter.depth_weight_frobenius_scaling ((TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (Λ := ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (M := M))^[j] ξ) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) y)
      OnePoint.infty 0).1
    rw [frobenius_specialization_relation] at h
    rw [Function.iterate_succ_apply', h, ih]

theorem frobenius_local_integrality (ξ : scalar_extension_condition_1 p M) : isi_100 ((TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (Λ := ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (M := M))^[j] ξ) = isi_100 ξ := by
  rw [← TranscendentalParameter.integrality_invariant_under_modification_1 ((TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (Λ := ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (M := M))^[j] ξ) OnePoint.infty, period_pair_map_eq, TranscendentalParameter.integrality_invariant_under_modification_1]

theorem frobenius_up_infty : (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up j OnePoint.infty = OnePoint.infty := by
  rfl

theorem frobenius_up_coe (a : K) : (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up j (a : OnePoint K) = ((a ^ (p ^ j) : K) : OnePoint K) := by
  simp only [ThresholdIndexedPath.up, OnePoint.map_some]
  congr 1
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]
    exact (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).residue_field_map_factorization_1 _

end com_125.Field.subspace_bound_condition
