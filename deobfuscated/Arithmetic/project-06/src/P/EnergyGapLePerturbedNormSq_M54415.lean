module

public import P.InvariantPairApproximation_M95002
import P.EnergyGapLePerturbedNormSq_M25398

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
open weighted_atlas_transform
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
open EquivariantVectorCovectorFamily
namespace PrimeMeasureOperators
variable (X : EquivariantVectorCovectorFamily a)

def projective_residue_value_1 (i : OnePoint (ZMod p)) (r : ZMod p) : M.F := X.F (rescale_invariant_form subsequence_embedding (projective_line_vector_1 i) + r • e p 0)
def projective_pair_action (y : M.F) (i : OnePoint (ZMod p)) (t : OnePoint (ZMod p)) : M.F := t.elim y (projective_residue_value_1 X i)
def projective_residue_element_1 (r r' : ZMod p) (t : OnePoint (ZMod p)) : M.F :=
  t.elim (projective_residue_value_1 X OnePoint.infty r') fun s => projective_residue_value_1 X s (r + s * r')

section AdmissibleSequenceBounds
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem modular_shift_invariant (i r) : isi_100 (projective_residue_value_1 X i r) = isi_100 (X.f 0) := by
  refine X.residue_model_values_eq fun h => ?_
  cases i with
  | infty => simpa [projective_line_vector_1] using congrArg (indexed_coordinate_functional p 2) h
  | coe s => simpa [projective_line_vector_1] using congrArg (indexed_coordinate_functional p 1) h
theorem projective_action_base : ∃ γ : GL (Fin 2) (ZMod p), γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
    ∀ i, projective_pair_action X (X.f 0) i = fun t => X.F (projective_line_incidence (projective_line_vector_1 i) (γ • t)) := by
  obtain ⟨γ, h₁, h₂, h₃⟩ := exists_projective_inversion (p := p)
  refine ⟨γ, h₁, fun i => funext fun t => ?_⟩
  cases t with
  | infty => simp [h₁, projective_pair_action, projective_line_incidence]
  | coe t =>
    rcases eq_or_ne t 0 with rfl | ht
    · simp [h₂, projective_pair_action, projective_line_incidence, projective_residue_value_1]
    · rw [h₃ t ht, ← X.map_smul_of_ne_zero t _ ht]
      simp [projective_pair_action, projective_line_incidence, projective_residue_value_1, smul_inv_smul₀ ht, add_comm]
theorem homogeneous_line_evaluation (r r' : ZMod p) :
    projective_residue_element_1 X r r' = fun t => X.F (homogeneous_zero_of_linear_tests (e p 1 + r • e p 0) (e p 2 + r' • e p 0) t) := by
  funext t
  cases t with
  | infty => simp [projective_residue_element_1, projective_residue_value_1, homogeneous_zero_of_linear_tests, projective_line_vector_1]
  | coe t =>
    simp only [projective_residue_element_1, projective_residue_value_1, homogeneous_zero_of_linear_tests, projective_line_vector_1, OnePoint.elim_some, map_add, _root_.map_smul, reindex_basis, subsequence_embedding_eq_succ]
    congr 1
    module
theorem sum_projective_dist (y y' : M.F) (i) : ∑ t, dist (projective_pair_action X y i t) (projective_pair_action X y' i t) = dist y y' := by
  rw [Finset.sum_eq_single OnePoint.infty _ (by simp)]
  · rfl
  · intro t _ ht
    cases t with
    | infty => exact absurd rfl ht
    | coe t => exact dist_self _
end AdmissibleSequenceBounds

theorem pairing_invariant_under_action (g : residue_linear_subgroup p) : projective_family_weight_2 (fun s => X.F (homogeneous_zero_of_linear_tests (g.1 (e p 0)) (g.1 (e p 1)) s)) = isi_100 X.equivariant_pairing_2 := by
  rw [pairing_eq_projective_weight, ← projective_weight_map (fun s => X.F (projective_line_vector_1 s)) (a.hom g) (a.eta_100 g Unit)]
  refine congrArg projective_family_weight_2 (funext fun s => ?_)
  rw [← homogeneous_tests_equivariant, ← projective_line_vector_eq_rep, ← X.equivariant_on_nonzero g _ (basis_add_smul_ne_zero s), AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit]
theorem pairing_invariant_under_translation (r r' : ZMod p) : projective_family_weight_2 (projective_residue_element_1 X r r') = isi_100 X.equivariant_pairing_2 := by
  obtain ⟨g, h₁, h₂⟩ := exists_subgroup_map_basis_pair (u := e p 1 + r • e p 0) (w := e p 2 + r' • e p 0) (i := 1) (k := 2)
    (by simp) (by simp) (by simp) (by simp)
  rw [homogeneous_line_evaluation, ← h₁, ← h₂, pairing_invariant_under_action]

namespace InvariantPairApproximation
variable {X} {j : ℕ} {c : CoreHypotheses M} {η : ℝ} (h : InvariantPairApproximation X j c η)
include h
theorem interpolant_pairing_eq (i) : isi_100 (projective_interpolant X j c (projective_line_vector_1 i)) = isi_100 X.equivariant_pairing_2 := by
  obtain ⟨g, hg⟩ := exists_map_basis_to_projective_vector i
  rw [← hg, ← h.interpolant_equivariant g (exponent_ne_zero_1 0), AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_preserves_integral_test, interpolant_pairing_identity]
theorem frobenius_scaled_projective_bound (i) : isi_100 X.equivariant_pairing_2 - η ≤ projective_family_weight_2 (projective_pair_action X (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹ • c.z) i) := by
  obtain ⟨γ, -, eq⟩ := projective_action_base X
  have exists_eval_growth_lipschitz := projective_weight_le_add_sum_dist (projective_pair_action X (X.f 0) i) (projective_pair_action X (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹ • c.z) i)
  rw [sum_projective_dist, dist_comm, eq, projective_weight_smul fun s => X.F (projective_line_incidence (projective_line_vector_1 i) s), ← matrix_action_weight_eq _ j (0 : K) c,
    ← projective_interpolant, h.interpolant_pairing_eq] at exists_eval_growth_lipschitz
  linarith [h.mab_100]
theorem projective_interpolation_error_le (i) : dist ((scalar_extension_of_values (projective_pair_action X (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹ • c.z) i)).matrix_action_value j OnePoint.infty c)
    (projective_interpolant X j c (projective_line_vector_1 i)) ≤ η := by
  obtain ⟨γ, hγ, eq⟩ := projective_action_base X
  have fib : projective_interpolant X j c (projective_line_vector_1 i) = (scalar_extension_of_values (projective_pair_action X (X.f 0) i)).matrix_action_value j OnePoint.infty c := by
    rw [eq, ← representative_infty (p := p), matrix_action_representative fun s => X.F (projective_line_incidence (projective_line_vector_1 i) s), hγ, one_point_map_zero, projective_interpolant]
  rw [fib]
  exact (TranscendentalParameter.matrix_action_nonexpansive ..).trans ((dist_scalar_extension_le_sum ..).trans ((sum_projective_dist ..).trans_le h.mab_100))
theorem frobenius_scaled_sum_le : isi_100 (projective_residue_value_3 (fun i => (scalar_extension_of_values (projective_pair_action X (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹ • c.z) i)).matrix_action_value j OnePoint.infty c)
      OnePoint.infty ⊞₂ (p : ℝ≥0) • ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹ • c.z') ≤
    projective_family_weight_2 (fun s => projective_interpolant X j c (projective_line_vector_1 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) + (2 * p + 1) * η := by
  set δ := ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹
  set t : ℝ≥0 := p / (p + 1)
  set H := fun i => (scalar_extension_of_values (projective_pair_action X (δ • c.z) i)).matrix_action_value j OnePoint.infty c
  have ht : (p + 1) * t = p := mul_div_cancel₀ _ (by positivity)
  have ht' : ((p : ℝ) + 1) * t = p := by exact_mod_cast ht
  have adj_100 : Mri_100.compatible_ring_filtrations (δ • c.z') (δ • c.z) := compatible_pair_smul_1 ((binary_sum_comm _ _).trans c.adj_100) δ
  have the_104 (i) : Mri_100.weighted_witt_matrix_condition (δ • c.z') (δ • c.z) (H i) :=
    (adj_100.filtration_split_iff _).2 (HomogeneousEliminationData.bilinear_rat_smul_left (HomogeneousEliminationData.symm ((c.adj_100.filtration_split_iff _).1 (TranscendentalParameter.matrix_action_filtration_compatible _ _ _ _))) δ)
  have mab_100 (i) : dist (H i ⊞₂ t • δ • c.z') (projective_interpolant X j c (projective_line_vector_1 i) ⊞₂ t • X.h 0) ≤ η + t * η := by
    refine (dist_translate_scaled_sum ..).trans (add_le_add (h.projective_interpolation_error_le i) ?_)
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left h.valuation_aeval_lt_one_iff_specialize t.2
  have keep := projective_value_translate H adj_100 the_104 t OnePoint.infty
  rw [ht] at keep
  rw [← keep, ← projective_family_weight_2]
  refine (projective_weight_le_add_sum_dist _ _).trans (add_le_add le_rfl ((Finset.sum_le_sum fun i _ => mab_100 i).trans_eq ?_))
  rw [sum_projective_line_const, mul_add, ← mul_assoc, ht']; ring
theorem projective_quadratic_estimate : projective_family_weight_2 (fun s => projective_interpolant X j c (projective_line_vector_1 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
    (p + 1) * isi_100 X.equivariant_pairing_2 + p * isi_100 (X.f 0) := by
  have label (s) : isi_100 (projective_interpolant X j c (projective_line_vector_1 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
      isi_100 X.equivariant_pairing_2 + p / (p + 1) * isi_100 (X.f 0) := by
    have := dist_translate_scaled_sum (projective_interpolant X j c (projective_line_vector_1 s)) (((p : ℝ≥0) / (p + 1)) • X.h 0) 0 0
    rw [box_zero_eq_top, ← isi_100, ← isi_100, ← isi_100, h.interpolant_pairing_eq, gauss_valuation_smul, X.chart_height_eq (coordinate_functional_condition 0)] at this
    exact_mod_cast this
  refine (projective_weight_le_sum _).trans ((Finset.sum_le_sum fun s _ => label s).trans_eq ?_)
  rw [sum_projective_line_const]; field_simp
theorem energy_gap_le_perturbed_norm_sq : (p ^ 2 + p + 1) * (X.exists_aeval_compatible_specialization - p * isi_100 (X.f 0) ^ 2) ≤
    projective_family_weight_2 (fun s => projective_interpolant X j c (projective_line_vector_1 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      ((p + 1) * (2 * η * isi_100 X.equivariant_pairing_2) + p * (2 * η * isi_100 (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * isi_100 X.equivariant_pairing_2 + p * isi_100 (X.f 0)) + ((2 * p + 1) * η) ^ 2) := by
  set δ := ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹
  have count : ∑ i, isi_100 (scalar_extension_of_values (projective_pair_action X (δ • c.z) i)) ^ 2 + ∑ r, ∑ r', isi_100 (scalar_extension_of_values (projective_residue_element_1 X r r')) ^ 2 -
      p * (isi_100 (δ • c.z) ^ 2 + ∑ i, ∑ r, isi_100 (projective_residue_value_1 X i r) ^ 2) ≤
      isi_100 (projective_residue_value_3 (fun i => (scalar_extension_of_values (projective_pair_action X (δ • c.z) i)).matrix_action_value j OnePoint.infty c) OnePoint.infty ⊞₂
        (p : ℝ≥0) • δ • c.z') ^ 2 := PrimeLocalAnalysis.energy_gap_le_perturbed_norm_sq j c (projective_residue_value_1 X) OnePoint.infty
  have hη := h.nonneg_of_invariant_approximation
  have hS := matrix_norm_nonneg X.equivariant_pairing_2
  have hf := matrix_norm_nonneg (X.f 0)
  have hp : (0 : ℝ) ≤ p := by positivity
  have star (i) : isi_100 X.equivariant_pairing_2 ^ 2 - 2 * η * isi_100 X.equivariant_pairing_2 ≤ isi_100 (scalar_extension_of_values (projective_pair_action X (δ • c.z) i)) ^ 2 := by
    have h₁ := h.frobenius_scaled_projective_bound i
    rw [← scalar_extension_weight_eq] at h₁
    nlinarith [matrix_norm_nonneg (scalar_extension_of_values (projective_pair_action X (δ • c.z) i)), sq_nonneg (isi_100 X.equivariant_pairing_2 - isi_100 (scalar_extension_of_values (projective_pair_action X (δ • c.z) i)))]
  have stars := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => star i
  have label : isi_100 (δ • c.z) ^ 2 ≤ (isi_100 (X.f 0) + η) ^ 2 := by
    refine pow_le_pow_left₀ (matrix_norm_nonneg _) ?_ 2
    unfold isi_100
    linarith [dist_triangle (δ • c.z) (X.f 0) 0, h.mab_100]
  have upper := pow_le_pow_left₀ (matrix_norm_nonneg _) h.frobenius_scaled_sum_le 2
  have bound := mul_le_mul_of_nonneg_left h.projective_quadratic_estimate (show 0 ≤ 2 * ((2 * p + 1) * η) by positivity)
  simp only [scalar_extension_weight_eq (projective_residue_element_1 X _ _), pairing_invariant_under_translation, modular_shift_invariant, sum_projective_line_const] at count stars
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at count
  rw [exists_aeval_compatible_specialization]
  nlinarith [mul_le_mul_of_nonneg_left label hp]
end InvariantPairApproximation

end PrimeMeasureOperators
end Ari_102.PrimeLocalAnalysis
