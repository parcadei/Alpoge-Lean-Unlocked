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
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
open EquivariantVectorCovectorFamily
namespace PrimeMeasureOperators
variable (X : EquivariantVectorCovectorFamily a)
def projective_residue_value_1 (i : OnePoint (ZMod p)) (r : ZMod p) : M.F := X.F (rescale_invariant_form subsequence_embedding (projective_line_vector_1 i) + r • e p 0)
def projective_pair_action (y : M.F) (i : OnePoint (ZMod p)) (t : OnePoint (ZMod p)) : M.F :=
  t.elim y (projective_residue_value_1 X i)
def projective_residue_element_1 (r r' : ZMod p) (t : OnePoint (ZMod p)) : M.F :=
  t.elim (projective_residue_value_1 X OnePoint.infty r') fun s => projective_residue_value_1 X s (r + s * r')
section AdmissibleSequenceBounds
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem modular_shift_invariant (i r) : isi_100 (projective_residue_value_1 X i r) = isi_100 (X.f 0) := by
  refine X.residue_model_values_eq fun h0 => ?_
  obtain rfl : r = 0 := by simpa [coordinate_rescale_eq_zero] using congrArg (indexed_coordinate_functional p 0) h0
  rw [zero_smul, add_zero, ← map_zero (rescale_invariant_form (p := p) subsequence_embedding)] at h0
  exact basis_add_smul_ne_zero i (up_injective_1 subsequence_embedding h0)
theorem projective_action_base : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
    ∀ i, projective_pair_action X (X.f 0) i = fun t => X.F (projective_line_incidence (projective_line_vector_1 i) (γ • t)) := by
  obtain ⟨γ, hinf, h0, hs⟩ := exists_projective_inversion (p := p)
  refine ⟨γ, hinf, fun i => funext fun t => ?_⟩
  induction t using OnePoint.rec with
  | infty => simp [projective_pair_action, hinf, projective_line_incidence]
  | coe s =>
    by_cases hs0 : s = 0
    · subst hs0; simp [projective_pair_action, projective_residue_value_1, h0, projective_line_incidence]
    · rw [hs s hs0]
      simp only [projective_pair_action, projective_residue_value_1, OnePoint.elim_some, projective_line_incidence]
      conv_rhs => rw [← X.map_smul_of_ne_zero s _ hs0]
      rw [smul_add, _root_.smul_smul, mul_inv_cancel₀ hs0, one_smul, add_comm]
theorem homogeneous_line_evaluation (r r' : ZMod p) :
    projective_residue_element_1 X r r' = fun t => X.F (homogeneous_zero_of_linear_tests (e p 1 + r • e p 0) (e p 2 + r' • e p 0) t) := by
  funext t
  induction t using OnePoint.rec with
  | infty => simp [projective_residue_element_1, projective_residue_value_1, homogeneous_zero_of_linear_tests, projective_line_vector_1]
  | coe s =>
    simp only [projective_residue_element_1, projective_residue_value_1, homogeneous_zero_of_linear_tests, projective_line_vector_1, OnePoint.elim_some, map_add, map_smul, reindex_basis,
      subsequence_embedding_eq_succ]
    congr 1
    module
theorem sum_projective_dist (y y' : M.F) (i) :
    ∑ t, dist (projective_pair_action X y i t) (projective_pair_action X y' i t) = dist y y' := by
  rw [Finset.sum_eq_single OnePoint.infty (fun t _ ht => ?_) (by simp)]
  · rfl
  · induction t using OnePoint.rec with
    | infty => exact absurd rfl ht
    | coe s => simp [projective_pair_action]
end AdmissibleSequenceBounds
private theorem norm_projective_sum_eq_pairing_norm (g : residue_linear_subgroup p) : projective_family_weight_2 (fun s => a.adjoint_sub_eq_smul_imaginary_unit g (X.F (projective_line_vector_1 s))) = isi_100 X.equivariant_pairing_2 :=
  projective_weight_map (fun s => X.F (projective_line_vector_1 s)) (a.hom g) (a.eta_100 g Unit)
theorem pairing_invariant_under_action (g : residue_linear_subgroup p) :
    projective_family_weight_2 (fun s => X.F (homogeneous_zero_of_linear_tests (g.1 (e p 0)) (g.1 (e p 1)) s)) = isi_100 X.equivariant_pairing_2 := by
  rw [← norm_projective_sum_eq_pairing_norm X g]
  congr 1 with s
  rw [X.equivariant_on_nonzero g _ (basis_add_smul_ne_zero s), projective_line_vector_eq_rep, homogeneous_tests_equivariant]
theorem pairing_invariant_under_translation (r r' : ZMod p) : projective_family_weight_2 (projective_residue_element_1 X r r') = isi_100 X.equivariant_pairing_2 := by
  obtain ⟨g, hg0, hg1⟩ := exists_subgroup_map_basis_pair (u := e p 1 + r • e p 0) (w := e p 2 + r' • e p 0)
    (i := 1) (k := 2) (by simp) (by simp) (by simp) (by simp)
  rw [homogeneous_line_evaluation, ← hg0, ← hg1]
  exact pairing_invariant_under_action X g
private theorem norm_projective_column_eq_pairing_norm (i : OnePoint (ZMod p)) :
    projective_family_weight_2 (fun s => X.F (projective_line_incidence (projective_line_vector_1 i) s)) = isi_100 X.equivariant_pairing_2 := by
  obtain ⟨g, hg⟩ := exists_map_basis_to_projective_vector (p := p) i
  rw [← norm_projective_sum_eq_pairing_norm X (exists_reindex_transcendence_basis p subsequence_embedding g)]
  congr 1 with s
  rw [X.equivariant_on_nonzero _ _ (basis_add_smul_ne_zero s), ← hg, ← projective_incidence_equivariant, incidence_zero_eq_line_vector]
private theorem local_weight_sum_bound (j : ℕ) (c : CoreHypotheses M) :
    ∑ i, projective_family_weight_2 (projective_pair_action X (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹ • c.z) i) ^ 2 + ∑ r, ∑ r', projective_family_weight_2 (projective_residue_element_1 X r r') ^ 2 -
        p * (isi_100 (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹ • c.z) ^ 2 + ∑ i, ∑ r, isi_100 (projective_residue_value_1 X i r) ^ 2) ≤
      isi_100 (projective_residue_value_3 (fun i => (scalar_extension_of_values (projective_pair_action X (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹ • c.z) i)).matrix_action_value j
        OnePoint.infty c) OnePoint.infty ⊞₂ (p : ℝ≥0) • ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹ • c.z') ^ 2 := by
  simp only [← scalar_extension_weight_eq, projective_values_lift]
  exact _root_.Ari_102.PrimeLocalAnalysis.energy_gap_le_perturbed_norm_sq j c (projective_residue_value_1 X) OnePoint.infty
omit [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem fraction_representation_mul : (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) * (p + 1) = p := by
  push_cast
  field_simp
namespace InvariantPairApproximation
variable {X} {j : ℕ} {c : CoreHypotheses M} {η : ℝ} (h : InvariantPairApproximation X j c η)
include h
theorem interpolant_pairing_eq (i) : isi_100 (projective_interpolant X j c (projective_line_vector_1 i)) = isi_100 X.equivariant_pairing_2 := by
  rw [projective_interpolant, matrix_action_weight_eq, norm_projective_column_eq_pairing_norm]
theorem frobenius_scaled_projective_bound (i) : isi_100 X.equivariant_pairing_2 - η ≤ projective_family_weight_2 (projective_pair_action X (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹ • c.z) i) := by
  obtain ⟨γ, -, hγ⟩ := projective_action_base X
  have h1 := projective_weight_le_add_sum_dist (projective_pair_action X (X.f 0) i) (projective_pair_action X (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹ • c.z) i)
  rw [sum_projective_dist, dist_comm, hγ i, projective_weight_smul (fun t => X.F (projective_line_incidence (projective_line_vector_1 i) t)) γ,
    norm_projective_column_eq_pairing_norm] at h1
  linarith [h.mab_100]
theorem projective_interpolation_error_le (i) :
    dist ((scalar_extension_of_values (projective_pair_action X (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹ • c.z) i)).matrix_action_value j OnePoint.infty c)
      (projective_interpolant X j c (projective_line_vector_1 i)) ≤ η := by
  obtain ⟨γ, hinf, hγ⟩ := projective_action_base X
  have e := matrix_action_representative (K := K) (fun t => X.F (projective_line_incidence (projective_line_vector_1 i) t)) j c γ OnePoint.infty
  rw [representative_infty, hinf, one_point_map_zero, ← hγ i] at e
  rw [projective_interpolant, ← e]
  refine (TranscendentalParameter.matrix_action_nonexpansive _ _ j _ c).trans ((dist_scalar_extension_le_sum _ _).trans ?_)
  exact (sum_projective_dist X _ _ i).trans_le h.mab_100
theorem frobenius_scaled_sum_le :
    isi_100 (projective_residue_value_3 (fun i => (scalar_extension_of_values (projective_pair_action X (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹ • c.z) i)).matrix_action_value j OnePoint.infty c)
      OnePoint.infty ⊞₂ (p : ℝ≥0) • ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹ • c.z') ≤
    projective_family_weight_2 (fun s => projective_interpolant X j c (projective_line_vector_1 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) + (2 * p + 1) * η := by
  set q := ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  set G := fun i => (scalar_extension_of_values (projective_pair_action X (q • c.z) i)).matrix_action_value j OnePoint.infty c
  have trace_bound_of_entry_bounds : (t : ℝ) * (p + 1) = p := fraction_representation_mul
  have hk := projective_value_translate G (c.adj_100.symm.smul q)
    (fun s => Mri_100.compatible_ring_filtrations.weighted_matrix_condition_smul_1 c.adj_100.symm (TranscendentalParameter.matrix_action_filtration_compatible _ j _ c).symm q) t OnePoint.infty
  rw [show ((p : ℝ≥0) + 1) * t = p from mul_div_cancel₀ _ (by positivity)] at hk
  rw [← hk]
  have hd : ∀ s, dist (G s ⊞₂ t • (q • c.z')) (projective_interpolant X j c (projective_line_vector_1 s) ⊞₂ t • X.h 0) ≤
      η + t * η := fun s => by
    refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans (add_le_add (projective_interpolation_error_le h s) ?_)
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left h.valuation_aeval_lt_one_iff_specialize t.2
  have hsum := Finset.sum_le_sum (s := .univ) fun s _ => hd s
  rw [sum_projective_line_const] at hsum
  have hle := projective_weight_le_add_sum_dist (fun s => G s ⊞₂ t • (q • c.z'))
    fun s => projective_interpolant X j c (projective_line_vector_1 s) ⊞₂ t • X.h 0
  change projective_family_weight_2 _ ≤ _
  nlinarith [h.nonneg_of_invariant_approximation]
theorem projective_quadratic_estimate : projective_family_weight_2 (fun s => projective_interpolant X j c (projective_line_vector_1 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
    (p + 1) * isi_100 X.equivariant_pairing_2 + p * isi_100 (X.f 0) := by
  have hs := Finset.sum_le_sum (s := .univ) fun s _ => by
    have hb := MetricCone.dist_translate_scaled_sum (projective_interpolant X j c (projective_line_vector_1 s)) (((p : ℝ≥0) / (p + 1)) • X.h 0) 0 0
    rw [MetricCone.box_zero_eq_top] at hb
    change isi_100 _ ≤ isi_100 _ + isi_100 _ at hb
    rwa [interpolant_pairing_eq h, MetricCone.gauss_valuation_smul, X.chart_height_eq (coordinate_functional_condition 0)] at hb
  rw [sum_projective_line_const] at hs
  refine (projective_weight_le_sum _).trans (hs.trans (le_of_eq ?_))
  linear_combination (isi_100 (X.f 0)) * fraction_representation_mul (p := p)
theorem energy_gap_le_perturbed_norm_sq : (p ^ 2 + p + 1) * (X.exists_aeval_compatible_specialization - p * isi_100 (X.f 0) ^ 2) ≤
    projective_family_weight_2 (fun s => projective_interpolant X j c (projective_line_vector_1 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      ((p + 1) * (2 * η * isi_100 X.equivariant_pairing_2) + p * (2 * η * isi_100 (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * isi_100 X.equivariant_pairing_2 + p * isi_100 (X.f 0)) +
        ((2 * p + 1) * η) ^ 2) := by
  set z₀ := ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹ • c.z
  have h_loc_18314 := local_weight_sum_bound X j c
  have hs := Finset.sum_le_sum (s := .univ) fun i _ => (by
    nlinarith [sq_nonneg (projective_family_weight_2 (projective_pair_action X z₀ i) - isi_100 X.equivariant_pairing_2),
      mul_nonneg (MetricCone.matrix_norm_nonneg X.equivariant_pairing_2) (sub_nonneg.2 (frobenius_scaled_projective_bound h i))] :
    isi_100 X.equivariant_pairing_2 ^ 2 - 2 * η * isi_100 X.equivariant_pairing_2 ≤ projective_family_weight_2 (projective_pair_action X z₀ i) ^ 2)
  have hz : isi_100 z₀ ≤ isi_100 (X.f 0) + η := by unfold isi_100; linarith [dist_triangle z₀ (X.f 0) 0, h.mab_100]
  simp only [pairing_invariant_under_translation, modular_shift_invariant, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    card_one_point_triple] at h_loc_18314 hs
  have hz2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (MetricCone.matrix_norm_nonneg _) hz 2) p.cast_nonneg
  have hN2 := pow_le_pow_left₀ (MetricCone.matrix_norm_nonneg _) (frobenius_scaled_sum_le h) 2
  have hE := mul_le_mul_of_nonneg_left (projective_quadratic_estimate h)
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * p + 1) h.nonneg_of_invariant_approximation)
  change _ * (isi_100 X.equivariant_pairing_2 ^ 2 - _) ≤ _
  push_cast at h_loc_18314 hs
  nlinarith
end InvariantPairApproximation
end PrimeMeasureOperators
end Ari_102.PrimeLocalAnalysis
