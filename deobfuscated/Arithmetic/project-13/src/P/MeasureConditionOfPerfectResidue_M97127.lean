module

public import P.NumberFieldCoordinateConditions_M09897
public import P.MapSubSumZsmul_M48901
import P.PadicComplexValuation_M52636
import P.CardOnePointTriple_M52497

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {a₂ : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
open EquivariantVectorCovectorFamily PrimeMeasureBounds_5
namespace EquivariantFiltrationFamily
variable {X G : EquivariantVectorCovectorFamily a} (Φ : EquivariantFiltrationFamily X 0)
theorem initial_norm_sq_eq : isi_100 Φ.H₀ ^ 2 = X.exists_aeval_compatible_specialization := by
  rw [exists_aeval_compatible_specialization, sub_eq_zero.1 (abs_nonpos_iff.1 Φ.norm)]
private theorem equivariant_expansion_condition.measure_condition_of_perfect_residue (h : Φ.equivariant_expansion_condition G 0) {i : ℕ} (hi : i ≤ 2) : G.local_height_condition_on_valuation_subring i Φ.H₀ :=
  local_height_of_nonpositive_defect (h i hi)
private theorem measure_condition_of_perfect_residue {i : ℕ} (hi : i ≤ 2) : X.local_height_condition_on_valuation_subring i Φ.H₀ := local_height_of_nonpositive_defect (Φ.local_derivation_defect_le i hi)
theorem equivariant_expansion_condition.reindexed_bilinear_orthogonality (h : Φ.equivariant_expansion_condition G 0) :
    G.local_height_condition_on_valuation_subring 0 Φ.b ∧ ∀ v ψ, etale_chart_condition p ψ → ψ v ≠ 0 → Mri_100.weighted_witt_matrix_condition (G.F (rescale_invariant_form subsequence_embedding v)) (G.H (chart_condition_reindex subsequence_embedding ψ)) Φ.b ∧
      matrix_family_bilinear_form Φ.b (G.F (rescale_invariant_form subsequence_embedding v)) = 0 ∧ matrix_family_bilinear_form Φ.b (G.H (chart_condition_reindex subsequence_embedding ψ)) = 0 :=
  ⟨local_height_base Φ (h.measure_condition_of_perfect_residue Φ (by norm_num)), fun _ _ hψ wed_100 =>
    ⟨invariant_form_reindex_bound Φ (h.measure_condition_of_perfect_residue Φ le_rfl) hψ wed_100, exists_orthogonal_subsequence Φ (h.measure_condition_of_perfect_residue Φ le_rfl) hψ wed_100⟩⟩
theorem chart_reindex_pairing (h : local_derivation_defect (G.f 2) (G.h 2) Φ.H₀ ≤ 0) {v ψ} (hψ : etale_chart_condition p ψ) (h0 : ψ (e p 0) = 0)
    (wed_100 : ψ v ≠ 0) : Mri_100.weighted_witt_matrix_condition (G.F (rescale_invariant_form subsequence_embedding v)) (G.H (chart_condition_reindex subsequence_embedding ψ)) Φ.H₀ ∧ matrix_family_bilinear_form Φ.H₀ (G.H (chart_condition_reindex subsequence_embedding ψ)) = 0 :=
  exists_bilinear_form_comparison Φ (local_height_of_nonpositive_defect h) (exponent_ne_zero_1 0) hψ h0 wed_100
theorem local_height_succ {ε : ℝ} (Φ : EquivariantFiltrationFamily X ε) (hc : theta_transformation_law X G) (h : local_derivation_defect (G.f 2) (G.h 2) Φ.H₀ ≤ 0) (i : ℕ) :
    G.local_height_condition_on_valuation_subring (i + 1) Φ.b ∧ G.local_height_condition_on_valuation_subring (i + 1) Φ.block_diagonal_adjoint := by
  have hb := local_height_base_succ Φ (local_height_of_nonpositive_defect h) i
  have ho := compatible_pair_at G (i + 1)
  exact ⟨hb, ho.weighted_matrix_condition_add_2 hb (ho.weighted_matrix_condition_smul_2 (hc.local_height_of_distinct_indices G (Nat.succ_ne_zero i).symm) _)⟩
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem pairing_binary_sum {z : M.F} (h₀ : X.local_height_condition_on_valuation_subring 0 z) (h₁ : X.local_height_condition_on_valuation_subring 1 z) :
    Mri_100.weighted_witt_matrix_condition X.V X.V' z ∧ matrix_family_bilinear_form z X.V = matrix_family_bilinear_form z (X.f 0) + matrix_family_bilinear_form z (X.f 1) := by
  have hf := local_height_of_ne X (i := 1) (j := 0) one_ne_zero
  have hh := X.theta_transformation_refl.local_height_of_distinct_indices X (i := 1) (j := 0) zero_ne_one
  exact ⟨(compatible_pair_at X 1).weighted_matrix_condition_add (compatible_pair_at X 0) hf hh h₁ h₀, (compatible_pair_at X 1).pairing_box_add_of_opposite hf h₁⟩
private theorem pairing_sum_eq_scaled_norm_sq : matrix_family_bilinear_form Φ.H₀ (X.f 0) + matrix_family_bilinear_form Φ.H₀ (X.f 1) = (p + 1) * isi_100 (X.f 0) ^ 2 :=
  sub_eq_zero.1 (abs_nonpos_iff.1 Φ.pairing_sum_error)
theorem lifting_coefficient_criterion : Mri_100.weighted_witt_matrix_condition X.V X.V' Φ.H₀ ∧ matrix_family_bilinear_form Φ.H₀ X.V = (p + 1) * isi_100 (X.f 0) ^ 2 :=
  (pairing_binary_sum (Φ.measure_condition_of_perfect_residue zero_le_two) (Φ.measure_condition_of_perfect_residue one_le_two)).imp_right fun h => h.trans Φ.pairing_sum_eq_scaled_norm_sq
theorem pairing_projective_interpolant : matrix_family_bilinear_form Φ.H₀ (X.f 1) = (p + 1) * isi_100 (X.f 0) ^ 2 / 2 - Φ.g := by
  rw [g]
  linarith [Φ.pairing_sum_eq_scaled_norm_sq]
theorem bilinear_form_at_initial_vector : matrix_family_bilinear_form Φ.b (X.f 0) = (p + 1) * isi_100 (X.f 0) ^ 2 / 2 + Φ.g := by
  rw [bilinear_form_origin_eq Φ (Φ.measure_condition_of_perfect_residue zero_le_two), g]
  ring
private theorem local_height_zero_3 : X.local_height_condition_on_valuation_subring 0 Φ.b := local_height_base Φ (Φ.measure_condition_of_perfect_residue zero_le_two)
private theorem bilinear_form_at_zero : matrix_family_bilinear_form Φ.b (X.h 0) = -((p + 1) * isi_100 (X.f 0) ^ 2 / 2 + Φ.g) := by
  rw [(compatible_pair_at X 0).bilinear_form_eq_neg Φ.local_height_zero_3, bilinear_form_at_initial_vector]
theorem block_adjoint_identity : Φ.block_diagonal_adjoint ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.f 0 = Φ.b :=
  ((compatible_pair_at X 0).symm.smul _).double_translate_eq_self ((compatible_pair_at X 0).symm.weighted_matrix_condition_smul_1 Φ.local_height_zero_3.symm _)
theorem block_adjoint_estimate : isi_100 Φ.b ^ 2 = (p + 1) ^ 2 * isi_100 (X.f 0) ^ 2 / 4 + (p + 1) * Φ.g + isi_100 Φ.block_diagonal_adjoint ^ 2 := by
  rw [block_diagonal_adjoint, norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, bilinear_form_at_zero, (compatible_pair_at X 0).witt_matrix_residue_comparison]
  push_cast
  ring
theorem adjoint_self_pairing_eq_norm_sq : matrix_family_bilinear_form Φ.sig Φ.block_diagonal_adjoint = isi_100 Φ.block_diagonal_adjoint ^ 2 := by
  have l := compatible_pair_at X 0
  have V := X.compatible_vector_covector_pair
  have hh := X.theta_transformation_refl.local_height_of_distinct_indices X (i := 1) (j := 0) zero_ne_one
  obtain ⟨paired_block_subspace, h_arg_8660⟩ := pairing_binary_sum Φ.local_height_zero_3 (local_height_base_succ Φ (Φ.measure_condition_of_perfect_residue le_rfl) 0)
  obtain ⟨NormalizedMultiplicativeWeight, h_arg_11067⟩ := pairing_binary_sum l.weighted_matrix_self hh
  have h_loc_5738 : X.local_height_condition_on_valuation_subring 0 X.V' := l.weighted_matrix_condition_add_2 l.weighted_matrix_self (X.theta_transformation_refl.local_height_of_distinct_indices X one_ne_zero)
  have h_loc_1226 : X.local_height_condition_on_valuation_subring 0 Φ.sig := l.weighted_matrix_condition_add_2 (Φ.measure_condition_of_perfect_residue zero_le_two) (l.weighted_matrix_condition_smul_2 h_loc_5738 _)
  have h₁ : matrix_family_bilinear_form (X.h 0) (X.f 1) = 0 := by
    rw [matrix_family_pairing_comm, X.theta_transformation_refl.theta_pairing_eq_ite (coordinate_functional_condition 0) (exponent_ne_zero_1 1)]
    simp
  have h₂ : matrix_family_bilinear_form (X.h 0) (X.f 0) = -isi_100 (X.f 0) ^ 2 := (matrix_family_pairing_comm _ _).trans (norm_pairing_dist_of_sum_eq_zero l).2.1
  have h₃ : matrix_family_bilinear_form (X.h 0) Φ.H₀ = matrix_family_bilinear_form Φ.b (X.h 0) := by
    rw [matrix_family_pairing_comm, l.bilinear_form_eq_neg (Φ.measure_condition_of_perfect_residue zero_le_two), l.bilinear_form_eq_neg Φ.local_height_zero_3, bilinear_form_origin_eq Φ (Φ.measure_condition_of_perfect_residue zero_le_two)]
  have h_loc_4272 : matrix_family_bilinear_form Φ.b Φ.sig = isi_100 Φ.b ^ 2 + ((p : ℝ) + 1) / 2 * matrix_family_bilinear_form Φ.b (X.h 0) := by
    rw [sig, V.symm.pairing_affine_combination Φ.lifting_coefficient_criterion.1.symm paired_block_subspace.symm, V.bilinear_form_eq_neg paired_block_subspace, h_arg_8660, (successor_pairings_zero Φ (Φ.measure_condition_of_perfect_residue le_rfl) 0).1,
      matrix_family_pairing_comm, pairing_base_of_ne_zero Φ (exponent_ne_zero_1 0), l.bilinear_form_eq_neg Φ.local_height_zero_3]
    push_cast
    ring
  have h_loc_19085 : matrix_family_bilinear_form (X.h 0) Φ.sig = matrix_family_bilinear_form Φ.b (X.h 0) + ((p : ℝ) + 1) / 2 * isi_100 (X.f 0) ^ 2 := by
    rw [sig, V.symm.pairing_affine_combination Φ.lifting_coefficient_criterion.1.symm NormalizedMultiplicativeWeight.symm, V.bilinear_form_eq_neg NormalizedMultiplicativeWeight, h_arg_11067, h₁, h₂, h₃]
    push_cast
    ring
  have h_loc_7079 := Φ.block_adjoint_estimate
  rw [block_diagonal_adjoint, l.symm.pairing_affine_combination Φ.local_height_zero_3.symm h_loc_1226.symm, matrix_family_pairing_comm, h_loc_4272, matrix_family_pairing_comm Φ.sig, h_loc_19085, bilinear_form_at_zero, ← block_diagonal_adjoint]
  push_cast
  linarith
variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1)
include hM
theorem sigma_sq_eq : isi_100 Φ.sig ^ 2 = X.S ^ 2 := by
  have hV : isi_100 X.V' ^ 2 = 2 * isi_100 (X.f 0) ^ 2 := by
    rw [X.compatible_vector_covector_pair.witt_matrix_residue_comparison, EquivariantVectorCovectorFamily.V, norm_add_sq_1, X.residue_eq, X.residue_model_values_eq (exponent_ne_zero_1 1)]
    ring
  rw [sig, norm_add_sq_1, initial_norm_sq_eq, derivation_lift_identity hM, gauss_valuation_smul, mul_pow, hV, matrix_family_bilinear_form_smul_right, X.compatible_vector_covector_pair.bilinear_form_eq_neg Φ.lifting_coefficient_criterion.1,
    Φ.lifting_coefficient_criterion.2]
  push_cast
  ring
section GradedFractionGenerators
variable {a' : AdmissibleSubobjectAction (residue_linear_subgroup p) N} {c : EquivariantSubobjectMap (a.comp (exists_reindex_transcendence_basis p subsequence_embedding)) a'} {b' : N.F}
  (hc : Fin_101.CompatibleMeasureSubspaces c.toMeasurePreservingSubmoduleMap Φ.b b')
include hc
private theorem projective_family_weight_sq_lower_bound : (p ^ 2 + 1) * isi_100 (PadicComplexValuation Φ c b' (e p 0)) ^ 2 + p * (X.S ^ 2 - 2 * isi_100 Φ.block_diagonal_adjoint ^ 2) ≤
    projective_family_weight_2 (fun s => PadicComplexValuation Φ c b' (projective_line_vector_1 s)) ^ 2 := by
  have h₁ := Φ.energy_gap_le_perturbed_norm_sq.trans_eq (add_zero _)
  have h₂ := projective_quadratic_estimate Φ hc hM (Φ.measure_condition_of_perfect_residue zero_le_two) ((p : ℝ≥0) / (p + 1))
  have hk : (p : ℝ) + 1 ≠ 0 := by positivity
  have h₃ : ((p : ℝ) + 1) ^ 2 * (isi_100 Φ.b ^ 2 + (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) ^ 2 * isi_100 (X.f 0) ^ 2 -
      2 * (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) * matrix_family_bilinear_form Φ.b (X.f 0)) =
      (p + 1) ^ 2 * isi_100 Φ.b ^ 2 + p ^ 2 * isi_100 (X.f 0) ^ 2 - 2 * p * (p + 1) * matrix_family_bilinear_form Φ.b (X.f 0) := by
    push_cast
    field_simp
  rw [h₃, bilinear_form_at_initial_vector, block_adjoint_estimate] at h₂
  rw [derivation_lift_identity hM] at h₁
  rw [valuation_norm_sq_eq_sub Φ hc (exponent_ne_zero_1 0), initial_norm_sq_eq, derivation_lift_identity hM, block_adjoint_estimate]
  linarith
private theorem projective_pairing_expansion (hb' : ∀ g, a'.adjoint_sub_eq_smul_imaginary_unit g b' = b') :
    X.S ^ 2 / 2 ≤ isi_100 Φ.block_diagonal_adjoint ^ 2 + matrix_family_bilinear_form (PadicComplexValuation Φ c b' (e p 0)) (PadicComplexValuation Φ c b' (e p 1)) := by
  have h₁ := Φ.projective_family_weight_sq_lower_bound hM hc
  have h₂ := projective_weight_sq_bound ((total_mass_eq_of_measure_map c.toMeasurePreservingSubmoduleMap).trans hM) (fun s => PadicComplexValuation Φ c b' (projective_line_vector_1 s))
    (fun s => valuation_norm_sq_eq_sub Φ hc (basis_add_smul_ne_zero s)) fun _ _ h => valuation_pairing Φ hb' h
  rw [valuation_norm_sq_eq_sub Φ hc (exponent_ne_zero_1 0)] at h₁
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine le_of_mul_le_mul_left ?_ hp
  linarith
end GradedFractionGenerators
theorem half_square_le_norm_sq : X.S ^ 2 / 2 ≤ isi_100 Φ.block_diagonal_adjoint ^ 2 := by
  obtain ⟨O', c, b', hc, hb'⟩ := exists_invariant_compatible_subspace ⟨M, a.comp (exists_reindex_transcendence_basis p subsequence_embedding), hM⟩ Φ.b Φ.subgroup_fixes_base
  linarith [Φ.projective_pairing_expansion hM hc hb', valuation_pairing_nonpos Φ hc hb']
theorem exists_residue_operator_lift (hb : isi_100 Φ.block_diagonal_adjoint ^ 2 ≤ X.S ^ 2 / 2) {a' : AdmissibleSubobjectAction (residue_linear_subgroup p) N} (c : EquivariantSubobjectMap (a.comp (exists_reindex_transcendence_basis p subsequence_embedding)) a')
    {b' : N.F} (hc : Fin_101.CompatibleMeasureSubspaces c.toMeasurePreservingSubmoduleMap Φ.b b') (hb' : ∀ g, a'.adjoint_sub_eq_smul_imaginary_unit g b' = b') :
    ∃ Q : GradedOperatorExpansion a', (∀ v, Q.F v = c.adjoint_sub_eq_smul_imaginary_unit (Φ.H v) ⊞₂ b') ∧ Q.uniform_number_field_property_2 ∧
      (p ^ 2 + 1) * isi_100 (Q.F (e p 0)) ^ 2 ≤ projective_family_weight_2 (fun s => Q.F (projective_line_vector_1 s)) ^ 2 ∧
      dist (Q.F (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.adjoint_sub_eq_smul_imaginary_unit (X.f 1)) ^ 2 = X.S ^ 2 / 2 ∧
      ∀ G : EquivariantVectorCovectorFamily a, Φ.equivariant_expansion_condition G 0 → ∃ G' : EquivariantVectorCovectorFamily a', c.PrescribedLocalFactors (G.exists_residue_specialization subsequence_embedding) G' ∧ Q.equivariant_expansion_condition G' := by
  have hbl : isi_100 Φ.block_diagonal_adjoint ^ 2 = X.S ^ 2 / 2 := le_antisymm hb (Φ.half_square_le_norm_sq hM)
  have ske_100 : matrix_family_bilinear_form (PadicComplexValuation Φ c b' (e p 0)) (PadicComplexValuation Φ c b' (e p 1)) = 0 :=
    le_antisymm (valuation_pairing_nonpos Φ hc hb') (by linarith [Φ.projective_pairing_expansion hM hc hb'])
  have star : (p ^ 2 + 1) * isi_100 (PadicComplexValuation Φ c b' (e p 0)) ^ 2 ≤ projective_family_weight_2 (fun s => PadicComplexValuation Φ c b' (projective_line_vector_1 s)) ^ 2 := by
    have := Φ.projective_family_weight_sq_lower_bound hM hc
    rw [hbl] at this
    linarith
  have flat : PadicComplexValuation Φ c b' (e p 0 + e p 1) ⊞₂ PadicComplexValuation Φ c b' (e p 1) = PadicComplexValuation Φ c b' (e p 0) ⊞₂ PadicComplexValuation Φ c b' (e p 1) := by
    have := projective_line_distinct_points (fun s => PadicComplexValuation Φ c b' (projective_line_vector_1 s))
      (fun s => (valuation_norm_sq_eq_sub Φ hc (basis_add_smul_ne_zero s)).trans (valuation_norm_sq_eq_sub Φ hc (exponent_ne_zero_1 0)).symm)
      (fun _ _ h => (valuation_pairing Φ hb' h).trans ske_100) star (a := OnePoint.infty) (b := (1 : ZMod p))
      (s := (0 : ZMod p)) (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _) (by simp)
    simp only [projective_line_vector_1, _root_.one_smul, _root_.zero_smul, add_zero] at this
    rw [binary_sum_comm, this, binary_sum_comm]
  refine ⟨⟨PadicComplexValuation Φ c b', fun g _ => padic_complex_valuation_action Φ hb' g, fun r v hr => by rw [PadicComplexValuation, Φ.h_smul r v hr, PadicComplexValuation], padic_projection_zero Φ hc, ske_100,
    flat⟩, fun _ => rfl, fun _ => pairing_nonpos_of_fixed Φ hc hb', star, ?_, fun G hG => ?_⟩
  ·
    have nonproportional_of_distinct_unit_residues : X.local_height_condition_on_valuation_subring 2 Φ.H₀ := Φ.measure_condition_of_perfect_residue le_rfl
    have h₁ := (orthogonal_filtration_comparison Φ hc (compatible_pair_at X 1) (local_height_base_succ Φ nonproportional_of_distinct_unit_residues 0) (Φ.measure_condition_of_perfect_residue one_le_two)).2
    rw [(successor_pairings_zero Φ nonproportional_of_distinct_unit_residues 0).1, pairing_projective_interpolant] at h₁
    change dist (PadicComplexValuation Φ c b' (e p 0)) _ ^ 2 = _
    rw [EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, dist_sq_eq_symm_integral, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, h₁, valuation_norm_sq_eq_sub Φ hc (exponent_ne_zero_1 0), initial_norm_sq_eq, derivation_lift_identity hM,
      block_adjoint_estimate, hbl, norm_map_1, X.residue_model_values_eq (exponent_ne_zero_1 1)]
    push_cast
    ring
  ·
    have nonproportional_of_distinct_unit_residues : G.local_height_condition_on_valuation_subring 2 Φ.H₀ := hG.measure_condition_of_perfect_residue Φ le_rfl
    have analytic_growth_bound_of_local_estimates := local_height_base_succ Φ nonproportional_of_distinct_unit_residues 0
    have trace_projected_ad_mul_ad : G.local_height_condition_on_valuation_subring 1 (Φ.H (e p 1)) := by
      simpa using (exists_bilinear_form_comparison Φ nonproportional_of_distinct_unit_residues (v := e p 0) (exponent_ne_zero_1 1) (coordinate_functional_condition 0) (by simp) (by simp)).1
    have hk : c.weighted_witt_matrix_condition (G.exists_residue_specialization subsequence_embedding) := by
      rw [EquivariantSubobjectMap.weighted_witt_matrix_condition, residue_mul_basis_eq_sum, specialization_apply]
      exact (weighted_matrix_of_compatible_pair hc (compatible_pair_at G 1) analytic_growth_bound_of_local_estimates).1
    have operator_relations_of_anticommutation := map_prescribed_local_factors c hk
    refine ⟨_, operator_relations_of_anticommutation, ?_⟩
    rw [GradedOperatorExpansion.equivariant_expansion_condition, local_height_condition_on_valuation_subring, local_height_condition_on_valuation_subring, operator_relations_of_anticommutation.1, operator_relations_of_anticommutation.2, residue_mul_basis_eq_sum, specialization_apply]
    exact ⟨(orthogonal_filtration_comparison Φ hc (compatible_pair_at G 1) analytic_growth_bound_of_local_estimates (hG.measure_condition_of_perfect_residue Φ one_le_two)).1, (orthogonal_filtration_comparison Φ hc (compatible_pair_at G 1) analytic_growth_bound_of_local_estimates trace_projected_ad_mul_ad).1⟩
end EquivariantFiltrationFamily
theorem distance_sq_estimate [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) {X P : EquivariantVectorCovectorFamily a} (hc : theta_transformation_law X P) {x : ℝ}
    (hx : x ≤ X.S ^ 2) (hs : (p ^ 2 + 1) * isi_100 (P.f 0) ^ 2 ≤ P.exists_aeval_compatible_specialization)
    (hd : dist (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0) ^ 2 ≤ x / 2) : CompatibleThetaPair X P := by
  have hu := equivariant_pair_of_square_le hM hs
  refine ⟨hc, hu, le_antisymm (torsion_subspace_bound hM X hu) ((sq_le_sq₀ dist_nonneg (matrix_norm_nonneg _)).1 ?_)⟩
  rw [dist_sq_eq_symm_integral, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm] at hd
  push_cast at hd
  change field_tower_derivation_property_of_uniformity X P ^ 2 ≤ X.S ^ 2
  rw [pairing_quadratic_formula hc]
  linarith

end Ari_102.PrimeLocalAnalysis
