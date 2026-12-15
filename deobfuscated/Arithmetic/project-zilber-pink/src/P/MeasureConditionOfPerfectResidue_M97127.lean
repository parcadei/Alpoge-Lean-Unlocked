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

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {a₂ : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
open EquivariantVectorCovectorFamily PrimeMeasureBounds_5
namespace EquivariantFiltrationFamily
variable {X G : EquivariantVectorCovectorFamily a} (Φ : EquivariantFiltrationFamily X 0)
theorem initial_norm_sq_eq : isi_100 Φ.H₀ ^ 2 = X.exists_aeval_compatible_specialization := by
  have h := Φ.norm
  rw [abs_nonpos_iff, sub_eq_zero] at h
  rw [h, exists_aeval_compatible_specialization]

private theorem equivariant_expansion_condition.measure_condition_of_perfect_residue (h : Φ.equivariant_expansion_condition G 0) {i : ℕ} (hi : i ≤ 2) : G.local_height_condition_on_valuation_subring i Φ.H₀ :=
  local_height_of_nonpositive_defect (h i hi)

private theorem measure_condition_of_perfect_residue {i : ℕ} (hi : i ≤ 2) : X.local_height_condition_on_valuation_subring i Φ.H₀ :=
  local_height_of_nonpositive_defect (Φ.local_derivation_defect_le i hi)

theorem equivariant_expansion_condition.reindexed_bilinear_orthogonality (h : Φ.equivariant_expansion_condition G 0) :
    G.local_height_condition_on_valuation_subring 0 Φ.b ∧ ∀ v ψ, etale_chart_condition p ψ → ψ v ≠ 0 →
      Mri_100.weighted_witt_matrix_condition (G.F (rescale_invariant_form subsequence_embedding v)) (G.H (chart_condition_reindex subsequence_embedding ψ)) Φ.b ∧
      matrix_family_bilinear_form Φ.b (G.F (rescale_invariant_form subsequence_embedding v)) = 0 ∧ matrix_family_bilinear_form Φ.b (G.H (chart_condition_reindex subsequence_embedding ψ)) = 0 :=
  ⟨local_height_base Φ (equivariant_expansion_condition.measure_condition_of_perfect_residue Φ h (by norm_num)), fun _ _ hψ wed_100 =>
    ⟨invariant_form_reindex_bound Φ (equivariant_expansion_condition.measure_condition_of_perfect_residue Φ h le_rfl) hψ wed_100, exists_orthogonal_subsequence Φ (equivariant_expansion_condition.measure_condition_of_perfect_residue Φ h le_rfl) hψ wed_100⟩⟩

theorem chart_reindex_pairing (h : local_derivation_defect (G.f 2) (G.h 2) Φ.H₀ ≤ 0) {v ψ} (hψ : etale_chart_condition p ψ) (h0 : ψ (e p 0) = 0)
    (wed_100 : ψ v ≠ 0) :
    Mri_100.weighted_witt_matrix_condition (G.F (rescale_invariant_form subsequence_embedding v)) (G.H (chart_condition_reindex subsequence_embedding ψ)) Φ.H₀ ∧ matrix_family_bilinear_form Φ.H₀ (G.H (chart_condition_reindex subsequence_embedding ψ)) = 0 :=
  exists_bilinear_form_comparison Φ (local_height_of_nonpositive_defect h) (exponent_ne_zero_1 0) hψ h0 wed_100

theorem local_height_succ {ε : ℝ} (Φ : EquivariantFiltrationFamily X ε) (hc : theta_transformation_law X G) (h : local_derivation_defect (G.f 2) (G.h 2) Φ.H₀ ≤ 0)
    (i : ℕ) :
    G.local_height_condition_on_valuation_subring (i + 1) Φ.b ∧ G.local_height_condition_on_valuation_subring (i + 1) Φ.block_diagonal_adjoint := by
  have hb : G.local_height_condition_on_valuation_subring (i + 1) Φ.b := local_height_base_succ Φ (local_height_of_nonpositive_defect (G := G) (i := 2) h) i
  have hl : G.local_height_condition_on_valuation_subring (i + 1) (X.h 0) := hc.local_height_of_distinct_indices G (i := i + 1) (j := 0) (by omega)
  refine ⟨hb, ?_⟩
  rw [EquivariantFiltrationFamily.block_diagonal_adjoint]
  exact (compatible_pair_at G (i + 1)).weighted_matrix_condition_add_2 hb ((compatible_pair_at G (i + 1)).weighted_matrix_condition_smul_2 hl _)

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem pairing_binary_sum {z : M.F} (h₀ : X.local_height_condition_on_valuation_subring 0 z) (h₁ : X.local_height_condition_on_valuation_subring 1 z) :
    Mri_100.weighted_witt_matrix_condition X.V X.V' z ∧ matrix_family_bilinear_form z X.V = matrix_family_bilinear_form z (X.f 0) + matrix_family_bilinear_form z (X.f 1) := by
  have o₁ : Mri_100.compatible_ring_filtrations (X.f 1) (X.h 1) := compatible_pair_at X 1
  have k₀ : X.local_height_condition_on_valuation_subring 1 (X.f 0) := local_height_of_ne X (i := 1) (j := 0) (by norm_num)
  have k₀' : X.local_height_condition_on_valuation_subring 1 (X.h 0) := X.theta_transformation_refl.local_height_of_distinct_indices X (i := 1) (j := 0) (by norm_num)
  have e := o₁.pairing_affine_combination k₀ h₁ 1
  rw [one_smul, NNReal.coe_one, one_mul] at e
  rw [EquivariantVectorCovectorFamily.V, EquivariantVectorCovectorFamily.V']
  exact ⟨o₁.weighted_matrix_condition_add (compatible_pair_at X 0) k₀ k₀' h₁ h₀, e⟩

private theorem pairing_sum_eq_scaled_norm_sq : matrix_family_bilinear_form Φ.H₀ (X.f 0) + matrix_family_bilinear_form Φ.H₀ (X.f 1) = (p + 1) * isi_100 (X.f 0) ^ 2 := by
  have h := Φ.pairing_sum_error
  rw [abs_nonpos_iff, sub_eq_zero] at h
  exact h

theorem lifting_coefficient_criterion : Mri_100.weighted_witt_matrix_condition X.V X.V' Φ.H₀ ∧ matrix_family_bilinear_form Φ.H₀ X.V = (p + 1) * isi_100 (X.f 0) ^ 2 := by
  obtain ⟨k, e⟩ := pairing_binary_sum (measure_condition_of_perfect_residue Φ (by norm_num)) (measure_condition_of_perfect_residue Φ (by norm_num))
  exact ⟨k, e.trans (pairing_sum_eq_scaled_norm_sq Φ)⟩

theorem pairing_projective_interpolant : matrix_family_bilinear_form Φ.H₀ (X.f 1) = (p + 1) * isi_100 (X.f 0) ^ 2 / 2 - Φ.g := by
  have := pairing_sum_eq_scaled_norm_sq Φ
  rw [g]
  linarith

theorem bilinear_form_at_initial_vector : matrix_family_bilinear_form Φ.b (X.f 0) = (p + 1) * isi_100 (X.f 0) ^ 2 / 2 + Φ.g := by
  rw [bilinear_form_origin_eq Φ (measure_condition_of_perfect_residue Φ (by norm_num)), g]
  ring

private theorem local_height_zero_3 : X.local_height_condition_on_valuation_subring 0 Φ.b := local_height_base Φ (measure_condition_of_perfect_residue Φ (by norm_num))

private theorem bilinear_form_at_zero : matrix_family_bilinear_form Φ.b (X.h 0) = -((p + 1) * isi_100 (X.f 0) ^ 2 / 2 + Φ.g) := by
  rw [(compatible_pair_at X 0).bilinear_form_eq_neg (local_height_zero_3 Φ), bilinear_form_at_initial_vector]

theorem block_adjoint_identity : Φ.block_diagonal_adjoint ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.f 0 = Φ.b :=
  ((compatible_pair_at X 0).symm.smul _).double_translate_eq_self ((compatible_pair_at X 0).symm.weighted_matrix_condition_smul_1 (local_height_zero_3 Φ).symm _)

theorem block_adjoint_estimate :
    isi_100 Φ.b ^ 2 = (p + 1) ^ 2 * isi_100 (X.f 0) ^ 2 / 4 + (p + 1) * Φ.g + isi_100 Φ.block_diagonal_adjoint ^ 2 := by
  rw [block_diagonal_adjoint, norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, bilinear_form_at_zero, (compatible_pair_at X 0).witt_matrix_residue_comparison]
  push_cast
  ring

theorem adjoint_self_pairing_eq_norm_sq : matrix_family_bilinear_form Φ.sig Φ.block_diagonal_adjoint = isi_100 Φ.block_diagonal_adjoint ^ 2 := by
  set T : ℝ≥0 := ((p : ℝ≥0) + 1) / 2
  have o := compatible_pair_at X 0
  have com_109 : X.local_height_condition_on_valuation_subring 0 Φ.H₀ := measure_condition_of_perfect_residue Φ (by norm_num)
  have hei_103 : X.local_height_condition_on_valuation_subring 1 (X.h 0) := X.theta_transformation_refl.local_height_of_distinct_indices X (i := 1) (j := 0) (by norm_num)
  have analytic_growth_bound_of_local_estimates := pairing_binary_sum (local_height_zero_3 Φ) (local_height_base_succ Φ (measure_condition_of_perfect_residue Φ le_rfl) 0)
  have linear_approximation_filter := pairing_binary_sum o.weighted_matrix_self hei_103
  have translated_coordinate_estimate : X.local_height_condition_on_valuation_subring 0 Φ.sig := o.weighted_matrix_condition_add_2 com_109 (o.weighted_matrix_condition_smul_2
    (o.weighted_matrix_condition_add_2 o.weighted_matrix_self (X.theta_transformation_refl.local_height_of_distinct_indices X (i := 0) (j := 1) (by norm_num))) T)
  have A : matrix_family_bilinear_form Φ.sig Φ.block_diagonal_adjoint = _ := o.symm.pairing_affine_combination (local_height_zero_3 Φ).symm translated_coordinate_estimate.symm T
  have B : matrix_family_bilinear_form Φ.b Φ.sig = _ := X.compatible_vector_covector_pair.symm.pairing_affine_combination (lifting_coefficient_criterion Φ).1.symm analytic_growth_bound_of_local_estimates.1.symm T
  have C : matrix_family_bilinear_form (X.h 0) Φ.sig = _ := X.compatible_vector_covector_pair.symm.pairing_affine_combination (lifting_coefficient_criterion Φ).1.symm linear_approximation_filter.1.symm T
  have D := (compatible_pair_at X 1).bilinear_form_eq_neg hei_103
  have E := o.bilinear_form_eq_neg o.weighted_matrix_self
  rw [X.residue_identity] at D
  rw [pairing_self_eq_norm_sq, o.witt_matrix_residue_comparison] at E
  have hg : matrix_family_bilinear_form Φ.H₀ (X.f 0) = Φ.g + (p + 1) * isi_100 (X.f 0) ^ 2 / 2 := by unfold EquivariantFiltrationFamily.g; ring
  rw [A, matrix_family_pairing_comm Φ.sig, B, matrix_family_pairing_comm Φ.sig, C, matrix_family_pairing_comm Φ.b, pairing_base_of_ne_zero Φ (exponent_ne_zero_1 0),
    X.compatible_vector_covector_pair.bilinear_form_eq_neg analytic_growth_bound_of_local_estimates.1, analytic_growth_bound_of_local_estimates.2, X.compatible_vector_covector_pair.bilinear_form_eq_neg linear_approximation_filter.1, linear_approximation_filter.2, matrix_family_pairing_comm (X.h 0), o.bilinear_form_eq_neg com_109,
    (successor_pairings_zero Φ (measure_condition_of_perfect_residue Φ le_rfl) 0).1,
    bilinear_form_at_initial_vector Φ, hg, block_adjoint_estimate Φ]
  simp only [T]
  push_cast
  linear_combination -((↑p + 1) ^ 2 / 4) * E - (↑p + 1) ^ 2 / 4 * D

variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1)
include hM
theorem sigma_sq_eq : isi_100 Φ.sig ^ 2 = X.S ^ 2 := by
  have e := (lifting_coefficient_criterion Φ).2
  rw [EquivariantFiltrationFamily.sig, norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, X.compatible_vector_covector_pair.bilinear_form_eq_neg (lifting_coefficient_criterion Φ).1, e, initial_norm_sq_eq,
    EquivariantVectorCovectorFamily.derivation_lift_identity hM X, X.compatible_vector_covector_pair.witt_matrix_residue_comparison]
  have hV : isi_100 X.V ^ 2 = 2 * isi_100 (X.f 0) ^ 2 := by
    rw [EquivariantVectorCovectorFamily.V, norm_add_sq_1, X.residue_eq, X.residue_model_values_eq (exponent_ne_zero_1 1)]
    ring
  push_cast
  nlinarith [hV]

section GradedFractionGenerators
variable {a' : AdmissibleSubobjectAction (residue_linear_subgroup p) N} {c : EquivariantSubobjectMap (a.comp (exists_reindex_transcendence_basis p subsequence_embedding)) a'} {b' : N.F}
  (hc : Fin_101.CompatibleMeasureSubspaces c.toMeasurePreservingSubmoduleMap Φ.b b')
include hc
private theorem projective_family_weight_sq_lower_bound :
    (p ^ 2 + 1) * isi_100 (PadicComplexValuation Φ c b' (e p 0)) ^ 2 + p * (X.S ^ 2 - 2 * isi_100 Φ.block_diagonal_adjoint ^ 2) ≤
    projective_family_weight_2 (fun s => PadicComplexValuation Φ c b' (projective_line_vector_1 s)) ^ 2 := by
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have pl := Φ.energy_gap_le_perturbed_norm_sq
  have scaled_pair_sum := projective_quadratic_estimate Φ hc hM (measure_condition_of_perfect_residue Φ (by norm_num)) t
  have key : ((p : ℝ) + 1) ^ 2 * ((t : ℝ) ^ 2 * isi_100 (X.f 0) ^ 2 - 2 * t * matrix_family_bilinear_form Φ.b (X.f 0)) =
      p ^ 2 * isi_100 (X.f 0) ^ 2 - 2 * p * (p + 1) * matrix_family_bilinear_form Φ.b (X.f 0) := by
    have : (p : ℝ) + 1 ≠ 0 := by positivity
    simp only [t]
    push_cast
    field_simp
  rw [valuation_norm_sq_eq_sub Φ hc (exponent_ne_zero_1 0), initial_norm_sq_eq, derivation_lift_identity hM X, block_adjoint_estimate Φ]
  rw [derivation_lift_identity hM X, add_zero] at pl
  rw [block_adjoint_estimate Φ] at scaled_pair_sum
  rw [bilinear_form_at_initial_vector Φ] at key scaled_pair_sum
  linear_combination pl + scaled_pair_sum + key

private theorem projective_pairing_expansion (hb' : ∀ g, a'.adjoint_sub_eq_smul_imaginary_unit g b' = b') :
    X.S ^ 2 / 2 ≤ isi_100 Φ.block_diagonal_adjoint ^ 2 + matrix_family_bilinear_form (PadicComplexValuation Φ c b' (e p 0)) (PadicComplexValuation Φ c b' (e p 1)) := by
  have st := projective_family_weight_sq_lower_bound Φ hM hc
  have up := projective_weight_sq_bound ((total_mass_eq_of_measure_map c.toMeasurePreservingSubmoduleMap).trans hM) (fun s => PadicComplexValuation Φ c b' (projective_line_vector_1 s))
    (n := isi_100 (PadicComplexValuation Φ c b' (e p 0)) ^ 2) (t := matrix_family_bilinear_form (PadicComplexValuation Φ c b' (e p 0)) (PadicComplexValuation Φ c b' (e p 1)))
    (fun s => by rw [valuation_norm_sq_eq_sub Φ hc (basis_add_smul_ne_zero s), valuation_norm_sq_eq_sub Φ hc (exponent_ne_zero_1 0)])
    (fun s s' h => valuation_pairing Φ hb' h)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  nlinarith

end GradedFractionGenerators
theorem half_square_le_norm_sq : X.S ^ 2 / 2 ≤ isi_100 Φ.block_diagonal_adjoint ^ 2 := by
  obtain ⟨O', c, b', hc, hb'⟩ :=
    exists_invariant_compatible_subspace (⟨M, a.comp (exists_reindex_transcendence_basis p subsequence_embedding), hM⟩ : ProbabilityAction K (residue_linear_subgroup p)) Φ.b fun g => Φ.subgroup_fixes_base g
  have h₁ := projective_pairing_expansion Φ hM hc hb'
  have h₂ := valuation_pairing_nonpos Φ hc hb'
  linarith

theorem exists_residue_operator_lift (hb : isi_100 Φ.block_diagonal_adjoint ^ 2 ≤ X.S ^ 2 / 2) {a' : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
    (c : EquivariantSubobjectMap (a.comp (exists_reindex_transcendence_basis p subsequence_embedding)) a')
    {b' : N.F} (hc : Fin_101.CompatibleMeasureSubspaces c.toMeasurePreservingSubmoduleMap Φ.b b') (hb' : ∀ g, a'.adjoint_sub_eq_smul_imaginary_unit g b' = b') :
    ∃ Q : GradedOperatorExpansion a', (∀ v, Q.F v = c.adjoint_sub_eq_smul_imaginary_unit (Φ.H v) ⊞₂ b') ∧ Q.uniform_number_field_property_2 ∧
      (p ^ 2 + 1) * isi_100 (Q.F (e p 0)) ^ 2 ≤ projective_family_weight_2 (fun s => Q.F (projective_line_vector_1 s)) ^ 2 ∧
      dist (Q.F (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.adjoint_sub_eq_smul_imaginary_unit (X.f 1)) ^ 2 = X.S ^ 2 / 2 ∧
      ∀ G : EquivariantVectorCovectorFamily a, Φ.equivariant_expansion_condition G 0 →
        ∃ G' : EquivariantVectorCovectorFamily a', c.PrescribedLocalFactors (G.exists_residue_specialization subsequence_embedding) G' ∧ Q.equivariant_expansion_condition G' := by
  have hbl : isi_100 Φ.block_diagonal_adjoint ^ 2 = X.S ^ 2 / 2 := le_antisymm hb (half_square_le_norm_sq Φ hM)
  have hei_103 : matrix_family_bilinear_form (PadicComplexValuation Φ c b' (e p 0)) (PadicComplexValuation Φ c b' (e p 1)) = 0 :=
    le_antisymm (valuation_pairing_nonpos Φ hc hb') (by linarith [projective_pairing_expansion Φ hM hc hb'])
  have star := projective_family_weight_sq_lower_bound Φ hM hc
  rw [hbl, show X.S ^ 2 - 2 * (X.S ^ 2 / 2) = 0 by ring, mul_zero, add_zero] at star
  have hn : ∀ s, isi_100 (PadicComplexValuation Φ c b' (projective_line_vector_1 s)) ^ 2 = isi_100 (PadicComplexValuation Φ c b' (e p 0)) ^ 2 := fun s => by
    rw [valuation_norm_sq_eq_sub Φ hc (basis_add_smul_ne_zero s), valuation_norm_sq_eq_sub Φ hc (exponent_ne_zero_1 0)]
  have flat := projective_line_distinct_points (fun s => PadicComplexValuation Φ c b' (projective_line_vector_1 s)) hn
    (fun s s' h => (valuation_pairing Φ hb' h).trans hei_103) star (a := OnePoint.infty)
    (b := ((1 : ZMod p) : OnePoint (ZMod p))) (s := ((0 : ZMod p) : OnePoint (ZMod p)))
    (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _) (by simp)
  simp only [projective_line_vector_1, one_smul, zero_smul, add_zero] at flat
  let Q : GradedOperatorExpansion a' :=
    { F := PadicComplexValuation Φ c b'
      equivariant_on_nonzero := fun g d hd => padic_complex_valuation_action Φ hb' g hd
      map_smul_of_ne_zero := fun r d hr => by simp only [PadicComplexValuation, Φ.h_smul r d hr]
      mean := padic_projection_zero Φ hc
      residue_eq := hei_103
      add_independent_shear_invariant := by rw [binary_sum_comm, flat, binary_sum_comm] }
  refine ⟨Q, fun v => rfl, fun ξ hξ => pairing_nonpos_of_fixed Φ hc hb' hξ, star, ?_, ?_⟩
  · have shifted_commutator_sandwich_eq_zero : X.local_height_condition_on_valuation_subring 1 Φ.b := local_height_base_succ Φ (measure_condition_of_perfect_residue Φ le_rfl) 0
    have e1 := (orthogonal_filtration_comparison Φ hc (compatible_pair_at X 1) shifted_commutator_sandwich_eq_zero (measure_condition_of_perfect_residue Φ (i := 1) (by norm_num))).2
    have evr_100 : matrix_family_bilinear_form Φ.b (X.f 1) = 0 := (successor_pairings_zero Φ (measure_condition_of_perfect_residue Φ le_rfl) 0).1
    change dist (PadicComplexValuation Φ c b' (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit (X.f 1)) ^ 2 = _
    rw [dist_sq_eq_symm_integral, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, norm_map_1, X.residue_model_values_eq (exponent_ne_zero_1 1), e1, evr_100, pairing_projective_interpolant,
      valuation_norm_sq_eq_sub Φ hc (exponent_ne_zero_1 0), initial_norm_sq_eq, derivation_lift_identity hM X, block_adjoint_estimate Φ, hbl]
    push_cast
    ring
  · intro G hG
    have ho : Mri_100.compatible_ring_filtrations ((G.exists_residue_specialization subsequence_embedding).f 0) ((G.exists_residue_specialization subsequence_embedding).h 0) := compatible_pair_at _ 0
    have residue_matrix_finset_property : (G.exists_residue_specialization subsequence_embedding).local_height_condition_on_valuation_subring 0 Φ.b := by
      simpa [EquivariantVectorCovectorFamily.local_height_condition_on_valuation_subring] using
        ((equivariant_expansion_condition.reindexed_bilinear_orthogonality Φ hG).2 (e p 0) (indexed_coordinate_functional p 0) (coordinate_functional_condition 0) (by simp)).1
    have hH : ∀ i ≤ 1, (G.exists_residue_specialization subsequence_embedding).local_height_condition_on_valuation_subring 0 (Φ.H (e p i)) := fun i hi => by
      interval_cases i
      · simpa [EquivariantVectorCovectorFamily.local_height_condition_on_valuation_subring] using equivariant_expansion_condition.measure_condition_of_perfect_residue Φ hG (i := 1) (by norm_num)
      · simpa [EquivariantVectorCovectorFamily.local_height_condition_on_valuation_subring] using (exists_bilinear_form_comparison Φ (equivariant_expansion_condition.measure_condition_of_perfect_residue Φ hG le_rfl) (exponent_ne_zero_1 1)
          (coordinate_functional_condition 0) (v := e p 0) (by simp) (by simp)).1
    obtain ⟨o, -, -⟩ := weighted_matrix_of_compatible_pair hc ho residue_matrix_finset_property
    exact ⟨_, map_prescribed_local_factors c o, (orthogonal_filtration_comparison Φ hc ho residue_matrix_finset_property (hH 0 (by norm_num))).1,
      (orthogonal_filtration_comparison Φ hc ho residue_matrix_finset_property (hH 1 le_rfl)).1⟩
end EquivariantFiltrationFamily
theorem distance_sq_estimate [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) {X P : EquivariantVectorCovectorFamily a} (hc : theta_transformation_law X P) {x : ℝ}
    (hx : x ≤ X.S ^ 2) (hs : (p ^ 2 + 1) * isi_100 (P.f 0) ^ 2 ≤ P.exists_aeval_compatible_specialization)
    (hd : dist (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0) ^ 2 ≤ x / 2) : CompatibleThetaPair X P := by
  classical
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have change_box_modulus : isi_100 (P.change_box_modulus OnePoint.infty) ^ 2 = isi_100 (P.f 0) ^ 2 / 2 := by
    rw [← pairing_self_eq_norm_sq, P.theta_transformation_refl.pairing_modulus_eq_ite, ite_eq_left rfl, has_line_deriv_at_pairing, pairing_self_eq_norm_sq]
  have place_outside : P.equivariant_pair_condition := by
    apply equivariant_pair_of_infinity_bound hM
    rw [change_box_modulus]
    rw [derivation_lift_identity hM P] at hs
    nlinarith
  refine ⟨hc, place_outside, le_antisymm (torsion_subspace_bound hM X place_outside) ?_⟩
  have g2 := pairing_quadratic_formula hc
  have exists_continuous_polynomial_divided_difference := dist_sq_eq_symm_integral (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0)
  rw [gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm] at exists_continuous_polynomial_divided_difference
  rw [has_line_deriv_at_pairing] at g2
  push_cast at exists_continuous_polynomial_divided_difference
  have symmetric_shear_conjugation : 0 ≤ field_tower_derivation_property_of_uniformity X P := dist_nonneg
  have s0 : 0 ≤ X.S := matrix_norm_nonneg _
  nlinarith

end Ari_102.PrimeLocalAnalysis
