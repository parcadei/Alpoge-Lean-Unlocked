module

public import P.RationalShadowApproximation_M36193
public import P.FrameSquareEqGaloisWeight_M11194

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeIntegration_1
open MetricCone Had_100 EquivariantVectorCovectorFamily
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {X : EquivariantVectorCovectorFamily a} (B : FundamentalIntervalMeasure X)

def measure_pair_relation : Set (M.F × M.F) :=
  {g | ∃ δ : galois_weight_type (p := p), (∃ s t, s ≠ t ∧ g = ((B.frame_vanishing_and_independence δ).change_box_modulus s, (B.frame_vanishing_and_independence δ).change_box_modulus t)) ∨
    (∃ s, g = ((B.frame_vanishing_and_independence δ).F (exists_coprime_singular_locus_bound s), (B.frame_vanishing_and_independence δ).H (projective_functional s))) ∨ g = ((B.frame_vanishing_and_independence δ).V, (B.frame_vanishing_and_independence δ).V')}
theorem change_modulus_pair_mem (δ) {s t} (h : s ≠ t) : ((B.frame_vanishing_and_independence δ).change_box_modulus s, (B.frame_vanishing_and_independence δ).change_box_modulus t) ∈ measure_pair_relation B := ⟨δ, .inl ⟨s, t, h, rfl⟩⟩
theorem frame_pair_mem_measure_relation (δ s) : ((B.frame_vanishing_and_independence δ).F (exists_coprime_singular_locus_bound s), (B.frame_vanishing_and_independence δ).H (projective_functional s)) ∈ measure_pair_relation B :=
  ⟨δ, .inr (.inl ⟨s, rfl⟩)⟩
theorem frame_pair_mem_relation (δ) : ((B.frame_vanishing_and_independence δ).V, (B.frame_vanishing_and_independence δ).V') ∈ measure_pair_relation B := ⟨δ, .inr (.inr rfl)⟩
theorem compatible_pair_of_measure_relation : ∀ g ∈ measure_pair_relation B, Mri_100.compatible_ring_filtrations g.1 g.2 := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  exacts [compatible_pair_of_ne_1 _ h, compatible_pair_of_eval_ne_zero _ (projective_point_condition_2 s) (projective_functional_ne_zero s), compatible_vector_covector_pair _]
theorem projective_frame_evaluation (δ ψ s) :
    Mri_100.weighted_witt_matrix_condition ((B.frame_vanishing_and_independence δ).F (exists_coprime_singular_locus_bound s)) ((B.frame_vanishing_and_independence δ).H (projective_functional s)) ((B.frame_vanishing_and_independence ψ).F (projective_line_vector_1 s)) :=
  (B.local_sections_of_radial_contraction ψ δ).weighted_condition_of_kernel_or_span (projective_point_condition_2 s) (projective_functional_ne_zero s) (basis_add_smul_ne_zero s) (.inl (projective_functional_self s))
theorem frame_weighted_matrix_condition (ψ) : ∀ g ∈ measure_pair_relation B, Mri_100.weighted_witt_matrix_condition g.1 g.2 (B.frame_vanishing_and_independence ψ).V := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · exact (exists_common_matrix_levels (compatible_pair_of_ne_1 _ h) (compatible_vector_covector_pair _) ((B.local_sections_of_radial_contraction δ ψ).weighted_conditions_of_theta_law s).1 ((B.local_sections_of_radial_contraction δ ψ).weighted_conditions_of_theta_law t).1).1
  · rw [analytic_transform_apply _ s]
    exact weighted_matrix_condition_add_2 (compatible_pair_of_eval_ne_zero _ (projective_point_condition_2 s) (projective_functional_ne_zero s)) (projective_frame_evaluation B δ ψ s)
      ((B.local_sections_of_radial_contraction ψ δ).weighted_condition_of_kernel_or_span (projective_point_condition_2 s) (projective_functional_ne_zero s) (projective_residue_ne_zero s) (.inr ⟨1, by simp⟩))
  · have h₀ := ((B.local_sections_of_radial_contraction ψ δ).weighted_conditions_of_theta_law ((0 : ZMod p) : OnePoint (ZMod p))).2.1
    rw [projective_line_vector_zero] at h₀
    exact weighted_matrix_condition_add_2 (compatible_vector_covector_pair _) h₀ ((B.local_sections_of_radial_contraction ψ δ).weighted_conditions_of_theta_law OnePoint.infty).2.1

def AdmissibleSequenceBounds (z : OnePoint (ZMod p) → M.F) : Prop :=
  ∀ δ s, matrix_family_bilinear_form (z s) ((B.frame_vanishing_and_independence δ).F (exists_coprime_singular_locus_bound s)) = 0 ∧ matrix_family_bilinear_form (z s) ((B.frame_vanishing_and_independence δ).H (projective_functional s)) = 0
variable {B} {z : OnePoint (ZMod p) → M.F}
theorem AdmissibleSequenceBounds.the_104 (hz : AdmissibleSequenceBounds B z) (δ s) :
    Mri_100.weighted_witt_matrix_condition ((B.frame_vanishing_and_independence δ).F (exists_coprime_singular_locus_bound s)) ((B.frame_vanishing_and_independence δ).H (projective_functional s)) (z s) :=
  ((compatible_pair_of_measure_relation B _ (frame_pair_mem_measure_relation B δ s)).filtration_split_iff _).2 (by rw [(hz δ s).1, (hz δ s).2, add_zero])
theorem AdmissibleSequenceBounds.shadow_frame_of_admissible_sequence (hz : AdmissibleSequenceBounds B z) (σ : RationalShadowApproximation (measure_pair_relation B)) (ψ s) :
    matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (σ.d.adjoint_sub_eq_smul_imaginary_unit (B.frame_vanishing_and_independence ψ).V) = matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence ψ).F (projective_line_vector_1 s))) := by
  have adj_100 := σ.adj_100 _ (frame_pair_mem_measure_relation B ψ s)
  have h₁ := transport_weighted_condition_and_pairings σ.d adj_100 (hz.the_104 ψ s)
  have h₂ := transport_weighted_condition_and_pairings σ.d adj_100 (projective_frame_evaluation B ψ ψ s)
  rw [analytic_transform_apply _ s, (σ.shadow_map_add_pair (frame_pair_mem_measure_relation B ψ s) (projective_frame_evaluation B ψ ψ s)).1,
    HomogeneousEliminationData.pairing_box_add_of_opposite adj_100 ((adj_100.filtration_split_iff _).1 h₂.1) ((adj_100.filtration_split_iff _).1 h₁.1), h₁.2.1, (hz ψ s).1, add_zero]
theorem AdmissibleSequenceBounds.adjoint_modulus_comparison (hz : AdmissibleSequenceBounds B z) (σ : RationalShadowApproximation (measure_pair_relation B)) (ψ s) :
    matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (σ.d.adjoint_sub_eq_smul_imaginary_unit (B.frame_vanishing_and_independence ψ).V) / 2 ≤ matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence ψ).change_box_modulus s)) := by
  have h₁ := pairing_box_add_of_opposite (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence ψ).F (projective_line_vector_1 s))) (σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence ψ).H (projective_functional s)))
  have h₂ := bilinear_form_le_map σ.d (z s) ((B.frame_vanishing_and_independence ψ).H (projective_functional s))
  rw [hz.shadow_frame_of_admissible_sequence, change_box_modulus, adjoint_map_nnreal_smul, (σ.shadow_map_add_pair (frame_pair_mem_measure_relation B ψ s) (projective_frame_evaluation B ψ ψ s)).2, matrix_family_bilinear_form_smul_right]
  rw [(hz ψ s).2] at h₂
  push_cast
  linarith

def weighted_residue_transform (z : OnePoint (ZMod p) → M.F) (σ : RationalShadowApproximation (measure_pair_relation B)) (ψ : galois_weight_type (p := p)) : ℝ :=
  ∑ s, matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (σ.d.adjoint_sub_eq_smul_imaginary_unit (B.frame_vanishing_and_independence ψ).V)
theorem card_one_point_triple : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
  have h : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [h, Fintype.card_option, ZMod.card, Nat.cast_succ]

theorem adjoint_modulus_vanishing [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (σ : RationalShadowApproximation (measure_pair_relation B)) {u} (hu : (B.frame_vanishing_and_independence u).equivariant_pair_condition) :
    projective_family_weight_2 (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence u).change_box_modulus s)) = 0 := by
  have hn : ∀ s, isi_100 ((B.frame_vanishing_and_independence u).change_box_modulus s) = isi_100 ((B.frame_vanishing_and_independence u).change_box_modulus OnePoint.infty) := fun s => by
    rw [← sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _), norm_sq_eq_add_of_orthogonal, norm_sq_eq_add_of_orthogonal]
  have h₁ : (p - 1) * isi_100 ((B.frame_vanishing_and_independence u).change_box_modulus OnePoint.infty) = projective_family_weight_2 (B.frame_vanishing_and_independence u).change_box_modulus := by
    rw [← show isi_100 _ = _ from hu, EquivariantVectorCovectorFamily.star, projective_family_weight_2]
    simp only [_root_.one_smul]
  exact projective_weight_smul_2 ((total_mass_eq_of_measure_map σ.d).trans hM) (fun s => σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence u).change_box_modulus s))
    (fun s t h => σ.adj_100 ((B.frame_vanishing_and_independence u).change_box_modulus s, (B.frame_vanishing_and_independence u).change_box_modulus t) (change_modulus_pair_mem B u h))
    (fun s => (norm_map_1 σ.d _).trans (hn s)) (h₁.trans_le (projective_weight_le_transformed hM σ.d (B.frame_vanishing_and_independence u).change_box_modulus))

theorem AdmissibleSequenceBounds.bilinear_norm_estimate [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (hz : AdmissibleSequenceBounds B z) (σ : RationalShadowApproximation (measure_pair_relation B)) {u}
    (hu : (B.frame_vanishing_and_independence u).equivariant_pair_condition) :
    projective_family_weight_2 z ^ 2 ≤ (p + 1) * ∑ s, isi_100 (z s) ^ 2 - 2 * weighted_residue_transform z σ u + 2 * isi_100 ((B.frame_vanishing_and_independence u).f 0) ^ 2 := by
  have hk : (0 : ℝ) < p + 1 := by positivity
  set L : OnePoint (ZMod p) → σ.N.F := fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence u).change_box_modulus s) with hL
  have h₁ : projective_family_weight_2 z ≤ ∑ s, dist (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (L s) := by
    have h := projective_weight_le_add_dist ((total_mass_eq_of_measure_map σ.d).trans hM) (fun s => σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) L
    rw [hL, adjoint_modulus_vanishing hM σ hu, zero_add] at h
    exact (projective_weight_le_transformed hM σ.d z).trans h
  have h₂ : ∀ s, (p + 1) * dist (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (L s) ^ 2 ≤ (p + 1) * isi_100 (z s) ^ 2 -
      2 * matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (σ.d.adjoint_sub_eq_smul_imaginary_unit (B.frame_vanishing_and_independence u).V) + 2 * isi_100 ((B.frame_vanishing_and_independence u).f 0) ^ 2 / (p + 1) := fun s => by
    have h := hz.adjoint_modulus_comparison σ u s
    rw [dist_sq_eq_symm_integral, hL, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, norm_map_1, norm_map_1, mul_pow, norm_sq_eq_add_of_orthogonal]
    push_cast
    have e : ∀ n f i : ℝ, (p + 1 : ℝ) * (n + (2 / (p + 1)) ^ 2 * (f / 2) - 2 * (2 / (p + 1) * i)) =
        (p + 1) * n - 4 * i + 2 * f / (p + 1) := fun n f i => by field_simp; ring
    rw [e]
    linarith
  have h₃ := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s => dist (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (L s))
  rw [Finset.card_univ, card_one_point_triple, Finset.mul_sum] at h₃
  have h₄ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h₂ s
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum _ _ (2 : ℝ), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_one_point_triple, mul_div_cancel₀ _ hk.ne', ← Finset.mul_sum _ (fun s => isi_100 (z s) ^ 2)] at h₄
  exact ((pow_le_pow_left₀ (matrix_norm_nonneg _) h₁ 2).trans h₃).trans h₄

def ideal_variable_locus (z : OnePoint (ZMod p) → M.F) (c : galois_weight_type (p := p)) (σ : RationalShadowApproximation (measure_pair_relation B)) (ψ : galois_weight_type (p := p)) : ℝ :=
  weighted_residue_transform z σ ψ - (p + 1) * has_line_deriv_at_pairing (B.frame_vanishing_and_independence ψ) (B.frame_vanishing_and_independence c)
variable {c : galois_weight_type (p := p)}
theorem ideal_locus_smul (σ : RationalShadowApproximation (measure_pair_relation B)) (t : ℝ≥0) (ψ) : ideal_variable_locus z c σ (ψ.smul t) = t * ideal_variable_locus z c σ ψ := by
  have h := B.smul t ψ (ψ.smul t) fun _ => rfl
  simp only [ideal_variable_locus, weighted_residue_transform, has_line_deriv_at_pairing, value_eq_of_equivalent h, smul_vector, adjoint_map_nnreal_smul, matrix_family_bilinear_form_smul_right, h.1]
  rw [← Finset.mul_sum, f, smul_family_apply, bilinear_form_smul_left]
  ring
def exists_eval_growth_lipschitz (B : FundamentalIntervalMeasure X) (z : OnePoint (ZMod p) → M.F) (c : galois_weight_type (p := p)) : ℝ :=
  2 * ∑ s, isi_100 (z s) + (p + 1) * isi_100 ((B.frame_vanishing_and_independence c).f 0)
theorem evaluation_growth_nonneg : 0 ≤ exists_eval_growth_lipschitz B z c :=
  add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => matrix_norm_nonneg _))
    (mul_nonneg (by positivity) (matrix_norm_nonneg _))
theorem frame_origin_comparison (σ : RationalShadowApproximation (measure_pair_relation B)) (ψ ψ') :
    ideal_variable_locus z c σ ψ ≤ ideal_variable_locus z c σ ψ' + exists_eval_growth_lipschitz B z c * dist ((B.frame_vanishing_and_independence ψ).f 0) ((B.frame_vanishing_and_independence ψ').f 0) := by
  set ρ := dist ((B.frame_vanishing_and_independence ψ).f 0) ((B.frame_vanishing_and_independence ψ').f 0) with hρ
  have h₁ : ∀ s, matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (σ.d.adjoint_sub_eq_smul_imaginary_unit (B.frame_vanishing_and_independence ψ).V) ≤
      matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (σ.d.adjoint_sub_eq_smul_imaginary_unit (B.frame_vanishing_and_independence ψ').V) + isi_100 (z s) * (2 * ρ) := fun s => by
    have h := pairing_sub_le_dist_mul_norm (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (σ.d.adjoint_sub_eq_smul_imaginary_unit (B.frame_vanishing_and_independence ψ).V) (σ.d.adjoint_sub_eq_smul_imaginary_unit (B.frame_vanishing_and_independence ψ').V)
    have h' := (adjoint_nonexpansive σ.d).dist_le_mul (B.frame_vanishing_and_independence ψ).V (B.frame_vanishing_and_independence ψ').V
    rw [NNReal.coe_one, one_mul] at h'
    rw [norm_map_1] at h
    linarith [mul_le_mul_of_nonneg_left (h'.trans (dist_transform_le (B.local_sections_of_radial_contraction ψ ψ'))) (matrix_norm_nonneg (z s))]
  have h₂ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h₁ s
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h₂
  have h₃ := pairing_sub_le_dist_mul_norm ((B.frame_vanishing_and_independence c).f 0) ((B.frame_vanishing_and_independence ψ').f 0) ((B.frame_vanishing_and_independence ψ).f 0)
  rw [dist_comm, ← hρ, matrix_family_pairing_comm, matrix_family_pairing_comm ((B.frame_vanishing_and_independence c).f 0)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show (0 : ℝ) ≤ p + 1 by positivity)
  simp only [ideal_variable_locus, weighted_residue_transform, exists_eval_growth_lipschitz, has_line_deriv_at_pairing]
  linarith

def derivation_scalar_integrality (B : FundamentalIntervalMeasure X) (z : OnePoint (ZMod p) → M.F) (c ψ : galois_weight_type (p := p)) (C : ℝ) : Prop :=
  ∀ σ : RationalShadowApproximation (measure_pair_relation B), ideal_variable_locus z c σ ψ ≤ C
theorem derivation_scalar_integrality.lintegral_le_of_exceptional_set {h_loc_16503 ψ₁ ψ C} (h : derivation_scalar_integrality B z c h_loc_16503 C) (hs : ScalarRetractionFamily (B.frame_vanishing_and_independence h_loc_16503) (B.frame_vanishing_and_independence ψ₁) (B.frame_vanishing_and_independence ψ))
    (σ : RationalShadowApproximation (measure_pair_relation B)) : ideal_variable_locus z c σ ψ ≤ C + ideal_variable_locus z c σ ψ₁ := by
  obtain ⟨τ, hle, heq, log_height_add_le_of_finrank_le⟩ := σ.adjoint_bilinear_orthogonality (frame_weighted_matrix_condition B ψ₁)
  have h₁ : weighted_residue_transform z σ ψ ≤ weighted_residue_transform z τ ψ := Finset.sum_le_sum fun s _ => hle (z s) (B.frame_vanishing_and_independence ψ).V
  have h₂ : weighted_residue_transform z τ ψ₁ = weighted_residue_transform z σ ψ₁ := Finset.sum_congr rfl fun s _ => heq (z s)
  have h₃ : weighted_residue_transform z τ ψ = weighted_residue_transform z τ h_loc_16503 + weighted_residue_transform z τ ψ₁ := by
    have hk := frame_weighted_matrix_condition B h_loc_16503 _ (frame_pair_mem_relation B ψ₁)
    dsimp only at hk
    rw [weighted_residue_transform, weighted_residue_transform, weighted_residue_transform, ← Finset.sum_add_distrib, value_add_of_scalar_retraction hs, (τ.shadow_map_add_pair (frame_pair_mem_relation B ψ₁) hk).1]
    exact Finset.sum_congr rfl fun s _ => log_height_add_le_of_finrank_le (z s) (B.frame_vanishing_and_independence h_loc_16503).V
  have h₄ := h τ
  rw [ideal_variable_locus] at h₄
  rw [ideal_variable_locus, ideal_variable_locus, hs.has_line_deriv_at_pairing (B.local_sections_of_radial_contraction h_loc_16503 c) (B.local_sections_of_radial_contraction ψ₁ c)]
  linarith
theorem derivation_scalar_integrality.add {h_loc_16503 ψ₁ ψ C₀ C₁} (h₀ : derivation_scalar_integrality B z c h_loc_16503 C₀) (h₁ : derivation_scalar_integrality B z c ψ₁ C₁)
    (hs : ScalarRetractionFamily (B.frame_vanishing_and_independence h_loc_16503) (B.frame_vanishing_and_independence ψ₁) (B.frame_vanishing_and_independence ψ)) : derivation_scalar_integrality B z c ψ (C₀ + C₁) :=
  fun σ => (h₀.lintegral_le_of_exceptional_set hs σ).trans (by linarith [h₁ σ])
theorem derivation_scalar_integrality.indexed_presentation_of_dist_le {ψ ψ' C ρ} (h : derivation_scalar_integrality B z c ψ' C) (hρ : dist ((B.frame_vanishing_and_independence ψ).f 0) ((B.frame_vanishing_and_independence ψ').f 0) ≤ ρ) :
    derivation_scalar_integrality B z c ψ (C + exists_eval_growth_lipschitz B z c * ρ) :=
  fun σ => (frame_origin_comparison σ ψ ψ').trans (add_le_add (h σ) (mul_le_mul_of_nonneg_left hρ evaluation_growth_nonneg))

end Ari_102.PrimeLocalAnalysis.PrimeIntegration_1
