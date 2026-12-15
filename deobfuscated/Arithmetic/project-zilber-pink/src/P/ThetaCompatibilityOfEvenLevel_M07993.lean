module

public import P.RationalShadowApproximation_M36193
public import P.FrameSquareEqGaloisWeight_M11194

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeIntegration_1
open MetricCone Had_100 EquivariantVectorCovectorFamily
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {X : EquivariantVectorCovectorFamily a} (B : FundamentalIntervalMeasure X)
def measure_pair_relation : Set (M.F × M.F) :=
  {g | ∃ δ : galois_weight_type (p := p), (∃ s t, s ≠ t ∧ g = ((B.frame_vanishing_and_independence δ).change_box_modulus s, (B.frame_vanishing_and_independence δ).change_box_modulus t)) ∨
    (∃ s, g = ((B.frame_vanishing_and_independence δ).F (exists_coprime_singular_locus_bound s), (B.frame_vanishing_and_independence δ).H (projective_functional s))) ∨
      g = ((B.frame_vanishing_and_independence δ).V, (B.frame_vanishing_and_independence δ).V')}
theorem change_modulus_pair_mem (δ) {s t} (h : s ≠ t) : ((B.frame_vanishing_and_independence δ).change_box_modulus s, (B.frame_vanishing_and_independence δ).change_box_modulus t) ∈ measure_pair_relation B :=
  ⟨δ, .inl ⟨s, t, h, rfl⟩⟩
theorem frame_pair_mem_measure_relation (δ s) : ((B.frame_vanishing_and_independence δ).F (exists_coprime_singular_locus_bound s), (B.frame_vanishing_and_independence δ).H (projective_functional s)) ∈ measure_pair_relation B :=
  ⟨δ, .inr (.inl ⟨s, rfl⟩)⟩
theorem frame_pair_mem_relation (δ) : ((B.frame_vanishing_and_independence δ).V, (B.frame_vanishing_and_independence δ).V') ∈ measure_pair_relation B := ⟨δ, .inr (.inr rfl)⟩
theorem compatible_pair_of_measure_relation : ∀ g ∈ measure_pair_relation B, Mri_100.compatible_ring_filtrations g.1 g.2 := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · exact (B.frame_vanishing_and_independence δ).compatible_pair_of_ne_1 h
  · exact (B.frame_vanishing_and_independence δ).compatible_pair_of_eval_ne_zero (projective_point_condition_2 s) (projective_functional_ne_zero s)
  · exact (B.frame_vanishing_and_independence δ).compatible_vector_covector_pair
theorem projective_frame_evaluation (δ ψ s) :
    Mri_100.weighted_witt_matrix_condition ((B.frame_vanishing_and_independence δ).F (exists_coprime_singular_locus_bound s)) ((B.frame_vanishing_and_independence δ).H (projective_functional s)) ((B.frame_vanishing_and_independence ψ).F (projective_line_vector_1 s)) :=
  (B.local_sections_of_radial_contraction ψ δ).weighted_condition_of_kernel_or_span (projective_point_condition_2 s) (projective_functional_ne_zero s) (basis_add_smul_ne_zero s)
    (.inl (projective_functional_self s))
theorem frame_weighted_matrix_condition (ψ) : ∀ g ∈ measure_pair_relation B, Mri_100.weighted_witt_matrix_condition g.1 g.2 (B.frame_vanishing_and_independence ψ).V := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · have k := (B.local_sections_of_radial_contraction δ ψ).weighted_conditions_of_theta_law
    have o : Mri_100.compatible_ring_filtrations ((B.frame_vanishing_and_independence δ).change_box_modulus s) ((B.frame_vanishing_and_independence δ).change_box_modulus t) := (B.frame_vanishing_and_independence δ).compatible_pair_of_ne_1 h
    refine (o.filtration_split_iff _).2 (le_antisymm (o.bilinear_le_adjoint_transform _) ?_)
    linarith [o.bilinear_le_adjoint_transform (B.frame_vanishing_and_independence ψ).V', ((B.frame_vanishing_and_independence ψ).compatible_vector_covector_pair.filtration_split_iff _).1 (k s).1,
      ((B.frame_vanishing_and_independence ψ).compatible_vector_covector_pair.filtration_split_iff _).1 (k t).1, matrix_family_pairing_comm ((B.frame_vanishing_and_independence δ).change_box_modulus s) (B.frame_vanishing_and_independence ψ).V,
      matrix_family_pairing_comm ((B.frame_vanishing_and_independence δ).change_box_modulus s) (B.frame_vanishing_and_independence ψ).V', matrix_family_pairing_comm ((B.frame_vanishing_and_independence δ).change_box_modulus t) (B.frame_vanishing_and_independence ψ).V,
      matrix_family_pairing_comm ((B.frame_vanishing_and_independence δ).change_box_modulus t) (B.frame_vanishing_and_independence ψ).V']
  · rw [PrimeIntegration_1.analytic_transform_apply _ s]
    exact ((B.frame_vanishing_and_independence δ).compatible_pair_of_eval_ne_zero (projective_point_condition_2 s) (projective_functional_ne_zero s)).weighted_matrix_condition_add_2
      (projective_frame_evaluation B δ ψ s)
      ((B.local_sections_of_radial_contraction ψ δ).weighted_condition_of_kernel_or_span (projective_point_condition_2 s) (projective_functional_ne_zero s) (projective_residue_ne_zero s)
        (.inr ⟨1, (one_smul _ _).symm⟩))
  · have k := (B.local_sections_of_radial_contraction ψ δ).weighted_conditions_of_theta_law
    exact (B.frame_vanishing_and_independence δ).compatible_vector_covector_pair.weighted_matrix_condition_add_2 (by simpa only [projective_line_vector_zero] using (k (0 : ZMod p)).2.1)
      (k OnePoint.infty).2.1
def AdmissibleSequenceBounds (z : OnePoint (ZMod p) → M.F) : Prop :=
  ∀ δ s, matrix_family_bilinear_form (z s) ((B.frame_vanishing_and_independence δ).F (exists_coprime_singular_locus_bound s)) = 0 ∧ matrix_family_bilinear_form (z s) ((B.frame_vanishing_and_independence δ).H (projective_functional s)) = 0
variable {B} {z : OnePoint (ZMod p) → M.F}
theorem AdmissibleSequenceBounds.the_104 (hz : AdmissibleSequenceBounds B z) (δ s) :
    Mri_100.weighted_witt_matrix_condition ((B.frame_vanishing_and_independence δ).F (exists_coprime_singular_locus_bound s)) ((B.frame_vanishing_and_independence δ).H (projective_functional s)) (z s) :=
  (((B.frame_vanishing_and_independence δ).compatible_pair_of_eval_ne_zero (projective_point_condition_2 s) (projective_functional_ne_zero s)).filtration_split_iff _).2
    (by rw [(hz δ s).1, (hz δ s).2, add_zero])
private theorem AdmissibleSequenceBounds.projective_frame_vanishing (hz : AdmissibleSequenceBounds B z) (σ : RationalShadowApproximation (measure_pair_relation B)) (δ s) :
    matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence δ).F (exists_coprime_singular_locus_bound s))) = 0 ∧
      matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence δ).H (projective_functional s))) = 0 := by
  obtain ⟨-, h₁, h₂⟩ := transport_weighted_condition_and_pairings σ.d (σ.adj_100 (_, _) (frame_pair_mem_measure_relation B δ s)) (hz.the_104 δ s)
  exact ⟨h₁.trans (hz δ s).1, h₂.trans (hz δ s).2⟩
theorem AdmissibleSequenceBounds.shadow_frame_of_admissible_sequence (hz : AdmissibleSequenceBounds B z) (σ : RationalShadowApproximation (measure_pair_relation B)) (ψ s) :
    matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (σ.d.adjoint_sub_eq_smul_imaginary_unit (B.frame_vanishing_and_independence ψ).V) =
      matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence ψ).F (projective_line_vector_1 s))) := by
  have hg := frame_pair_mem_measure_relation B ψ s
  have o : Mri_100.compatible_ring_filtrations (σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence ψ).F (exists_coprime_singular_locus_bound s))) (σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence ψ).H (projective_functional s))) :=
    σ.adj_100 (_, _) hg
  rw [PrimeIntegration_1.analytic_transform_apply _ s, (σ.shadow_map_add_pair hg (projective_frame_evaluation B ψ ψ s)).1,
    HomogeneousEliminationData.pairing_box_add_of_opposite o ((o.filtration_split_iff _).1 (transport_weighted_condition_and_pairings σ.d o (projective_frame_evaluation B ψ ψ s)).1)
      ((o.filtration_split_iff _).1 (transport_weighted_condition_and_pairings σ.d o (hz.the_104 ψ s)).1), (hz.projective_frame_vanishing σ ψ s).1, add_zero]
theorem AdmissibleSequenceBounds.adjoint_modulus_comparison (hz : AdmissibleSequenceBounds B z) (σ : RationalShadowApproximation (measure_pair_relation B)) (ψ s) :
    matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (σ.d.adjoint_sub_eq_smul_imaginary_unit (B.frame_vanishing_and_independence ψ).V) / 2 ≤
      matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence ψ).change_box_modulus s)) := by
  have hg := frame_pair_mem_measure_relation B ψ s
  have o : Mri_100.compatible_ring_filtrations (σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence ψ).F (exists_coprime_singular_locus_bound s))) (σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence ψ).H (projective_functional s))) :=
    σ.adj_100 (_, _) hg
  have admissible_of_bounded_matrix_tests := (o.filtration_split_iff _).1 (transport_weighted_condition_and_pairings σ.d o (projective_frame_evaluation B ψ ψ s)).1
  have exists_unimodular_congr_lower_bound_of_diag := (o.filtration_split_iff _).1 (transport_weighted_condition_and_pairings σ.d o (hz.the_104 ψ s)).1
  have e := HomogeneousEliminationData.pairing_box_add_of_opposite (x := σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence ψ).F (projective_line_vector_1 s))) (z := σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) o.symm
    (by unfold HomogeneousEliminationData; linarith) (by unfold HomogeneousEliminationData; linarith)
  rw [hz.shadow_frame_of_admissible_sequence σ ψ s, EquivariantVectorCovectorFamily.change_box_modulus, adjoint_map_nnreal_smul, matrix_family_bilinear_form_smul_right,
    (σ.shadow_map_add_pair hg (projective_frame_evaluation B ψ ψ s)).2, e, (hz.projective_frame_vanishing σ ψ s).2]
  push_cast; linarith
def weighted_residue_transform (z : OnePoint (ZMod p) → M.F) (σ : RationalShadowApproximation (measure_pair_relation B)) (ψ : galois_weight_type (p := p)) : ℝ :=
  ∑ s, matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (σ.d.adjoint_sub_eq_smul_imaginary_unit (B.frame_vanishing_and_independence ψ).V)
theorem card_one_point_triple : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
  exact_mod_cast Fintype.card_option.trans (congrArg (· + 1) (ZMod.card p))
theorem adjoint_modulus_vanishing [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (σ : RationalShadowApproximation (measure_pair_relation B)) {u}
    (hu : (B.frame_vanishing_and_independence u).equivariant_pair_condition) :
    projective_family_weight_2 (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence u).change_box_modulus s)) = 0 := by
  refine projective_weight_smul_2 ((total_mass_eq_of_measure_map σ.d).trans hM) (fun s => σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence u).change_box_modulus s))
    (fun s t h => σ.adj_100 (_, _) (change_modulus_pair_mem B u h)) (n := isi_100 ((B.frame_vanishing_and_independence u).change_box_modulus OnePoint.infty))
    (fun s => by
      rw [norm_map_1, ← sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _), norm_sq_eq_add_of_orthogonal, norm_sq_eq_add_of_orthogonal]) ?_
  have hS : (B.frame_vanishing_and_independence u).S = (p - 1) * isi_100 ((B.frame_vanishing_and_independence u).change_box_modulus OnePoint.infty) := hu
  rw [← hS, size_eq_prime_power_product]
  exact projective_weight_le_transformed hM σ.d _
theorem AdmissibleSequenceBounds.bilinear_norm_estimate [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (hz : AdmissibleSequenceBounds B z) (σ : RationalShadowApproximation (measure_pair_relation B))
    {u} (hu : (B.frame_vanishing_and_independence u).equivariant_pair_condition) :
    projective_family_weight_2 z ^ 2 ≤ (p + 1) * ∑ s, isi_100 (z s) ^ 2 - 2 * weighted_residue_transform z σ u + 2 * isi_100 ((B.frame_vanishing_and_independence u).f 0) ^ 2 := by
  have h₂ := projective_weight_le_add_dist ((total_mass_eq_of_measure_map σ.d).trans hM) (fun s => σ.d.adjoint_sub_eq_smul_imaginary_unit (z s))
    (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence u).change_box_modulus s))
  rw [adjoint_modulus_vanishing hM σ hu, zero_add] at h₂
  set c : ℝ≥0 := 2 / ((p : ℝ≥0) + 1) with hc
  have hk : ((p : ℝ) + 1) * c = 2 := by rw [hc]; push_cast; field_simp
  have hd (s) : dist (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (c • σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence u).change_box_modulus s)) ^ 2 ≤ isi_100 (z s) ^ 2 +
      c ^ 2 * (isi_100 ((B.frame_vanishing_and_independence u).f 0) ^ 2 / 2) - c * matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (σ.d.adjoint_sub_eq_smul_imaginary_unit (B.frame_vanishing_and_independence u).V) := by
    rw [dist_sq_eq_symm_integral, gauss_valuation_smul, norm_map_1, norm_map_1, matrix_family_bilinear_form_smul_right, mul_pow, norm_sq_eq_add_of_orthogonal]
    linarith [mul_le_mul_of_nonneg_left (hz.adjoint_modulus_comparison σ u s) c.coe_nonneg]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun s => dist (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (c • σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence u).change_box_modulus s)))
  rw [Finset.card_univ, card_one_point_triple] at hcs
  calc projective_family_weight_2 z ^ 2 ≤ (∑ s, dist (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (c • σ.d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence u).change_box_modulus s))) ^ 2 :=
        pow_le_pow_left₀ (matrix_norm_nonneg _) ((projective_weight_le_transformed hM σ.d z).trans h₂) 2
    _ ≤ (p + 1) * ∑ s, (isi_100 (z s) ^ 2 + c ^ 2 * (isi_100 ((B.frame_vanishing_and_independence u).f 0) ^ 2 / 2) -
        c * matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (σ.d.adjoint_sub_eq_smul_imaginary_unit (B.frame_vanishing_and_independence u).V)) :=
      hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hd s) (by positivity))
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, card_one_point_triple, ← Finset.mul_sum, weighted_residue_transform]
      linear_combination (isi_100 ((B.frame_vanishing_and_independence u).f 0) ^ 2 / 2 * ((p + 1) * c + 2) -
        ∑ s, matrix_family_bilinear_form (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (σ.d.adjoint_sub_eq_smul_imaginary_unit (B.frame_vanishing_and_independence u).V)) * hk
def ideal_variable_locus (z : OnePoint (ZMod p) → M.F) (c : galois_weight_type (p := p)) (σ : RationalShadowApproximation (measure_pair_relation B))
    (ψ : galois_weight_type (p := p)) : ℝ :=
  weighted_residue_transform z σ ψ - (p + 1) * has_line_deriv_at_pairing (B.frame_vanishing_and_independence ψ) (B.frame_vanishing_and_independence c)
variable {c : galois_weight_type (p := p)}
theorem ideal_locus_smul (σ : RationalShadowApproximation (measure_pair_relation B)) (t : ℝ≥0) (ψ) : ideal_variable_locus z c σ (ψ.smul t) = t * ideal_variable_locus z c σ ψ := by
  have h := B.smul t ψ (ψ.smul t) fun _ => rfl
  have hV : (B.frame_vanishing_and_independence (ψ.smul t)).V = t • (B.frame_vanishing_and_independence ψ).V := (value_eq_of_equivalent h).trans (smul_vector t _)
  have hf : (B.frame_vanishing_and_independence (ψ.smul t)).f 0 = t • (B.frame_vanishing_and_independence ψ).f 0 := h.1
  simp only [ideal_variable_locus, weighted_residue_transform, EquivariantVectorCovectorFamily.has_line_deriv_at_pairing, hV, hf, adjoint_map_nnreal_smul, matrix_family_bilinear_form_smul_right, bilinear_form_smul_left, ← Finset.mul_sum]
  ring
def exists_eval_growth_lipschitz (B : FundamentalIntervalMeasure X) (z : OnePoint (ZMod p) → M.F) (c : galois_weight_type (p := p)) : ℝ :=
  2 * ∑ s, isi_100 (z s) + (p + 1) * isi_100 ((B.frame_vanishing_and_independence c).f 0)
theorem evaluation_growth_nonneg : 0 ≤ exists_eval_growth_lipschitz B z c :=
  add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun s _ => matrix_norm_nonneg _))
    (mul_nonneg (by positivity) (matrix_norm_nonneg _))
theorem frame_origin_comparison (σ : RationalShadowApproximation (measure_pair_relation B)) (ψ ψ') :
    ideal_variable_locus z c σ ψ ≤ ideal_variable_locus z c σ ψ' + exists_eval_growth_lipschitz B z c * dist ((B.frame_vanishing_and_independence ψ).f 0) ((B.frame_vanishing_and_independence ψ').f 0) := by
  have hV := dist_transform_le (B.local_sections_of_radial_contraction ψ ψ')
  have hs : weighted_residue_transform z σ ψ ≤
      weighted_residue_transform z σ ψ' + 2 * (∑ s, isi_100 (z s)) * dist ((B.frame_vanishing_and_independence ψ).f 0) ((B.frame_vanishing_and_independence ψ').f 0) := by
    rw [Finset.mul_sum, Finset.sum_mul, weighted_residue_transform, weighted_residue_transform, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have h₁ := pairing_sub_profile_bound (σ.d.adjoint_sub_eq_smul_imaginary_unit (z s)) (σ.d.adjoint_sub_eq_smul_imaginary_unit (B.frame_vanishing_and_independence ψ).V) (σ.d.adjoint_sub_eq_smul_imaginary_unit (B.frame_vanishing_and_independence ψ').V)
    have h₂ : dist (σ.d.adjoint_sub_eq_smul_imaginary_unit (B.frame_vanishing_and_independence ψ).V) (σ.d.adjoint_sub_eq_smul_imaginary_unit (B.frame_vanishing_and_independence ψ').V) ≤
        dist (B.frame_vanishing_and_independence ψ).V (B.frame_vanishing_and_independence ψ').V := by
      simpa using (adjoint_nonexpansive σ.d).dist_le_mul (B.frame_vanishing_and_independence ψ).V (B.frame_vanishing_and_independence ψ').V
    rw [norm_map_1] at h₁
    linarith [(abs_le.1 h₁).2, mul_le_mul_of_nonneg_left (h₂.trans hV) (matrix_norm_nonneg (z s))]
  have hc := pairing_sub_profile_bound ((B.frame_vanishing_and_independence c).f 0) ((B.frame_vanishing_and_independence ψ).f 0) ((B.frame_vanishing_and_independence ψ').f 0)
  simp only [ideal_variable_locus, exists_eval_growth_lipschitz, EquivariantVectorCovectorFamily.has_line_deriv_at_pairing]
  rw [matrix_family_pairing_comm ((B.frame_vanishing_and_independence ψ).f 0), matrix_family_pairing_comm ((B.frame_vanishing_and_independence ψ').f 0)]
  linarith [mul_le_mul_of_nonneg_left (abs_le.1 hc).1 (by positivity : (0 : ℝ) ≤ p + 1)]
def derivation_scalar_integrality (B : FundamentalIntervalMeasure X) (z : OnePoint (ZMod p) → M.F) (c ψ : galois_weight_type (p := p)) (C : ℝ) : Prop :=
  ∀ σ : RationalShadowApproximation (measure_pair_relation B), ideal_variable_locus z c σ ψ ≤ C
theorem derivation_scalar_integrality.lintegral_le_of_exceptional_set {h_loc_16503 ψ₁ ψ C} (h : derivation_scalar_integrality B z c h_loc_16503 C)
    (hs : ScalarRetractionFamily (B.frame_vanishing_and_independence h_loc_16503) (B.frame_vanishing_and_independence ψ₁) (B.frame_vanishing_and_independence ψ)) (σ : RationalShadowApproximation (measure_pair_relation B)) :
    ideal_variable_locus z c σ ψ ≤ C + ideal_variable_locus z c σ ψ₁ := by
  obtain ⟨τ, hle, hV, hsplit⟩ := σ.adjoint_bilinear_orthogonality (frame_weighted_matrix_condition B ψ₁)
  have hg := frame_pair_mem_relation B ψ₁
  have height_bound_scaled_monomial := (τ.shadow_map_add_pair hg (frame_weighted_matrix_condition B h_loc_16503 (_, _) hg)).1
  have hN : weighted_residue_transform z σ ψ ≤ weighted_residue_transform z τ h_loc_16503 + weighted_residue_transform z σ ψ₁ := by
    rw [weighted_residue_transform, weighted_residue_transform, weighted_residue_transform, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← hV (z s), ← hsplit (z s) (B.frame_vanishing_and_independence h_loc_16503).V, ← height_bound_scaled_monomial, ← PrimeIntegration_1.value_add_of_scalar_retraction hs]
    exact hle _ _
  have h₀ := h τ
  simp only [ideal_variable_locus, hs.has_line_deriv_at_pairing (B.local_sections_of_radial_contraction h_loc_16503 c) (B.local_sections_of_radial_contraction ψ₁ c)] at h₀ ⊢
  linarith
theorem derivation_scalar_integrality.add {h_loc_16503 ψ₁ ψ C₀ C₁} (h₀ : derivation_scalar_integrality B z c h_loc_16503 C₀) (h₁ : derivation_scalar_integrality B z c ψ₁ C₁)
    (hs : ScalarRetractionFamily (B.frame_vanishing_and_independence h_loc_16503) (B.frame_vanishing_and_independence ψ₁) (B.frame_vanishing_and_independence ψ)) : derivation_scalar_integrality B z c ψ (C₀ + C₁) := fun σ =>
  (h₀.lintegral_le_of_exceptional_set hs σ).trans (by linarith [h₁ σ])
theorem derivation_scalar_integrality.indexed_presentation_of_dist_le {ψ ψ' C ρ} (h : derivation_scalar_integrality B z c ψ' C)
    (hρ : dist ((B.frame_vanishing_and_independence ψ).f 0) ((B.frame_vanishing_and_independence ψ').f 0) ≤ ρ) :
    derivation_scalar_integrality B z c ψ (C + exists_eval_growth_lipschitz B z c * ρ) := fun σ =>
  (frame_origin_comparison σ ψ ψ').trans (add_le_add (h σ) (mul_le_mul_of_nonneg_left hρ evaluation_growth_nonneg))

end Ari_102.PrimeLocalAnalysis.PrimeIntegration_1
