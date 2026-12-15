module

public import P.MatrixBoundsOfEntrywiseApprox_M05537
public import P.MeasureConditionOfPerfectResidue_M97127
public import P.Cone_M52225
import P.StepPairingEqIntegral_M95519

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeIntegration_1
open MetricCone Had_100 EquivariantVectorCovectorFamily

theorem pairing_eq_zero_of_prime_support_1 {L : Type*} [CompleteValuedLattice L] {x y : Mri_100 L} (h : ∀ t, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step t)) y = 0)
    (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) : matrix_family_bilinear_form x y = 0 := by
  simp [Mri_100.integrable_and_pairing_eq_integral x y, h, hy]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N} {Y : EquivariantVectorCovectorFamily a} (Φ : EquivariantFiltrationFamily Y 0)
def hat : M.F := Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
theorem homogeneous_elimination_at_origin : HomogeneousEliminationData (Y.f 0) (Y.h 0) Φ.H₀ := by
  have h₁ := Φ.local_derivation_defect_le 0 (by norm_num)
  have h₂ := Y.adj_100.bilinear_le_adjoint_transform Φ.H₀
  rw [local_derivation_defect] at h₁
  exact le_antisymm h₂ (by linarith)
theorem prime_transform_quadratic_identity : ((p : ℝ) + 1) ^ 2 * isi_100 (hat Φ) ^ 2 = (p + 1) ^ 2 * Y.exists_aeval_compatible_specialization -
    2 * p * (p + 1) * ((p + 1) * isi_100 (Y.f 0) ^ 2 / 2 + Φ.g) + p ^ 2 * isi_100 (Y.f 0) ^ 2 := by
  have h : matrix_family_bilinear_form Φ.H₀ (Y.h 0) = -matrix_family_bilinear_form Φ.H₀ (Y.f 0) := eq_neg_of_add_eq_zero_right (homogeneous_elimination_at_origin Φ)
  rw [hat, norm_add_sq_1, Φ.initial_norm_sq_eq, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, h, Y.chart_height_eq (coordinate_functional_condition 0), EquivariantFiltrationFamily.g]
  push_cast
  field_simp
  ring
theorem hat_projective_value (s : OnePoint (ZMod p)) :
    a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding (residue_line s)) (hat Φ) = Φ.H (projective_line_vector_1 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0 := by
  have h₁ := Φ.dual_equivariant (residue_line s) _ (exponent_ne_zero_1 0)
  have h₂ := Y.dual_equivariant (exists_reindex_transcendence_basis p subsequence_embedding (residue_line s)) _ (coordinate_functional_condition 0)
  rw [projective_lift_initial_coordinate] at h₁
  rw [show _ ∘ₗ _ = _ from reindex_fixes_coordinate_outside_range subsequence_embedding (residue_line s) (n := 0) (by simp)] at h₂
  rw [← h₁]
  conv_rhs => rw [h, ← h₂]
  rw [hat, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_binary_sum, map_cone_smul]
  rfl

variable {d : EquivariantSubobjectMap a b} {Y' : EquivariantVectorCovectorFamily b} (hY : d.PrescribedLocalFactors Y Y')
include hY
theorem pairing_eq_zero_of_orthogonal_1 {u : N.F} (hu : Mri_100.weighted_witt_matrix_condition (Y'.f 0) (Y'.h 0) u) (h0 : matrix_family_bilinear_form u (Y'.h 0) = 0) :
    matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (hat Φ)) u = matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) u := by
  have h₁ := transport_weighted_condition_and_pairings d.toMeasurePreservingSubmoduleMap hY.the_104 ((Y.adj_100.filtration_split_iff _).2 (homogeneous_elimination_at_origin Φ))
  have h₂ : d.adjoint_sub_eq_smul_imaginary_unit (hat Φ) = d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y'.h 0 := by
    rw [hY.2, hat, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, map_sum_of_pairing_le, adjoint_map_nnreal_smul]
    · rfl
    · rw [adjoint_map_nnreal_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, h₁.2.2]
  have h₃ : Mri_100.weighted_witt_matrix_condition (Y'.f 0) (Y'.h 0) (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) := by rw [hY.1, hY.2]; exact h₁.1
  have adj_100 : Y'.h 0 ⊞₂ Y'.f 0 = 0 := (binary_sum_comm _ _).trans Y'.adj_100
  rw [matrix_family_pairing_comm, h₂, HomogeneousEliminationData.pairing_box_add_of_opposite (compatible_pair_smul_1 adj_100 _) ((HomogeneousEliminationData.symm ((Y'.adj_100.filtration_split_iff _).1 h₃)).bilinear_rat_smul_left _)
    ((HomogeneousEliminationData.symm ((Y'.adj_100.filtration_split_iff _).1 hu)).bilinear_rat_smul_left _), matrix_family_bilinear_form_smul_right, h0, mul_zero, add_zero, matrix_family_pairing_comm]
theorem bilinear_form_successor {W : EquivariantVectorCovectorFamily b} (hW : theta_transformation_law W Y') (i : ℕ) :
    matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (hat Φ)) (W.f (i + 1)) = matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (W.f (i + 1)) :=
  pairing_eq_zero_of_orthogonal_1 Φ hY (hW.weighted_condition_of_kernel_or_span (coordinate_functional_condition 0) (by simp) (exponent_ne_zero_1 _) (.inl (by simp)))
    ((hW.theta_pairing_eq_ite (coordinate_functional_condition 0) (exponent_ne_zero_1 _)).trans (by simp))
theorem shifted_pairing_identity {W : EquivariantVectorCovectorFamily b} (hW : theta_transformation_law W Y') (i : ℕ) :
    matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (hat Φ)) (W.h (i + 1)) = matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (W.h (i + 1)) := by
  refine pairing_eq_zero_of_orthogonal_1 Φ hY (hW.weighted_matrix_of_theta_law (coordinate_functional_condition 0) (by simp) (coordinate_functional_condition _) (.inl (by simp)))
    (hW.pairing_eq_zero_of_linear_independent (coordinate_functional_condition _) (coordinate_functional_condition 0) (LinearIndependent.pair_iff.2 fun s t h => ⟨?_, ?_⟩))
  · simpa using LinearMap.congr_fun h (e p (i + 1))
  · simpa using LinearMap.congr_fun h (e p 0)
theorem lower_bound_hat_pairing : (p + 1) * isi_100 (Y.f 0) ^ 2 / 2 - Φ.g ≤ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (hat Φ)) (Y'.f 1) := by
  rw [bilinear_form_successor Φ hY Y'.theta_transformation_refl 0, ← Φ.pairing_projective_interpolant, show Y'.f (0 + 1) = _ from hY.F (exponent_ne_zero_1 1)]
  exact bilinear_form_le_map _ _ _

omit hY
variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (hN : N.paired_integrals_eq_diagonal = 1)
include hM in
theorem power_window_endpoint_bound : (p ^ 2 + p + 1) * (Y.exists_aeval_compatible_specialization - p * isi_100 (Y.f 0) ^ 2) ≤
    projective_family_weight_2 (theta_bound_of_reduced_periods (b.comp (exists_reindex_transcendence_basis p subsequence_embedding)) (d.adjoint_sub_eq_smul_imaginary_unit (hat Φ))) ^ 2 := by
  have h₁ := projective_weight_le_transformed hM d.toMeasurePreservingSubmoduleMap fun s => Φ.H (projective_line_vector_1 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
  have h₂ : theta_bound_of_reduced_periods (b.comp (exists_reindex_transcendence_basis p subsequence_embedding)) (d.adjoint_sub_eq_smul_imaginary_unit (hat Φ)) =
      fun s => d.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit (Φ.H (projective_line_vector_1 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0) := funext fun s => by
    rw [theta_bound_of_reduced_periods, AdmissibleSubobjectAction.filtration_map_comp, ← d.map_action_1, hat_projective_value, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit]
  rw [h₂]
  exact (Φ.energy_gap_le_perturbed_norm_sq.trans_eq (add_zero _)).trans (pow_le_pow_left₀ (matrix_norm_nonneg _) h₁ 2)

variable {X : EquivariantVectorCovectorFamily a} {X' : EquivariantVectorCovectorFamily b} (hX : d.PrescribedLocalFactors X X') (B : FundamentalIntervalMeasure X')
  (hK : local_derivation_defect (X.f 2) (X.h 2) Φ.H₀ ≤ 0)
include hX hK in
theorem specialization_pairing_eq_zero (δ) : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (((B.exists_residue_specialization hN subsequence_embedding).frame_vanishing_and_independence δ).f 1) = 0 ∧
    matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (((B.exists_residue_specialization hN subsequence_embedding).frame_vanishing_and_independence δ).h 1) = 0 := by
  have nonproportional_of_distinct_unit_residues := fun t => (B.exists_residue_specialization hN subsequence_embedding).filtration_compatibility_of_chart_tests hN 1 ((d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀).step t) (fun v φ hφ h0 wed_100 => by
    have hv' : rescale_invariant_form subsequence_embedding v ≠ 0 := fun h => wed_100 (by rw [← reindex_chart_apply subsequence_embedding, h, map_zero])
    have adj_100 := X'.compatible_pair_of_eval_ne_zero (hφ.chart_condition_reindex subsequence_embedding) (d := rescale_invariant_form subsequence_embedding v) (by rwa [reindex_chart_apply])
    change Mri_100.filtration_pair_compatible_1 (X'.F (rescale_invariant_form subsequence_embedding v)) (X'.H (chart_condition_reindex subsequence_embedding φ)) _
    rw [hX.F hv', hX.H (hφ.chart_condition_reindex subsequence_embedding)] at adj_100 ⊢
    exact (transport_weighted_condition_and_pairings d.toMeasurePreservingSubmoduleMap adj_100 (Φ.chart_reindex_pairing hK hφ (h0 0 one_pos) wed_100).1).1 t) δ (e p 1) (indexed_coordinate_functional p 1)
    (coordinate_functional_condition 1) (fun i hi => by simp [hi.ne']) (by simp)
  exact ⟨pairing_eq_zero_of_prime_support_1 (fun t => (nonproportional_of_distinct_unit_residues t).1) (eventual_residue_invariants _ (exponent_ne_zero_1 1)),
    pairing_eq_zero_of_prime_support_1 (fun t => (nonproportional_of_distinct_unit_residues t).2) (projection_weight_eq_sum _ (coordinate_functional_condition 1))⟩

include hM in
theorem norm_sq_estimate (d : EquivariantSubobjectMap a b) (B₁ : FundamentalIntervalMeasure (X'.exists_residue_specialization subsequence_embedding)) (c) :
    linear_independence_field_intersection B₁ (theta_bound_of_reduced_periods (b.comp (exists_reindex_transcendence_basis p subsequence_embedding)) (d.adjoint_sub_eq_smul_imaginary_unit (hat Φ))) c ≤ p * ((p + 1) ^ 2 * isi_100 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 -
      (p + 1) * Φ.g - isi_100 ((B₁.frame_vanishing_and_independence c).f 0) ^ 2) := by
  have h₁ := power_window_endpoint_bound Φ (d := d) hM
  rw [frame_quadratic_identity, show isi_100 (d.adjoint_sub_eq_smul_imaginary_unit (hat Φ)) = _ from norm_map_1 _ _, prime_transform_quadratic_identity]
  rw [derivation_lift_identity hM] at h₁ ⊢
  linarith

variable {γ : galois_weight_type (p := p)} (hγ : d.PrescribedLocalFactors Y (B.frame_vanishing_and_independence γ))
include hX hK hγ in
theorem supported_rational_lift_hat : SupportedRationalLift (B.exists_residue_specialization hN subsequence_embedding) (d.adjoint_sub_eq_smul_imaginary_unit (hat Φ)) := fun δ => by
  have h := specialization_pairing_eq_zero Φ hN hX B hK δ
  rw [B.frame_reindex_eq, residue_mul_basis_eq_sum, specialization_apply] at h ⊢
  exact ⟨(bilinear_form_successor Φ hγ (B.local_sections_of_radial_contraction δ γ) 1).trans h.1, (shifted_pairing_identity Φ hγ (B.local_sections_of_radial_contraction δ γ) 1).trans h.2⟩
theorem frame_coordinate_shift (δ) : ((B.exists_residue_specialization hN subsequence_embedding).frame_vanishing_and_independence δ).f 0 = (B.frame_vanishing_and_independence δ).f 1 := by rw [B.frame_reindex_eq, residue_mul_basis_eq_sum]; rfl
include hγ in
theorem galois_weight_expression_eq : γ.galois_weight_expression B.m = (p + 1) ^ 2 * isi_100 (Y.f 0) ^ 2 / 2 -
    2 * (p + 1) * has_line_deriv_at_pairing ((B.exists_residue_specialization hN subsequence_embedding).frame_vanishing_and_independence γ) ((B.exists_residue_specialization hN subsequence_embedding).frame_vanishing_and_independence γ.bounded_sum_nat_ceil) +
      2 * isi_100 (((B.exists_residue_specialization hN subsequence_embedding).frame_vanishing_and_independence γ.bounded_sum_nat_ceil).f 0) ^ 2 := by
  have h : isi_100 (((B.exists_residue_specialization hN subsequence_embedding).frame_vanishing_and_independence γ).f 0) = isi_100 (Y.f 0) := by
    rw [frame_coordinate_shift, f, hγ.F (exponent_ne_zero_1 1), ← Y.residue_model_values_eq (exponent_ne_zero_1 1)]
    exact norm_map_1 _ _
  rw [← B.specialization_measure_eq hN subsequence_embedding, ← (B.exists_residue_specialization hN subsequence_embedding).frame_square_eq_galois_weight hN, ((B.exists_residue_specialization hN subsequence_embedding).compatible_theta_pair_ceil hN γ).eq,
    pairing_quadratic_formula ((B.exists_residue_specialization hN subsequence_embedding).local_sections_of_radial_contraction _ _), h]
  ring

include hM hN hX hK hγ
theorem tendsto_zero_of_le_finset_sum : Y.S ^ 2 = γ.galois_weight_expression B.m := by
  refine le_antisymm ?_ ?_
  · rw [← B.frame_square_eq_galois_weight hN]
    exact pow_le_pow_left₀ (matrix_norm_nonneg _) (support_le_of_prescribed_local_factors hM hγ) 2
  · have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have h₁ := le_of_mul_le_mul_left
      (((supported_rational_lift_hat Φ hN hX B hK hγ).galois_frame_estimate hN γ).trans (norm_sq_estimate Φ hM d (B.exists_residue_specialization hN subsequence_embedding) γ.bounded_sum_nat_ceil)) hp
    have h₂ := mul_le_mul_of_nonneg_left (lower_bound_hat_pairing Φ hγ) (show (0 : ℝ) ≤ p + 1 by positivity)
    rw [← frame_coordinate_shift hN] at h₂
    rw [galois_weight_expression_eq hN B hγ]
    linarith

omit hγ in
theorem frame_integrality_bounds {l : ℝ≥0} (hl : measure_scale_condition p B.m l) (hγ : d.PrescribedLocalFactors Y (B.frame_vanishing_and_independence (.const l))) :
    isi_100 ((B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil).f 1) ^ 2 ≤ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) ((B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil).f 1) ∧
      isi_100 ((B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil).f 1) ^ 2 =
        (p + 1) ^ 2 * isi_100 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g := by
  have hx := (tendsto_zero_of_le_finset_sum Φ hM hN hX B hK hγ).trans (galois_weight_expression_eq hN B hγ)
  have h := (supported_rational_lift_hat Φ hN hX B hK hγ).frame_square_le_and_error_zero hN (l := l) (by rwa [B.specialization_measure_eq])
    (E := (p + 1) * isi_100 (Y.f 0) ^ 2 / 2 - Φ.g -
      has_line_deriv_at_pairing ((B.exists_residue_specialization hN subsequence_embedding).frame_vanishing_and_independence (.const l)) ((B.exists_residue_specialization hN subsequence_embedding).frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil))
    (by rw [frame_coordinate_shift hN B (.const l)]; linarith [lower_bound_hat_pairing Φ hγ])
    ((norm_sq_estimate Φ hM d _ _).trans_eq (by rw [hx]; ring))
  rw [frame_coordinate_shift, bilinear_form_successor Φ hγ (B.local_sections_of_radial_contraction _ _) 0] at h
  rw [frame_coordinate_shift] at hx
  exact ⟨h.1, by linear_combination -hx / 2 - (p + 1) * h.2⟩

end Ari_102.PrimeLocalAnalysis.PrimeIntegration_1
