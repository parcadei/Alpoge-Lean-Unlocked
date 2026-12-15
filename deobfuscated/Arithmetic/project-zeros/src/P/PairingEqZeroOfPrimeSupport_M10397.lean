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

theorem pairing_eq_zero_of_prime_support_1 {L : Type*} [CompleteValuedLattice L] {x y : Mri_100 L}
    (h : ∀ t, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step t)) y = 0) (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) : matrix_family_bilinear_form x y = 0 := by
  rw [Mri_100.integrable_and_pairing_eq_integral]; simp [h, hy]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N} {Y : EquivariantVectorCovectorFamily a} (Φ : EquivariantFiltrationFamily Y 0)
def hat : M.F := Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
theorem homogeneous_elimination_at_origin : HomogeneousEliminationData (Y.f 0) (Y.h 0) Φ.H₀ := by
  have h := Φ.local_derivation_defect_le 0 (by norm_num)
  rw [local_derivation_defect] at h; exact le_antisymm (Y.adj_100.bilinear_le_adjoint_transform _) (by linarith)

theorem prime_transform_quadratic_identity : ((p : ℝ) + 1) ^ 2 * isi_100 (hat Φ) ^ 2 = (p + 1) ^ 2 * Y.exists_aeval_compatible_specialization -
    2 * p * (p + 1) * ((p + 1) * isi_100 (Y.f 0) ^ 2 / 2 + Φ.g) + p ^ 2 * isi_100 (Y.f 0) ^ 2 := by
  have h : matrix_family_bilinear_form Φ.H₀ (Y.f 0) + matrix_family_bilinear_form Φ.H₀ (Y.h 0) = 0 := homogeneous_elimination_at_origin Φ
  rw [hat, norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, Φ.initial_norm_sq_eq, Y.chart_height_eq (coordinate_functional_condition 0),
    eq_neg_of_add_eq_zero_right h, EquivariantFiltrationFamily.g]
  push_cast; field_simp; ring

theorem hat_projective_value (s : OnePoint (ZMod p)) :
    a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding (residue_line s)) (hat Φ) =
      Φ.H (projective_line_vector_1 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0 := by
  rw [hat, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_binary_sum, map_cone_smul, ← AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, ← AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, Φ.dual_equivariant _ _ (exponent_ne_zero_1 0), projective_lift_initial_coordinate,
    Y.dual_equivariant _ _ (coordinate_functional_condition 0)]
  exact congrArg (fun φ => _ ⊞₂ _ • Y.H φ) (reindex_fixes_coordinate_outside_range subsequence_embedding _ (by simp [subsequence_embedding]))

variable {d : EquivariantSubobjectMap a b} {Y' : EquivariantVectorCovectorFamily b} (hY : d.PrescribedLocalFactors Y Y')
include hY
theorem pairing_eq_zero_of_orthogonal_1 {u : N.F} (hu : Mri_100.weighted_witt_matrix_condition (Y'.f 0) (Y'.h 0) u) (h0 : matrix_family_bilinear_form u (Y'.h 0) = 0) :
    matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (hat Φ)) u = matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) u := by
  rw [hY.1, hY.2] at hu; rw [hY.2] at h0
  have ho : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit (Y.f 0)) (d.adjoint_sub_eq_smul_imaginary_unit (Y.h 0)) := by rw [← hY.1, ← hY.2]; exact Y'.adj_100
  have hp : matrix_family_bilinear_form Φ.H₀ (Y.f 0) + matrix_family_bilinear_form Φ.H₀ (Y.h 0) = 0 := homogeneous_elimination_at_origin Φ
  obtain ⟨-, e₁, e₂⟩ : _ ∧ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (d.adjoint_sub_eq_smul_imaginary_unit (Y.f 0)) = _ ∧
      matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (d.adjoint_sub_eq_smul_imaginary_unit (Y.h 0)) = _ :=
    transport_weighted_condition_and_pairings d.toMeasurePreservingSubmoduleMap ho (Y.adj_100.weighted_condition_iff_elimination.2 hp)
  have hu' : matrix_family_bilinear_form u (d.adjoint_sub_eq_smul_imaginary_unit (Y.f 0)) + matrix_family_bilinear_form u (d.adjoint_sub_eq_smul_imaginary_unit (Y.h 0)) = 0 := ho.weighted_condition_iff_elimination.1 hu
  rw [hat]
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have ht := (ho.smul t).symm
  have key := ht.pairing_box_add_of_opposite (x := d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (z := u)
    (ht.weighted_condition_iff_elimination.2 (by simp only [HomogeneousEliminationData, matrix_family_bilinear_form_smul_right]; linear_combination t * (e₁ + e₂ + hp)))
    (ht.weighted_condition_iff_elimination.2 (by simp only [HomogeneousEliminationData, matrix_family_bilinear_form_smul_right]; linear_combination t * hu'))
  have hb := map_sum_of_pairing_le d.toMeasurePreservingSubmoduleMap (x := Φ.H₀) (y := t • Y.h 0) (by
    rw [adjoint_map_nnreal_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right]; exact (congrArg _ e₂).le)
  rw [adjoint_map_nnreal_smul] at hb
  rw [show d.adjoint_sub_eq_smul_imaginary_unit (Φ.H₀ ⊞₂ t • Y.h 0) = d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀ ⊞₂ t • d.adjoint_sub_eq_smul_imaginary_unit (Y.h 0) from hb, matrix_family_pairing_comm, key,
    matrix_family_bilinear_form_smul_right, h0, mul_zero, add_zero, matrix_family_pairing_comm]

theorem bilinear_form_successor {W : EquivariantVectorCovectorFamily b} (hW : theta_transformation_law W Y') (i : ℕ) :
    matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (hat Φ)) (W.f (i + 1)) = matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (W.f (i + 1)) := by
  have hn : (indexed_coordinate_functional p 0) (e p (i + 1)) = 0 := by simp
  refine pairing_eq_zero_of_orthogonal_1 Φ hY (hW.weighted_condition_of_kernel_or_span (coordinate_functional_condition 0) (by simp) (exponent_ne_zero_1 _) (.inl hn)) ?_
  simpa only [hn, ↓reduceIte] using hW.theta_pairing_eq_ite (coordinate_functional_condition 0) (exponent_ne_zero_1 (i + 1))

theorem shifted_pairing_identity {W : EquivariantVectorCovectorFamily b} (hW : theta_transformation_law W Y') (i : ℕ) :
    matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (hat Φ)) (W.h (i + 1)) = matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (W.h (i + 1)) := by
  have hn : (indexed_coordinate_functional p (i + 1)) (e p 0) = 0 := by simp
  have hk := hW.weighted_matrix_of_theta_law (coordinate_functional_condition 0) (by simp) (coordinate_functional_condition (i + 1)) (.inl hn)
  refine pairing_eq_zero_of_orthogonal_1 Φ hY hk ?_
  have h := hW.symm.theta_pairing_eq_ite (coordinate_functional_condition (i + 1)) (exponent_ne_zero_1 0)
  simp only [hn, ↓reduceIte] at h
  have hp : matrix_family_bilinear_form (W.h (i + 1)) (Y'.f 0) + matrix_family_bilinear_form (W.h (i + 1)) (Y'.h 0) = 0 := Y'.adj_100.weighted_condition_iff_elimination.1 hk
  rw [matrix_family_pairing_comm] at h
  change matrix_family_bilinear_form (W.h (i + 1)) (Y'.f 0) = 0 at h
  linarith

theorem lower_bound_hat_pairing : (p + 1) * isi_100 (Y.f 0) ^ 2 / 2 - Φ.g ≤ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (hat Φ)) (Y'.f 1) := by
  rw [bilinear_form_successor Φ hY Y'.theta_transformation_refl 0, show Y'.f (0 + 1) = d.adjoint_sub_eq_smul_imaginary_unit (Y.f 1) from hY.F (exponent_ne_zero_1 1),
    ← Φ.pairing_projective_interpolant]
  exact bilinear_form_le_map d.toMeasurePreservingSubmoduleMap _ _

omit hY
variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (hN : N.paired_integrals_eq_diagonal = 1)
include hM in
theorem power_window_endpoint_bound : (p ^ 2 + p + 1) * (Y.exists_aeval_compatible_specialization - p * isi_100 (Y.f 0) ^ 2) ≤
    projective_family_weight_2 (theta_bound_of_reduced_periods (b.comp (exists_reindex_transcendence_basis p subsequence_embedding)) (d.adjoint_sub_eq_smul_imaginary_unit (hat Φ))) ^ 2 := by
  refine (Φ.energy_gap_le_perturbed_norm_sq.trans_eq (add_zero _)).trans (pow_le_pow_left₀ (matrix_norm_nonneg _)
    ((projective_weight_le_transformed hM d.toMeasurePreservingSubmoduleMap _).trans_eq (congrArg projective_family_weight_2 (funext fun s => ?_))) 2)
  rw [theta_bound_of_reduced_periods, AdmissibleSubobjectAction.filtration_map_comp, ← EquivariantSubobjectMap.map_action_1, hat_projective_value]; rfl

variable {X : EquivariantVectorCovectorFamily a} {X' : EquivariantVectorCovectorFamily b} (hX : d.PrescribedLocalFactors X X') (B : FundamentalIntervalMeasure X')
  (hK : local_derivation_defect (X.f 2) (X.h 2) Φ.H₀ ≤ 0)
include hX hK in
theorem specialization_pairing_eq_zero (δ) : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (((B.exists_residue_specialization hN subsequence_embedding).frame_vanishing_and_independence δ).f 1) = 0 ∧
    matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (((B.exists_residue_specialization hN subsequence_embedding).frame_vanishing_and_independence δ).h 1) = 0 := by
  have nonproportional_of_distinct_unit_residues := fun t => (B.exists_residue_specialization hN subsequence_embedding).filtration_compatibility_of_chart_tests hN 1 ((d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀).step t) (fun v φ hφ h0 wed_100 => by
    have hu : rescale_invariant_form subsequence_embedding v ≠ 0 := fun h => wed_100 (by rw [← reindex_chart_apply subsequence_embedding, h, map_zero])
    have ho := X'.compatible_pair_of_eval_ne_zero (hφ.chart_condition_reindex subsequence_embedding) (d := rescale_invariant_form subsequence_embedding v) (by rwa [reindex_chart_apply])
    rw [hX.F hu, hX.H (hφ.chart_condition_reindex subsequence_embedding)] at ho
    show Mri_100.filtration_pair_compatible_1 (X'.F (rescale_invariant_form subsequence_embedding v)) (X'.H (chart_condition_reindex subsequence_embedding φ)) _
    rw [hX.F hu, hX.H (hφ.chart_condition_reindex subsequence_embedding)]
    exact (transport_weighted_condition_and_pairings d.toMeasurePreservingSubmoduleMap ho (Φ.chart_reindex_pairing hK hφ (h0 0 one_pos) wed_100).1).1 t)
    δ (e p 1) (indexed_coordinate_functional p 1) (coordinate_functional_condition 1) (by simp) (by simp)
  exact ⟨pairing_eq_zero_of_prime_support_1 (fun t => (nonproportional_of_distinct_unit_residues t).1) (eventual_residue_invariants _ (exponent_ne_zero_1 1)),
    pairing_eq_zero_of_prime_support_1 (fun t => (nonproportional_of_distinct_unit_residues t).2) (projection_weight_eq_sum _ (coordinate_functional_condition 1))⟩

include hM in
theorem norm_sq_estimate (d : EquivariantSubobjectMap a b) (B₁ : FundamentalIntervalMeasure (X'.exists_residue_specialization subsequence_embedding)) (c) :
    linear_independence_field_intersection B₁ (theta_bound_of_reduced_periods (b.comp (exists_reindex_transcendence_basis p subsequence_embedding)) (d.adjoint_sub_eq_smul_imaginary_unit (hat Φ))) c ≤
      p * ((p + 1) ^ 2 * isi_100 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g -
        isi_100 ((B₁.frame_vanishing_and_independence c).f 0) ^ 2) := by
  rw [frame_quadratic_identity, show isi_100 (d.adjoint_sub_eq_smul_imaginary_unit (hat Φ)) = isi_100 (hat Φ) from norm_map_1 d.toMeasurePreservingSubmoduleMap _]
  nlinarith [power_window_endpoint_bound Φ hM (d := d), prime_transform_quadratic_identity Φ, derivation_lift_identity hM Y]

variable {γ : galois_weight_type (p := p)} (hγ : d.PrescribedLocalFactors Y (B.frame_vanishing_and_independence γ))
include hX hK hγ in
theorem supported_rational_lift_hat : SupportedRationalLift (B.exists_residue_specialization hN subsequence_embedding) (d.adjoint_sub_eq_smul_imaginary_unit (hat Φ)) := by
  intro δ
  have h₀ := specialization_pairing_eq_zero Φ hN hX B hK δ
  simp only [FundamentalIntervalMeasure.frame_reindex_eq, residue_mul_basis_eq_sum, specialization_apply] at h₀ ⊢
  exact ⟨(bilinear_form_successor Φ hγ (B.local_sections_of_radial_contraction δ γ) 1).trans h₀.1, (shifted_pairing_identity Φ hγ (B.local_sections_of_radial_contraction δ γ) 1).trans h₀.2⟩

theorem frame_coordinate_shift (δ) : ((B.exists_residue_specialization hN subsequence_embedding).frame_vanishing_and_independence δ).f 0 = (B.frame_vanishing_and_independence δ).f 1 := by
  rw [FundamentalIntervalMeasure.frame_reindex_eq, residue_mul_basis_eq_sum]; rfl

include hγ in
theorem galois_weight_expression_eq : γ.galois_weight_expression B.m = (p + 1) ^ 2 * isi_100 (Y.f 0) ^ 2 / 2 -
    2 * (p + 1) * has_line_deriv_at_pairing ((B.exists_residue_specialization hN subsequence_embedding).frame_vanishing_and_independence γ) ((B.exists_residue_specialization hN subsequence_embedding).frame_vanishing_and_independence γ.bounded_sum_nat_ceil) +
      2 * isi_100 (((B.exists_residue_specialization hN subsequence_embedding).frame_vanishing_and_independence γ.bounded_sum_nat_ceil).f 0) ^ 2 := by
  have hf : isi_100 (((B.exists_residue_specialization hN subsequence_embedding).frame_vanishing_and_independence γ).f 0) = isi_100 (Y.f 0) := by
    rw [frame_coordinate_shift, residue_model_values_eq _ (exponent_ne_zero_1 1), hγ.1]
    exact norm_map_1 d.toMeasurePreservingSubmoduleMap _
  have e : γ.galois_weight_expression B.m =
      2 * ∫ μ, (((p : ℝ) + 1) / 2 * γ.1 μ - 1 * γ.bounded_sum_nat_ceil.1 μ) ^ 2 ∂B.m := by
    rw [galois_weight_type.galois_weight_expression, ← integral_const_mul]
    exact B.integral_congr_on_fundamental_interval fun μ hμ => by rw [galois_weight_estimate_1 γ hμ]; ring
  have h := (B.exists_residue_specialization hN subsequence_embedding).galois_weight_pair_estimate ((p + 1) / 2) 1 γ γ.bounded_sum_nat_ceil
  rw [FundamentalIntervalMeasure.specialization_measure_eq] at h; rw [e, h]; simp only [has_line_deriv_at_pairing, pairing_self_eq_norm_sq, hf]; ring

include hM hN hX hK hγ
theorem tendsto_zero_of_le_finset_sum : Y.S ^ 2 = γ.galois_weight_expression B.m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have height_linear_forms_le : Y.S ^ 2 ≤ γ.galois_weight_expression B.m := by
    rw [← B.frame_square_eq_galois_weight hN γ]
    exact pow_le_pow_left₀ (matrix_norm_nonneg _) (support_le_of_prescribed_local_factors hM hγ) 2
  have h₁ := (supported_rational_lift_hat Φ hN hX B hK hγ).galois_frame_estimate hN γ
  have h₂ := norm_sq_estimate Φ hM d (B.exists_residue_specialization hN subsequence_embedding) γ.bounded_sum_nat_ceil
  have h₃ := mul_le_mul_of_nonneg_left (lower_bound_hat_pairing Φ hγ) (by positivity : (0 : ℝ) ≤ p + 1)
  have h₄ := galois_weight_expression_eq hN B hγ
  rw [frame_coordinate_shift hN B γ] at h₁
  have h₅ := le_of_mul_le_mul_left (h₁.trans h₂) hp
  exact le_antisymm height_linear_forms_le (by linarith)

omit hγ in
theorem frame_integrality_bounds {l : ℝ≥0} (hl : measure_scale_condition p B.m l) (hγ : d.PrescribedLocalFactors Y (B.frame_vanishing_and_independence (.const l))) :
    isi_100 ((B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil).f 1) ^ 2 ≤
            matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) ((B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil).f 1) ∧
      isi_100 ((B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil).f 1) ^ 2 =
        (p + 1) ^ 2 * isi_100 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g := by
  have hS := tendsto_zero_of_le_finset_sum Φ hM hN hX B hK hγ
  have hx := galois_weight_expression_eq hN B hγ
  have hI := lower_bound_hat_pairing Φ hγ
  rw [← frame_coordinate_shift hN B] at hI
  have hl' : measure_scale_condition p (B.exists_residue_specialization hN subsequence_embedding).m l := by rwa [FundamentalIntervalMeasure.specialization_measure_eq]
  have hcap := norm_sq_estimate Φ hM d (B.exists_residue_specialization hN subsequence_embedding) (galois_weight_type.const l).bounded_sum_nat_ceil
  have e := ((supported_rational_lift_hat Φ hN hX B hK hγ).frame_square_le_and_error_zero hN hl'
    (E := (p + 1) * isi_100 (Y.f 0) ^ 2 / 2 - Φ.g -
      has_line_deriv_at_pairing ((B.exists_residue_specialization hN subsequence_embedding).frame_vanishing_and_independence (.const l)) ((B.exists_residue_specialization hN subsequence_embedding).frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil)) (by linarith)
    (hcap.trans_eq (by rw [hS, hx]; ring)))
  rw [frame_coordinate_shift hN B, bilinear_form_successor Φ hγ (B.local_sections_of_radial_contraction (galois_weight_type.const l).bounded_sum_nat_ceil _) 0] at e
  rw [frame_coordinate_shift hN B] at hx
  exact ⟨e.1, by rw [hS, hx]; linear_combination (-(p : ℝ) - 1) * e.2⟩

end Ari_102.PrimeLocalAnalysis.PrimeIntegration_1
