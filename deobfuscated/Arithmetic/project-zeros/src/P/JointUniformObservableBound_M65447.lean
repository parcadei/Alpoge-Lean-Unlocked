module

public import P.BilinearFormShiftBound_M81768
public import P.BoundedFiltrationMapAddSmul_M67664
public import P.LieRepresentationOfAdjointGeneration_M73837
public import P.MatrixBoundsOfEntrywiseApprox_M59184
public import P.BoundedParameterSetOfLoc_M68071

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.FiniteMeasureAverage

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone Had_100

variable (A : DenseRationalPlaceSystem) {h_arg_513 h_loc_8158 h_arg_14329 h_loc_18173 h_arg_5369 h_arg_14147 h_arg_13129 h_arg_4963 : Type} [Fintype h_arg_513] [Fintype h_loc_8158] [Fintype h_arg_14329] [Fintype h_loc_18173]

set_option maxHeartbeats 800000 in
theorem joint_uniform_observable_bound {r : characteristic_locus → h_arg_513} {B'' : characteristic_locus → h_loc_8158} {X' : characteristic_locus → h_arg_14329} {c : characteristic_locus → h_loc_18173} {B' : characteristic_locus → h_arg_5369}
    {X : characteristic_locus → h_arg_14147} {V : characteristic_locus → h_arg_13129} {W : characteristic_locus → h_arg_4963}
    (hU : siegel_uniformization_1 (fun o => (r o, B'' o, X' o, c o)))
    (h_loc_6087 : observable_relation B' (exi_114 r (exi_114 B'' c))) (h_loc_7462 : observable_relation (exi_114 r (exi_114 B'' c)) (exi_114 B' c))
    (h_arg_13447 : Indep B' (exi_114 X' c)) (h_loc_16121 : observable_relation X (exi_114 X' c)) (h_loc_1837 : observable_relation V (exi_114 B'' X'))
    (h_cont_42 : Indep W c)
    {f x y z : A.M.F} (eq_zero_of_rat_mul_integral : f.mul_volume_ball_le_lintegral_of_circle_average = 0) (hx0 : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hy0 : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (h_loc_8439 : z.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hff : bou_100 W f) (hxf : bou_100 V x) (hyf : bou_100 X y) (hzf : bou_100 X' z)
    {ε o δ ℓ Λ T : ℝ} (hε : 0 ≤ ε) (ho : 0 ≤ o) (hΛ : 1 ≤ Λ) (h_loc_1738 : H c ≤ T) (h_le_484 : H B' ≤ T)
    (h1 : dist (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') (y ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ≤ ε)
    (h2 : dist (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r) (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r) ≤ ε)
    (h3 : matrix_family_bilinear_form x (witt_lift_matrix_condition A.toNormalizedMeasureAction B'') ≤ o)
    (hC : dist (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B'') (z ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B'') ≤ δ)
    (hei_109 : -ℓ ≤ matrix_family_bilinear_form f (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c))) :
    dist (y ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction c) (z ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction c) ≤
      δ + 2 * ε +
        √(2 * (2 * Λ * (o + ε * √(H (exi_114 r (exi_114 B'' c)))) + T / (2 * Λ) + ε * (1 + Λ) * √T +
          ε * √(H c))) +
        √(2 * (o + ε * √(H (exi_114 B'' c))) + 2 * ℓ) := by
  classical
  let eA : h_arg_513 × h_loc_8158 × h_arg_14329 × h_loc_18173 ≃ h_loc_18173 × ((h_loc_8158 × h_arg_14329) × h_arg_513) :=
    { toFun := fun t => (t.2.2.2, ((t.2.1, t.2.2.1), t.1))
      invFun := fun s => (s.2.2, s.2.1.1, s.2.1.2, s.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eB : h_arg_513 × h_loc_8158 × h_arg_14329 × h_loc_18173 ≃ ((h_loc_8158 × h_arg_14329) × h_loc_18173) × h_arg_513 :=
    { toFun := fun t => (((t.2.1, t.2.2.1), t.2.2.2), t.1)
      invFun := fun s => (s.2, s.1.1.1, s.1.1.2, s.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let assemble_modular_levels : h_arg_513 × h_loc_8158 × h_arg_14329 × h_loc_18173 ≃ (h_loc_8158 × h_arg_14329) × (h_arg_513 × h_loc_18173) :=
    { toFun := fun t => ((t.2.1, t.2.2.1), (t.1, t.2.2.2))
      invFun := fun s => (s.2.1, s.1.1, s.1.2, s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let lie_derivation_defects : h_arg_513 × h_loc_8158 × h_arg_14329 × h_loc_18173 ≃ h_loc_8158 × ((h_arg_513 × h_arg_14329) × h_loc_18173) :=
    { toFun := fun t => (t.2.1, ((t.1, t.2.2.1), t.2.2.2))
      invFun := fun s => (s.2.1.1, s.1, s.2.1.2, s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hme_110 : siegel_uniformization_1 (exi_114 c (exi_114 (exi_114 B'' X') r)) := siegel_uniformization_comp_equiv hU eA
  have h_loc_2730 : siegel_uniformization_1 (exi_114 (exi_114 (exi_114 B'' X') c) r) := siegel_uniformization_comp_equiv hU eB
  have h_ne_zero_1173 : siegel_uniformization_1 (exi_114 (exi_114 B'' X') (exi_114 r c)) := siegel_uniformization_comp_equiv hU assemble_modular_levels
  have h_le_8462 : siegel_uniformization_1 (exi_114 B'' (exi_114 (exi_114 r X') c)) := siegel_uniformization_comp_equiv hU lie_derivation_defects
  have complex_sequence_estimate : Indep c (exi_114 (exi_114 B'' X') r) := (uniform_pair_iff.1 hme_110).2.2
  have two_mul_I_ne_zero : Indep (exi_114 (exi_114 B'' X') c) r := (uniform_pair_iff.1 h_loc_2730).2.2
  have projective_modification_condition : Indep (exi_114 B'' X') (exi_114 r c) := (uniform_pair_iff.1 h_ne_zero_1173).2.2
  have continuous_derivative_bound_3 : Indep B'' (exi_114 (exi_114 r X') c) := (uniform_pair_iff.1 h_le_8462).2.2
  have h_loc_11605 : observable_relation (exi_114 B'' c) (exi_114 (exi_114 B'' X') c) := by
    intro ω ω' h; simp only [exi_114, Prod.mk.injEq] at h ⊢; exact ⟨h.1.1, h.2⟩
  have sublattice_degree_inequalities : Indep r (exi_114 B'' c) := two_mul_I_ne_zero.symm.mono (random_variable_relation_refl _) h_loc_11605
  have modular_matrix_family : Indep c (exi_114 B'' X') := complex_sequence_estimate.mono (random_variable_relation_refl _) (observable_relation_prime_power_zero_one _ _)
  have h_loc_7389 : Indep B'' c := continuous_derivative_bound_3.mono (random_variable_relation_refl _) (coordinate_pair_relation _ _)
  have h_loc_19886 : observable_relation (exi_114 r c) (exi_114 (exi_114 r X') c) := by
    intro ω ω' h; simp only [exi_114, Prod.mk.injEq] at h ⊢; exact ⟨h.1.1, h.2⟩
  have h_loc_1151 : Indep B'' (exi_114 r c) := continuous_derivative_bound_3.mono (random_variable_relation_refl _) h_loc_19886
  have differential_vanishing_condition : Indep (exi_114 X' c) B' := h_arg_13447.symm
  have genus_index : Indep B' c := h_arg_13447.mono (random_variable_relation_refl _) (coordinate_pair_relation _ _)
  have h_loc_4164 : Indep r c := sublattice_degree_inequalities.mono (random_variable_relation_refl _) (coordinate_pair_relation _ _)
  have hLr : Loc r := two_mul_I_ne_zero.2.1
  have hLc : Loc c := complex_sequence_estimate.1
  have h_loc_23423 : Loc B'' := continuous_derivative_bound_3.1
  have h_loc_19480 : Loc B' := h_arg_13447.1
  have h_loc_13912 : Loc (exi_114 X' c) := h_arg_13447.2.1
  have h_loc_19269 : Loc (exi_114 (exi_114 B'' X') c) := two_mul_I_ne_zero.1
  have h_loc_12396 : Loc (exi_114 B'' X') := projective_modification_condition.1
  have h_loc_21920 : Loc (exi_114 r c) := projective_modification_condition.2.1
  have h_loc_20318 : Loc (exi_114 B'' c) := ResidueSums.loc_map_two h_loc_23423 hLc Prod.mk
  have h_le_610 : Loc (exi_114 r (exi_114 B'' c)) := ResidueSums.loc_map_two hLr h_loc_20318 Prod.mk
  have h_loc_16537 : mem_polar_cone_1 (witt_lift_matrix_condition A.toNormalizedMeasureAction r) := mem_polar_cone_of_local hLr
  have h_loc_11841 : mem_polar_cone_1 (witt_lift_matrix_condition A.toNormalizedMeasureAction c) := mem_polar_cone_of_local hLc
  have h_loc_19765 : mem_polar_cone_1 (witt_lift_matrix_condition A.toNormalizedMeasureAction B'') := mem_polar_cone_of_local h_loc_23423
  have h_loc_9199 : mem_polar_cone_1 (witt_lift_matrix_condition A.toNormalizedMeasureAction B') := mem_polar_cone_of_local h_loc_19480
  have h_le_391 : mem_polar_cone_1 (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c)) := mem_polar_cone_of_local h_loc_20318
  have h_loc_12618 : mem_polar_cone_1 (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r c)) := mem_polar_cone_of_local h_loc_21920
  have h_loc_7051 : bou_100 r (witt_lift_matrix_condition A.toNormalizedMeasureAction r) := bounded_parameter_set_of_loc hLr
  have h_loc_16312 : bou_100 c (witt_lift_matrix_condition A.toNormalizedMeasureAction c) := bounded_parameter_set_of_loc hLc
  have h_loc_14665 : bou_100 B' (witt_lift_matrix_condition A.toNormalizedMeasureAction B') := bounded_parameter_set_of_loc h_loc_19480
  have complex_function_space : bou_100 (exi_114 r c) (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r c)) := bounded_parameter_set_of_loc h_loc_21920
  have h_loc_17196 : bou_100 (exi_114 X' c) (witt_lift_matrix_condition A.toNormalizedMeasureAction c) := h_loc_16312.mono (coordinate_pair_relation _ _)
  have h_loc_13941 : bou_100 (exi_114 B'' X') (witt_lift_matrix_condition A.toNormalizedMeasureAction B'') := (bounded_parameter_set_of_loc h_loc_23423).mono (observable_relation_prime_power_zero_one _ _)
  have h_loc_9515 : bou_100 (exi_114 (exi_114 B'' X') c) (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c)) := (bounded_parameter_set_of_loc h_loc_20318).mono h_loc_11605
  have h_loc_20715 : observable_relation V (exi_114 (exi_114 B'' X') c) := by
    intro ω ω' h; simp only [exi_114, Prod.mk.injEq] at h; exact h_loc_1837 ω ω' (by simp only [exi_114, Prod.mk.injEq]; exact h.1)
  have h_loc_14231 : bou_100 (exi_114 (exi_114 B'' X') c) x := hxf.mono h_loc_20715
  have h_loc_946 : bou_100 (exi_114 B'' X') x := hxf.mono h_loc_1837
  have h_loc_2433 : bou_100 (exi_114 B'' X') z := hzf.mono (coordinate_pair_relation _ _)
  have h_loc_967 : bou_100 (exi_114 X' c) y := hyf.mono h_loc_16121
  have h_loc_21645 : bou_100 (exi_114 X' c) z := hzf.mono (observable_relation_prime_power_zero_one _ _)
  have exists_extension_matrix_data : mem_polar_cone_1 f := mem_polar_cone_of_action_eq_zero eq_zero_of_rat_mul_integral
  have mem_succ_of_bounded_iteration : mem_polar_cone_1 x := mem_polar_cone_of_action_eq_zero hx0
  have ny : mem_polar_cone_1 y := mem_polar_cone_of_action_eq_zero hy0
  have nz : mem_polar_cone_1 z := mem_polar_cone_of_action_eq_zero h_loc_8439
  have h_loc_24934 : mem_polar_cone_1 (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c)) :=
    mem_polar_cone_of_action_eq_zero (by rw [Mri_100.filtration_sum_projection, hx0, h_le_391.mul_volume_ball_le_lintegral_of_circle_average, add_zero])
  have h_loc_10272 : mem_polar_cone_1 (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B'') := mem_polar_cone_of_action_eq_zero (by rw [Mri_100.filtration_sum_projection, hx0, h_loc_19765.mul_volume_ball_le_lintegral_of_circle_average, add_zero])
  have h_loc_14349 : mem_polar_cone_1 (z ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B'') := mem_polar_cone_of_action_eq_zero (by rw [Mri_100.filtration_sum_projection, h_loc_8439, h_loc_19765.mul_volume_ball_le_lintegral_of_circle_average, add_zero])
  have h_loc_23457 : mem_polar_cone_1 (y ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction c) := mem_polar_cone_of_action_eq_zero (by rw [Mri_100.filtration_sum_projection, hy0, h_loc_11841.mul_volume_ball_le_lintegral_of_circle_average, add_zero])
  have exists_admissible_polynomial_bounds : mem_polar_cone_1 (z ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction c) := mem_polar_cone_of_action_eq_zero (by rw [Mri_100.filtration_sum_projection, h_loc_8439, h_loc_11841.mul_volume_ball_le_lintegral_of_circle_average, add_zero])
  have hG := independent_sum_and_orthogonality (W := A.toNormalizedMeasureAction) h_loc_7389
  have hFs := independent_sum_and_orthogonality (W := A.toNormalizedMeasureAction) sublattice_degree_inequalities
  have h_loc_11263 := independent_sum_and_orthogonality (W := A.toNormalizedMeasureAction) genus_index
  have h_loc_8778 := independent_sum_and_orthogonality (W := A.toNormalizedMeasureAction) h_loc_4164
  have h1s : observable_relation (exi_114 B' c) (exi_114 r (exi_114 B'' c)) := by
    intro ω ω' h
    have hc : c ω = c ω' := by simp only [exi_114, Prod.mk.injEq] at h; exact h.2.2
    simp only [exi_114, Prod.mk.injEq]; exact ⟨h_loc_6087 ω ω' h, hc⟩
  have hbc : witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' c) = witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r (exi_114 B'' c)) := valuation_matrix_eq_of_same_fibers h1s h_loc_7462
  have h_loc_23899 : observable_relation (exi_114 c B') (exi_114 B' c) := by
    intro ω ω' h; simp only [exi_114, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  have h_loc_18921 : observable_relation (exi_114 B' c) (exi_114 c B') := by
    intro ω ω' h; simp only [exi_114, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  have h_loc_13642 : witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 c B') = witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' c) := valuation_matrix_eq_of_same_fibers h_loc_23899 h_loc_18921
  have hs1 : observable_relation (exi_114 r (exi_114 B'' c)) (exi_114 B'' (exi_114 r c)) := by
    intro ω ω' h; simp only [exi_114, Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩
  have det_eq_weight_two_minor : observable_relation (exi_114 B'' (exi_114 r c)) (exi_114 r (exi_114 B'' c)) := by
    intro ω ω' h; simp only [exi_114, Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩
  have h_loc_3075 : witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r (exi_114 B'' c)) =
      witt_lift_matrix_condition A.toNormalizedMeasureAction B'' ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r c) := by
    rw [valuation_matrix_eq_of_same_fibers hs1 det_eq_weight_two_minor]; exact (independent_sum_and_orthogonality (W := A.toNormalizedMeasureAction) h_loc_1151).1
  have h_loc_6445 : ∀ {Γ : Type} {Z : characteristic_locus → Γ}, Loc Z → isi_100 (witt_lift_matrix_condition A.toNormalizedMeasureAction Z) = √(H Z) := by
    intro Γ Z int_109
    rw [← local_value_sq_eq (W := A.toNormalizedMeasureAction) int_109, Real.sqrt_sq (matrix_norm_nonneg _)]
  have h_loc_16802 : matrix_family_bilinear_form (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r (exi_114 B'' c))) (witt_lift_matrix_condition A.toNormalizedMeasureAction r) = H r :=
    pairing_eq_entropy_of_observable h_le_610 (observable_relation_prime_power_zero_one _ _)
  have h_loc_1643 := pairing_box_add_of_opposite (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r (exi_114 B'' c))) f (witt_lift_matrix_condition A.toNormalizedMeasureAction r)
  have h_loc_12951 := (abs_le.1 (pairing_sub_profile_bound (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r (exi_114 B'' c)))
    (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r) (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r))).2
  have h_loc_12113 := (polar_cone_of_indep (W := A.toNormalizedMeasureAction) two_mul_I_ne_zero mem_succ_of_bounded_iteration h_le_391 h_loc_24934 h_loc_14231 h_loc_9515 h_loc_7051 h_loc_7051).2.1
  have h_loc_14227 : matrix_family_bilinear_form (witt_lift_matrix_condition A.toNormalizedMeasureAction r) (witt_lift_matrix_condition A.toNormalizedMeasureAction r) = H r := pairing_eq_entropy_of_observable hLr (random_variable_relation_refl _)
  have h_loc_15876 : matrix_family_bilinear_form x (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c)) = matrix_family_bilinear_form x (witt_lift_matrix_condition A.toNormalizedMeasureAction B'') := by
    rw [hG.1, matrix_family_pairing_comm, binary_sum_comm, PrimeAverages.pairing_add_of_indep modular_matrix_family h_loc_11841 h_loc_16312 h_loc_13941 h_loc_946, matrix_family_pairing_comm]
  have h_loc_3801 : matrix_family_bilinear_form (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r (exi_114 B'' c))) (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r) =
      matrix_family_bilinear_form x (witt_lift_matrix_condition A.toNormalizedMeasureAction B'') + H r := by
    rw [hFs.1, binary_sum_comm, matrix_family_pairing_comm, h_loc_12113, h_loc_14227, h_loc_15876]
  have h_loc_16837 : isi_100 (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r (exi_114 B'' c))) * dist (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r)
      (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r) ≤ √(H (exi_114 r (exi_114 B'' c))) * ε := by
    rw [h_loc_6445 h_le_610]; exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  have determinant_product_equations_of_pos : matrix_family_bilinear_form f (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r (exi_114 B'' c))) ≤ o + ε * √(H (exi_114 r (exi_114 B'' c))) := by
    have c1 := matrix_family_pairing_comm f (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r (exi_114 B'' c)))
    have c2 := matrix_family_pairing_comm (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r (exi_114 B'' c))) (witt_lift_matrix_condition A.toNormalizedMeasureAction r)
    linarith
  have h_ne_zero_458 : matrix_family_bilinear_form f (witt_lift_matrix_condition A.toNormalizedMeasureAction c) = 0 := by
    have := PrimeAverages.pairing_add_of_indep h_cont_42.symm h_loc_11841 h_loc_16312 (PrimeLocalAnalysis.ProjectiveKobayashiChain.bounded_parameter_set_at_zero W) hff
    rw [box_zero_eq_top, bilinear_form_zero_left] at this
    rw [matrix_family_pairing_comm]; exact this
  have lie_bracket_eq_zero_of_ne : 0 ≤ o + ε * √(H (exi_114 r (exi_114 B'' c))) := by positivity
  have h_loc_7251 : matrix_family_bilinear_form f (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 c B')) ≤ o + ε * √(H (exi_114 r (exi_114 B'' c))) := by
    rw [h_loc_13642, hbc]; exact determinant_product_equations_of_pos
  have h_loc_17311 : observable_relation (exi_114 (exi_114 X' c) c) (exi_114 X' c) := by
    intro ω ω' h; simp only [exi_114, Prod.mk.injEq] at h ⊢; exact ⟨⟨h.1, h.2⟩, h.2⟩
  have det_102 := cartier_image_condition.polar_cone_parameter_bound A (U := c) (V := B') (Z := exi_114 X' c) hLc h_loc_19480 h_loc_13912
    (genus_index.symm) (differential_vanishing_condition.mono h_loc_17311 (random_variable_relation_refl _)) eq_zero_of_rat_mul_integral hy0 h_loc_967 hΛ lie_bracket_eq_zero_of_ne h_loc_1738 h_le_484 h1 h_loc_7251
    (by rw [h_ne_zero_458]; linarith)
  have diff_integral_of_matrix_bounds := bilinear_form_shift_bound A genus_index f
  have h_loc_22798 : matrix_family_bilinear_form (y ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') (witt_lift_matrix_condition A.toNormalizedMeasureAction c) = matrix_family_bilinear_form y (witt_lift_matrix_condition A.toNormalizedMeasureAction c) := by
    rw [binary_sum_comm]; exact PrimeAverages.pairing_add_of_indep h_arg_13447 h_loc_9199 h_loc_14665 h_loc_967 h_loc_17196
  have h_loc_1990 := (abs_le.1 (pairing_sub_profile_bound (witt_lift_matrix_condition A.toNormalizedMeasureAction c)
    (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') (y ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B'))).2
  have h_le_3213 : isi_100 (witt_lift_matrix_condition A.toNormalizedMeasureAction c) * dist (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') (y ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ≤
      √(H c) * ε := by
    rw [h_loc_6445 hLc]; exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  have h_le_989 : dist ((f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction c) (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' c)) ^ 2 ≤
      2 * (2 * Λ * (o + ε * √(H (exi_114 r (exi_114 B'' c)))) + T / (2 * Λ) + ε * (1 + Λ) * √T + ε * √(H c)) := by
    have c1 := matrix_family_pairing_comm (witt_lift_matrix_condition A.toNormalizedMeasureAction c) (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B')
    have c2 := matrix_family_pairing_comm (witt_lift_matrix_condition A.toNormalizedMeasureAction c) (y ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B')
    rw [h_ne_zero_458] at diff_integral_of_matrix_bounds
    linarith
  have derivation_six_eq_zero := le_trans (le_abs_self _) (Real.abs_le_sqrt h_le_989)
  have h_loc_22404 := (polar_cone_of_indep (W := A.toNormalizedMeasureAction) differential_vanishing_condition ny h_loc_11841 h_loc_23457 h_loc_967 h_loc_17196 h_loc_14665 (PrimeLocalAnalysis.ProjectiveKobayashiChain.bounded_parameter_set_at_zero B')).2.2
  simp only [box_zero_eq_top] at h_loc_22404
  have eval_zero_combination_eq_sq : dist ((y ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction c)
      ((f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction c) ≤ ε := by
    have := dist_translate_scaled_sum (y ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') (witt_lift_matrix_condition A.toNormalizedMeasureAction c) (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B')
      (witt_lift_matrix_condition A.toNormalizedMeasureAction c)
    rw [dist_self, add_zero] at this
    exact this.trans (by rw [dist_comm]; exact h1)
  have differential_comparison := bilinear_form_shift_bound A sublattice_degree_inequalities f
  have h_loc_13979 : matrix_family_bilinear_form (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r) (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c)) =
      matrix_family_bilinear_form x (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c)) := by
    rw [binary_sum_comm]; exact PrimeAverages.pairing_add_of_indep two_mul_I_ne_zero.symm h_loc_16537 h_loc_7051 h_loc_14231 h_loc_9515
  have h_loc_7419 := (abs_le.1 (pairing_sub_profile_bound (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c))
    (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r) (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r))).2
  have h_le_723 : isi_100 (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c)) * dist (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r) (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r) ≤
      √(H (exi_114 B'' c)) * ε := by
    rw [h_loc_6445 h_loc_20318]; exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  have h_loc_9418 : dist ((f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c))
      (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r (exi_114 B'' c))) ^ 2 ≤ 2 * (o + ε * √(H (exi_114 B'' c))) + 2 * ℓ := by
    have c1 := matrix_family_pairing_comm (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c)) (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r)
    have c2 := matrix_family_pairing_comm (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c)) (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r)
    linarith
  have h_loc_23559 := le_trans (le_abs_self _) (Real.abs_le_sqrt h_loc_9418)
  have h_loc_14860 : dist ((f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c))
      ((x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c)) ≤ ε := by
    have := dist_translate_scaled_sum (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r) (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c)) (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r)
      (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c))
    rw [dist_self, add_zero] at this
    exact this.trans h2
  have h_loc_20989 := bilinear_form_shift_bound A sublattice_degree_inequalities x
  rw [h_loc_13979, sub_self] at h_loc_20989
  have h_loc_19342 : dist ((x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c))
      (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r (exi_114 B'' c))) = 0 := by
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h_loc_20989 (sq_nonneg _))
  have h_loc_2051 := (polar_cone_of_indep (W := A.toNormalizedMeasureAction) projective_modification_condition mem_succ_of_bounded_iteration h_loc_19765 h_loc_10272 h_loc_946 h_loc_13941 (PrimeLocalAnalysis.ProjectiveKobayashiChain.bounded_parameter_set_at_zero _) complex_function_space).2.2
  have h_loc_19954 := (polar_cone_of_indep (W := A.toNormalizedMeasureAction) projective_modification_condition nz h_loc_19765 h_loc_14349 h_loc_2433 h_loc_13941 (PrimeLocalAnalysis.ProjectiveKobayashiChain.bounded_parameter_set_at_zero _) complex_function_space).2.2
  simp only [box_zero_eq_top, zero_box_add_1] at h_loc_2051 h_loc_19954
  have h_le_90 : dist (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r (exi_114 B'' c))) (z ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r (exi_114 B'' c))) ≤ δ := by
    rw [h_loc_3075, h_loc_2051, h_loc_19954]
    have := dist_translate_scaled_sum (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B'') (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r c)) (z ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B'')
      (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r c))
    rw [dist_self, add_zero] at this
    exact this.trans hC
  have h_loc_14255 := (polar_cone_of_indep (W := A.toNormalizedMeasureAction) differential_vanishing_condition nz h_loc_11841 exists_admissible_polynomial_bounds h_loc_21645 h_loc_17196 (PrimeLocalAnalysis.ProjectiveKobayashiChain.bounded_parameter_set_at_zero B') h_loc_14665).2.2
  simp only [box_zero_eq_top, zero_box_add_1] at h_loc_14255
  have h_loc_18056 : z ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r (exi_114 B'' c)) = (z ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction c) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B' := by
    rw [← hbc, h_loc_11263.1, binary_sum_comm (witt_lift_matrix_condition A.toNormalizedMeasureAction B'), h_loc_14255]
  have h_le_1215 := cartier_image_condition.bounded_parameter_sum_estimate A (X := exi_114 X' c) (c := B') h_loc_13912 h_loc_19480 differential_vanishing_condition
    (by rw [Mri_100.filtration_sum_projection, hy0, h_loc_11841.mul_volume_ball_le_lintegral_of_circle_average, add_zero]) (by rw [Mri_100.filtration_sum_projection, h_loc_8439, h_loc_11841.mul_volume_ball_le_lintegral_of_circle_average, add_zero])
    (ModularMeasure_3.exists_uniform_witt_bound_1 h_loc_967 h_loc_17196) (ModularMeasure_3.exists_uniform_witt_bound_1 h_loc_21645 h_loc_17196) 1
  simp only [one_smul] at h_le_1215
  rw [← h_le_1215, ← h_loc_22404, ← h_loc_18056]
  rw [hbc] at derivation_six_eq_zero
  have t1 := dist_triangle ((y ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction c)
    ((f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction c) (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r (exi_114 B'' c)))
  have t2 := dist_triangle (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r (exi_114 B'' c)))
    ((f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c))
    ((x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c))
  have matrix_submodule_bound_combined := dist_triangle ((x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c))
    (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r (exi_114 B'' c))) (z ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r (exi_114 B'' c)))
  have integral_base_of_positive_level := dist_triangle ((y ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction c)
    (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r (exi_114 B'' c))) ((x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c))
  have valuation_of_lie_reduction_1 := dist_triangle ((y ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction c)
    ((x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction r) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B'' c)) (z ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 r (exi_114 B'' c)))
  rw [dist_comm] at h_loc_23559
  linarith

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.FiniteMeasureAverage
