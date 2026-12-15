import P.AdmissiblePairOfWeightNonpos_M74285

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

theorem prime_residue_condition_holds_10 : observable_closeness_of_local_subgroup_bounds := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y r hN hj hS hY hr hle hlo
  obtain ⟨P, h_le_5781, h_loc_9411⟩ := exists_independent_subset_rank_bound (ZMod (p ^ j) × ZMod (p ^ j)) hS.loc
  set A : characteristic_locus → ZMod (p ^ j) := fun ω => (P ω).1
  set E : characteristic_locus → ZMod (p ^ j) := fun ω => (P ω).2
  have hP : exi_114 A E = P := rfl
  rw [← hP] at h_le_5781 h_loc_9411
  refine equivariant_bound_of_indep hr.eqv hY.1 h_le_5781 ?_
  obtain ⟨eval_det_mul_det_mem, successor_subspace, h_arg_6231⟩ := uniform_pair_iff.1 h_le_5781
  have iA : Indep A (exi_114 E Z) := indep_coordinate_complement h_arg_6231 h_loc_9411
  have even_coordinate_form : observable_relation E (exi_114 E Z) := ModularMeasure_3.observable_relation_prime_power_zero_one _ _
  have h_loc_2979 : observable_relation Z (exi_114 E Z) := ModularMeasure_3.coordinate_pair_relation _ _
  set X : characteristic_locus → ZMod Q := x ∘ Z with hX
  set matrix_pair_compatible_1 : characteristic_locus → ZMod Q := valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound E) with h_loc_3366
  set F : W.M.F := l • witt_lift_matrix_condition W matrix_pair_compatible_1 with hF
  have h_loc_12232 : observable_relation matrix_pair_compatible_1 (exi_114 E Z) := fun ω ω' h => by
    simp only [exi_114, Prod.mk.injEq] at h
    simp [h_loc_3366, hX, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, h.1, h.2]
  have fa : bou_100 (exi_114 E Z) a := hS.fix.mono h_loc_2979
  have arithmetic_parameter_bound_3 : bou_100 (exi_114 E Z) F := bounded_and_zero_smul ((bounded_parameter_set_of_loc ((successor_subspace.1.exi_114 hS.loc).smooth_curve_pair_function h_loc_12232)).mono h_loc_12232) l
  have transform_polynomial_pair : bou_100 (exi_114 E Z) (a ⊞₂ F) := exists_uniform_witt_bound_1 fa arithmetic_parameter_bound_3
  have hYE : Y E = filtration_level_condition_bounded_filtration_map E (a ⊞₂ F) := by
    rw [hY.2 E successor_subspace (ModularMeasure_3.indep_of_observable_left h_loc_9411 (ModularMeasure_3.coordinate_pair_relation A E)), scaled_integer_observable]
    refine filtration_map_eq_of_mutual_observability (fun ω ω' h => by simp [exists_uniform_adjoint_residual_bound, h]) (fun ω ω' h => ?_) _
    have := congrArg (Int.cast : ℤ → ZMod (p ^ j)) h
    rwa [ModularMeasure_3.integer_lift_mod, ModularMeasure_3.integer_lift_mod] at this
  have proj : ∀ S : characteristic_locus → ZMod (p ^ j), siegel_uniformization_1 S → Indep S (exi_114 E Z) →
      filtration_level_condition_bounded_filtration_map (exi_114 S E) (r S ⊞₂ (a ⊞₂ F)) = r S ⊞₂ Y E := fun S uS coefficient_ring_hom_1 => by
    rw [hYE]
    exact filtration_map_independent_sum coefficient_ring_hom_1 even_coordinate_form (hr.preserved_under_nonneg_shift S uS) (hr.eqv.exists_base_coordinates_of_galois_stable_line uS) transform_polynomial_pair
  obtain ⟨-, -, -, ⟨exh_100, ht, htJ⟩, h_loc_11946⟩ := hN
  have blo_104 : 16 ≤ J := by nlinarith
  have h_loc_16021 : 0 < J := by linarith
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hinv : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) blo_104
  have h_loc_2861 : 0 ≤ J⁻¹ := inv_nonneg.2 h_loc_16021.le
  have h3 : J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one h_loc_2861 (by linarith) (by norm_num)
  have h_le_3684 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one h_loc_2861 (by linarith) (by norm_num)
  have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := by positivity
  obtain ⟨h_loc_24666, h_arg_10728⟩ := ModularMeasure_3.shift eval_det_mul_det_mem iA even_coordinate_form
  set Rx : characteristic_locus → ZMod (p ^ j) := fun ω => ((x (Z ω)).val : ZMod (p ^ j)) with h_loc_15028
  obtain ⟨uD, finite_configuration_data⟩ := ModularMeasure_3.shift (f := fun ω => -Rx ω) eval_det_mul_det_mem iA fun ω ω' h => by
    simp only [exi_114, Prod.mk.injEq] at h
    simp [h_loc_15028, h.2]
  set D : characteristic_locus → ZMod (p ^ j) := fun ω => A ω + -Rx ω with hD
  set κ : ZMod Q → ZMod (p ^ j) := fun w => (w.val : ZMod (p ^ j)) with hκ
  obtain ⟨h_arg_7872, h_arg_7400⟩ := ModularMeasure_3.shift (f := fun ω => κ (matrix_pair_compatible_1 ω)) uD finite_configuration_data fun ω ω' h => congrArg κ (h_loc_12232 ω ω' h)
  have wrap : thi_100 (fun ω => A ω + E ω ≠ D ω + κ (matrix_pair_compatible_1 ω)) ≤ 2 * J⁻¹ ^ 3 := by
    have sub : ∀ ω, exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound E)) ω = exists_uniform_adjoint_residual_bound X ω + exists_uniform_adjoint_residual_bound E ω → A ω + E ω = D ω + κ (matrix_pair_compatible_1 ω) := fun ω hw => by
      have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ j)) hw
      simp only [exists_uniform_adjoint_residual_bound, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
      simp only [hD, hκ, h_loc_15028, h_loc_3366, hX]
      rw [show ((valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E) ω).val : ZMod (p ^ j)) = ((x (Z ω)).val : ZMod (p ^ j)) + E ω from h2]
      ring
    refine (ModularMeasure_3.event_functional_mono (B := fun ω => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound E)) ω ≠ exists_uniform_adjoint_residual_bound X ω + exists_uniform_adjoint_residual_bound E ω)
      fun ω eva_108 hw => eva_108 (sub ω hw)).trans ?_
    have iX : Indep X (exists_uniform_adjoint_residual_bound E) := ModularMeasure_3.indep_of_observable_relation (ModularMeasure_3.indep_of_observable_left h_loc_9411.symm fun ω ω' h => by simp [hX, h])
      fun ω ω' h => by simp [exi_114, exists_uniform_adjoint_residual_bound] at h ⊢; rw [h.2]
    refine (measure_lift_add_error_le hS.eventually_norm_sub_fderiv_le_second_variable iX (m := m) fun ω => (ModularMeasure_3.abs_residue_representative_le_modulus E ω).trans ?_).trans ?_
    · push_cast; linarith [hS.size.1]
    · rw [div_le_iff₀ hQ]
      have e : J⁻¹ ^ 5 * J ^ 5 = 1 := by rw [← mul_pow, inv_mul_cancel₀ h_loc_16021.ne', one_pow]
      have m0 : 0 ≤ m := by linarith [hS.size.1]
      nlinarith [hS.size.2.1, pow_nonneg h_loc_2861 5, pow_nonneg h_loc_2861 3]
  have c1 : dist (r (fun ω => A ω + E ω)) (r fun ω => D ω + κ (matrix_pair_compatible_1 ω)) ≤ 1 := by
    refine (estimate_of_small_disagreement hr.eqv (valuation_le_iff_inv_mul_mem_comap.1 hle) h_loc_24666 h_arg_7872 wrap (by linarith)).trans ?_
    have card : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have := Real.log_nonneg (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
      calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
        _ ≤ J := exh_100.trans htJ
    have le : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j)))) ≤
        √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
      gcongr
    have analytic_at_of_local_condition : (0 : ℝ) ≤ l := l.coe_nonneg
    nlinarith [Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)]
  have degree_expression_le_exp := hr.preserved_under_nonneg_shift D uD
  have c2 : r (fun ω => D ω + κ (matrix_pair_compatible_1 ω)) ⊞₂ (a ⊞₂ F) = (r D ⊞₂ a) ⊞₂ F := by
    calc r (fun ω => D ω + κ (matrix_pair_compatible_1 ω)) ⊞₂ (a ⊞₂ F) = r (fun ω => D ω + κ (matrix_pair_compatible_1 ω)) ⊞₂ (F ⊞₂ a) := by rw [binary_sum_comm a F]
      _ = (r (fun ω => D ω + κ (matrix_pair_compatible_1 ω)) ⊞₂ F) ⊞₂ a :=
          (indep_dist_and_assoc h_arg_7400 (hr.preserved_under_nonneg_shift _ h_arg_7872) (hr.eqv.exists_base_coordinates_of_galois_stable_line h_arg_7872) arithmetic_parameter_bound_3 fa).2
      _ = (r D ⊞₂ F) ⊞₂ a := by rw [hF, independent_shift_identity hr.eqv hle uD (ModularMeasure_3.indep_of_observable_relation finite_configuration_data h_loc_12232)             κ]
      _ = r D ⊞₂ (a ⊞₂ F) := by rw [← (indep_dist_and_assoc finite_configuration_data degree_expression_le_exp (hr.eqv.exists_base_coordinates_of_galois_stable_line uD) arithmetic_parameter_bound_3 fa).2, binary_sum_comm F a]
      _ = (r D ⊞₂ a) ⊞₂ F := (indep_dist_and_assoc finite_configuration_data degree_expression_le_exp (hr.eqv.exists_base_coordinates_of_galois_stable_line uD) fa arithmetic_parameter_bound_3).2
  have curve_point_vanishing_of_fiber_hypotheses : dist ((r D ⊞₂ a) ⊞₂ F) (r A ⊞₂ (a ⊞₂ F)) ≤ d := by
    rw [(indep_dist_and_assoc iA (hr.preserved_under_nonneg_shift A eval_det_mul_det_mem) (hr.eqv.exists_base_coordinates_of_galois_stable_line eval_det_mul_det_mem) fa arithmetic_parameter_bound_3).2]
    refine (dist_add_right_le _ _ _).trans ?_
    have back : (fun ω => D ω + ((x (Z ω)).val : ZMod (p ^ j))) = A := funext fun ω => by simp [hD, h_loc_15028]
    have := hlo D uD (ModularMeasure_3.indep_of_observable_relation finite_configuration_data h_loc_2979)
    beta_reduce at this
    rw [back] at this
    rwa [dist_comm]
  rw [← proj _ h_loc_24666 h_arg_10728, ← proj _ eval_det_mul_det_mem iA, filtration_map_eq_of_mutual_observability (Z' := exi_114 A E) (fun ω ω' h => by
      simp only [exi_114, Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1, h.2], h.2⟩) (fun ω ω' h => by
      simp only [exi_114, Prod.mk.injEq] at h ⊢; exact ⟨by simpa [h.2] using h.1, h.2⟩)]
  refine (dist_filtration_map_le_1 _ _ _).trans ((dist_triangle _ (r (fun ω => D ω + κ (matrix_pair_compatible_1 ω)) ⊞₂ (a ⊞₂ F)) _).trans ?_)
  have h_loc_7735 := (dist_add_right_le _ _ (a ⊞₂ F)).trans c1
  rw [c2] at h_loc_7735 ⊢
  linarith

end w_arith.E.PrimePowerResidues
