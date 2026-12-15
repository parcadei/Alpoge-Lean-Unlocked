import P.AdmissiblePairOfWeightNonpos_M74285
import P.MatrixBoundsOfEntrywiseApprox_M59184

section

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
  obtain ⟨h_arg_7872, h_arg_7400⟩ := ModularMeasure_3.shift (f := fun ω => κ (matrix_pair_compatible_1 ω)) uD finite_configuration_data fun ω ω' h =>
      congrArg κ (h_loc_12232 ω ω' h)
  have wrap : thi_100 (fun ω => A ω + E ω ≠ D ω + κ (matrix_pair_compatible_1 ω)) ≤ 2 * J⁻¹ ^ 3 := by
    have sub : ∀ ω, exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound E)) ω = exists_uniform_adjoint_residual_bound X ω + exists_uniform_adjoint_residual_bound E ω → A ω + E ω = D ω + κ (matrix_pair_compatible_1 ω) :=
        fun ω hw => by
      have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ j)) hw
      simp only [exists_uniform_adjoint_residual_bound, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
      simp only [hD, hκ, h_loc_15028, h_loc_3366, hX]
      rw [show ((valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E) ω).val : ZMod (p ^ j)) =
          ((x (Z ω)).val : ZMod (p ^ j)) + E ω from h2]
      ring
    refine (ModularMeasure_3.event_functional_mono (B := fun ω => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound E)) ω ≠ exists_uniform_adjoint_residual_bound X ω + exists_uniform_adjoint_residual_bound E ω)
      fun ω eva_108 hw => eva_108 (sub ω hw)).trans ?_
    have iX : Indep X (exists_uniform_adjoint_residual_bound E) := ModularMeasure_3.indep_of_observable_relation
        (ModularMeasure_3.indep_of_observable_left h_loc_9411.symm fun ω ω' h => by simp [hX, h])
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
    have le : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log
        (Fintype.card (ZMod (p ^ j)))) ≤
        √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
      gcongr
    have analytic_at_of_local_condition : (0 : ℝ) ≤ l := l.coe_nonneg
    nlinarith [Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)]
  have degree_expression_le_exp := hr.preserved_under_nonneg_shift D uD
  have c2 : r (fun ω => D ω + κ (matrix_pair_compatible_1 ω)) ⊞₂ (a ⊞₂ F) = (r D ⊞₂ a) ⊞₂ F := by
    calc r (fun ω => D ω + κ (matrix_pair_compatible_1 ω)) ⊞₂ (a ⊞₂ F) = r (fun ω => D ω + κ (matrix_pair_compatible_1 ω)) ⊞₂ (F ⊞₂ a) := by
          rw [binary_sum_comm a F]
      _ = (r (fun ω => D ω + κ (matrix_pair_compatible_1 ω)) ⊞₂ F) ⊞₂ a :=
          (indep_dist_and_assoc h_arg_7400 (hr.preserved_under_nonneg_shift _ h_arg_7872) (hr.eqv.exists_base_coordinates_of_galois_stable_line h_arg_7872) arithmetic_parameter_bound_3 fa).2
      _ = (r D ⊞₂ F) ⊞₂ a := by rw [hF, independent_shift_identity hr.eqv hle uD
                                  (ModularMeasure_3.indep_of_observable_relation finite_configuration_data h_loc_12232) κ]
      _ = r D ⊞₂ (a ⊞₂ F) := by rw [← (indep_dist_and_assoc finite_configuration_data degree_expression_le_exp (hr.eqv.exists_base_coordinates_of_galois_stable_line uD) arithmetic_parameter_bound_3 fa).2, binary_sum_comm F a]
      _ = (r D ⊞₂ a) ⊞₂ F := (indep_dist_and_assoc finite_configuration_data degree_expression_le_exp (hr.eqv.exists_base_coordinates_of_galois_stable_line uD) fa arithmetic_parameter_bound_3).2
  have curve_point_vanishing_of_fiber_hypotheses : dist ((r D ⊞₂ a) ⊞₂ F) (r A ⊞₂ (a ⊞₂ F)) ≤ d := by
    rw [(indep_dist_and_assoc iA (hr.preserved_under_nonneg_shift A eval_det_mul_det_mem) (hr.eqv.exists_base_coordinates_of_galois_stable_line eval_det_mul_det_mem) fa arithmetic_parameter_bound_3).2]
    refine (dist_add_right_le _ _ _).trans ?_
    have back : (fun ω => D ω + ((x (Z ω)).val : ZMod (p ^ j))) = A := funext fun ω => by
      simp [hD, h_loc_15028]
    have := hlo D uD (ModularMeasure_3.indep_of_observable_relation finite_configuration_data h_loc_2979)
    beta_reduce at this
    rw [back] at this
    rwa [dist_comm]
  rw [← proj _ h_loc_24666 h_arg_10728, ← proj _ eval_det_mul_det_mem iA, filtration_map_eq_of_mutual_observability (Z' := exi_114 A E) (fun ω ω' h => by
      simp only [exi_114, Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1, h.2], h.2⟩) (fun ω ω' h => by
      simp only [exi_114, Prod.mk.injEq] at h ⊢; exact ⟨by simpa [h.2] using h.1, h.2⟩)]
  refine (dist_filtration_map_le_1 _ _ _).trans ((dist_triangle _
      (r (fun ω => D ω + κ (matrix_pair_compatible_1 ω)) ⊞₂ (a ⊞₂ F)) _).trans ?_)
  have h_loc_7735 := (dist_add_right_le _ _ (a ⊞₂ F)).trans c1
  rw [c2] at h_loc_7735 ⊢
  linarith

end w_arith.E.PrimePowerResidues

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense]

private theorem valuation_matrix_le_sqrt {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : RankLevelSizeBounds p n l θ R t J)
    (hj : j ≤ n)
    {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) : isi_100 (witt_lift_matrix_condition W E) ≤ t := by
  refine (integral_le_sqrt_log_card equivariant_valuation_assignment valuation_matrix_le_self hE).trans ?_
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have ht : (0 : ℝ) ≤ t := by linarith [hN.exists_uniform_residue_bound.2.1]
  rw [ZMod.card, Nat.cast_pow, Real.log_pow, ← Real.sqrt_sq ht]
  refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp).trans hN.exists_uniform_residue_bound.1)

private theorem siegel_uniformization_disagreement_bound {n j Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ}
    (hN : RankLevelSizeBounds p n l θ R t J)
    (hj : j ≤ n) (hQ : Real.log Q ≤ J) {U U' : characteristic_locus → ZMod (p ^ j) × ZMod Q} (hU : siegel_uniformization_1 U)
    (hU' : siegel_uniformization_1 U')
    (hpr : thi_100 (fun ω => U ω ≠ U' ω) ≤ J⁻¹ ^ 3) : l * dist (witt_lift_matrix_condition W U) (witt_lift_matrix_condition W U') ≤ 1 := by
  obtain ⟨h_loc_576, h4, htJ⟩ := hN.exists_uniform_residue_bound
  have blo_104 : 16 ≤ J := by nlinarith
  have h_loc_16021 : 0 < J := by linarith
  have h_le_4907 : 0 ≤ J⁻¹ ^ 3 := by positivity
  have hτ : J⁻¹ ^ 3 ≤ 1 / 16 := by
    have : J⁻¹ ≤ 1 / 16 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) blo_104
    calc J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one (by positivity) (this.trans (by norm_num)) (by norm_num)
      _ ≤ 1 / 16 := this
  have mab_100 := estimate_of_small_disagreement (x := witt_lift_matrix_condition W) valuation_assignment_equivariant (ModularMeasure_3.residue_bound_of_divisibility valuation_matrix_le_self) hU hU' hpr (by linarith)
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
        Real.log_mul (by exact_mod_cast pow_ne_zero j (NeZero.ne p)) (by
      exact_mod_cast NeZero.ne Q), Nat.cast_pow, Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by exact_mod_cast hj) hp]
  have exists_uniform_residue_bound : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h_le_4907, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith)
  have root : √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log
      (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left card h_le_4907])
  have exists_uniform_approximation_exponent := hN.exists_uniform_approximation_exponent
  have hl : (0 : ℝ) ≤ l := l.coe_nonneg
  have hs := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  calc (l : ℝ) * dist (witt_lift_matrix_condition W U) (witt_lift_matrix_condition W U') ≤
        l * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
        refine mul_le_mul_of_nonneg_left (mab_100.trans ?_) hl
        simp only [NNReal.coe_one, mul_zero, zero_add, mul_one]
        linarith
    _ ≤ 1 := by nlinarith

private theorem filtration_estimate_of_indep {j : ℕ} {Δ Γ : Type} {q : ReductionCompatible W j} (hq : EquivariantFiltrationAssignment q) (l : ℝ≥0)
    {A B : characteristic_locus → ZMod (p ^ j)}
    {K : characteristic_locus → Δ} {V : characteristic_locus → Γ} (hAB : siegel_uniformization_1 (exi_114 A B)) (hK : Indep (exi_114 A B) K) (hV : observable_relation V K)
    {a : W.M.F}
    (ha : bou_100 K a) : (q B ⊞₂ l • witt_lift_matrix_condition W (fun ω => A ω + B ω)) ⊞₂ (a ⊞₂ l • witt_lift_matrix_condition W V) =
      (q B ⊞₂ a) ⊞₂ l • witt_lift_matrix_condition W (exi_114 (fun ω => A ω + B ω) V) := by
  obtain ⟨eval_det_mul_det_mem, h_loc_23199, h_loc_19567⟩ := uniform_pair_iff.1 hAB
  obtain ⟨uS, coefficient_ring_hom_1⟩ := ModularMeasure_3.shift eval_det_mul_det_mem h_loc_19567 (ModularMeasure_3.random_variable_relation_refl B)
  have hK' : Indep (exi_114 (fun ω => A ω + B ω) B) K := hK.mono (by analytic_polynomial_condition_holds_2) (ModularMeasure_3.random_variable_relation_refl K)
  have h_loc_5738 : Loc V := hK.2.1.smooth_curve_pair_function hV
  rw [binary_sum_comm (q B) (l • witt_lift_matrix_condition W _), binary_sum_comm a (l • witt_lift_matrix_condition W V),
    independent_parameter_bound coefficient_ring_hom_1 hK' ((mem_polar_cone_of_local uS.1).smul l) (bounded_and_zero_smul (bounded_parameter_set_of_loc uS.1) l) (hq.preserved_under_nonneg_shift B h_loc_23199) (hq.eqv.exists_base_coordinates_of_galois_stable_line h_loc_23199)
      (bounded_and_zero_smul ((bounded_parameter_set_of_loc h_loc_5738).mono hV) l) ha, ← smul_metric_cone_box,
          ← (independent_sum_and_orthogonality (hK'.mono (ModularMeasure_3.observable_relation_prime_power_zero_one _ _) hV)).1]

theorem modular_reduction_condition_holds : modular_reduction_condition_8 := by
  intro p _ _ W _ n j Q _ Δ l θ R ρ t J m d ν Z x a Y q hN hj hS hY hq hρ module_condition_of_extension hm hH hν
  have int_109 : Loc Z := hS.loc
  obtain ⟨E, successor_subspace, h_loc_17204⟩ := exists_independent_subset_rank_bound (ZMod (p ^ j)) int_109
  obtain ⟨U, weight_sequence_element_2, iU⟩ := exists_independent_subset_rank_bound (ZMod (p ^ j) × ZMod (p ^ j)) (successor_subspace.1.exi_114 int_109)
  obtain ⟨A, B, rfl⟩ : ∃ A B : characteristic_locus → ZMod (p ^ j), U = exi_114 A B :=
      ⟨fun ω => (U ω).1, fun ω => (U ω).2, rfl⟩
  obtain ⟨eval_det_mul_det_mem, h_loc_23199, h_loc_19567⟩ := uniform_pair_iff.1 weight_sequence_element_2
  obtain ⟨theta_coefficient_1, h_arg_735⟩ := ModularMeasure_3.shift eval_det_mul_det_mem h_loc_19567 (ModularMeasure_3.random_variable_relation_refl B)
  obtain ⟨h_loc_9407, h_arg_12467⟩ := iU.indep_pair_reassoc h_loc_17204
  have h_loc_22291 : Indep (exi_114 A B) Z := iU.mono (ModularMeasure_3.random_variable_relation_refl _) (ModularMeasure_3.coordinate_pair_relation E Z)
  obtain ⟨mat_105, h_loc_19442⟩ := ModularMeasure_3.shift (f := A) successor_subspace h_arg_12467 (by analytic_polynomial_condition_holds_2)
  have h_loc_24543 : Indep (exi_114 A B) (exi_114 Z fun ω => E ω + A ω) :=
    (h_loc_19442.indep_pair_reassoc h_loc_22291).2.mono (ModularMeasure_3.random_variable_relation_refl _) (by analytic_polynomial_condition_holds_2)
  have h_loc_5673 : Indep (exi_114 A B) (exi_114 Z E) := iU.mono (ModularMeasure_3.random_variable_relation_refl _) (by analytic_polynomial_condition_holds_2)
  have h_loc_17213 : Indep (fun ω => E ω + A ω) Z :=
      h_loc_19442.mono (ModularMeasure_3.random_variable_relation_refl _) (ModularMeasure_3.coordinate_pair_relation _ _)
  have h_loc_6064 : siegel_uniformization_1 (exi_114 E A) :=
    uniform_pair_iff.2 ⟨successor_subspace, eval_det_mul_det_mem, (iU.mono (ModularMeasure_3.observable_relation_prime_power_zero_one A B) (ModularMeasure_3.observable_relation_prime_power_zero_one E Z)).symm⟩
  have h_loc_17569 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : (0 : ℝ) ≤ t := by linarith [hN.exists_uniform_residue_bound.2.1]
  set indexed_univariate_polynomial := q B ⊞₂ l • witt_lift_matrix_condition W (fun ω => A ω + B ω)
  have fx : bou_100 (exi_114 A B) indexed_univariate_polynomial :=
    exists_uniform_witt_bound_1 ((hq.eqv.exists_base_coordinates_of_galois_stable_line h_loc_23199).mono (ModularMeasure_3.coordinate_pair_relation _ _))
        (bounded_and_zero_smul ((bounded_parameter_set_of_loc theta_coefficient_1.1).mono (by analytic_polynomial_condition_holds_2)) l)
  have mem_succ_of_bounded_iteration : mem_polar_cone_1 indexed_univariate_polynomial :=
    (indep_sum_polar_properties h_arg_735.symm (hq.preserved_under_nonneg_shift B h_loc_23199) (hq.eqv.exists_base_coordinates_of_galois_stable_line h_loc_23199) (bounded_and_zero_smul (bounded_parameter_set_of_loc theta_coefficient_1.1) l)).2
        ((mem_polar_cone_of_local theta_coefficient_1.1).smul l)
  have hD : isi_100 indexed_univariate_polynomial ≤ 3 * ρ * l * t := by
    have h₁ := module_condition_of_extension B h_loc_23199
    have h₂ := valuation_matrix_le_sqrt (W := W) hN hj theta_coefficient_1
    have hl : (0 : ℝ) ≤ l := l.coe_nonneg
    refine (uniformization_weighted_bound _ _).trans ?_
    rw [gauss_valuation_smul]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hl, mul_le_mul_of_nonneg_right h_loc_17569 (mul_nonneg hl ht)]
  have mul_idempotent_both : bounded_multiplier_of_cell_bounds W l q A = filtration_level_condition_bounded_filtration_map A indexed_univariate_polynomial := equivariant_transport_eq hq.eqv l weight_sequence_element_2
  have key : ∀ {E' : characteristic_locus → ZMod (p ^ j)}, siegel_uniformization_1 E' → Indep E' Z → Indep (exi_114 A B) (exi_114 Z E') →
      dist (filtration_level_condition_bounded_filtration_map (exi_114 A E') (indexed_univariate_polynomial ⊞₂ (a ⊞₂ l • witt_lift_matrix_condition W (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E'))))) (bounded_multiplier_of_cell_bounds W l q A ⊞₂ Y E') ≤
        √(6 * ρ * l * t * ν) := by
    intro E' u' i' h'
    have definable_iterate_growth_bounds : observable_relation (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E')) (exi_114 Z E') := by analytic_polynomial_condition_holds_2
    have hy : bou_100 (exi_114 Z E') (a ⊞₂ l • witt_lift_matrix_condition W (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E'))) :=
      exists_uniform_witt_bound_1 (hS.fix.mono (ModularMeasure_3.observable_relation_prime_power_zero_one _ _))
          (bounded_and_zero_smul ((bounded_parameter_set_of_loc ((int_109.exi_114 u'.1).smooth_curve_pair_function definable_iterate_growth_bounds)).mono definable_iterate_growth_bounds) l)
    have ye : Y E' = filtration_level_condition_bounded_filtration_map E' (a ⊞₂ l • witt_lift_matrix_condition W (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E'))) := by
      rw [hY.2 E' u' i', scaled_integer_observable, filtration_map_eq_of_mutual_observability (fun ω ω' e => by simp [exists_uniform_adjoint_residual_bound, e])
          (ModularMeasure_3.observable_residual_right E')]
    have := ModularMeasure_3.independent_bounded_parameters h' (ModularMeasure_3.observable_relation_prime_power_zero_one A B)
        (ModularMeasure_3.coordinate_pair_relation Z E') fx hy mem_succ_of_bounded_iteration (D := 3 * ρ * l * t) (ν := ν)
      (by rw [← mul_idempotent_both]; exact hm.preserved_under_nonneg_shift A eval_det_mul_det_mem) hD (by rw [← ye]; exact hν E' u')
    rwa [← mul_idempotent_both, ← ye, show 2 * (3 * (ρ : ℝ) * l * t) * ν = 6 * ρ * l * t * ν by ring] at this
  let S : (ZMod (p ^ j) × ZMod (p ^ j)) × ZMod (p ^ j) → ℤ := fun v =>
    ((v.1.1 + v.1.2).val : ℤ) + (v.2.val : ℤ) - ((v.2 + v.1.1).val : ℤ)
  have h_loc_22687 : ∀ ω, |(S ((exi_114 (exi_114 A B) E) ω) : ℝ)| ≤ m := fun ω => by
    have h₁ := ModularMeasure_3.residual_bound_le_modulus (fun ω => A ω + B ω) ω
    have h₂ := ModularMeasure_3.residual_bound_le_modulus E ω
    have h₃ := ModularMeasure_3.residual_bound_le_modulus (fun ω => E ω + A ω) ω
    have h₄ := ModularMeasure_3.residual_bound_nonneg (fun ω => A ω + B ω) ω
    have h₅ := ModularMeasure_3.residual_bound_nonneg E ω
    have h₆ := ModularMeasure_3.residual_bound_nonneg (fun ω => E ω + A ω) ω
    have e : (S ((exi_114 (exi_114 A B) E) ω) : ℝ) =
        exists_uniform_adjoint_residual_bound (fun ω => A ω + B ω) ω + exists_uniform_adjoint_residual_bound E ω - exists_uniform_adjoint_residual_bound (fun ω => E ω + A ω) ω := by
      simp [S, exi_114, exists_uniform_adjoint_residual_bound]
    have hm' := hS.size.1
    push_cast at h₁ h₂ h₃
    rw [e, abs_le]
    constructor <;> linarith
  have hrs : derivation_residue_set (p ^ j) (S ∘ (exi_114 (exi_114 A B) E)) = B := funext fun ω => by
    simp only [derivation_residue_set, S, Function.comp_apply]
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]
    ring
  obtain ⟨g, ⟨coordinate_valuation_data, coordinate_variable⟩, g_of_lefschetz_and_symmetric_operators⟩ := hH (exi_114 (exi_114 A B) E) S h_loc_9407 h_loc_22687 (by rw [hrs]; exact h_loc_23199)
  rw [hrs] at g_of_lefschetz_and_symmetric_operators
  have h_loc_21524 : ∀ {Γ' : Type} {V : characteristic_locus → Γ'}, observable_relation V (exi_114 (exi_114 A B) E) → prime_power_lift_condition_reindex g V = V :=
      fun hV => reindex_eq_of_observable coordinate_valuation_data hV
  have eventually_eq_chart_transition : prime_power_lift_condition_reindex g A = A := h_loc_21524 (by analytic_polynomial_condition_holds_2)
  have chart_repr_eventually_eq_comp : prime_power_lift_condition_reindex g B = B := h_loc_21524 (by analytic_polynomial_condition_holds_2)
  have pow_mul_pow_mem : prime_power_lift_condition_reindex g E = E := h_loc_21524 (by analytic_polynomial_condition_holds_2)
  have h_loc_24865 : Indep (x ∘ Z) (exi_114 (exi_114 A B) E) :=
      h_loc_9407.symm.mono (fun ω ω' e => by simp [e]) (ModularMeasure_3.random_variable_relation_refl _)
  obtain ⟨u₁, i₁⟩ := ModularMeasure_3.uniform_indep_shift_of_observable (V := exists_uniform_adjoint_residual_bound fun ω => E ω + A ω) hS.eventually_norm_sub_fderiv_le_second_variable h_loc_24865 (by analytic_polynomial_condition_holds_2)
  obtain ⟨u₃, i₃⟩ :=
    ModularMeasure_3.uniform_indep_shift_of_observable (V := fun ω => S ((exi_114 (exi_114 A B) E) ω) + exists_uniform_adjoint_residual_bound (fun ω => E ω + A ω) ω)
        hS.eventually_norm_sub_fderiv_le_second_variable h_loc_24865 (by analytic_polynomial_condition_holds_2)
  have hC : observable_relation (fun ω => A ω + B ω) (exi_114 (exi_114 A B) E) := by analytic_polynomial_condition_holds_2
  have h_loc_12796 : siegel_uniformization_1 (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound fun ω => E ω + A ω))) :=
    uniform_pair_iff.2 ⟨theta_coefficient_1, u₁, (i₁.mono (ModularMeasure_3.random_variable_relation_refl _) hC).symm⟩
  have h_loc_6913 : siegel_uniformization_1 (exi_114 (fun ω => A ω + B ω)
      (valuation_of_directional_difference (x ∘ Z) fun ω => S ((exi_114 (exi_114 A B) E) ω) + exists_uniform_adjoint_residual_bound (fun ω => E ω + A ω) ω)) :=
    uniform_pair_iff.2 ⟨theta_coefficient_1, u₃, (i₃.mono (ModularMeasure_3.random_variable_relation_refl _) hC).symm⟩
  have hg₁ : prime_power_lift_condition_reindex g (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound fun ω => E ω + A ω))) =
      exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (prime_power_lift_condition_reindex g (x ∘ Z)) (exists_uniform_adjoint_residual_bound fun ω => E ω + A ω)) := by
    show exi_114 (fun ω => prime_power_lift_condition_reindex g A ω + prime_power_lift_condition_reindex g B ω)
        (valuation_of_directional_difference (prime_power_lift_condition_reindex g (x ∘ Z)) (exists_uniform_adjoint_residual_bound fun ω => prime_power_lift_condition_reindex g E ω + prime_power_lift_condition_reindex g A ω)) = _
    rw [eventually_eq_chart_transition, chart_repr_eventually_eq_comp, pow_mul_pow_mem]
  have nonproportional_of_distinct_unit_residues : (l : ℝ) * dist (witt_lift_matrix_condition W (prime_power_lift_condition_reindex g
      (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound fun ω => E ω + A ω)))))
      (witt_lift_matrix_condition W (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) fun ω =>
               S ((exi_114 (exi_114 A B) E) ω) + exists_uniform_adjoint_residual_bound (fun ω => E ω + A ω) ω))) ≤ 1 := by
    refine siegel_uniformization_disagreement_bound hN hj hS.size.2.2 (h_loc_12796.prime_power_lift_condition_reindex g) h_loc_6913 ?_
    rw [hg₁]
    refine (ModularMeasure_3.event_functional_mono fun ω eva_108 e => eva_108 (Prod.ext rfl ?_)).trans coordinate_variable
    show prime_power_lift_condition_reindex g (x ∘ Z) ω + _ = (x ∘ Z) ω + _
    rw [e]
    simp only [valuation_of_directional_difference, Function.comp_apply]
    push_cast
    ring
  have hV₃ : ∀ ω, valuation_of_directional_difference (x ∘ Z) (fun ω => S ((exi_114 (exi_114 A B) E) ω) + exists_uniform_adjoint_residual_bound (fun ω => E ω + A ω) ω) ω =
      valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E) ω + (((A ω + B ω).val : ℤ) : ZMod Q) := fun ω => by
    simp only [valuation_of_directional_difference, S, exi_114, exists_uniform_adjoint_residual_bound]
    push_cast
    ring
  have upper_half_plane_twist : witt_lift_matrix_condition W (exi_114 (fun ω => A ω + B ω)
      (valuation_of_directional_difference (x ∘ Z) fun ω => S ((exi_114 (exi_114 A B) E) ω) + exists_uniform_adjoint_residual_bound (fun ω => E ω + A ω) ω)) =
      witt_lift_matrix_condition W (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E))) := by
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' e => ?_) (fun ω ω' e => ?_)
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₂ : valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E) ω = valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E) ω' := congrArg Prod.snd e
      exact Prod.ext e₁ (by
        show valuation_of_directional_difference (x ∘ Z) (fun ω => S (exi_114 (exi_114 A B) E ω) + exists_uniform_adjoint_residual_bound (fun ω => E ω + A ω) ω) ω =
          valuation_of_directional_difference (x ∘ Z) (fun ω => S (exi_114 (exi_114 A B) E ω) + exists_uniform_adjoint_residual_bound (fun ω => E ω + A ω) ω) ω'
        rw [hV₃, hV₃, e₂, e₁])
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₃ : valuation_of_directional_difference (x ∘ Z) (fun ω => S ((exi_114 (exi_114 A B) E) ω) + exists_uniform_adjoint_residual_bound (fun ω => E ω + A ω) ω) ω =
          valuation_of_directional_difference (x ∘ Z) (fun ω => S ((exi_114 (exi_114 A B) E) ω) + exists_uniform_adjoint_residual_bound (fun ω => E ω + A ω) ω) ω' :=
                   congrArg Prod.snd e
      rw [hV₃, hV₃, e₁] at e₃
      exact Prod.ext e₁ (add_right_cancel e₃)
  have exists_simultaneous_valuation_decomposition : g • ((q B ⊞₂ a) ⊞₂ l • witt_lift_matrix_condition W (exi_114 (fun ω => A ω + B ω)
      (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound fun ω => E ω + A ω)))) =
      (q B ⊞₂ g • a) ⊞₂ l • witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (exi_114 (fun ω => A ω + B ω)
          (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound fun ω => E ω + A ω)))) := by
    rw [smul_box_add, smul_box_add, (hq.eqv.exists_base_coordinates_of_galois_stable_line h_loc_23199) g chart_repr_eventually_eq_comp, smul_comm, smul_local_observable g h_loc_12796.1]
  have move : dist (g • ((q B ⊞₂ a) ⊞₂ l • witt_lift_matrix_condition W
      (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound fun ω => E ω + A ω)))))
      ((q B ⊞₂ a) ⊞₂ l • witt_lift_matrix_condition W (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E)))) ≤ d + 1 := by
    rw [exists_simultaneous_valuation_decomposition, ← upper_half_plane_twist]
    refine (dist_translate_scaled_sum _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [binary_sum_comm (q B), binary_sum_comm (q B)]
      exact g_of_lefschetz_and_symmetric_operators
    · rw [MetricCone.dist_smul_smul]
      exact nonproportional_of_distinct_unit_residues
  have k₁ := key mat_105 h_loc_17213 h_loc_24543
  have k₂ := key successor_subspace h_loc_17204 h_loc_5673
  rw [filtration_estimate_of_indep hq l weight_sequence_element_2 h_loc_24543 (by analytic_polynomial_condition_holds_2) (hS.fix.mono (ModularMeasure_3.observable_relation_prime_power_zero_one _ _)),
    filtration_map_eq_of_mutual_observability (Z' := exi_114 A E) (fun ω ω' e => by
      simp only [exi_114, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by simp [e.1, e.2]⟩) (fun ω ω' e => by
      simp only [exi_114, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (by rw [← e.1] at e; exact e.2)⟩)] at k₁
  rw [filtration_estimate_of_indep hq l weight_sequence_element_2 h_loc_5673 (by analytic_polynomial_condition_holds_2) (hS.fix.mono (ModularMeasure_3.observable_relation_prime_power_zero_one _ _))] at k₂
  have automorphism_fixes_generators := bounded_filtration_map_mem (exi_114 A E)
    ((q B ⊞₂ a) ⊞₂ l • witt_lift_matrix_condition W (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound fun ω => E ω + A ω)))) g
        (h_loc_21524 (by analytic_polynomial_condition_holds_2))
  rw [smul_bounded_filtration_map, h_loc_21524 (by analytic_polynomial_condition_holds_2)] at automorphism_fixes_generators
  have mid := (dist_filtration_map_le_1 (exi_114 A E) _ _).trans move
  rw [automorphism_fixes_generators] at mid
  refine equivariant_bound_of_indep hY.1 (equiv_bounded_multiplier hq.eqv l) h_loc_6064 ?_
  rw [binary_sum_comm (Y _), binary_sum_comm (Y E)]
  rw [dist_comm] at k₁
  linarith [dist_triangle4 (bounded_multiplier_of_cell_bounds W l q A ⊞₂ Y fun ω => E ω + A ω)
    (filtration_level_condition_bounded_filtration_map (exi_114 A E) ((q B ⊞₂ a) ⊞₂ l • witt_lift_matrix_condition W
        (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound fun ω => E ω + A ω)))))
    (filtration_level_condition_bounded_filtration_map (exi_114 A E) ((q B ⊞₂ a) ⊞₂ l • witt_lift_matrix_condition W (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E)))))
    (bounded_multiplier_of_cell_bounds W l q A ⊞₂ Y E)]

end w_arith.E.PrimePowerResidues

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

namespace prime_reduction_condition

theorem exists_independent_siegel_extension {N n : ℕ} [NeZero N] {Δ : Type} {E : characteristic_locus → Fin n → ZMod N} {Z : characteristic_locus → Δ}
    (hE : siegel_uniformization_1 E)
    (hi : Indep E Z) : ∃ E' : characteristic_locus → Fin (n + 1) → ZMod N, siegel_uniformization_1 E' ∧ Indep E' Z ∧
      ∀ ω (a : Fin n), E' ω a.castSucc = E ω a := by
  obtain ⟨F, hF, hFi⟩ := exists_independent_subset_rank_bound (ZMod N) (hE.1.exi_114 hi.2.1)
  have hFE : Indep F E := hFi.mono (FiniteMeasureModels.random_variable_relation_refl F) (FiniteMeasureModels.observable_relation_prime_power_zero_one E Z)
  have hu : siegel_uniformization_1 (exi_114 E F) := uniform_pair_iff.2 ⟨hE, hF, hFE.symm⟩
  have hEF : Indep (exi_114 E F) Z := (hFi.indep_pair_reassoc hi).1.mono
    (fun ω ω' h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (FiniteMeasureModels.random_variable_relation_refl Z)
  let e : (Fin n → ZMod N) × ZMod N ≃ (Fin (n + 1) → ZMod N) :=
    { toFun := fun x => Fin.snoc (α := fun _ => ZMod N) x.1 x.2
      invFun := fun f => (Fin.init f, f (Fin.last n))
      left_inv := fun x => by simp
      right_inv := fun f => by simp }
  refine ⟨fun ω => e (exi_114 E F ω), FiniteMeasureModels.siegel_uniformization_comp_equiv hu e,
    hEF.mono (fun ω ω' h => congrArg e h) (FiniteMeasureModels.random_variable_relation_refl Z), fun ω a => ?_⟩
  simp [e, exi_114]

end prime_reduction_condition

theorem prime_reduction_of_average_and_congruence (h_arg_4353 : residue_average_dist_bound) (h_arg_2013 : admissible_pair_prime_congruence_condition) : prime_reduction_condition := by
  intro p _ _ W _ n k l θ R t J η δ D L q _ c I u i v hN hP hq rat_norm_inv_two_le_one hη hI hu hA hk hlk wed_100 hinj
  have hsub : (c.box i).I ⊆ I := by
    intro x hx
    simp only [Box.I, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [(c.level_seven_fiber_relations i).1]
      exact hI i (by omega)
    · rw [(c.level_seven_fiber_relations i).2]
      exact hI (i + 1) (by omega)
  have label : ∀ a, bou_100 (fin_110 I) ((c.box i).g (v a) • u) := fun a =>
    (hu.smul _).mono fun ω ω' e => ((((c.box i).exists_polynomial_lift_with_support (v a)).mono hsub).exi_104).2 ω ω' e
  have h_loc_21733 : Function.Injective fun a => ((v a : ℤ) : ZMod p) :=
      fun a b h => hinj (by simpa using h)
  have h_le_8713 : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    h_loc_21733 ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
            (by simpa only [map_intCast] using h))
  refine ⟨bounded_and_zero_smul (bounded_interpolate_at_int h_le_8713 label 0) _, fun E hE hi => ?_⟩
  obtain ⟨E', hle_121, hi', h_arg_1529⟩ := prime_reduction_condition.exists_independent_siegel_extension hE hi
  have hf : observable_relation (fun ω (a : Fin (n + 1)) => derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X a)) ω) (fin_110 I) :=
      fun ω ω' e => funext fun a => by
    have h := congrFun e ⟨c.name a, hI a (Nat.lt_succ_iff.1 a.2)⟩
    simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound, ProjectiveKobayashiChain.X, exists_geometric_bound_of_generators, fin_110] at h ⊢
    rw [h]
  have h_loc_129 : siegel_uniformization_1 (fun ω a => E' ω a + derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X a)) ω) :=
      (ModularMeasure_3.shift hle_121 hi' hf).1
  have hi'' : Indep (fun ω a => E' ω a + derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X a)) ω) (fin_110 I) :=
      (ModularMeasure_3.shift hle_121 hi' hf).2
  have s0 : admissible_pair_of_weight_nonpos E' i 0 = E := by
    funext ω a
    simp [admissible_pair_of_weight_nonpos, h_arg_1529]
  have h_loc_22890 : admissible_pair_of_weight_nonpos (fun ω a => E' ω a + derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X a)) ω) i 0 =
      fun ω a => E ω a + derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X a)) ω := by
    funext ω a
    simp [admissible_pair_of_weight_nonpos, h_arg_1529]
  have ht : 0 < t := by linarith [hN.exists_uniform_residue_bound.2.1]
  have one := h_arg_4353 L (c := fun a => (v a : ℤ))
      (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    h_loc_21733 hle_121 hi' label
  have two := h_arg_4353 L (c := fun a => (v a : ℤ))
      (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    h_loc_21733 h_loc_129 hi'' label
  rw [s0] at one
  rw [h_loc_22890] at two
  have exists_eval_growth_lipschitz := dist_interpolate_int_le_sum p h_le_8713
    (fun a => truncated_geometric_transform L n (admissible_pair_of_weight_nonpos (fun ω a => E' ω a + derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X a)) ω) i (v a)) ⊞₂
        (c.box i).g (v a) • u)
    (fun a => truncated_geometric_transform L n (admissible_pair_of_weight_nonpos E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0
  have sum := Finset.sum_le_card_nsmul Finset.univ _ (δ + 1 / 2) fun a _ =>
    h_arg_2013 L c i (v a) hN hP hq rat_norm_inv_two_le_one hI hu hA (wed_100 a) hle_121 hi'
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have mid : dist ((k : ℝ≥0)⁻¹ • int_109 p (fun a => (v a : ℤ)) (fun a =>
        truncated_geometric_transform L n (admissible_pair_of_weight_nonpos (fun ω a => E' ω a + derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g
            (v a) • u) 0)
      ((k : ℝ≥0)⁻¹ • int_109 p (fun a => (v a : ℤ)) (fun a =>
        truncated_geometric_transform L n (admissible_pair_of_weight_nonpos E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0) ≤ δ + 1 / 2 := by
    rw [MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ matrix_comparison_of_local_data]
    exact exists_eval_growth_lipschitz.trans sum
  have h2t : 2 / t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ ht (by norm_num)]
    linarith [hN.exists_uniform_residue_bound.2.1]
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ 2 / t + (δ + 1 / 2) + 2 / t := add_le_add
        (add_le_add (by rw [dist_comm]; exact two) mid) one
    _ ≤ δ + 2 := by linarith

end w_arith.E.PrimePowerResidues

end

end
