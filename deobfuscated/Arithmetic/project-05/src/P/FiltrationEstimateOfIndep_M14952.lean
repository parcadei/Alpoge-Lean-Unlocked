import P.AdmissiblePairOfWeightNonpos_M74285
import P.MatrixBoundsOfEntrywiseApprox_M59184

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense]

private theorem valuation_matrix_le_sqrt {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : RankLevelSizeBounds p n l θ R t J) (hj : j ≤ n)
    {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) : isi_100 (witt_lift_matrix_condition W E) ≤ t := by
  refine (integral_le_sqrt_log_card equivariant_valuation_assignment valuation_matrix_le_self hE).trans ?_
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have ht : (0 : ℝ) ≤ t := by linarith [hN.exists_uniform_residue_bound.2.1]
  rw [ZMod.card, Nat.cast_pow, Real.log_pow, ← Real.sqrt_sq ht]
  refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp).trans hN.exists_uniform_residue_bound.1)

private theorem siegel_uniformization_disagreement_bound {n j Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : RankLevelSizeBounds p n l θ R t J)
    (hj : j ≤ n) (hQ : Real.log Q ≤ J) {U U' : characteristic_locus → ZMod (p ^ j) × ZMod Q} (hU : siegel_uniformization_1 U) (hU' : siegel_uniformization_1 U')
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
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (by exact_mod_cast pow_ne_zero j (NeZero.ne p)) (by
      exact_mod_cast NeZero.ne Q), Nat.cast_pow, Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by exact_mod_cast hj) hp]
  have exists_uniform_residue_bound : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h_le_4907, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have root : √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left card h_le_4907])
  have exists_uniform_approximation_exponent := hN.exists_uniform_approximation_exponent
  have hl : (0 : ℝ) ≤ l := l.coe_nonneg
  have hs := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  calc (l : ℝ) * dist (witt_lift_matrix_condition W U) (witt_lift_matrix_condition W U') ≤ l * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
        refine mul_le_mul_of_nonneg_left (mab_100.trans ?_) hl
        simp only [NNReal.coe_one, mul_zero, zero_add, mul_one]
        linarith
    _ ≤ 1 := by nlinarith

private theorem filtration_estimate_of_indep {j : ℕ} {Δ Γ : Type} {q : ReductionCompatible W j} (hq : EquivariantFiltrationAssignment q) (l : ℝ≥0) {A B : characteristic_locus → ZMod (p ^ j)}
    {K : characteristic_locus → Δ} {V : characteristic_locus → Γ} (hAB : siegel_uniformization_1 (exi_114 A B)) (hK : Indep (exi_114 A B) K) (hV : observable_relation V K) {a : W.M.F}
    (ha : bou_100 K a) : (q B ⊞₂ l • witt_lift_matrix_condition W (fun ω => A ω + B ω)) ⊞₂ (a ⊞₂ l • witt_lift_matrix_condition W V) =
      (q B ⊞₂ a) ⊞₂ l • witt_lift_matrix_condition W (exi_114 (fun ω => A ω + B ω) V) := by
  obtain ⟨eval_det_mul_det_mem, h_loc_23199, h_loc_19567⟩ := uniform_pair_iff.1 hAB
  obtain ⟨uS, coefficient_ring_hom_1⟩ := ModularMeasure_3.shift eval_det_mul_det_mem h_loc_19567 (ModularMeasure_3.random_variable_relation_refl B)
  have hK' : Indep (exi_114 (fun ω => A ω + B ω) B) K := hK.mono (by analytic_polynomial_condition_holds_2) (ModularMeasure_3.random_variable_relation_refl K)
  have h_loc_5738 : Loc V := hK.2.1.smooth_curve_pair_function hV
  rw [binary_sum_comm (q B) (l • witt_lift_matrix_condition W _), binary_sum_comm a (l • witt_lift_matrix_condition W V),
    independent_parameter_bound coefficient_ring_hom_1 hK' ((mem_polar_cone_of_local uS.1).smul l) (bounded_and_zero_smul (bounded_parameter_set_of_loc uS.1) l) (hq.preserved_under_nonneg_shift B h_loc_23199) (hq.eqv.exists_base_coordinates_of_galois_stable_line h_loc_23199)
      (bounded_and_zero_smul ((bounded_parameter_set_of_loc h_loc_5738).mono hV) l) ha, ← smul_metric_cone_box, ← (independent_sum_and_orthogonality (hK'.mono (ModularMeasure_3.observable_relation_prime_power_zero_one _ _) hV)).1]

theorem modular_reduction_condition_holds : modular_reduction_condition_8 := by
  intro p _ _ W _ n j Q _ Δ l θ R ρ t J m d ν Z x a Y q hN hj hS hY hq hρ module_condition_of_extension hm hH hν
  have int_109 : Loc Z := hS.loc
  obtain ⟨E, successor_subspace, h_loc_17204⟩ := exists_independent_subset_rank_bound (ZMod (p ^ j)) int_109
  obtain ⟨U, weight_sequence_element_2, iU⟩ := exists_independent_subset_rank_bound (ZMod (p ^ j) × ZMod (p ^ j)) (successor_subspace.1.exi_114 int_109)
  obtain ⟨A, B, rfl⟩ : ∃ A B : characteristic_locus → ZMod (p ^ j), U = exi_114 A B := ⟨fun ω => (U ω).1, fun ω => (U ω).2, rfl⟩
  obtain ⟨eval_det_mul_det_mem, h_loc_23199, h_loc_19567⟩ := uniform_pair_iff.1 weight_sequence_element_2
  obtain ⟨theta_coefficient_1, h_arg_735⟩ := ModularMeasure_3.shift eval_det_mul_det_mem h_loc_19567 (ModularMeasure_3.random_variable_relation_refl B)
  obtain ⟨h_loc_9407, h_arg_12467⟩ := iU.indep_pair_reassoc h_loc_17204
  have h_loc_22291 : Indep (exi_114 A B) Z := iU.mono (ModularMeasure_3.random_variable_relation_refl _) (ModularMeasure_3.coordinate_pair_relation E Z)
  obtain ⟨mat_105, h_loc_19442⟩ := ModularMeasure_3.shift (f := A) successor_subspace h_arg_12467 (by analytic_polynomial_condition_holds_2)
  have h_loc_24543 : Indep (exi_114 A B) (exi_114 Z fun ω => E ω + A ω) :=
    (h_loc_19442.indep_pair_reassoc h_loc_22291).2.mono (ModularMeasure_3.random_variable_relation_refl _) (by analytic_polynomial_condition_holds_2)
  have h_loc_5673 : Indep (exi_114 A B) (exi_114 Z E) := iU.mono (ModularMeasure_3.random_variable_relation_refl _) (by analytic_polynomial_condition_holds_2)
  have h_loc_17213 : Indep (fun ω => E ω + A ω) Z := h_loc_19442.mono (ModularMeasure_3.random_variable_relation_refl _) (ModularMeasure_3.coordinate_pair_relation _ _)
  have h_loc_6064 : siegel_uniformization_1 (exi_114 E A) :=
    uniform_pair_iff.2 ⟨successor_subspace, eval_det_mul_det_mem, (iU.mono (ModularMeasure_3.observable_relation_prime_power_zero_one A B) (ModularMeasure_3.observable_relation_prime_power_zero_one E Z)).symm⟩
  have h_loc_17569 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : (0 : ℝ) ≤ t := by linarith [hN.exists_uniform_residue_bound.2.1]
  set indexed_univariate_polynomial := q B ⊞₂ l • witt_lift_matrix_condition W (fun ω => A ω + B ω)
  have fx : bou_100 (exi_114 A B) indexed_univariate_polynomial :=
    exists_uniform_witt_bound_1 ((hq.eqv.exists_base_coordinates_of_galois_stable_line h_loc_23199).mono (ModularMeasure_3.coordinate_pair_relation _ _)) (bounded_and_zero_smul ((bounded_parameter_set_of_loc theta_coefficient_1.1).mono (by analytic_polynomial_condition_holds_2)) l)
  have mem_succ_of_bounded_iteration : mem_polar_cone_1 indexed_univariate_polynomial :=
    (indep_sum_polar_properties h_arg_735.symm (hq.preserved_under_nonneg_shift B h_loc_23199) (hq.eqv.exists_base_coordinates_of_galois_stable_line h_loc_23199) (bounded_and_zero_smul (bounded_parameter_set_of_loc theta_coefficient_1.1) l)).2 ((mem_polar_cone_of_local theta_coefficient_1.1).smul l)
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
      exists_uniform_witt_bound_1 (hS.fix.mono (ModularMeasure_3.observable_relation_prime_power_zero_one _ _)) (bounded_and_zero_smul ((bounded_parameter_set_of_loc ((int_109.exi_114 u'.1).smooth_curve_pair_function definable_iterate_growth_bounds)).mono definable_iterate_growth_bounds) l)
    have ye : Y E' = filtration_level_condition_bounded_filtration_map E' (a ⊞₂ l • witt_lift_matrix_condition W (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E'))) := by
      rw [hY.2 E' u' i', scaled_integer_observable, filtration_map_eq_of_mutual_observability (fun ω ω' e => by simp [exists_uniform_adjoint_residual_bound, e]) (ModularMeasure_3.observable_residual_right E')]
    have := ModularMeasure_3.independent_bounded_parameters h' (ModularMeasure_3.observable_relation_prime_power_zero_one A B) (ModularMeasure_3.coordinate_pair_relation Z E') fx hy mem_succ_of_bounded_iteration (D := 3 * ρ * l * t) (ν := ν)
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
    have e : (S ((exi_114 (exi_114 A B) E) ω) : ℝ) = exists_uniform_adjoint_residual_bound (fun ω => A ω + B ω) ω + exists_uniform_adjoint_residual_bound E ω - exists_uniform_adjoint_residual_bound (fun ω => E ω + A ω) ω := by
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
  have h_loc_21524 : ∀ {Γ' : Type} {V : characteristic_locus → Γ'}, observable_relation V (exi_114 (exi_114 A B) E) → prime_power_lift_condition_reindex g V = V := fun hV => reindex_eq_of_observable coordinate_valuation_data hV
  have eventually_eq_chart_transition : prime_power_lift_condition_reindex g A = A := h_loc_21524 (by analytic_polynomial_condition_holds_2)
  have chart_repr_eventually_eq_comp : prime_power_lift_condition_reindex g B = B := h_loc_21524 (by analytic_polynomial_condition_holds_2)
  have pow_mul_pow_mem : prime_power_lift_condition_reindex g E = E := h_loc_21524 (by analytic_polynomial_condition_holds_2)
  have h_loc_24865 : Indep (x ∘ Z) (exi_114 (exi_114 A B) E) := h_loc_9407.symm.mono (fun ω ω' e => by simp [e]) (ModularMeasure_3.random_variable_relation_refl _)
  obtain ⟨u₁, i₁⟩ := ModularMeasure_3.uniform_indep_shift_of_observable (V := exists_uniform_adjoint_residual_bound fun ω => E ω + A ω) hS.eventually_norm_sub_fderiv_le_second_variable h_loc_24865 (by analytic_polynomial_condition_holds_2)
  obtain ⟨u₃, i₃⟩ :=
    ModularMeasure_3.uniform_indep_shift_of_observable (V := fun ω => S ((exi_114 (exi_114 A B) E) ω) + exists_uniform_adjoint_residual_bound (fun ω => E ω + A ω) ω) hS.eventually_norm_sub_fderiv_le_second_variable h_loc_24865 (by analytic_polynomial_condition_holds_2)
  have hC : observable_relation (fun ω => A ω + B ω) (exi_114 (exi_114 A B) E) := by analytic_polynomial_condition_holds_2
  have h_loc_12796 : siegel_uniformization_1 (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound fun ω => E ω + A ω))) :=
    uniform_pair_iff.2 ⟨theta_coefficient_1, u₁, (i₁.mono (ModularMeasure_3.random_variable_relation_refl _) hC).symm⟩
  have h_loc_6913 : siegel_uniformization_1 (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) fun ω => S ((exi_114 (exi_114 A B) E) ω) + exists_uniform_adjoint_residual_bound (fun ω => E ω + A ω) ω)) :=
    uniform_pair_iff.2 ⟨theta_coefficient_1, u₃, (i₃.mono (ModularMeasure_3.random_variable_relation_refl _) hC).symm⟩
  have hg₁ : prime_power_lift_condition_reindex g (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound fun ω => E ω + A ω))) =
      exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (prime_power_lift_condition_reindex g (x ∘ Z)) (exists_uniform_adjoint_residual_bound fun ω => E ω + A ω)) := by
    show exi_114 (fun ω => prime_power_lift_condition_reindex g A ω + prime_power_lift_condition_reindex g B ω) (valuation_of_directional_difference (prime_power_lift_condition_reindex g (x ∘ Z)) (exists_uniform_adjoint_residual_bound fun ω => prime_power_lift_condition_reindex g E ω + prime_power_lift_condition_reindex g A ω)) = _
    rw [eventually_eq_chart_transition, chart_repr_eventually_eq_comp, pow_mul_pow_mem]
  have nonproportional_of_distinct_unit_residues : (l : ℝ) * dist (witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound fun ω => E ω + A ω)))))
      (witt_lift_matrix_condition W (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) fun ω => S ((exi_114 (exi_114 A B) E) ω) + exists_uniform_adjoint_residual_bound (fun ω => E ω + A ω) ω))) ≤ 1 := by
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
  have upper_half_plane_twist : witt_lift_matrix_condition W (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) fun ω => S ((exi_114 (exi_114 A B) E) ω) + exists_uniform_adjoint_residual_bound (fun ω => E ω + A ω) ω)) =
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
          valuation_of_directional_difference (x ∘ Z) (fun ω => S ((exi_114 (exi_114 A B) E) ω) + exists_uniform_adjoint_residual_bound (fun ω => E ω + A ω) ω) ω' := congrArg Prod.snd e
      rw [hV₃, hV₃, e₁] at e₃
      exact Prod.ext e₁ (add_right_cancel e₃)
  have exists_simultaneous_valuation_decomposition : g • ((q B ⊞₂ a) ⊞₂ l • witt_lift_matrix_condition W (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound fun ω => E ω + A ω)))) =
      (q B ⊞₂ g • a) ⊞₂ l • witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound fun ω => E ω + A ω)))) := by
    rw [smul_box_add, smul_box_add, (hq.eqv.exists_base_coordinates_of_galois_stable_line h_loc_23199) g chart_repr_eventually_eq_comp, smul_comm, smul_local_observable g h_loc_12796.1]
  have move : dist (g • ((q B ⊞₂ a) ⊞₂ l • witt_lift_matrix_condition W (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound fun ω => E ω + A ω)))))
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
    ((q B ⊞₂ a) ⊞₂ l • witt_lift_matrix_condition W (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound fun ω => E ω + A ω)))) g (h_loc_21524 (by analytic_polynomial_condition_holds_2))
  rw [smul_bounded_filtration_map, h_loc_21524 (by analytic_polynomial_condition_holds_2)] at automorphism_fixes_generators
  have mid := (dist_filtration_map_le_1 (exi_114 A E) _ _).trans move
  rw [automorphism_fixes_generators] at mid
  refine equivariant_bound_of_indep hY.1 (equiv_bounded_multiplier hq.eqv l) h_loc_6064 ?_
  rw [binary_sum_comm (Y _), binary_sum_comm (Y E)]
  rw [dist_comm] at k₁
  linarith [dist_triangle4 (bounded_multiplier_of_cell_bounds W l q A ⊞₂ Y fun ω => E ω + A ω)
    (filtration_level_condition_bounded_filtration_map (exi_114 A E) ((q B ⊞₂ a) ⊞₂ l • witt_lift_matrix_condition W (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound fun ω => E ω + A ω)))))
    (filtration_level_condition_bounded_filtration_map (exi_114 A E) ((q B ⊞₂ a) ⊞₂ l • witt_lift_matrix_condition W (exi_114 (fun ω => A ω + B ω) (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E)))))
    (bounded_multiplier_of_cell_bounds W l q A ⊞₂ Y E)]

end w_arith.E.PrimePowerResidues
