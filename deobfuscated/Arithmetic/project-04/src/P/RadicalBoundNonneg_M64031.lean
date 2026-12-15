import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate mem_weight_subgroup_of_block_diagonal)

theorem exp_log_rescaling (φ α L A : ℝ) (hL : 0 < L) (hA : 0 < A) :
    Real.exp (-(φ + 2 * α)) * L = A * Real.exp (-(φ + α - (Real.log L - α - Real.log A))) := by
  have h : -(φ + α - (Real.log L - α - Real.log A)) =
      -(φ + 2 * α) + Real.log L - Real.log A := by
    ring
  rw [h, Real.exp_sub, Real.exp_add, Real.exp_log hL, Real.exp_log hA]
  field_simp

theorem radical_bound_nonneg {m : ℕ} (z : Space_1 m) : 0 ≤ exists_bounded_radical_certificate z :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem core_auxiliary_estimate : core_extension_3 := by
  intro exists_map_of_projective_relations theta_subobject structural_condition_17 eventually_exists_prime_measure_data matrix_subring
  obtain ⟨c0, h_arg_8607⟩ := eventually_exists_prime_measure_data
  refine ⟨Real.toNNReal (2 + 32 * max c0 0), ?_⟩
  intro n Y _ _ C a φ g ε M hC hpc hφ hε0 congruent_one_pow hg h_loc_18941
  haveI := hC.borel
  haveI := hC.second
  haveI := hC.t2
  have hG : C.LocalSectionAxioms := exists_map_of_projective_relations.germ (n + 1) Y C hC
  have hM : C.FiberCountingMeasure := exists_map_of_projective_relations.mass (n + 1) Y C hC
  have hF : C.DifferentialExactness := exists_map_of_projective_relations.form (n + 1) Y C hC
  have exists_bounded_automorphy_factor_1 := theta_subobject n a
  have h_analytic_51 : ∀ z, AnalyticAt ℂ (exists_monic_annihilator_of_commute a) z := fun z => (exists_bounded_automorphy_factor_1.1 z).1
  have hlc : Continuous (exists_monic_annihilator_of_commute a) := continuous_iff_continuousAt.2 fun z => (h_analytic_51 z).continuousAt
  have h_ne_zero_1184 : 0 ≤ max c0 0 := le_max_right _ _
  have hε2 : 0 < ε ^ 2 := by positivity
  have h_ne_zero_861 : 0 ≤ exists_bounded_radical_certificate a := radical_bound_nonneg a
  set S : Set (Space_1 (n + 1)) := C.base ∩ {z | ‖exists_monic_annihilator_of_commute a z‖ < ε} with hS
  have hSo : IsOpen S := hC.isOpen.inter (isOpen_lt (continuous_norm.comp hlc) continuous_const)
  have h_le_6888 : S ⊆ C.base := inter_subset_left
  have h_loc_22687 : MeasurableSet (C.p ⁻¹' S) := (hSo.preimage hC.cont).measurableSet
  have hCS : (C.exists_algebraically_closed_lift S).Num_100 := hG.restrict S hSo h_le_6888
  have h_le_6322 : (C.exists_algebraically_closed_lift S).LocalSectionAxioms := exists_map_of_projective_relations.germ (n + 1) Y _ hCS
  have submodule_integrality : (C.exists_algebraically_closed_lift S).FiberCountingMeasure := exists_map_of_projective_relations.mass (n + 1) Y _ hCS
  obtain ⟨G, v, h_arg_4515, hme_100, h_loc_10308⟩ := h_arg_8607 n Y C a g ε hC hε0 hg
  set κ : Space_1 (n + 1) → ℝ := fun z => Real.log (1 + exists_bounded_radical_certificate z) with hκ
  set f : Space_1 (n + 1) → ℝ := fun z => Real.log (ε ^ 2 + ‖exists_monic_annihilator_of_commute a z‖ ^ 2) with hf
  set K0 : ℝ := Real.log (2 * (1 + exists_bounded_radical_certificate a)) with hK0
  set s : Space_1 (n + 1) → ℝ := fun z => (f z - κ z) - K0 with hs
  have h_loc_24204 : ∀ z, ContDiffAt ℝ ∞ κ z ∧ ∀ w, 0 ≤ mem_weight_subgroup_of_block_diagonal κ z w := fun z =>
    (structural_condition_17 (n + 1) z 1 one_pos).1 (Fin (n + 1)) (fun z => z) fun i =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt z
  have hfd : ∀ z, ContDiffAt ℝ ∞ f z ∧
      ∀ w, mem_weight_subgroup_of_block_diagonal f z w =
        ε ^ 2 * ‖fderiv ℂ (exists_monic_annihilator_of_commute a) z w‖ ^ 2 / (ε ^ 2 + ‖exists_monic_annihilator_of_commute a z‖ ^ 2) ^ 2 :=
    fun z => (structural_condition_17 (n + 1) z (ε ^ 2) hε2).2 (exists_monic_annihilator_of_commute a) (h_analytic_51 z)
  have hfl : ∀ z w, 0 ≤ mem_weight_subgroup_of_block_diagonal f z w := fun z w => by rw [(hfd z).2 w]; positivity
  have module_condition_of_valuation_and_aut : ∀ z, ContDiffAt ℝ ∞ s z := fun z =>
    ((hfd z).1.sub (h_loc_24204 z).1).sub contDiffAt_const
  have h_loc_1296 : ∀ z w, mem_weight_subgroup_of_block_diagonal s z w = mem_weight_subgroup_of_block_diagonal f z w - mem_weight_subgroup_of_block_diagonal κ z w := by
    intro z w
    have h2 : ∀ {q : Space_1 (n + 1) → ℝ}, ContDiffAt ℝ ∞ q z → ContDiffAt ℝ 2 q z :=
      fun h => h.of_le (by exact WithTop.coe_le_coe.mpr le_top)
    have e1 := exists_map_of_projective_relations.second.second_derivative_rule (n + 1) (fun z => f z - κ z) (fun _ => K0) K0 z w
      (h2 ((hfd z).1.sub (h_loc_24204 z).1)) contDiffAt_const
    have e2 := exists_map_of_projective_relations.second.second_derivative_rule (n + 1) f κ 0 z w (h2 (hfd z).1) (h2 (h_loc_24204 z).1)
    calc mem_weight_subgroup_of_block_diagonal s z w = mem_weight_subgroup_of_block_diagonal (fun z => f z - κ z) z w - mem_weight_subgroup_of_block_diagonal (fun _ => K0) z w := e1.2.1
      _ = mem_weight_subgroup_of_block_diagonal f z w - mem_weight_subgroup_of_block_diagonal κ z w := by rw [e1.2.2.2.1, sub_zero]; exact e2.2.1
  have hs0 : ∀ z, s z ≤ 0 := by
    intro z
    have hz := radical_bound_nonneg z
    have hl := (exists_bounded_automorphy_factor_1.1 z).2.1
    have h_le_4257 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le congruent_one_pow
    have key : ε ^ 2 + ‖exists_monic_annihilator_of_commute a z‖ ^ 2 ≤ (1 + exists_bounded_radical_certificate z) * (2 * (1 + exists_bounded_radical_certificate a)) := by
      nlinarith [mul_nonneg h_ne_zero_861 hz]
    have : f z ≤ κ z + K0 := by
      simp only [hf, hκ, hK0]
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) key
    simp only [hs]; linarith
  set φ' : Y → ℝ := fun x => φ x + κ (C.p x) with hφ'
  have h_loc_3899 : ContDiffOn ℝ ∞ κ C.base := fun z _ => (h_loc_24204 z).1.contDiffWithinAt
  have h_loc_9611 := hF.norm_kronecker_eq_mul φ κ hφ.1 h_loc_3899
  have h_loc_22876 : C.AnalyticPlurisubharmonicFunction φ' :=
    ⟨h_loc_9611.1, fun x hx w => by
      rw [h_loc_9611.2 x hx w]; exact add_nonneg (hφ.2 x hx w) ((h_loc_24204 _).2 w)⟩
  set F : Y → ℝ := (C.p ⁻¹' S).indicator (fun x => max c0 0 / ε ^ 2 * ‖g x‖ ^ 2)
    with h_loc_13165
  set h : Y → ℝ := fun x => max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 * Real.exp (-φ' x) with hh
  have h_monic_44 : (fun x => F x * Real.exp (-φ' x)) = (C.p ⁻¹' S).indicator h := by
    funext x
    exact (Set.indicator_mul_left (C.p ⁻¹' S) (fun x => max c0 0 / ε ^ 2 * ‖g x‖ ^ 2)
      (fun x => Real.exp (-φ' x))).symm
  have mem_bot_of_is_algebraic : ContinuousOn g (C.p ⁻¹' S) := (h_le_6322.smooth ℂ g (h_le_6322.integral_of_derivation_valuation_bounds g hg).1).1
  have hφc : ContinuousOn φ' C.prime_quotient_substitution_relations := (hG.smooth ℝ φ' h_loc_22876.1).1
  have h_subset_24 : C.p ⁻¹' S ⊆ C.prime_quotient_substitution_relations := preimage_mono h_le_6888
  have h_loc_6867 : ContinuousOn h (C.p ⁻¹' S) :=
    (continuousOn_const.mul (mem_bot_of_is_algebraic.norm.pow 2)).mul (hφc.mono h_subset_24).neg.rexp
  have h_monic_45 : AEStronglyMeasurable h (C.μ.restrict (C.p ⁻¹' S)) := (submodule_integrality.cont ℝ h h_loc_6867).1
  have log_height_linear_family : ∀ x, 0 ≤ h x := fun x =>
    mul_nonneg (mul_nonneg (div_nonneg h_ne_zero_1184 hε2.le) (sq_nonneg _)) (Real.exp_pos _).le
  have coefficient_linear_map_3 : ∫⁻ x in C.p ⁻¹' S, ENNReal.ofReal (h x) ∂C.μ ≤
      ENNReal.ofReal (max c0 0) * M := by
    have e : ∀ x, ENNReal.ofReal (h x) =
        ENNReal.ofReal (max c0 0 / ε ^ 2) * wt g (φ + C.α) x := by
      intro x
      rw [wt, ← ENNReal.ofReal_mul (div_nonneg h_ne_zero_1184 hε2.le)]
      congr 1
      simp only [hh, mul_assoc]
      rfl
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (max c0 0 / ε ^ 2) * ∫⁻ x in C.p ⁻¹' S, wt g (φ + C.α) x ∂C.μ
        ≤ ENNReal.ofReal (max c0 0 / ε ^ 2) * (ENNReal.ofReal (ε ^ 2) * M) := by gcongr
      _ = ENNReal.ofReal (max c0 0) * M := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg h_ne_zero_1184 hε2.le),
          div_mul_cancel₀ _ hε2.ne']
  have hhi : IntegrableOn h (C.p ⁻¹' S) C.μ := by
    refine ⟨h_monic_45, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall log_height_linear_family)]
    exact lt_of_le_of_lt coefficient_linear_map_3 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
  have hint : Integrable (fun x => F x * Real.exp (-φ' x)) C.μ := by
    rw [h_monic_44, integrable_indicator_iff h_loc_22687]; exact hhi
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x ∈ C.prime_quotient_substitution_relations, 0 ≤ F x ∧ ∀ w, 0 ≤ C.norm_kronecker_eq_mul φ' x w + mem_weight_subgroup_of_block_diagonal s (C.p x) w ∧
      ‖exi_114 (v x) w‖ ^ 2 ≤ F x * (C.norm_kronecker_eq_mul φ' x w + mem_weight_subgroup_of_block_diagonal s (C.p x) w) := by
    intro x hx
    have hsum : ∀ w, C.norm_kronecker_eq_mul φ' x w + mem_weight_subgroup_of_block_diagonal s (C.p x) w = C.norm_kronecker_eq_mul φ x w + mem_weight_subgroup_of_block_diagonal f (C.p x) w := by
      intro w; rw [h_loc_9611.2 x hx w, h_loc_1296]; ring
    have hF0 : 0 ≤ F x :=
      Set.indicator_nonneg (fun y _ => mul_nonneg (div_nonneg h_ne_zero_1184 hε2.le) (sq_nonneg _)) x
    refine ⟨hF0, fun w => ?_⟩
    rw [hsum w]
    have hpos : 0 ≤ C.norm_kronecker_eq_mul φ x w + mem_weight_subgroup_of_block_diagonal f (C.p x) w := add_nonneg (hφ.2 x hx w) (hfl _ w)
    refine ⟨hpos, ?_⟩
    obtain ⟨-, -, h_le_8549, hb⟩ := h_loc_10308 x hx
    by_cases hxS : x ∈ C.p ⁻¹' S
    · have h_ne_zero_818 : F x = max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 := Set.indicator_of_mem hxS _
      rw [h_ne_zero_818]
      calc ‖exi_114 (v x) w‖ ^ 2 ≤ c0 / ε ^ 2 * ‖g x‖ ^ 2 * mem_weight_subgroup_of_block_diagonal f (C.p x) w := hb w
        _ ≤ max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 * mem_weight_subgroup_of_block_diagonal f (C.p x) w :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_left _ _) hε2.le) (sq_nonneg _)) (hfl _ w)
        _ ≤ max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 * (C.norm_kronecker_eq_mul φ x w + mem_weight_subgroup_of_block_diagonal f (C.p x) w) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (div_nonneg h_ne_zero_1184 hε2.le) (sq_nonneg _))
          linarith [hφ.2 x hx w]
    · have h_loc_24339 : ε ≤ ‖exists_monic_annihilator_of_commute a (C.p x)‖ := by
        by_contra hlt
        exact hxS ⟨hx, lt_of_not_ge hlt⟩
      have hp0 : exi_114 (0 : Space_1 (n + 1)) w = 0 := by simp [exi_114]
      rw [(h_le_8549 h_loc_24339).2, hp0, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg hF0 hpos
  obtain ⟨u, hu, valuation_polynomial_data⟩ := matrix_subring (n + 1) Y C φ' F s v hC hpc h_loc_22876
    (fun z _ => (module_condition_of_valuation_and_aut z).contDiffWithinAt) (fun z _ => hs0 z) h_arg_4515 hint exists_ad_nilpotent_eigenvector_of_row_pairings
  have h_finite_46 : ENNReal.ofReal (8 * ∫ x, F x * Real.exp (-φ' x) ∂C.μ) ≤
      8 * (ENNReal.ofReal (max c0 0) * M) := by
    rw [ENNReal.ofReal_mul (by norm_num), h_monic_44, integral_indicator h_loc_22687,
      ofReal_integral_eq_lintegral_ofReal hhi (Eventually.of_forall log_height_linear_family), ENNReal.ofReal_ofNat]
    gcongr
  refine ⟨fun x => G x - exists_monic_annihilator_of_commute a (C.p x) * u x, hme_100 u hu, fun x hx h0 => ?_, ?_⟩
  · obtain ⟨-, hon, -, -⟩ := h_loc_10308 x hx
    simp only [h0, zero_mul, sub_zero]
    exact hon h0
  have aev_102 : Continuous s := continuous_iff_continuousAt.2 fun z => (module_condition_of_valuation_and_aut z).continuousAt
  have huc : ContinuousOn u C.prime_quotient_substitution_relations := (hG.smooth ℂ u hu.1).1
  set h2 : Y → ℝ := fun x => ‖u x‖ ^ 2 * Real.exp (-(φ' x - s (C.p x))) with h_loc_110
  have h_cont_135 : ContinuousOn h2 C.prime_quotient_substitution_relations :=
    (huc.norm.pow 2).mul (hφc.sub (aev_102.comp hC.cont).continuousOn).neg.rexp
  have h_measurable_46 : AEMeasurable (fun x => ENNReal.ofReal (h2 x)) C.μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hM.cont ℝ h2 h_cont_135).1.aemeasurable
  have matrix_differential_eq : 0 ≤ 4 * (1 + exists_bounded_radical_certificate a) := by linarith
  have h_loc_19250 : ∀ᵐ x ∂C.μ, wt (fun x => G x - exists_monic_annihilator_of_commute a (C.p x) * u x) (φ + 2 • C.α) x ≤
      2 * (C.p ⁻¹' S).indicator (wt g (φ + C.α)) x +
        ENNReal.ofReal (4 * (1 + exists_bounded_radical_certificate a)) * ENNReal.ofReal (h2 x) := by
    filter_upwards [hM.ae_mem_relations] with x hx
    obtain ⟨h_le_422, -, h_le_8549, -⟩ := h_loc_10308 x hx
    have hαx : 0 ≤ C.α x :=
      Real.log_nonneg (by linarith [radical_bound_nonneg (C.p x)])
    have h_loc_18357 : (φ + 2 • C.α) x = φ x + 2 * C.α x := by
      simp only [Pi.add_apply, Pi.smul_apply, two_nsmul]; ring
    set e := Real.exp (-(φ + 2 • C.α) x) with he
    have he0 : 0 < e := Real.exp_pos _
    have hL : 0 < ε ^ 2 + ‖exists_monic_annihilator_of_commute a (C.p x)‖ ^ 2 := by positivity
    have local_valuation_transfer_of_variable_family : e * (ε ^ 2 + ‖exists_monic_annihilator_of_commute a (C.p x)‖ ^ 2) =
        2 * (1 + exists_bounded_radical_certificate a) * Real.exp (-(φ' x - s (C.p x))) := by
      rw [he, h_loc_18357]
      exact exp_log_rescaling _ _ _ _ hL (by linarith)
    have hr : ‖G x - exists_monic_annihilator_of_commute a (C.p x) * u x‖ ^ 2 * e ≤
        2 * (‖G x‖ ^ 2 * e) + 4 * (1 + exists_bounded_radical_certificate a) * h2 x := by
      have e1 : ‖G x - exists_monic_annihilator_of_commute a (C.p x) * u x‖ ≤ ‖G x‖ + ‖exists_monic_annihilator_of_commute a (C.p x)‖ * ‖u x‖ :=
        (norm_sub_le _ _).trans (by rw [norm_mul])
      have e2 : ‖G x - exists_monic_annihilator_of_commute a (C.p x) * u x‖ ^ 2 ≤
          2 * ‖G x‖ ^ 2 + 2 * (‖exists_monic_annihilator_of_commute a (C.p x)‖ ^ 2 * ‖u x‖ ^ 2) := by
        nlinarith [norm_nonneg (G x - exists_monic_annihilator_of_commute a (C.p x) * u x), norm_nonneg (G x),
          mul_nonneg (norm_nonneg (exists_monic_annihilator_of_commute a (C.p x))) (norm_nonneg (u x)),
          sq_nonneg (‖G x‖ - ‖exists_monic_annihilator_of_commute a (C.p x)‖ * ‖u x‖)]
      calc ‖G x - exists_monic_annihilator_of_commute a (C.p x) * u x‖ ^ 2 * e
          ≤ (2 * ‖G x‖ ^ 2 + 2 * (‖exists_monic_annihilator_of_commute a (C.p x)‖ ^ 2 * ‖u x‖ ^ 2)) * e :=
            mul_le_mul_of_nonneg_right e2 he0.le
        _ = 2 * (‖G x‖ ^ 2 * e) + 2 * ‖u x‖ ^ 2 * (e * ‖exists_monic_annihilator_of_commute a (C.p x)‖ ^ 2) := by ring
        _ ≤ 2 * (‖G x‖ ^ 2 * e) +
              2 * ‖u x‖ ^ 2 * (e * (ε ^ 2 + ‖exists_monic_annihilator_of_commute a (C.p x)‖ ^ 2)) := by
            gcongr; linarith
        _ = 2 * (‖G x‖ ^ 2 * e) + 4 * (1 + exists_bounded_radical_certificate a) * h2 x := by rw [local_valuation_transfer_of_variable_family, h_loc_110]; ring
    have h_loc_10555 : ENNReal.ofReal (‖G x‖ ^ 2 * e) ≤ (C.p ⁻¹' S).indicator (wt g (φ + C.α)) x := by
      by_cases hxS : x ∈ C.p ⁻¹' S
      · rw [Set.indicator_of_mem hxS, wt]
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h_le_422 2) _ he0.le (sq_nonneg _)
        rw [he, h_loc_18357, Real.exp_le_exp, Pi.add_apply]
        linarith
      · have h_loc_24339 : ε ≤ ‖exists_monic_annihilator_of_commute a (C.p x)‖ := by
          by_contra hlt
          exact hxS ⟨hx, lt_of_not_ge hlt⟩
        rw [Set.indicator_of_notMem hxS, (h_le_8549 h_loc_24339).1, norm_zero, zero_pow two_ne_zero,
          zero_mul, ENNReal.ofReal_zero]
    calc wt (fun x => G x - exists_monic_annihilator_of_commute a (C.p x) * u x) (φ + 2 • C.α) x
        = ENNReal.ofReal (‖G x - exists_monic_annihilator_of_commute a (C.p x) * u x‖ ^ 2 * e) := rfl
      _ ≤ ENNReal.ofReal (2 * (‖G x‖ ^ 2 * e) + 4 * (1 + exists_bounded_radical_certificate a) * h2 x) :=
          ENNReal.ofReal_le_ofReal hr
      _ = 2 * ENNReal.ofReal (‖G x‖ ^ 2 * e) +
            ENNReal.ofReal (4 * (1 + exists_bounded_radical_certificate a)) * ENNReal.ofReal (h2 x) := by
          rw [ENNReal.ofReal_add (by positivity) (mul_nonneg matrix_differential_eq (by positivity)),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul matrix_differential_eq, ENNReal.ofReal_ofNat]
      _ ≤ _ := by gcongr
  have hE : ENNReal.ofReal (ε ^ 2) ≤ 1 := ENNReal.ofReal_le_one.2 (pow_le_one₀ hε0.le congruent_one_pow)
  calc ∫⁻ x, wt (fun x => G x - exists_monic_annihilator_of_commute a (C.p x) * u x) (φ + 2 • C.α) x ∂C.μ
      ≤ ∫⁻ x, 2 * (C.p ⁻¹' S).indicator (wt g (φ + C.α)) x +
          ENNReal.ofReal (4 * (1 + exists_bounded_radical_certificate a)) * ENNReal.ofReal (h2 x) ∂C.μ := lintegral_mono_ae h_loc_19250
    _ = 2 * ∫⁻ x in C.p ⁻¹' S, wt g (φ + C.α) x ∂C.μ +
          ENNReal.ofReal (4 * (1 + exists_bounded_radical_certificate a)) *
            ∫⁻ x, wt u (fun x => φ' x - s (C.p x)) x ∂C.μ := by
        rw [lintegral_add_right' _ (h_measurable_46.const_mul _), lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator h_loc_22687]
        rfl
    _ ≤ 2 * (1 * M) +
          ENNReal.ofReal (4 * (1 + exists_bounded_radical_certificate a)) * (8 * (ENNReal.ofReal (max c0 0) * M)) := by
        gcongr
        · exact h_loc_18941.trans (by gcongr)
        · exact valuation_polynomial_data.trans h_finite_46
    _ = ENNReal.ofReal (2 + 4 * (1 + exists_bounded_radical_certificate a) * (8 * max c0 0)) * M := by
        rw [one_mul, ← ENNReal.ofReal_ofNat 8, ← mul_assoc (ENNReal.ofReal 8),
          ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc, ← ENNReal.ofReal_mul matrix_differential_eq,
          ← ENNReal.ofReal_ofNat 2, ← add_mul,
          ← ENNReal.ofReal_add (by norm_num) (mul_nonneg matrix_differential_eq (by positivity))]
    _ ≤ ENNReal.ofReal (2 + 32 * max c0 0) * ENNReal.ofReal (1 + exists_bounded_radical_certificate a) * M := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        gcongr
        nlinarith
    _ = _ := rfl

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
