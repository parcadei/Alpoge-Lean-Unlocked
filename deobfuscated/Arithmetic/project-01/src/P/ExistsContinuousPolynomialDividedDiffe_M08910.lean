import P.ExistsIntegralLiftOfInteger_M40516

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.F.MetricLimit

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F

theorem exists_ultralimit_functional (ρ : ℕ → ℂ) (h : ∀ᶠ m in IrreducibleChartCriterion, ‖ρ m‖ ≤ 1) : ∃ st : ℂ, Tendsto ρ IrreducibleChartCriterion (𝓝 st) := by
  obtain ⟨st, -, hst⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
    (Ultrafilter.map ρ (Filter.hyperfilter ℕ)) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
      filter_upwards [h] with m hm
      simpa [Metric.mem_closedBall, dist_zero_right] using hm)
  refine ⟨st, ?_⟩
  rw [Ultrafilter.coe_map] at hst
  exact hst

def ad_sq_sub_two_i_smul_ad_eq_zero (ℓ : ℕ) : HomogeneousEliminationData ℓ where
  r := 0
  p := 0
  lam := fun _ => 0
  c := fun _ => Fin.elim0
  κ := Fin.elim0
  map_c_four_cube_ne_c_six_sq := fun _ j => j.elim0
  tendsto_lambda_at_top := tendsto_const_nhds

theorem small_range_specialization_1 {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T IrreducibleChartCriterion atTop) (S : UltrafilterSpecialization N ℓ) :
    SmallRangeSequence T (ad_sq_sub_two_i_smul_ad_eq_zero ℓ) S := by
  intro C
  filter_upwards [hT.eventually_ge_atTop 0] with m hm x _
  exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hm _)).2 fun j => j.elim0

def coordinate_functional {ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (N : ℕ) (i : Fin N) : π.W N →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w.2.2 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def bound_succ_of_transfer {ℓ : ℕ} (π₁ π₂ : HomogeneousEliminationData ℓ) (μ : ℕ → ℂ) (hμ : Tendsto μ IrreducibleChartCriterion (𝓝 0)) : HomogeneousEliminationData ℓ where
  r := π₁.r + π₂.r + 1
  p := π₁.p + π₂.p
  lam m := Fin.append (Fin.append (π₁.lam m) (π₂.lam m)) (fun _ => μ m)
  c m := Fin.append (π₁.c m) (π₂.c m)
  κ := Fin.append π₁.κ π₂.κ
  map_c_four_cube_ne_c_six_sq m j := by
    induction j using Fin.addCases with
    | left i => simpa [Fin.append_left] using π₁.map_c_four_cube_ne_c_six_sq m i
    | right i => simpa [Fin.append_right] using π₂.map_c_four_cube_ne_c_six_sq m i
  tendsto_lambda_at_top := by
    rw [tendsto_pi_nhds]
    intro i
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => simpa [Fin.append_left] using tendsto_pi_nhds.1 π₁.tendsto_lambda_at_top i
      | right i => simpa [Fin.append_left, Fin.append_right] using tendsto_pi_nhds.1 π₂.tendsto_lambda_at_top i
    | right i => simpa [Fin.append_right] using hμ

section join

variable {N ℓ : ℕ} (π₁ π₂ : HomogeneousEliminationData ℓ) (μ : ℕ → ℂ) (hμ : Tendsto μ IrreducibleChartCriterion (𝓝 0))

theorem combined_coordinate_cast_add (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₁.p) :
    (bound_succ_of_transfer π₁ π₂ μ hμ).exists_fixed_tripotent_of_idempotent m E (Fin.castAdd π₂.p j) = π₁.exists_fixed_tripotent_of_idempotent m E j := by
  simp [HomogeneousEliminationData.exists_fixed_tripotent_of_idempotent, bound_succ_of_transfer, Fin.append_left]

theorem combined_coordinate_nat_add (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₂.p) :
    (bound_succ_of_transfer π₁ π₂ μ hμ).exists_fixed_tripotent_of_idempotent m E (Fin.natAdd π₁.p j) = π₂.exists_fixed_tripotent_of_idempotent m E j := by
  simp [HomogeneousEliminationData.exists_fixed_tripotent_of_idempotent, bound_succ_of_transfer, Fin.append_right]

theorem small_range_combine (T : ℕ → ℝ) (S : UltrafilterSpecialization N ℓ) (h₁ : SmallRangeSequence T π₁ S) (h₂ : SmallRangeSequence T π₂ S) :
    SmallRangeSequence T (bound_succ_of_transfer π₁ π₂ μ hμ) S := by
  intro C
  filter_upwards [h₁ C, h₂ C] with m hm₁ hm₂ x hx
  have a := hm₁ x hx
  have b := hm₂ x hx
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans a)).2 fun j => ?_
  induction j using Fin.addCases with
  | left j => rw [combined_coordinate_cast_add]; exact (norm_le_pi_norm _ j).trans a
  | right j => rw [combined_coordinate_nat_add]; exact (norm_le_pi_norm _ j).trans b

def first_projection : (bound_succ_of_transfer π₁ π₂ μ hμ).W N →L[ℂ] π₁.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (fun i => w.1 (Fin.castAdd 1 (Fin.castAdd π₂.r i)),
        fun j => w.2.1 (Fin.castAdd π₂.p j), w.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def second_projection : (bound_succ_of_transfer π₁ π₂ μ hμ).W N →L[ℂ] π₂.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (fun i => w.1 (Fin.castAdd 1 (Fin.natAdd π₁.r i)),
        fun j => w.2.1 (Fin.natAdd π₁.p j), w.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def transfer_functional : (bound_succ_of_transfer π₁ π₂ μ hμ).W N →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w.1 (Fin.natAdd (π₁.r + π₂.r) (0 : Fin 1))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem fst_combined_arg (m : ℕ) (y : X N ℓ) :
    first_projection π₁ π₂ μ hμ ((bound_succ_of_transfer π₁ π₂ μ hμ).arg m y) = π₁.arg m y := by
  simp only [first_projection, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, HomogeneousEliminationData.arg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    simp [bound_succ_of_transfer, Fin.append_left]
  · funext j
    exact combined_coordinate_cast_add π₁ π₂ μ hμ m y.2 j

theorem snd_combined_arg (m : ℕ) (y : X N ℓ) :
    second_projection π₁ π₂ μ hμ ((bound_succ_of_transfer π₁ π₂ μ hμ).arg m y) = π₂.arg m y := by
  simp only [second_projection, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, HomogeneousEliminationData.arg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    simp [bound_succ_of_transfer, Fin.append_left, Fin.append_right]
  · funext j
    exact combined_coordinate_nat_add π₁ π₂ μ hμ m y.2 j

theorem transfer_argument_value (m : ℕ) (y : X N ℓ) :
    transfer_functional π₁ π₂ μ hμ ((bound_succ_of_transfer π₁ π₂ μ hμ).arg m y) = μ m := by
  simp only [transfer_functional, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, HomogeneousEliminationData.arg]
  simp [bound_succ_of_transfer, Fin.append_right]

theorem analytic_at_comp_fst_linear {Φ : π₁.W N → ℂ} (hΦ : AnalyticAt ℂ Φ 0) (L : (bound_succ_of_transfer π₁ π₂ μ hμ).W N →L[ℂ] π₁.W N) :
    AnalyticAt ℂ (fun w => Φ (L w)) 0 :=
  AnalyticAt.comp (g := Φ) (f := L) (by rw [map_zero]; exact hΦ) (L.analyticAt 0)

theorem analytic_at_comp_snd_linear {Φ : π₂.W N → ℂ} (hΦ : AnalyticAt ℂ Φ 0) (L : (bound_succ_of_transfer π₁ π₂ μ hμ).W N →L[ℂ] π₂.W N) :
    AnalyticAt ℂ (fun w => Φ (L w)) 0 :=
  AnalyticAt.comp (g := Φ) (f := L) (by rw [map_zero]; exact hΦ) (L.analyticAt 0)

end join

theorem finite_parameter_condition_holds : AnalyticFieldExtensions_1.F.specialization_growth_one_and_coordinates := by
  intro N ℓ T hT S
  refine ⟨⟨ad_sq_sub_two_i_smul_ad_eq_zero ℓ, fun _ => 1, small_range_specialization_1 T hT S, analyticAt_const, fun _ => 1, fun _ => one_ne_zero,
    ?_⟩, fun i => ⟨ad_sq_sub_two_i_smul_ad_eq_zero ℓ, coordinate_functional (ad_sq_sub_two_i_smul_ad_eq_zero ℓ) N i, small_range_specialization_1 T hT S, (coordinate_functional (ad_sq_sub_two_i_smul_ad_eq_zero ℓ) N i).analyticAt 0,
    fun _ => 1, fun _ => one_ne_zero, ?_⟩⟩
  · exact Eventually.of_forall fun m x _ => Eventually.of_forall fun y => by simp
  · exact Eventually.of_forall fun m x _ => Eventually.of_forall fun y => by
      simp [coordinate_functional, HomogeneousEliminationData.arg]

theorem analytic_extension_polynomial_condition_holds : AnalyticFieldExtensions_1.F.analytic_polynomial_condition_6 := by
  intro N ℓ T _ S a f ⟨π, Φ, hA, hΦ, γ, hγ, h_mem_1067⟩
  by_cases h0 : ∀ᶠ m in IrreducibleChartCriterion, a m = 0
  · refine ⟨π, fun _ => 0, hA, analyticAt_const, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    filter_upwards [h0] with m hm x _
    exact Eventually.of_forall fun y => by simp [hm]
  · have eva_108 : ∀ᶠ m in IrreducibleChartCriterion, a m ≠ 0 := (Filter.hyperfilter ℕ).eventually_not.2 h0
    refine ⟨π, Φ, hA, hΦ, fun m => if a m = 0 then 1 else a m * γ m, fun m => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact one_ne_zero
      · exact mul_ne_zero h (hγ m)
    · filter_upwards [eva_108, h_mem_1067] with m ham hm x hx
      refine (hm x hx).mono fun y hy => ?_
      simp only [if_neg ham] at hy ⊢
      rw [hy, mul_assoc]

theorem analytic_field_extension_property_3 : AnalyticFieldExtensions_1.F.analytic_polynomial_bound_1 := by
  intro N ℓ T _ S f g ⟨π₁, Φ₁, hA₁, hΦ₁, γ₁, h_loc_11100, hf⟩ ⟨π₂, Φ₂, hA₂, hΦ₂, γ₂, h_loc_22239, hg⟩
  have hμ : Tendsto (fun _ : ℕ => (0 : ℂ)) IrreducibleChartCriterion (𝓝 0) := tendsto_const_nhds
  refine ⟨bound_succ_of_transfer π₁ π₂ _ hμ, fun w => Φ₁ (first_projection π₁ π₂ _ hμ w) * Φ₂ (second_projection π₁ π₂ _ hμ w),
    small_range_combine π₁ π₂ _ hμ T S hA₁ hA₂,
    (analytic_at_comp_fst_linear π₁ π₂ _ hμ hΦ₁ _).mul (analytic_at_comp_snd_linear π₁ π₂ _ hμ hΦ₂ _),
    fun m => γ₁ m * γ₂ m, fun m => mul_ne_zero (h_loc_11100 m) (h_loc_22239 m), ?_⟩
  filter_upwards [hf, hg] with m hfm hgm x hx
  filter_upwards [hfm x hx, hgm x hx] with y h1 h2
  simp only [fst_combined_arg, snd_combined_arg] at h1 h2 ⊢
  rw [h1, h2]
  ring

theorem combine_analytic_sequences {N ℓ : ℕ} (T : ℕ → ℝ) (S : UltrafilterSpecialization N ℓ) (f g : ℕ → X N ℓ → ℂ)
    (π₁ : HomogeneousEliminationData ℓ) (Φ₁ : π₁.W N → ℂ) (γ₁ : ℕ → ℂ) (π₂ : HomogeneousEliminationData ℓ) (Φ₂ : π₂.W N → ℂ) (γ₂ : ℕ → ℂ)
    (hA₁ : SmallRangeSequence T π₁ S) (hA₂ : SmallRangeSequence T π₂ S) (hΦ₁ : AnalyticAt ℂ Φ₁ 0) (hΦ₂ : AnalyticAt ℂ Φ₂ 0)
    (h_loc_11100 : ∀ m, γ₁ m ≠ 0)
    (hf : power_series_evaluation_condition S (fun m x => f m =ᶠ[𝓝 x] fun y => γ₁ m * Φ₁ (π₁.arg m y)))
    (hg : power_series_evaluation_condition S (fun m x => g m =ᶠ[𝓝 x] fun y => γ₂ m * Φ₂ (π₂.arg m y)))
    (hle : ∀ᶠ m in IrreducibleChartCriterion, ‖γ₂ m / γ₁ m‖ ≤ 1) :
    specialization_growth_condition_2 T S (fun m x => f m x + g m x) := by
  obtain ⟨st, hst⟩ := exists_ultralimit_functional _ hle
  have hμ : Tendsto (fun m => γ₂ m / γ₁ m - st) IrreducibleChartCriterion (𝓝 0) := by
    simpa using hst.sub_const st
  refine ⟨bound_succ_of_transfer π₁ π₂ _ hμ, fun w => Φ₁ (first_projection π₁ π₂ _ hμ w) +
      (st + transfer_functional π₁ π₂ _ hμ w) * Φ₂ (second_projection π₁ π₂ _ hμ w),
    small_range_combine π₁ π₂ _ hμ T S hA₁ hA₂,
    (analytic_at_comp_fst_linear π₁ π₂ _ hμ hΦ₁ _).add ((analyticAt_const.add ((transfer_functional π₁ π₂ _ hμ).analyticAt 0)).mul
      (analytic_at_comp_snd_linear π₁ π₂ _ hμ hΦ₂ _)),
    γ₁, h_loc_11100, ?_⟩
  filter_upwards [hf, hg] with m hfm hgm x hx
  filter_upwards [hfm x hx, hgm x hx] with y h1 h2
  simp only [fst_combined_arg, snd_combined_arg, transfer_argument_value] at h1 h2 ⊢
  rw [h1, h2]
  have e : γ₁ m * (γ₂ m / γ₁ m) = γ₂ m := by field_simp [h_loc_11100 m]
  linear_combination (-Φ₂ (π₂.arg m y)) * e

theorem analytic_polynomial_holds : AnalyticFieldExtensions_1.F.analytic_polynomial_bound_2 := by
  intro N ℓ T _ S f g ⟨π₁, Φ₁, hA₁, hΦ₁, γ₁, h_loc_11100, hf⟩ ⟨π₂, Φ₂, hA₂, hΦ₂, γ₂, h_loc_22239, hg⟩
  by_cases hle : ∀ᶠ m in IrreducibleChartCriterion, ‖γ₂ m / γ₁ m‖ ≤ 1
  · exact combine_analytic_sequences T S f g π₁ Φ₁ γ₁ π₂ Φ₂ γ₂ hA₁ hA₂ hΦ₁ hΦ₂ h_loc_11100 hf hg hle
  · have hgt : ∀ᶠ m in IrreducibleChartCriterion, ¬ ‖γ₂ m / γ₁ m‖ ≤ 1 := (Filter.hyperfilter ℕ).eventually_not.2 hle
    have hle' : ∀ᶠ m in IrreducibleChartCriterion, ‖γ₁ m / γ₂ m‖ ≤ 1 := by
      filter_upwards [hgt] with m hm
      rw [not_le] at hm
      rw [← inv_div, norm_inv]
      exact inv_le_one_of_one_le₀ hm.le
    have e : (fun m x => f m x + g m x) = fun m x => g m x + f m x := by
      funext m x
      ring
    rw [e]
    exact combine_analytic_sequences T S g f π₂ Φ₂ γ₂ π₁ Φ₁ γ₁ hA₂ hA₁ hΦ₂ hΦ₁ h_loc_22239 hg hf hle'

def exists_continuous_polynomial_divided_difference {ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (v₂ : Fin ℓ → ℂ) (j : Fin π.p) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * ∑ i, ((π.κ j i : ℚ) : ℂ) * v₂ i

def elimination_linear_operator {ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (N : ℕ) (v₂ : Fin ℓ → ℂ) : π.W N →L[ℂ] π.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (0, fun j => w.2.1 j * exists_continuous_polynomial_divided_difference π v₂ j, 0)
      map_add' := fun a b => by ext <;> simp [add_mul]
      map_smul' := fun c w => by ext <;> simp [mul_assoc] }

theorem exponential_sum_expansion {ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π.p) :
    HasFDerivAt (fun E : Fin ℓ → ℂ => π.c m j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ∑ i, ((π.κ j i : ℚ) : ℂ) * E i))
      (π.c m j • (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ∑ i, ((π.κ j i : ℚ) : ℂ) * E i) •
        ((2 * (Real.pi : ℂ) * Complex.I) • ∑ i, ((π.κ j i : ℚ) : ℂ) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ℓ => ℂ) i))) E := by
  have h1 : HasFDerivAt (fun E : Fin ℓ → ℂ => ∑ i, ((π.κ j i : ℚ) : ℂ) * E i)
      (∑ i, ((π.κ j i : ℚ) : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ℓ => ℂ) i) E :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply (𝕜 := ℂ) i E).const_mul ((π.κ j i : ℚ) : ℂ)
  exact ((h1.const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp).const_mul (π.c m j)

theorem coordinate_product_formula_1 {N ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (m : ℕ) (y v : X N ℓ) :
    ∃ L : X N ℓ →L[ℂ] π.W N, HasFDerivAt (π.arg m) L y ∧
      L v = (0, fun j => π.exists_fixed_tripotent_of_idempotent m y.2 j * exists_continuous_polynomial_divided_difference π v.2 j, v.1) := by
  have h_loc_6260 := hasFDerivAt_pi.2 (exponential_sum_expansion π m y.2)
  have h_loc_12229 : HasFDerivAt (π.exists_fixed_tripotent_of_idempotent m) _ y.2 :=
    h_loc_6260.congr_of_eventuallyEq (Eventually.of_forall fun E => by funext j; rfl)
  have hL := (hasFDerivAt_const (π.lam m) y).prodMk
    ((h_loc_12229.comp y hasFDerivAt_snd).prodMk hasFDerivAt_fst)
  have hL' : HasFDerivAt (π.arg m) _ y :=
    hL.congr_of_eventuallyEq (Eventually.of_forall fun z => rfl)
  refine ⟨_, hL', ?_⟩
  refine Prod.ext (by simp) (Prod.ext (funext fun j => ?_) (by simp))
  simp [HomogeneousEliminationData.exists_fixed_tripotent_of_idempotent, eval_product_coeff_relation, exists_continuous_polynomial_divided_difference]
  ring

theorem continuous_arg {N ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (m : ℕ) : Continuous (π.arg (N := N) m) :=
  continuous_iff_continuousAt.2 fun y => by
    obtain ⟨L, hL, -⟩ := coordinate_product_formula_1 π m y 0
    exact hL.continuousAt

theorem eventually_argument_norm_lt {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T IrreducibleChartCriterion atTop) (S : UltrafilterSpecialization N ℓ) (π : HomogeneousEliminationData ℓ)
    (hB : Base T S) (hA : SmallRangeSequence T π S) (ε : ℝ) (hε : 0 < ε) :
    power_series_evaluation_condition S (fun m x => ‖π.arg m x‖ < ε) := by
  obtain ⟨η, hη, hB⟩ := hB
  have h1 : ∀ᶠ m in IrreducibleChartCriterion, T m ^ (-η) < ε :=
    ((tendsto_rpow_neg_atTop hη).comp hT).eventually (gt_mem_nhds hε)
  have h2 : ∀ᶠ m in IrreducibleChartCriterion, T m ^ (-(1 : ℝ)) < ε :=
    ((tendsto_rpow_neg_atTop one_pos).comp hT).eventually (gt_mem_nhds hε)
  have h3 : ∀ᶠ m in IrreducibleChartCriterion, ‖π.lam m‖ < ε := by
    have := (Metric.tendsto_nhds.1 π.tendsto_lambda_at_top) ε hε
    simpa [dist_zero_right] using this
  filter_upwards [h1, h2, h3, hB, hA 1] with m a b c d e x hx
  simp only [HomogeneousEliminationData.arg, Prod.norm_mk]
  exact max_lt c (max_lt (lt_of_le_of_lt (e x hx) b) (lt_of_le_of_lt (d x hx) a))

theorem transfer_block_action {N ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (m : ℕ) (y v : X N ℓ) :
    ((0, 0, v.1) : π.W N) + elimination_linear_operator π N v.2 (π.arg m y) =
      (0, fun j => π.exists_fixed_tripotent_of_idempotent m y.2 j * exists_continuous_polynomial_divided_difference π v.2 j, v.1) := by
  ext <;> simp [elimination_linear_operator, HomogeneousEliminationData.arg]

theorem analytic_dir_derivative_at_zero {N ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (Φ : π.W N → ℂ) (hΦ : AnalyticAt ℂ Φ 0) (v : X N ℓ) :
    AnalyticAt ℂ (fun w => fderiv ℂ Φ w (((0, 0, v.1) : π.W N) + elimination_linear_operator π N v.2 w)) 0 :=
  (ContinuousLinearMap.analyticAt_bilinear (ContinuousLinearMap.id ℂ (π.W N →L[ℂ] ℂ)) _).comp
    (hΦ.fderiv.prod (analyticAt_const.add ((elimination_linear_operator π N v.2).analyticAt 0)))

theorem analytic_field_polynomial_condition : AnalyticFieldExtensions_1.F.integral_lift_analytic_polynomial_hypothesis_1 := by
  intro N ℓ T hT S f hB ⟨π, Φ, hA, hΦ, γ, hγ, h_mem_1067⟩ v
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_analyticAt ℂ Φ) 0 hΦ
  refine ⟨π, fun w => fderiv ℂ Φ w (((0, 0, v.1) : π.W N) + elimination_linear_operator π N v.2 w), hA,
    analytic_dir_derivative_at_zero π Φ hΦ v, γ, hγ, ?_⟩
  filter_upwards [h_mem_1067, eventually_argument_norm_lt T hT S π hB hA ε hε] with m hm hs x hx
  have hxV : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ Φ (π.arg m y) :=
    (continuous_arg π m).continuousAt.preimage_mem_nhds
      ((isOpen_analyticAt ℂ Φ).mem_nhds (hball (by simpa using hs x hx)))
  filter_upwards [(hm x hx).fderiv (𝕜 := ℂ), hxV] with y h1 h2
  obtain ⟨L, hL, h_loc_24748⟩ := coordinate_product_formula_1 π m y v
  have hg : HasFDerivAt (fun y => γ m * Φ (π.arg m y))
      (γ m • (fderiv ℂ Φ (π.arg m y)).comp L) y :=
    (h2.differentiableAt.hasFDerivAt.comp y hL).const_mul (γ m)
  rw [h1, hg.fderiv, transfer_block_action, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    h_loc_24748, smul_eq_mul]

end

end AnalyticFieldExtensions_1.F.MetricLimit
