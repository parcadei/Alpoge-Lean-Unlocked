import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace measure_condition_of_continuity

open MeasureTheory Set Filter Topology
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate mem_weight_subgroup_of_block_diagonal exists_real_invertible_intertwiner)

theorem reduced_gram_coordinate_bound {P M D : ℝ} (hP : 0 ≤ P) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (h : ∀ t : ℝ, 0 < t → 2 * P ≤ t * M + t⁻¹ * D) : P ^ 2 ≤ M * D := by
  rcases hP.eq_or_lt with rfl | hP
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  rcases hM.eq_or_lt with rfl | hM
  · exfalso
    have h1 := h ((D + 1) / P) (by positivity)
    rw [mul_zero, zero_add, inv_div] at h1
    have h2 : P / (D + 1) * D < P := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  · have h1 := h (P / M) (by positivity)
    rw [inv_div, div_mul_cancel₀ _ hM.ne'] at h1
    have h2 : P ≤ M / P * D := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hP] at h2
    nlinarith

theorem le_of_le_add_small_error {X R c : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → X ≤ R + ε * c) : X ≤ R := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hc' : 0 < max c 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hq : 0 < (X - R) / (2 * max c 1) := div_pos (by linarith) (by positivity)
  have hε : 0 < min 1 ((X - R) / (2 * max c 1)) := lt_min one_pos hq
  have h1 := h _ hε (min_le_left _ _)
  have h2 : min 1 ((X - R) / (2 * max c 1)) * c ≤ min 1 ((X - R) / (2 * max c 1)) * max c 1 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le
  have h3 : min 1 ((X - R) / (2 * max c 1)) * max c 1 ≤ (X - R) / 2 := by
    calc min 1 ((X - R) / (2 * max c 1)) * max c 1
        ≤ (X - R) / (2 * max c 1) * max c 1 := mul_le_mul_of_nonneg_right (min_le_right _ _) hc'.le
      _ = (X - R) / 2 := by field_simp
  linarith

theorem directional_term_congr {n : ℕ} {f g : Space_1 n → ℝ} {y : Space_1 n} (h : f =ᶠ[𝓝 y] g) (v : Space_1 n) :
    complex_directional_term f y v = complex_directional_term g y v := by
  have h' : (fun z => (f z : ℂ)) =ᶠ[𝓝 y] fun z => (g z : ℂ) := h.mono fun z hz => by simp [hz]
  simp only [complex_directional_term, Hyperbolic_1.exists_real_invertible_intertwiner, h'.fderiv_eq]

theorem continuous_complex_coordinate_function {n : ℕ} : Continuous (fun v : Space_1 n => exists_bounded_radical_certificate v) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

theorem hyperbolic_bound_nonneg {n : ℕ} (v : Space_1 n) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem radical_zero_1 {n : ℕ} : exists_bounded_radical_certificate (0 : Space_1 n) = 0 := by
  simp [Hyperbolic_1.exists_bounded_radical_certificate]

section
variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ} (C : AuxiliaryPolynomialBounds Y n)
  {W : Set (Space_1 n)}

theorem evaluation_chart_descends (hW : W ⊆ C.base) {O : Set (Space_1 n)} {σ : Space_1 n → Y}
    (h : (C.exists_algebraically_closed_lift W).evaluation_chart_condition O σ) : C.evaluation_chart_condition O σ :=
  ⟨h.1, h.2.1.trans hW, h.2.2.1, h.2.2.2⟩

theorem closed_pullback_1 (hW : W ⊆ C.base) {v : Y → Space_1 n} (h : C.Closed_1 v) :
    (C.exists_algebraically_closed_lift W).Closed_1 v :=
  fun O σ hs => h O σ (evaluation_chart_descends C hW hs)

theorem analytic_condition_lift (hW : W ⊆ C.base) {a : Y → Space_1 n} {b : Y → ℂ} (h : C.complex_coordinate_condition_2 a b) :
    (C.exists_algebraically_closed_lift W).complex_coordinate_condition_2 a b :=
  fun O σ hs => h O σ (evaluation_chart_descends C hW hs)

omit [TopologicalSpace Y] in
theorem smooth_lift (hW : W ⊆ C.base) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Y → E} (h : C.Smooth_1 f) : (C.exists_algebraically_closed_lift W).Smooth_1 f :=
  fun x hx => h x (hW hx)

end

theorem prime_specialization_of_uniformizer : auxiliary_lifting_condition := by
  intro exists_map_of_projective_relations h_loc_2340 h_arg_9445 h_loc_15221 h_loc_24806 n Y _ _ C φ F τ A v hC hB hφ hτ hA h_mem_890 wed_100 hFi hH a K ha hK
  have ConvexEquivariantParametrization := exists_map_of_projective_relations.germ n Y C hC
  have entrywise_finite_place_sum := exists_map_of_projective_relations.mass n Y C hC
  have OrthogonalTripotentDecomposition := exists_map_of_projective_relations.form n Y C hC
  have h_loc_12720 := exists_map_of_projective_relations.second
  obtain ⟨hKc, h_le_6544, ha0⟩ := hK
  obtain ⟨IndependentResidueFamily, W, τ', h_le_351, h_loc_22970, hKG, h_loc_8218, h_cont_42, h_loc_4403, h_arg_9954, h_arg_10952, hκ⟩ :=
    h_loc_2340 n C.base K τ hB hKc h_le_6544 hτ (fun y hy => (h_mem_890 y hy).1)
  have hW : W ⊆ C.base := subset_closure.trans h_loc_4403
  have hC' : (C.exists_algebraically_closed_lift W).Num_100 := ConvexEquivariantParametrization.restrict W h_loc_22970 hW
  have h_loc_6775 := exists_map_of_projective_relations.mass n Y (C.exists_algebraically_closed_lift W) hC'
  have hμ' : (C.exists_algebraically_closed_lift W).μ = C.μ.restrict (C.p ⁻¹' W) := rfl
  have hL : ∀ (E : Type) [NormedAddCommGroup E] (g : Y → E), ContinuousOn g C.prime_quotient_substitution_relations →
      ∀ q, MemLp g q (C.exists_algebraically_closed_lift W).μ :=
    fun E _ g hg => ((entrywise_finite_place_sum.cont E g hg).2.2 W h_loc_22970 h_cont_42 h_loc_4403).2
  have h_surj_15 : C.Smooth_1 φ := hφ.1
  have hφc : ContinuousOn φ C.prime_quotient_substitution_relations := (ConvexEquivariantParametrization.smooth ℝ φ h_surj_15).1
  have hvs : C.Smooth_1 v := (OrthogonalTripotentDecomposition.exact v wed_100).1
  have h_loc_10226 : C.Closed_1 v := (OrthogonalTripotentDecomposition.exact v wed_100).2
  have hvc : ContinuousOn v C.prime_quotient_substitution_relations := (ConvexEquivariantParametrization.smooth (Space_1 n) v hvs).1
  have hac : ContinuousOn a C.prime_quotient_substitution_relations := (ConvexEquivariantParametrization.smooth (Space_1 n) a ha).1
  obtain ⟨hbs, noe_100, h_le_7069⟩ := OrthogonalTripotentDecomposition.exists_monic_division_degree_bound a ha
  have analytic_polynomial_condition_of_special_linear : ∀ x ∈ C.prime_quotient_substitution_relations, C.p x ∉ K → C.exists_monic_division_degree_bound a x = 0 := (h_le_7069 K ⟨hKc, h_le_6544, ha0⟩).2.2
  have hbc : ContinuousOn (C.exists_monic_division_degree_bound a) C.prime_quotient_substitution_relations := (ConvexEquivariantParametrization.smooth ℂ (C.exists_monic_division_degree_bound a) hbs).1
  have hpc : ∀ (g : Space_1 n → ℝ), ContinuousOn g C.base → ContinuousOn (fun x => g (C.p x)) C.prime_quotient_substitution_relations :=
    fun g hg => hg.comp hC.cont.continuousOn (fun x hx => hx)
  have h_loc_6168 := hpc τ hτ.continuousOn
  have h_loc_13737 := hpc A hA
  set P := ‖∫ x, exi_114 (v x) (a x) ∂C.μ‖ with hP
  set M := ∫ x, F x * Real.exp (-φ x) ∂C.μ with hM
  set padic_field_derivation := ∫ x, ‖C.exists_monic_division_degree_bound a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)) ∂C.μ with hD0
  set fraction_generator_prime_residue_condition := ∫ x, exists_bounded_radical_certificate (a x) * Real.exp (φ x) ∂(C.exists_algebraically_closed_lift W).μ with h_lt_686
  set V := ∫ x, exists_bounded_radical_certificate (v x) * Real.exp (-φ x) ∂(C.exists_algebraically_closed_lift W).μ with hV
  have first_period_eq : 0 ≤ M := integral_nonneg_of_ae <| entrywise_finite_place_sum.ae_mem_relations.mono fun x hx =>
    mul_nonneg (hH x hx).1 (Real.exp_pos _).le
  have h_loc_9954 : 0 ≤ padic_field_derivation := integral_nonneg_of_ae <| entrywise_finite_place_sum.ae_mem_relations.mono fun x hx => by
    have := h_mem_890 (C.p x) hx
    dsimp only [Pi.zero_apply]
    have : 0 < τ (C.p x) + A (C.p x) := by linarith
    positivity
  have h_loc_19122 : ∫ x, exi_114 (v x) (a x) ∂C.μ = ∫ x, exi_114 (v x) (a x) ∂(C.exists_algebraically_closed_lift W).μ := by
    rw [hμ', setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [entrywise_finite_place_sum.ae_mem_relations] with x hx hxW
    have : a x = 0 := ha0 x hx fun hxK => hxW (h_loc_8218 (hKG hxK))
    simp [this, exi_114]
  have h_loc_1103 : padic_field_derivation = ∫ x, ‖C.exists_monic_division_degree_bound a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))
      ∂(C.exists_algebraically_closed_lift W).μ := by
    rw [hD0, hμ', setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [entrywise_finite_place_sum.ae_mem_relations] with x hx hxW
    have : C.exists_monic_division_degree_bound a x = 0 := analytic_polynomial_condition_of_special_linear x hx fun hxK => hxW (h_loc_8218 (hKG hxK))
    simp [this]
  have h_loc_5772 : ∫ x, F x * Real.exp (-φ x) ∂(C.exists_algebraically_closed_lift W).μ ≤ M := by
    rw [hμ']
    exact setIntegral_le_integral hFi (entrywise_finite_place_sum.ae_mem_relations.mono fun x hx =>
      mul_nonneg (hH x hx).1 (Real.exp_pos _).le)
  have h_ne_5 : Integrable (fun x => exists_bounded_radical_certificate (v x) * Real.exp (-φ x)) (C.exists_algebraically_closed_lift W).μ :=
    memLp_one_iff_integrable.mp (hL ℝ _ ((continuous_complex_coordinate_function.comp_continuousOn hvc).mul
      (Real.continuous_exp.comp_continuousOn hφc.neg)) 1)
  have h_integrable_35 : Integrable (fun x => ‖C.exists_monic_division_degree_bound a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)))
      (C.exists_algebraically_closed_lift W).μ :=
    memLp_one_iff_integrable.mp (hL ℝ _ ((hbc.norm.pow 2).mul ((h_loc_6168.add h_loc_13737).mul
      (Real.continuous_exp.comp_continuousOn hφc))) 1)
  have h_le_891 : Integrable (fun x => F x * Real.exp (-φ x)) (C.exists_algebraically_closed_lift W).μ := by
    rw [hμ']; exact hFi.restrict
  have key : ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      2 * P ≤ t * M + t⁻¹ * padic_field_derivation + ε * ((t⁻¹ + 1) * fraction_generator_prime_residue_condition + V) := by
    intro t ht ε hε congruent_one_pow
    obtain ⟨κ, hκs, h_mem_1116, h_arg_6368, h_arg_5355⟩ := hκ (ε ^ 2) (by positivity)
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Y → ℝ, ψ = fun x => φ x + κ (C.p x) := ⟨_, rfl⟩
    have h_loc_18357 : ∀ x, ψ x = φ x + κ (C.p x) := fun x => by rw [hψ]
    obtain ⟨hψs, h_arg_3554⟩ := OrthogonalTripotentDecomposition.norm_kronecker_eq_mul φ κ h_surj_15 hκs
    rw [← hψ] at hψs h_arg_3554
    have h_loc_9247 : ContinuousOn ψ C.prime_quotient_substitution_relations := (ConvexEquivariantParametrization.smooth ℝ ψ hψs).1
    obtain ⟨c, hc⟩ := ((entrywise_finite_place_sum.cont ℝ ψ h_loc_9247).2.2 W h_loc_22970 h_cont_42 h_loc_4403).1
    have h_measurable_40 : AEStronglyMeasurable ψ (C.exists_algebraically_closed_lift W).μ := by
      rw [hμ']; exact (entrywise_finite_place_sum.cont ℝ ψ h_loc_9247).1.restrict
    have h_loc_10293 : ∀ x ∈ C.prime_quotient_substitution_relations, C.p x ∈ K → ψ x = φ x := fun x _ hxK => by
      rw [h_loc_18357, h_mem_1116 _ hxK, add_zero]
    obtain ⟨α, h_loc_3810, h_loc_13040, h_loc_13558, h_le_4205, h_analytic_3⟩ := h_arg_9445 n Y (C.exists_algebraically_closed_lift W) ψ c a v (C.exists_monic_division_degree_bound a) hC'
      (h_loc_9247.mono fun x hx => hW hx) (fun x hx => by simpa [Real.norm_eq_abs] using hc x hx)
      (hL _ a hac 2) (analytic_condition_lift C hW noe_100) (hL _ v hvc 2) (closed_pullback_1 C hW h_loc_10226)
    obtain ⟨h_loc_20039, h_le_3096⟩ := h_loc_15221 n Y (C.exists_algebraically_closed_lift W) ψ τ' α (C.exists_monic_division_degree_bound a) hC' (smooth_lift C hW hψs)
      h_arg_9954 h_loc_3810 (hL _ _ hbc 2) h_loc_13040 h_loc_13558
    have h_integrable_43 : Integrable (fun x => local_derivation_defect τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.exists_monic_division_degree_bound a x))
        (C.exists_algebraically_closed_lift W).μ := h_loc_20039
    have h_le_8188 : ∫ x, local_derivation_defect τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.exists_monic_division_degree_bound a x) ∂(C.exists_algebraically_closed_lift W).μ ≤ 0 :=
      h_le_3096
    have h_loc_5862 : Integrable (fun x => exists_bounded_radical_certificate (α x) * Real.exp (-ψ x)) (C.exists_algebraically_closed_lift W).μ := by
      have h1 : Integrable (fun x => exists_bounded_radical_certificate (α x)) (C.exists_algebraically_closed_lift W).μ := by
        have h_loc_17278 := h_loc_3810.aestronglyMeasurable
        refine Integrable.mono' (((memLp_two_iff_integrable_sq_norm h_loc_17278).mp h_loc_3810).const_mul n)
          (continuous_complex_coordinate_function.comp_aestronglyMeasurable h_loc_17278) (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (hyperbolic_bound_nonneg _)]
        exact (exists_map_of_projective_relations.first.bound n (fun _ => 0) 0 (α x) 0).2.2.2
      refine h1.mul_bdd (c := Real.exp c)
        (Real.continuous_exp.comp_aestronglyMeasurable h_measurable_40.neg) ?_
      filter_upwards [h_loc_6775.ae_mem_relations] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have := hc x hx
      rw [Real.norm_eq_abs] at this
      linarith [neg_le_abs (ψ x)]
    have h_le_6079 : 0 ≤ ∫ x, exists_bounded_radical_certificate (α x) * Real.exp (-ψ x) ∂(C.exists_algebraically_closed_lift W).μ :=
      integral_nonneg fun x => mul_nonneg (hyperbolic_bound_nonneg _) (Real.exp_pos _).le
    have h_mem_2496 : ∫ x, exists_bounded_radical_certificate (a x) * Real.exp (ψ x) ∂(C.exists_algebraically_closed_lift W).μ = fraction_generator_prime_residue_condition := by
      rw [h_lt_686]
      refine integral_congr_ae ?_
      filter_upwards [h_loc_6775.ae_mem_relations] with x hx
      by_cases hxK : C.p x ∈ K
      · rw [h_loc_10293 x (hW hx) hxK]
      · simp [ha0 x (hW hx) hxK, radical_zero_1]
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x ∈ (C.exists_algebraically_closed_lift W).prime_quotient_substitution_relations, 2 * ‖exi_114 (v x) (Real.exp (-ψ x) • α x)‖ ≤
        t * (F x * Real.exp (-φ x)) + t⁻¹ * (local_derivation_defect τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.exists_monic_division_degree_bound a x) +
          ‖C.exists_monic_division_degree_bound a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))) +
        (t⁻¹ * ε ^ 2 + ε) * (exists_bounded_radical_certificate (α x) * Real.exp (-ψ x)) + ε * (exists_bounded_radical_certificate (v x) * Real.exp (-φ x)) := by
      intro x hxW
      have hx : x ∈ C.prime_quotient_substitution_relations := hW hxW
      have hy : (ψ ∘ C.sec x) (C.p x) = ψ x := by rw [Function.comp_apply, ConvexEquivariantParametrization.sec_proj_eq_self x hx]
      obtain ⟨hF0, hQ⟩ := hH x hx
      have h_le_6719 : 0 ≤ τ' (C.p x) := h_arg_9954.2.2.2 _
      have h_loc_12965 : C.norm_kronecker_eq_mul ψ x (α x) = C.norm_kronecker_eq_mul φ x (α x) + mem_weight_subgroup_of_block_diagonal κ (C.p x) (α x) := h_arg_3554 x hx (α x)
      obtain ⟨h_loc_8506, h_le_598⟩ := h_arg_6368 (C.p x) hx
      have number_field_polynomial_4 : 0 ≤ (t⁻¹ * ε ^ 2 + ε) * (exists_bounded_radical_certificate (α x) * Real.exp (-ψ x)) := by
        have := hyperbolic_bound_nonneg (α x); positivity
      have double_block_equiv_1 : 0 ≤ ε * (exists_bounded_radical_certificate (v x) * Real.exp (-φ x)) := by
        have := hyperbolic_bound_nonneg (v x); positivity
      have specialize_rename_eq_aeval : 0 ≤ t * (F x * Real.exp (-φ x)) := by positivity
      by_cases h_loc_22605 : C.p x ∈ IndependentResidueFamily
      · have exi_115 : τ' =ᶠ[𝓝 (C.p x)] τ := eventuallyEq_of_mem (h_le_351.mem_nhds h_loc_22605) h_arg_10952
        have h_loc_18371 : τ' (C.p x) = τ (C.p x) := h_arg_10952 h_loc_22605
        have hlv : mem_weight_subgroup_of_block_diagonal τ' (C.p x) (α x) = mem_weight_subgroup_of_block_diagonal τ (C.p x) (α x) :=
          (h_loc_12720.real_function_condition n τ' τ (C.p x) (α x)).2 exi_115
        have hrd : complex_directional_term τ' (C.p x) (α x) = complex_directional_term τ (C.p x) (α x) := directional_term_congr exi_115 _
        have h1 := (h_loc_24806 n τ' (ψ ∘ C.sec x) (C.p x) (v x) (α x) (C.exists_monic_division_degree_bound a x) (F x) (A (C.p x))
          (C.norm_kronecker_eq_mul φ x (α x)) (φ x) t ε ht hε hF0 h_le_6719
          (show C.norm_kronecker_eq_mul φ x (α x) ≤ C.norm_kronecker_eq_mul ψ x (α x) by rw [h_loc_12965]; linarith [h_le_598 (α x)])
          (by rw [hy, h_loc_18357]; linarith)).1 (h_mem_890 _ hx).2
          (by rw [h_loc_18371, hlv, hrd]; exact (hQ (α x)).1) (by rw [h_loc_18371, hlv, hrd]; exact (hQ (α x)).2)
        rw [hy, h_loc_18371] at h1
        have hbe : ‖C.exists_monic_division_degree_bound a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (ψ x)) =
            ‖C.exists_monic_division_degree_bound a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)) := by
          by_cases hxK : C.p x ∈ K
          · rw [h_loc_10293 x hx hxK]
          · simp [analytic_polynomial_condition_of_special_linear x hx hxK]
        rw [hbe] at h1
        linarith
      · have h_mem_1043 : C.p x ∈ W \ IndependentResidueFamily := ⟨hxW, h_loc_22605⟩
        have hbx : C.exists_monic_division_degree_bound a x = 0 := analytic_polynomial_condition_of_special_linear x hx fun hxK => h_loc_22605 (hKG hxK)
        obtain ⟨h_loc_8836, h_loc_5480⟩ := h_arg_5355 _ h_mem_1043
        have h2 := (h_loc_24806 n τ' (ψ ∘ C.sec x) (C.p x) (v x) (α x) (C.exists_monic_division_degree_bound a x) (F x) (A (C.p x))
          (mem_weight_subgroup_of_block_diagonal κ (C.p x) (α x)) (φ x) t ε ht hε hF0 h_le_6719
          (show mem_weight_subgroup_of_block_diagonal κ (C.p x) (α x) ≤ C.norm_kronecker_eq_mul ψ x (α x) by
            rw [h_loc_12965]; linarith [hφ.2 x hx (α x)])
          (by rw [hy, h_loc_18357]; linarith)).2 (h_loc_5480 (α x)) (by
            rw [hy, h_loc_18357, neg_add, Real.exp_add]
            have := mul_le_mul_of_nonneg_left h_loc_8836 (Real.exp_pos (-φ x)).le
            linarith)
        rw [hy] at h2
        rw [hbx]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
          add_zero]
        linarith
    have hmi : Integrable (fun x => t * (F x * Real.exp (-φ x)) + t⁻¹ *
        (local_derivation_defect τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.exists_monic_division_degree_bound a x) +
          ‖C.exists_monic_division_degree_bound a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))) +
        (t⁻¹ * ε ^ 2 + ε) * (exists_bounded_radical_certificate (α x) * Real.exp (-ψ x)) + ε * (exists_bounded_radical_certificate (v x) * Real.exp (-φ x)))
        (C.exists_algebraically_closed_lift W).μ :=
      (((h_le_891.const_mul t).add ((h_integrable_43.add h_integrable_35).const_mul t⁻¹)).add (h_loc_5862.const_mul _)).add
        (h_ne_5.const_mul ε)
    have hmono : 2 * P ≤ ∫ x, (t * (F x * Real.exp (-φ x)) + t⁻¹ *
        (local_derivation_defect τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.exists_monic_division_degree_bound a x) +
          ‖C.exists_monic_division_degree_bound a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))) +
        (t⁻¹ * ε ^ 2 + ε) * (exists_bounded_radical_certificate (α x) * Real.exp (-ψ x)) + ε * (exists_bounded_radical_certificate (v x) * Real.exp (-φ x)))
        ∂(C.exists_algebraically_closed_lift W).μ := by
      rw [hP, h_loc_19122, h_analytic_3]
      calc 2 * ‖∫ x, exi_114 (v x) (Real.exp (-ψ x) • α x) ∂(C.exists_algebraically_closed_lift W).μ‖
          ≤ 2 * ∫ x, ‖exi_114 (v x) (Real.exp (-ψ x) • α x)‖ ∂(C.exists_algebraically_closed_lift W).μ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num)
        _ = ∫ x, 2 * ‖exi_114 (v x) (Real.exp (-ψ x) • α x)‖ ∂(C.exists_algebraically_closed_lift W).μ :=
            (integral_const_mul _ _).symm
        _ ≤ _ := integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hmi
            (h_loc_6775.ae_mem_relations.mono exists_ad_nilpotent_eigenvector_of_row_pairings)
    rw [integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_add h_integrable_43 h_integrable_35, ← h_loc_1103] at hmono
    any_goals first
      | exact ((h_le_891.const_mul t).add ((h_integrable_43.add h_integrable_35).const_mul t⁻¹)).add (h_loc_5862.const_mul _)
      | exact h_ne_5.const_mul ε
      | exact (h_le_891.const_mul t).add ((h_integrable_43.add h_integrable_35).const_mul t⁻¹)
      | exact h_loc_5862.const_mul _
      | exact h_le_891.const_mul t
      | exact (h_integrable_43.add h_integrable_35).const_mul t⁻¹
    have s1 := mul_le_mul_of_nonneg_left h_loc_5772 ht.le
    have s2 := mul_le_mul_of_nonneg_left h_le_8188 (inv_nonneg.2 ht.le)
    have hk : t⁻¹ * ε ^ 2 + ε ≤ ε * (t⁻¹ + 1) := by
      have : ε ^ 2 ≤ ε := by nlinarith
      nlinarith [inv_nonneg.2 ht.le]
    have mul_vec_eq_zero_of_det_ne_zero := mul_le_mul hk (h_le_4205.trans h_mem_2496.le) h_le_6079 (by positivity)
    nlinarith
  have grading_compatibility_of_conjugation : ∀ t : ℝ, 0 < t → 2 * P ≤ t * M + t⁻¹ * padic_field_derivation := fun t ht =>
    le_of_le_add_small_error (key t ht)
  exact reduced_gram_coordinate_bound (norm_nonneg _) first_period_eq h_loc_9954 grading_compatibility_of_conjugation

end measure_condition_of_continuity

theorem measure_condition_of_continuity : auxiliary_lifting_condition := by
  exact measure_condition_of_continuity.prime_specialization_of_uniformizer

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
