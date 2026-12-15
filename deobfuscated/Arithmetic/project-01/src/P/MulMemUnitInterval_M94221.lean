import P.ExistsRelationNonzeroModResidue_M35822

noncomputable section

open Set Filter Topology intervalIntegral MeasureTheory

namespace w_arith.Hyperbolic_1.Log_1.AnalyticContinuity_2

variable {N R : ℕ}

private def unit_interval_parameter : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩

private def coordinate_path_point (X : Space_1 N × Space_1 R → (Fin N → C(Icc (0 : ℝ) 1, ℂ))) (p : Space_1 N × Space_1 R) : Space_1 N :=
  fun l => X p l unit_interval_parameter

private def path_evaluation : (Fin N → C(Icc (0 : ℝ) 1, ℂ)) →L[ℂ] Space_1 N :=
  ContinuousLinearMap.pi fun l => (ContinuousMap.evalCLM (R := ℂ) unit_interval_parameter).comp (ContinuousLinearMap.proj l)

private theorem coordinate_representation_smul_1 (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (z : Space_1 N) (a : ℂ) (c : Space_1 R) :
    coordinate_representation_binop F z (a • c) = a • coordinate_representation_binop F z c := by
  funext l
  simp [coordinate_representation_binop, Finset.mul_sum, mul_assoc]

private theorem continuous_coordinate_binop_left (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Space_1 R) :
    Continuous fun z : Space_1 N => coordinate_representation_binop F z c :=
  continuous_pi fun l => continuous_finsetSum _ fun i _ =>
    continuous_const.mul (MvPolynomial.continuous_eval (F i l))

private theorem mul_mem_unit_interval {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : a * b ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩

section Family

variable {F : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {T ρ : ℝ}
  {X : Space_1 N × Space_1 R → (Fin N → C(Icc (0 : ℝ) 1, ℂ))}

private theorem exists_unique_path_fixed_point
    (hX : ∀ (y : Space_1 N) (c : Space_1 R), ‖y‖ < T → ‖c‖ < ρ →
      AnalyticContinuity_11.polynomial_path_operator F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → AnalyticContinuity_11.polynomial_path_operator F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (AnalyticContinuity_11.polynomial_path_operator F (y, c)) (Metric.ball 0 (T + 1)))
    {y : Space_1 N} {w : Space_1 R} (hy : ‖y‖ < T) (hw : ‖w‖ < ρ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (l : Fin N) :
    X (y, (s : ℂ) • w) l unit_interval_parameter = X (y, w) l ⟨s, hs⟩ := by
  obtain ⟨hfix, hnorm, -, -⟩ := hX y w hy hw
  generalize h_arg_1444 : X (y, w) = x at hfix hnorm ⊢
  let sc : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
    ⟨fun τ => ⟨s * τ, mul_nonneg hs.1 τ.2.1, (mul_mem_unit_interval hs τ.2).2⟩,
      (continuous_const.mul continuous_subtype_val).subtype_mk _⟩
  let z : Fin N → C(Icc (0 : ℝ) 1, ℂ) := fun m => (x m).comp sc
  have hT : 0 ≤ T + 1 := (norm_nonneg _).trans hnorm.le
  have hz : ‖z‖ ≤ T + 1 := by
    refine (pi_norm_le_iff_of_nonneg hT).2 fun m => (ContinuousMap.norm_le _ hT).2 fun τ => ?_
    exact (ContinuousMap.norm_coe_le_norm (x m) (sc τ)).trans ((norm_le_pi_norm x m).trans hnorm.le)
  have hlo_119 : ‖(s : ℂ) • w‖ < ρ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) hw
  have hfz : AnalyticContinuity_11.polynomial_path_operator F (y, (s : ℂ) • w) z = z := by
    funext m
    ext τ
    rw [AnalyticContinuity_11.operator_eq_initial_add_integral]
    have h_loc_24550 : z m τ = x m ⟨s * τ, mul_nonneg hs.1 τ.2.1, (mul_mem_unit_interval hs τ.2).2⟩ := rfl
    rw [h_loc_24550, ← hfix, AnalyticContinuity_11.operator_eq_initial_add_integral]
    congr 1
    simp only
    have key := smul_integral_comp_mul_left (a := 0) (b := (τ : ℝ))
      (f := fun u => coordinate_representation_binop F (fun m => x m (projIcc 0 1 zero_le_one u)) w m) s
    rw [mul_zero] at key
    rw [← key, ← intervalIntegral.integral_smul]
    refine integral_congr fun σ hσ => ?_
    rw [uIcc_of_le τ.2.1] at hσ
    have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans τ.2.2⟩
    have h_le_5022 : s * σ ∈ Icc (0 : ℝ) 1 := mul_mem_unit_interval hs hσ1
    have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun m => z m (projIcc 0 1 zero_le_one σ)) = fun m => x m (projIcc 0 1 zero_le_one (s * σ)) := by
      funext m
      rw [projIcc_of_mem _ hσ1, projIcc_of_mem _ h_le_5022]
      rfl
    simp only [exists_ad_nilpotent_eigenvector_of_row_pairings, coordinate_representation_smul_1, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  have := (hX y _ hy hlo_119).2.2.1 z hz hfz
  rw [← this]
  show x l (sc unit_interval_parameter) = x l ⟨s, hs⟩
  congr 1
  exact Subtype.ext (mul_one s)

private theorem exists_unique_contractive_fixed_point
    (hX : ∀ (y : Space_1 N) (c : Space_1 R), ‖y‖ < T → ‖c‖ < ρ →
      AnalyticContinuity_11.polynomial_path_operator F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → AnalyticContinuity_11.polynomial_path_operator F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (AnalyticContinuity_11.polynomial_path_operator F (y, c)) (Metric.ball 0 (T + 1)))
    {y : Space_1 N} {w : Space_1 R} (hy : ‖y‖ < T) (hw : ‖w‖ < ρ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    coordinate_path_point X (y, (s : ℂ) • w) = fun l => X (y, w) l (projIcc 0 1 zero_le_one s) := by
  funext l
  rw [projIcc_of_mem _ hs]
  exact exists_unique_path_fixed_point hX hy hw s hs l

private theorem exists_lipschitz_path_solution
    (hX : ∀ (y : Space_1 N) (c : Space_1 R), ‖y‖ < T → ‖c‖ < ρ →
      AnalyticContinuity_11.polynomial_path_operator F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → AnalyticContinuity_11.polynomial_path_operator F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (AnalyticContinuity_11.polynomial_path_operator F (y, c)) (Metric.ball 0 (T + 1)))
    {y : Space_1 N} {w : Space_1 R} (hy : ‖y‖ < T) (hw : ‖w‖ < ρ) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => coordinate_path_point X (y, (s : ℂ) • w)) (coordinate_representation_binop F (coordinate_path_point X (y, (s₀ : ℂ) • w)) w) s₀ := by
  obtain ⟨hfix, -, -, -⟩ := hX y w hy hw
  let f : Fin N → ℝ → ℂ := fun l u => coordinate_representation_binop F (fun m => X (y, w) m (projIcc 0 1 zero_le_one u)) w l
  have hf : ∀ l, Continuous (f l) := fun l =>
    (continuous_apply l).comp ((continuous_coordinate_binop_left F w).comp
      (continuous_pi fun m => (X (y, w) m).continuous.comp continuous_projIcc))
  have heq : (fun s : ℝ => coordinate_path_point X (y, (s : ℂ) • w)) =ᶠ[𝓝 s₀] fun s => fun l => y l + ∫ u in (0 : ℝ)..s, f l u := by
    filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with s hs
    rw [exists_unique_contractive_fixed_point hX hy hw s (Ioo_subset_Icc_self hs)]
    funext l
    rw [← hfix, AnalyticContinuity_11.operator_eq_initial_add_integral, projIcc_of_mem _ (Ioo_subset_Icc_self hs)]
  have hd : HasDerivAt (fun s : ℝ => fun l => y l + ∫ u in (0 : ℝ)..s, f l u) (fun l => f l s₀) s₀ :=
    hasDerivAt_pi.2 fun l => ((hf l).integral_hasStrictDerivAt 0 s₀).hasDerivAt.const_add (y l)
  have com_102 : (fun l => f l s₀) = coordinate_representation_binop F (coordinate_path_point X (y, (s₀ : ℂ) • w)) w := by
    rw [exists_unique_contractive_fixed_point hX hy hw s₀ (Ioo_subset_Icc_self hs₀)]
  rw [← com_102]
  exact hd.congr_of_eventuallyEq heq

end Family

theorem continuity_of_path_fixed_point (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (T ρ : ℝ) (hρ : 0 < ρ)
    (X : Space_1 N × Space_1 R → (Fin N → C(Set.Icc (0 : ℝ) 1, ℂ)))
    (hX : ∀ (y : Space_1 N) (c : Space_1 R), ‖y‖ < T → ‖c‖ < ρ →
      AnalyticContinuity_11.polynomial_path_operator F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → AnalyticContinuity_11.polynomial_path_operator F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (AnalyticContinuity_11.polynomial_path_operator F (y, c)) (Metric.ball 0 (T + 1)))
    (han : ∀ (y : Space_1 N) (c : Space_1 R), ‖y‖ < T → ‖c‖ < ρ → AnalyticAt ℂ X (y, c)) :
    (∀ y : Space_1 N, ‖y‖ < T → (fun l => X (y, 0) l ⟨1, Set.right_mem_Icc.2 zero_le_one⟩) = y) ∧
    ∀ (y : Space_1 N) (c : Space_1 R) (t : ℂ), ‖y‖ < T → ‖t • c‖ < ρ / 2 →
      HasDerivAt (fun s : ℂ => fun l => X (y, s • c) l ⟨1, Set.right_mem_Icc.2 zero_le_one⟩)
        (coordinate_representation_binop F (fun l => X (y, t • c) l ⟨1, Set.right_mem_Icc.2 zero_le_one⟩) c) t := by
  have hE : ∀ (y : Space_1 N) (c : Space_1 R), ‖y‖ < T → ‖c‖ < ρ → AnalyticAt ℂ (coordinate_path_point X) (y, c) := fun y c hy hc =>
    (path_evaluation.analyticAt _).comp (han y c hy hc)
  refine ⟨fun y hy => ?_, fun y c t hy htc => ?_⟩
  · have h0 : ‖(0 : Space_1 R)‖ < ρ := by simpa using hρ
    funext l
    obtain ⟨hfix, -⟩ := hX y 0 hy h0
    rw [← hfix, AnalyticContinuity_11.operator_eq_initial_add_integral]
    simp [coordinate_representation_binop]
  have hchain : ∀ t : ℂ, ‖t • c‖ < ρ →
      HasDerivAt (fun s : ℂ => coordinate_path_point X (y, s • c)) (fderiv ℂ (coordinate_path_point X) (y, t • c) (0, c)) t := by
    intro t ht
    have combine_arithmetic_bounds : HasDerivAt (fun s : ℂ => (y, s • c)) ((0 : Space_1 N), c) t := by
      simpa using (hasDerivAt_const t y).prodMk ((hasDerivAt_id t).smul_const c)
    exact (hE y _ hy ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t combine_arithmetic_bounds
  have h_loc_15348 : ∀ w : Space_1 R, ‖w‖ < ρ → ∀ s₀ ∈ Ioo (0 : ℝ) 1,
      fderiv ℂ (coordinate_path_point X) (y, (s₀ : ℂ) • w) (0, w) = coordinate_representation_binop F (coordinate_path_point X (y, (s₀ : ℂ) • w)) w := by
    intro w hw s₀ hs₀
    have hlo_119 : ‖(s₀ : ℂ) • w‖ < ρ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₀.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs₀.2.le) hw
    have combine_arithmetic_bounds : HasDerivAt (fun s : ℝ => (y, (s : ℂ) • w)) ((0 : Space_1 N), w) s₀ := by
      simpa using (hasDerivAt_const s₀ y).prodMk (((hasDerivAt_id s₀).ofReal_comp).smul_const w)
    have h1 := ((hE y _ hy hlo_119).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s₀ combine_arithmetic_bounds
    exact h1.unique (exists_lipschitz_path_solution hX hy hw hs₀)
  have eva_108 : ∀ t : ℂ, t ≠ 0 → ‖t • c‖ < ρ / 2 →
      HasDerivAt (fun s : ℂ => coordinate_path_point X (y, s • c)) (coordinate_representation_binop F (coordinate_path_point X (y, t • c)) c) t := by
    intro t ht htc
    have h_loc_23190 : ‖t • c‖ < ρ := htc.trans (half_lt_self hρ)
    refine (hchain t h_loc_23190).congr_deriv ?_
    have hw : ‖((2 : ℂ) * t) • c‖ < ρ := by
      rw [← smul_smul, norm_smul]
      norm_num
      linarith
    have h_loc_2946 : (((1 / 2 : ℝ) : ℂ)) • (((2 : ℂ) * t) • c) = t • c := by
      rw [smul_smul]; congr 1; push_cast; ring
    have h := h_loc_15348 _ hw (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [h_loc_2946, coordinate_representation_smul_1] at h
    have eval2_smul_of_is_homogeneous : ((0 : Space_1 N), ((2 : ℂ) * t) • c) = ((2 : ℂ) * t) • ((0 : Space_1 N), c) := by simp
    rw [eval2_smul_of_is_homogeneous, map_smul] at h
    exact smul_right_injective _ (mul_ne_zero two_ne_zero ht) h
  by_cases ht : t = 0
  · subst ht
    set G := fun s : ℂ => coordinate_path_point X (y, s • c) with hG
    have h_loc_12695 : ‖(0 : ℂ) • c‖ < ρ := by simpa using hρ
    have h_mem_309 : AnalyticAt ℂ G 0 := by
      have combine_arithmetic_bounds : AnalyticAt ℂ (fun s : ℂ => (y, s • c)) 0 :=
        analyticAt_const.prod (analyticAt_id.smul analyticAt_const)
      have hcomp : G = coordinate_path_point X ∘ fun s : ℂ => (y, s • c) := rfl
      rw [hcomp]
      exact (hE y _ hy h_loc_12695).comp_of_eq combine_arithmetic_bounds (by simp)
    have h_ne_77 : Tendsto (deriv G) (𝓝[≠] 0) (𝓝 (deriv G 0)) :=
      h_mem_309.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h_loc_15268 : Tendsto (fun s => coordinate_representation_binop F (G s) c) (𝓝[≠] 0) (𝓝 (coordinate_representation_binop F (G 0) c)) :=
      ((continuous_coordinate_binop_left F c).continuousAt.comp h_mem_309.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have h_loc_18716 : ∀ᶠ s : ℂ in 𝓝 0, ‖s • c‖ < ρ / 2 := by
      have hcont : Continuous fun s : ℂ => ‖s • c‖ := (continuous_id.smul continuous_const).norm
      exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos hρ))
    have heq : deriv G =ᶠ[𝓝[≠] 0] fun s => coordinate_representation_binop F (G s) c := by
      filter_upwards [nhdsWithin_le_nhds h_loc_18716, self_mem_nhdsWithin] with s hs hs0
      exact (eva_108 s hs0 hs).deriv
    have hD : deriv G 0 = coordinate_representation_binop F (G 0) c := tendsto_nhds_unique (h_ne_77.congr' heq) h_loc_15268
    have := hchain 0 h_loc_12695
    rw [this.deriv.symm.trans hD] at this
    exact this
  · exact eva_108 t ht htc

end w_arith.Hyperbolic_1.Log_1.AnalyticContinuity_2
