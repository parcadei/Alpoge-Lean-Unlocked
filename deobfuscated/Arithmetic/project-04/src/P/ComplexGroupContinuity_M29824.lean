import P.ModelLiftingPrinciples_M51216

open Set Filter Topology Metric Complex

namespace w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints

theorem complex_group_continuity : analytic_function_differentiability := by
  intro X Z G _ _ _ _ p σ r hP hσ hC
  choose pre hpre using fun x : X => hP.surj x (mem_univ x)
  rcases le_or_gt r 0 with hr | hr
  · refine ⟨fun s => pre (σ s), ?_, fun s => hpre _⟩
    rw [ball_eq_empty.mpr hr, empty_sdiff]
    exact continuousOn_empty _
  set H : Set ℂ := {w | w.re < Real.log r} with hH
  have h_loc_17453 : IsOpen H := isOpen_lt continuous_re continuous_const
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ w ∈ H, exp w ∈ ball (0 : ℂ) r \ {0} := by
    intro w hw
    refine ⟨?_, exp_ne_zero w⟩
    rw [mem_ball_zero_iff, norm_exp]
    calc Real.exp w.re < Real.exp (Real.log r) := Real.exp_lt_exp.mpr hw
      _ = r := Real.exp_log hr
  have eva_108 : ∀ s ∈ ball (0 : ℂ) r \ {0}, s ≠ 0 := fun s hs => by simpa using hs.2
  have exh_100 : ∀ s ∈ ball (0 : ℂ) r \ {0}, log s ∈ H := by
    intro s hs
    have h := hs.1
    rw [mem_ball_zero_iff] at h
    show (log s).re < Real.log r
    rw [log_re]
    exact Real.log_lt_log (norm_pos_iff.mpr (eva_108 s hs)) h
  have hmem : ((Real.log r - 1 : ℝ) : ℂ) ∈ H := by simp [hH]
  have : ContractibleSpace H := (convex_halfSpace_re_lt (Real.log r)).contractibleSpace ⟨_, hmem⟩
  have : LocallyPathConnectedSpace H := h_loc_17453.locallyPathConnectedSpace
  have local_orbit_comparison : IsCoveringMap p := isCoveringMap_iff_isCoveringMapOn_univ.mpr hP.covering
  let f : C(H, X) := ⟨fun w => σ (exp w),
    hσ.comp_continuous (continuous_exp.comp continuous_subtype_val) fun w => parabolic_lie_automorphism_exp_of_nilpotent_ad w w.2⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := local_orbit_comparison.existsUnique_continuousMap_lifts f ⟨_, hmem⟩ (pre _) (hpre _)
  have h_loc_4252 : ∀ w : H, p (F w) = σ (exp w) := fun w => congr_fun hF w
  have hT : ∀ w ∈ H, w + 2 * Real.pi * I ∈ H := fun w hw => by simpa [hH] using hw
  let T : H → H := fun w => ⟨w + 2 * Real.pi * I, hT w w.2⟩
  have hme_102 : Continuous T := (continuous_subtype_val.add continuous_const).subtype_mk _
  have h_mem_894 : ∀ w : H, p (F (T w)) = p (F w) := fun w => by
    rw [h_loc_4252, h_loc_4252]
    exact congrArg σ (exp_periodic w.1)
  obtain ⟨g, hg, -⟩ := hP.trans (F ⟨_, hmem⟩) (F (T ⟨_, hmem⟩)) (mem_univ _) (h_mem_894 _)
  have hshift : ∀ w, F (T w) = g • F w := by
    have := local_orbit_comparison.eq_of_comp_eq (F.continuous.comp hme_102) ((hP.cont g).comp F.continuous)
      (funext fun w => by simp only [Function.comp_apply, hP.inv, h_mem_894]) ⟨_, hmem⟩ hg.symm
    exact fun w => congr_fun this w
  obtain ⟨ρ, h_loc_5280, h_lt_505, hρr⟩ := (hC.and (Ioo_mem_nhdsGT hr)).exists
  have h_mem_1183 : ∀ θ : ℝ, (Real.log ρ : ℂ) + θ * I ∈ H := fun θ => by
    simpa [hH] using Real.log_lt_log h_lt_505 hρr
  let γ : ℝ → Z := fun θ => F ⟨_, h_mem_1183 θ⟩
  have h_loc_1431 : Continuous γ :=
    F.continuous.comp ((continuous_const.add (continuous_ofReal.mul continuous_const)).subtype_mk _)
  have hg1 : g = 1 := by
    refine h_loc_5280 γ h_loc_1431.continuousOn (fun θ _ => ?_) g ?_
    · show p (F _) = _
      rw [h_loc_4252]
      congr 1
      rw [circleMap, exp_add, ← ofReal_exp, Real.exp_log h_lt_505, zero_add]
    · have : (⟨_, h_mem_1183 (2 * Real.pi)⟩ : H) = T ⟨_, h_mem_1183 0⟩ := Subtype.ext (by
        simp only [T]
        push_cast
        ring)
      show F _ = g • F _
      rw [this, hshift]
  classical
  let h_loc_5462 : ℂ → Z := fun w => if h : w ∈ H then F ⟨w, h⟩ else pre (σ 0)
  have h_loc_16605 : ∀ w (h : w ∈ H), h_loc_5462 w = F ⟨w, h⟩ := fun w h => dite_eq_left h
  have h_monic_44 : Function.Periodic h_loc_5462 (2 * Real.pi * I) := by
    intro w
    by_cases h : w ∈ H
    · rw [h_loc_16605 w h, h_loc_16605 _ (hT w h)]
      have := hshift ⟨w, h⟩
      rwa [hg1, one_smul] at this
    · have h' : w + 2 * Real.pi * I ∉ H := by simpa [hH] using h
      simp only [h_loc_5462, dite_eq_right h, dite_eq_right h']
  have h_cont_71 : ContinuousOn h_loc_5462 H := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext w
    exact h_loc_16605 w w.2
  let τ : ℂ → Z := fun s => if s ∈ ball (0 : ℂ) r \ {0} then h_loc_5462 (log s) else pre (σ s)
  have hτ : ∀ s ∈ ball (0 : ℂ) r \ {0}, τ s = h_loc_5462 (log s) := fun s hs => ite_eq_left hs
  have h_mem_1166 : ∀ w ∈ H, τ (exp w) = h_loc_5462 w := by
    intro w hw
    rw [hτ _ (parabolic_lie_automorphism_exp_of_nilpotent_ad w hw)]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp (exp_log (exp_ne_zero w))
    rw [hn, h_monic_44.int_mul n w]
  refine ⟨τ, ?_, fun s => ?_⟩
  · have hD : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
    rw [continuousOn_open_iff hD]
    intro t ht
    have : ball (0 : ℂ) r \ {0} ∩ τ ⁻¹' t = exp '' (H ∩ h_loc_5462 ⁻¹' t) := by
      ext s
      constructor
      · rintro ⟨hs, hst⟩
        refine ⟨log s, ⟨exh_100 s hs, ?_⟩, exp_log (eva_108 s hs)⟩
        show h_loc_5462 (log s) ∈ t
        rw [← hτ s hs]
        exact hst
      · rintro ⟨w, ⟨hw, hwt⟩, rfl⟩
        refine ⟨parabolic_lie_automorphism_exp_of_nilpotent_ad w hw, ?_⟩
        show τ (exp w) ∈ t
        rw [h_mem_1166 w hw]
        exact hwt
    rw [this]
    exact isOpenMap_exp _ ((continuousOn_open_iff h_loc_17453).mp h_cont_71 t ht)
  · by_cases hs : s ∈ ball (0 : ℂ) r \ {0}
    · rw [hτ s hs, h_loc_16605 _ (exh_100 s hs), h_loc_4252]
      exact congrArg σ (exp_log (eva_108 s hs))
    · simp only [τ, ite_eq_right hs, hpre]

end w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
