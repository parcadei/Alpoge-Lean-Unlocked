import P.ModelLiftingPrinciples_M96740
import P.ExistsContinuousRootBranch_M09590
import P.GraphMemConnectedComponent_M20512
import P.LocalRectangleRegularity_M38863
import P.MemConnectedComponentOfQuotEq_M28288

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace

open SeparableRootFrame ContinuousPolynomial_1

variable {k d : ℕ}

private def quotient_transport_condition (S : Frame k d) (u : GaloisEquivariantPlaneData k d) (a b h h' r : ℝ) (β : ℂ) (z : ℂ × ℂ)
    (q : Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w) : Prop :=
  ∃ ε > 0, ball z.1 ε ⊆ ball β r \ {β} ∧ ∃ g : ℂ → ℂ, ContinuousOn g (ball z.1 ε) ∧ g z.1 = z.2 ∧
    (∀ T ∈ ball z.1 ε, (u.F T).IsRoot (g T)) ∧
    (∀ T ∈ ball z.1 ε, β.re < T.re → ∃ j, g T = S.Y j (u, T.re, T.im) ∧ Quot.mk _ j = q) ∧
    (∀ T ∈ ball z.1 ε, T.re < β.re →
      ∃ i, g T = S.Y i (u, T.re, T.im) ∧ Quot.mk _ (S.M u a b h i) = q)

private theorem residue_comparison_rectangle (hP : IndexedResidueComparison) (hC : small_range_local_constancy) (S : Frame k d)
    (u : GaloisEquivariantPlaneData k d) {a b h h' r : ℝ} {β : ℂ} (hk : 0 < k) (twisted_real_part_cosine_bound : β.re ∈ Ioo a b)
    (has_fderiv_at_im_of_has_deriv_at : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → EquivariantDomainMap u x t) (hr : 0 < r)
    (height_bound_scaled_monomial : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') :
    Nat.card (ConnectedComponents (u.has_100 (ball β r \ {β}))) =
      Nat.card (Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w) := by
  classical
  set E := u.has_100 (ball β r \ {β}) with hE
  set Q := Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w with hQ
  have h_loc_11649 : ∀ z, z ∈ E ↔ z.1 ∈ ball β r \ {β} ∧ (u.F z.1).Separable ∧ (u.F z.1).IsRoot z.2 :=
    fun z => Iff.rfl
  have h_loc_14752 : ∀ T ∈ ball β r, T.re ∈ Icc a b := fun T hT => Ioo_subset_Icc_self (height_bound_scaled_monomial T hT).1
  have h_loc_17868 : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ t, EquivariantDomainMap u T.re t :=
    fun T hT eva_108 t => hreg _ (h_loc_14752 T hT) t (Or.inl eva_108)
  have hsep : ∀ T ∈ ball β r \ {β}, (u.F T).Separable := by
    rintro T ⟨hT, h_loc_22088⟩
    have exists_linear_derivation_matrix : T.re ≠ β.re ∨ T.im ∈ Icc h h' \ {β.im} := by
      by_cases h_cont_6 : T.re = β.re
      · exact Or.inr ⟨Ioo_subset_Icc_self (height_bound_scaled_monomial T hT).2, fun h_cont_127 => h_loc_22088 (Complex.ext h_cont_6 h_cont_127)⟩
      · exact Or.inl h_cont_6
    simpa [EquivariantDomainMap] using hreg _ (h_loc_14752 T hT) T.im exists_linear_derivation_matrix
  have h_loc_1897 : ∀ T : ℂ, T.re ≠ β.re → T ∉ ({β} : Set ℂ) := fun T eva_108 hT => eva_108 (by rw [mem_singleton_iff.mp hT])
  have scaled_root_bound : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ j, (u.F T).IsRoot (S.Y j (u, T.re, T.im)) :=
    fun T hT eva_108 j => by simpa using branch_value_is_root S u (h_loc_17868 T hT eva_108) (t := T.im) j
  have h_loc_12020 : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ j, (T, S.Y j (u, T.re, T.im)) ∈ E :=
    fun T hT eva_108 j => (h_loc_11649 _).2 ⟨⟨hT, h_loc_1897 T eva_108⟩, hsep T ⟨hT, h_loc_1897 T eva_108⟩, scaled_root_bound T hT eva_108 j⟩
  have h_loc_24752 : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ y, (u.F T).IsRoot y →
      ∃ j, S.Y j (u, T.re, T.im) = y :=
    fun T hT eva_108 y hy => exists_root_branch S u (h_loc_17868 T hT eva_108) (by simpa using hy)
  have hinj : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ j j',
      S.Y j (u, T.re, T.im) = S.Y j' (u, T.re, T.im) → j = j' :=
    fun T hT eva_108 j j' h_loc_15441 => root_branch_injective S u (h_loc_17868 T hT eva_108) h_loc_15441
  have h_loc_17814 : ∀ (P : Set ℂ), P ⊆ ball β r → (∀ T ∈ P, T.re ≠ β.re) → ∀ j,
      ContinuousOn (fun T : ℂ => S.Y j (u, T.re, T.im)) P :=
    fun P hP' eva_108 j T hT => (continuous_at_complex_parameter S u (h_loc_17868 T (hP' hT) (eva_108 T hT)) j).continuousWithinAt
  have h_loc_3888 : ∀ T T' : ℂ, |T'.re - T.re| ≤ dist T' T := fun T T' => by
    rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have hsq : ∀ (c : ℂ) (x t ε : ℝ), 0 < ε → |x - c.re| < ε → t = c.im → (⟨x, t⟩ : ℂ) ∈ ball c ε := by
    intro c x t ε hε hx ht
    apply mem_ball_of_sq_dist_lt hε.le
    simp only [ht, sub_self]
    nlinarith [abs_nonneg (x - c.re), sq_abs (x - c.re)]
  have h_loc_5359 : ∀ c : ℝ, Continuous (fun x : ℝ => (⟨x, c⟩ : ℂ)) := fun c => by
    have : (fun x : ℝ => (⟨x, c⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I := by
      funext x; apply Complex.ext <;> simp
    rw [this]; fun_prop
  have h_mem_342 : ∀ T ∈ ball β r, β.re < T.re →
      ∃ ε > 0, ball T ε ⊆ ball β r \ {β} ∧ ∀ T' ∈ ball T ε, β.re < T'.re := by
    intro T hT hlt
    refine ⟨min (T.re - β.re) (r - dist T β), lt_min (by linarith) (by linarith [mem_ball.mp hT]), ?_⟩
    have h_cont_6 : ∀ T' ∈ ball T (min (T.re - β.re) (r - dist T β)), β.re < T'.re := by
      intro T' hT'
      have h1 := h_loc_3888 T T'
      have h2 := (mem_ball.mp hT').trans_le (min_le_left _ _)
      have := (abs_sub_lt_iff.mp (h1.trans_lt h2)).2
      linarith
    refine ⟨fun T' hT' => ⟨?_, h_loc_1897 T' (h_cont_6 T' hT').ne'⟩, h_cont_6⟩
    have h2 := (mem_ball.mp hT').trans_le (min_le_right _ _)
    exact mem_ball.mpr (by linarith [dist_triangle T' T β])
  have h_lt_124 : ∀ T ∈ ball β r, T.re < β.re →
      ∃ ε > 0, ball T ε ⊆ ball β r \ {β} ∧ ∀ T' ∈ ball T ε, T'.re < β.re := by
    intro T hT hlt
    refine ⟨min (β.re - T.re) (r - dist T β), lt_min (by linarith) (by linarith [mem_ball.mp hT]), ?_⟩
    have h_cont_6 : ∀ T' ∈ ball T (min (β.re - T.re) (r - dist T β)), T'.re < β.re := by
      intro T' hT'
      have h1 := h_loc_3888 T T'
      have h2 := (mem_ball.mp hT').trans_le (min_le_left _ _)
      have := (abs_sub_lt_iff.mp (h1.trans_lt h2)).1
      linarith
    refine ⟨fun T' hT' => ⟨?_, h_loc_1897 T' (h_cont_6 T' hT').ne⟩, h_cont_6⟩
    have h2 := (mem_ball.mp hT').trans_le (min_le_right _ _)
    exact mem_ball.mpr (by linarith [dist_triangle T' T β])
  have h_lt_292 : ∀ T ∈ ball β r, β.re < T.re → ∀ j,
      quotient_transport_condition S u a b h h' r β (T, S.Y j (u, T.re, T.im)) (Quot.mk _ j) := by
    intro T hT hlt j
    obtain ⟨ε, hε, hB, hR⟩ := h_mem_342 T hT hlt
    refine ⟨ε, hε, hB, fun T' => S.Y j (u, T'.re, T'.im),
      h_loc_17814 _ (fun T' hT' => (hB hT').1) (fun T' hT' => (hR T' hT').ne') j, rfl,
      fun T' hT' => scaled_root_bound T' (hB hT').1 (hR T' hT').ne' j, fun T' _ _ => ⟨j, rfl, rfl⟩,
      fun T' hT' hlt' => absurd (hR T' hT') (not_lt.mpr hlt'.le)⟩
  have h_lt_1304 : ∀ T ∈ ball β r, T.re < β.re → ∀ i,
      quotient_transport_condition S u a b h h' r β (T, S.Y i (u, T.re, T.im)) (Quot.mk _ (S.M u a b h i)) := by
    intro T hT hlt i
    obtain ⟨ε, hε, hB, hL⟩ := h_lt_124 T hT hlt
    refine ⟨ε, hε, hB, fun T' => S.Y i (u, T'.re, T'.im),
      h_loc_17814 _ (fun T' hT' => (hB hT').1) (fun T' hT' => (hL T' hT').ne) i, rfl,
      fun T' hT' => scaled_root_bound T' (hB hT').1 (hL T' hT').ne i,
      fun T' hT' hlt' => absurd (hL T' hT') (not_lt.mpr hlt'.le), fun T' _ _ => ⟨i, rfl, rfl⟩⟩
  have hball : ∀ T ∈ ball β r \ {β}, ∃ ε > 0, ball T ε ⊆ ball β r \ {β} := fun T hT =>
    Metric.isOpen_iff.mp (isOpen_ball.sdiff isClosed_singleton) T hT
  have number_field_polynomial_4 : ∀ z ∈ E, ∃ q, quotient_transport_condition S u a b h h' r β z q := by
    intro z hz
    obtain ⟨⟨h_loc_14058, h_arg_14659⟩, hzs, hzr⟩ := (h_loc_11649 z).1 hz
    rcases lt_trichotomy z.1.re β.re with hl | heq | hg
    · obtain ⟨i, hi⟩ := h_loc_24752 z.1 h_loc_14058 hl.ne z.2 hzr
      have := h_lt_1304 z.1 h_loc_14058 hl i
      rw [hi] at this
      exact ⟨_, this⟩
    swap
    · obtain ⟨j, hj⟩ := h_loc_24752 z.1 h_loc_14058 hg.ne' z.2 hzr
      have := h_lt_292 z.1 h_loc_14058 hg j
      rw [hj] at this
      exact ⟨_, this⟩
    obtain ⟨g, ε₀, hε₀, mem_bot_of_is_algebraic, h_ne_zero_105, hgr, -⟩ := exists_continuous_root_branch hP hk u hzs hzr
    obtain ⟨ε₁, hε₁, hB₁⟩ := hball z.1 ⟨h_loc_14058, h_arg_14659⟩
    set ε := min ε₀ ε₁ with h_arg_3884
    have hε : 0 < ε := lt_min hε₀ hε₁
    have h_le_2914 : ball z.1 ε ⊆ ball β r \ {β} := (ball_subset_ball (min_le_right _ _)).trans hB₁
    have h_subset_32 : ball z.1 ε ⊆ ball z.1 ε₀ := ball_subset_ball (min_le_left _ _)
    have h_cont_73 : ContinuousOn g (ball z.1 ε) := mem_bot_of_is_algebraic.mono h_subset_32
    have h_mem_1545 : ∀ T ∈ ball z.1 ε, (u.F T).IsRoot (g T) := fun T hT => hgr T (h_subset_32 hT)
    have h_mem_1982 : ∀ T ∈ ball z.1 ε, (u.F T).Separable := fun T hT => hsep T (h_le_2914 hT)
    set monomial_parameter_count_condition : ℂ := ⟨z.1.re + ε / 2, z.1.im⟩ with hTR
    set iterated_bound_of_le : ℂ := ⟨z.1.re - ε / 2, z.1.im⟩ with h_mem_1944
    have h_mem_770 : monomial_parameter_count_condition ∈ ball z.1 ε := hsq _ _ _ _ hε (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
    have h_mem_1907 : iterated_bound_of_le ∈ ball z.1 ε := hsq _ _ _ _ hε
      (by rw [show z.1.re - ε / 2 - z.1.re = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith) rfl
    have h_lt_642 : β.re < monomial_parameter_count_condition.re := by simp only [hTR]; linarith
    have h_lt_1222 : iterated_bound_of_le.re < β.re := by simp only [h_mem_1944]; linarith
    set h_loc_23452 := ball z.1 ε ∩ {T : ℂ | β.re < T.re}
    set rectangular_matrix_condition := ball z.1 ε ∩ {T : ℂ | T.re < β.re}
    have h_loc_2700 : IsPreconnected h_loc_23452 := ((convex_ball _ _).inter (convex_halfSpace_re_gt β.re)).isPreconnected
    have h_loc_24534 : IsPreconnected rectangular_matrix_condition := ((convex_ball _ _).inter (convex_halfSpace_re_lt β.re)).isPreconnected
    obtain ⟨j, hj⟩ := h_loc_24752 monomial_parameter_count_condition (h_le_2914 h_mem_770).1 h_lt_642.ne' (g monomial_parameter_count_condition) (h_mem_1545 monomial_parameter_count_condition h_mem_770)
    obtain ⟨i, hi⟩ := h_loc_24752 iterated_bound_of_le (h_le_2914 h_mem_1907).1 h_lt_1222.ne (g iterated_bound_of_le) (h_mem_1545 iterated_bound_of_le h_mem_1907)
    have h_loc_14595 : EqOn g (fun T : ℂ => S.Y j (u, T.re, T.im)) h_loc_23452 :=
      analytic_root_comparison hP hk u h_loc_2700 (fun T hT => h_mem_1982 T hT.1) (h_cont_73.mono inter_subset_left)
        (h_loc_17814 _ (fun T hT => (h_le_2914 hT.1).1) (fun T hT => hT.2.ne') j) (fun T hT => h_mem_1545 T hT.1)
        (fun T hT => scaled_root_bound T (h_le_2914 hT.1).1 hT.2.ne' j) ⟨h_mem_770, h_lt_642⟩ hj.symm
    have h_loc_13970 : EqOn g (fun T : ℂ => S.Y i (u, T.re, T.im)) rectangular_matrix_condition :=
      analytic_root_comparison hP hk u h_loc_24534 (fun T hT => h_mem_1982 T hT.1) (h_cont_73.mono inter_subset_left)
        (h_loc_17814 _ (fun T hT => (h_le_2914 hT.1).1) (fun T hT => hT.2.ne) i) (fun T hT => h_mem_1545 T hT.1)
        (fun T hT => scaled_root_bound T (h_le_2914 hT.1).1 hT.2.ne i) ⟨h_mem_1907, h_lt_1222⟩ hi.symm
    have h_ne_169 : z.1.im ≠ β.im := fun h' => h_arg_14659 (mem_singleton_iff.mpr (Complex.ext heq h'))
    have h_loc_8607 : ∀ (η : ℝ → ℂ), ContinuousOn η (Icc iterated_bound_of_le.re monomial_parameter_count_condition.re) →
        (∀ x ∈ Icc iterated_bound_of_le.re monomial_parameter_count_condition.re, (u.F ⟨x, z.1.im⟩).IsRoot (η x)) → η iterated_bound_of_le.re = g iterated_bound_of_le → η monomial_parameter_count_condition.re = g monomial_parameter_count_condition := by
      intro η h_cont_70 h_loc_13140 hη₁
      set finite_place_sum := (fun x : ℝ => (⟨x, z.1.im⟩ : ℂ)) '' Icc iterated_bound_of_le.re monomial_parameter_count_condition.re
      have hHs : finite_place_sum ⊆ ball z.1 ε := by
        rintro _ ⟨x, hx, rfl⟩
        refine hsq _ _ _ _ hε (abs_sub_lt_iff.mpr ⟨?_, ?_⟩) rfl
        · have := hx.2; simp only [hTR] at this; linarith
        · have := hx.1; simp only [h_mem_1944] at this; linarith
      have h_loc_1738 : IsPreconnected finite_place_sum := isPreconnected_Icc.image _ (h_loc_5359 _).continuousOn
      have h_loc_5482 := analytic_root_comparison hP hk u h_loc_1738 (fun T hT => h_mem_1982 T (hHs hT))
        (h_cont_73.mono hHs) (g₂ := fun T => η T.re)
        (h_cont_70.comp Complex.continuous_re.continuousOn (by rintro _ ⟨x, hx, rfl⟩; exact hx))
        (fun T hT => h_mem_1545 T (hHs hT)) (by rintro _ ⟨x, hx, rfl⟩; exact h_loc_13140 x hx)
        (T₀ := iterated_bound_of_le) ⟨iterated_bound_of_le.re, left_mem_Icc.mpr (by simp only [h_mem_1944, hTR]; linarith), rfl⟩ hη₁.symm
      exact (h_loc_5482 ⟨monomial_parameter_count_condition.re, right_mem_Icc.mpr (by simp only [h_mem_1944, hTR]; linarith), rfl⟩).symm
    have h_loc_18868 := (h_le_2914 h_mem_770).1
    have h_loc_19263 := (h_le_2914 h_mem_1907).1
    have hq : (Quot.mk _ j : Q) = Quot.mk _ (S.M u a b h i) := by
      rcases lt_or_gt_of_ne h_ne_169 with hlo | hhi
      · obtain ⟨h_loc_5708, hM⟩ := equivariant_strip_regularity hC S u hk twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at hreg (x₁ := iterated_bound_of_le.re) (x₂ := monomial_parameter_count_condition.re)
          (t := z.1.im) (height_bound_scaled_monomial iterated_bound_of_le h_loc_19263).1.1.le h_lt_1222 h_lt_642 (height_bound_scaled_monomial monomial_parameter_count_condition h_loc_18868).1.2.le
          (height_bound_scaled_monomial z.1 h_loc_14058).2.1.le hlo
        obtain ⟨η, h_cont_70, h_loc_13140, hη₁, hη₂⟩ := S.cross u iterated_bound_of_le.re monomial_parameter_count_condition.re z.1.im i h_loc_5708
        have e1 : η monomial_parameter_count_condition.re = g monomial_parameter_count_condition := h_loc_8607 η h_cont_70 h_loc_13140 (by rw [hη₁]; exact (h_loc_13970 ⟨h_mem_1907, h_lt_1222⟩).symm)
        have e2 : S.Y j (u, monomial_parameter_count_condition.re, monomial_parameter_count_condition.im) = S.Y (S.M u iterated_bound_of_le.re monomial_parameter_count_condition.re z.1.im i) (u, monomial_parameter_count_condition.re, monomial_parameter_count_condition.im) :=
          (h_loc_14595 ⟨h_mem_770, h_lt_642⟩).symm.trans (e1.symm.trans hη₂)
        rw [hinj monomial_parameter_count_condition h_loc_18868 h_lt_642.ne' _ _ e2, hM]
      · obtain ⟨h_loc_5708, hM⟩ := regularity_on_punctured_rectangle_1 hC S u hk twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at hreg (x₁ := iterated_bound_of_le.re) (x₂ := monomial_parameter_count_condition.re)
          (t := z.1.im) (height_bound_scaled_monomial iterated_bound_of_le h_loc_19263).1.1.le h_lt_1222 h_lt_642 (height_bound_scaled_monomial monomial_parameter_count_condition h_loc_18868).1.2.le
          hhi (height_bound_scaled_monomial z.1 h_loc_14058).2.2.le
        obtain ⟨η, h_cont_70, h_loc_13140, hη₁, hη₂⟩ := S.cross u iterated_bound_of_le.re monomial_parameter_count_condition.re z.1.im i h_loc_5708
        have e1 : η monomial_parameter_count_condition.re = g monomial_parameter_count_condition := h_loc_8607 η h_cont_70 h_loc_13140 (by rw [hη₁]; exact (h_loc_13970 ⟨h_mem_1907, h_lt_1222⟩).symm)
        have e2 : S.Y j (u, monomial_parameter_count_condition.re, monomial_parameter_count_condition.im) = S.Y (S.M u iterated_bound_of_le.re monomial_parameter_count_condition.re z.1.im i) (u, monomial_parameter_count_condition.re, monomial_parameter_count_condition.im) :=
          (h_loc_14595 ⟨h_mem_770, h_lt_642⟩).symm.trans (e1.symm.trans hη₂)
        rw [hinj monomial_parameter_count_condition h_loc_18868 h_lt_642.ne' _ _ e2, hM]
        exact (Quot.sound (by simp)).symm
    refine ⟨Quot.mk _ j, ε, hε, h_le_2914, g, h_cont_73, h_ne_zero_105, h_mem_1545, fun T hT hlt => ⟨j, h_loc_14595 ⟨hT, hlt⟩, rfl⟩,
      fun T hT hlt => ⟨i, h_loc_13970 ⟨hT, hlt⟩, hq.symm⟩⟩
  have double_block_equiv_1 : ∀ z ∈ E, ∀ q₁ q₂, quotient_transport_condition S u a b h h' r β z q₁ → quotient_transport_condition S u a b h h' r β z q₂ →
      q₁ = q₂ := by
    intro z hz q₁ q₂ ⟨ε₁, hε₁, hB₁, g₁, hc₁, hz₁, hr₁, hR₁, hL₁⟩ ⟨ε₂, hε₂, hB₂, g₂, hc₂, hz₂, hr₂, hR₂, hL₂⟩
    set ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    have hs₁ : ball z.1 ε ⊆ ball z.1 ε₁ := ball_subset_ball (min_le_left _ _)
    have hs₂ : ball z.1 ε ⊆ ball z.1 ε₂ := ball_subset_ball (min_le_right _ _)
    have h_loc_5482 : EqOn g₁ g₂ (ball z.1 ε) :=
      analytic_root_comparison hP hk u (convex_ball _ _).isPreconnected
        (fun T hT => hsep T (hB₁ (hs₁ hT))) (hc₁.mono hs₁) (hc₂.mono hs₂) (fun T hT => hr₁ T (hs₁ hT))
        (fun T hT => hr₂ T (hs₂ hT)) (mem_ball_self hε) (hz₁.trans hz₂.symm)
    by_cases h_loc_484 : β.re ≤ z.1.re
    · set T : ℂ := ⟨z.1.re + ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε :=
        hsq _ _ _ _ hε (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
      have h_lt_590 : β.re < T.re := by show β.re < z.1.re + ε / 2; linarith
      obtain ⟨j₁, e₁, rfl⟩ := hR₁ T (hs₁ hT) h_lt_590
      obtain ⟨j₂, e₂, rfl⟩ := hR₂ T (hs₂ hT) h_lt_590
      rw [hinj T (hB₁ (hs₁ hT)).1 h_lt_590.ne' j₁ j₂ (e₁.symm.trans ((h_loc_5482 hT).trans e₂))]
    · rw [not_le] at h_loc_484
      set T : ℂ := ⟨z.1.re - ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε := hsq _ _ _ _ hε
        (by rw [show z.1.re - ε / 2 - z.1.re = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
            linarith) rfl
      have h_lt_590 : T.re < β.re := by show z.1.re - ε / 2 < β.re; linarith
      obtain ⟨i₁, e₁, rfl⟩ := hL₁ T (hs₁ hT) h_lt_590
      obtain ⟨i₂, e₂, rfl⟩ := hL₂ T (hs₂ hT) h_lt_590
      rw [hinj T (hB₁ (hs₁ hT)).1 h_lt_590.ne i₁ i₂ (e₁.symm.trans ((h_loc_5482 hT).trans e₂))]
  have specialize_rename_eq_aeval : ∀ z ∈ E, ∀ q, quotient_transport_condition S u a b h h' r β z q →
      ∀ᶠ z' in 𝓝 z, z' ∈ E → quotient_transport_condition S u a b h h' r β z' q := by
    intro z hz q ⟨ε, hε, hB, g, hc, h_ne_zero_105, hr', hR, hL⟩
    obtain ⟨-, hzs, hzr⟩ := (h_loc_11649 z).1 hz
    obtain ⟨g₀, ε₀, hε₀, hc₀, hz₀, hr₀, h_mem_1062⟩ := exists_continuous_root_branch hP hk u hzs hzr
    set δ := min ε ε₀
    have hδ : 0 < δ := lt_min hε hε₀
    have hs : ball z.1 δ ⊆ ball z.1 ε := ball_subset_ball (min_le_left _ _)
    have hs₀ : ball z.1 δ ⊆ ball z.1 ε₀ := ball_subset_ball (min_le_right _ _)
    have h_loc_5482 : EqOn g g₀ (ball z.1 δ) :=
      analytic_root_comparison hP hk u (convex_ball _ _).isPreconnected
        (fun T hT => hsep T (hB (hs hT))) (hc.mono hs) (hc₀.mono hs₀) (fun T hT => hr' T (hs hT))
        (fun T hT => hr₀ T (hs₀ hT)) (mem_ball_self hδ) (h_ne_zero_105.trans hz₀.symm)
    have h1 : ∀ᶠ z' in 𝓝 z, z'.1 ∈ ball z.1 δ :=
      (continuous_fst.tendsto z).eventually (ball_mem_nhds z.1 hδ)
    filter_upwards [h1, h_mem_1062] with z' h_arg_13557 h_arg_11619 h_arg_4121
    have h_loc_12187 : z'.2 = g z'.1 := (h_arg_11619 ((h_loc_11649 z').1 h_arg_4121).2.2).trans (h_loc_5482 h_arg_13557).symm
    have hd : dist z'.1 z.1 < ε := (mem_ball.mp h_arg_13557).trans_le (min_le_left _ _)
    have hsub : ball z'.1 (ε - dist z'.1 z.1) ⊆ ball z.1 ε := ball_subset_ball' (by linarith)
    exact ⟨ε - dist z'.1 z.1, by linarith, hsub.trans hB, g, hc.mono hsub, h_loc_12187.symm,
      fun T hT => hr' T (hsub hT), fun T hT => hR T (hsub hT), fun T hT => hL T (hsub hT)⟩
  have : Nonempty Q := ⟨Quot.mk _ ⟨0, hk⟩⟩
  let c : ℂ × ℂ → Q := fun z => Classical.epsilon (quotient_transport_condition S u a b h h' r β z)
  have h_mem_1377 : ∀ z ∈ E, quotient_transport_condition S u a b h h' r β z (c z) := fun z hz =>
    Classical.epsilon_spec (number_field_polynomial_4 z hz)
  have corrected_block_eq_scaled_eval : ∀ z ∈ E, ∀ q, quotient_transport_condition S u a b h h' r β z q → c z = q := fun z hz q hq =>
    double_block_equiv_1 z hz _ _ (h_mem_1377 z hz) hq
  have hloc : ∀ z ∈ E, ∀ᶠ z' in 𝓝[E] z, c z' = c z := by
    intro z hz
    filter_upwards [nhdsWithin_le_nhds (specialize_rename_eq_aeval z hz _ (h_mem_1377 z hz)), self_mem_nhdsWithin]
      with w hw h_le_923
    exact corrected_block_eq_scaled_eval w h_le_923 _ (hw h_le_923)
  set p : ℂ := ⟨β.re + r / 2, β.im⟩ with hp
  have h_monic_25 : p ∈ ball β r := hsq _ _ _ _ hr (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
  have hpre : β.re < p.re := by show β.re < β.re + r / 2; linarith
  let base : Fin k → ℂ × ℂ := fun j => (p, S.Y j (u, p.re, p.im))
  have hbase : ∀ j, base j ∈ E := fun j => h_loc_12020 p h_monic_25 hpre.ne' j
  have h_loc_9795 : ∀ j, c (base j) = Quot.mk _ j := fun j => corrected_block_eq_scaled_eval _ (hbase j) _ (h_lt_292 p h_monic_25 hpre j)
  have exists_square_parameter_configuration : ∀ i j, (S.M u a b h' * (S.M u a b h)⁻¹) i = j →
      base j ∈ connectedComponentIn E (base i) := fun i j hij =>
    FiniteGroupActions.equivariant_map_across_rectangle hC S u hk twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at hreg height_bound_scaled_monomial hpre h_monic_25 ⟨1, by simpa using hij⟩
  have h_loc_5323 : ∀ {x y w : ℂ × ℂ}, y ∈ connectedComponentIn E x → w ∈ connectedComponentIn E y →
      w ∈ connectedComponentIn E x := fun h1 h2 => by rwa [connectedComponentIn_eq h1]
  have h_lt_76 : ∀ T ∈ ball β r, β.re < T.re → ∀ j,
      base j ∈ connectedComponentIn E (T, S.Y j (u, T.re, T.im)) := by
    intro T hT hlt j
    have h_loc_1738 : IsPreconnected (ball β r ∩ {T : ℂ | β.re < T.re}) :=
      ((convex_ball _ _).inter (convex_halfSpace_re_gt β.re)).isPreconnected
    exact graph_mem_connected_component h_loc_1738
      (h_loc_17814 _ (fun T hT => hT.1) (fun T hT => hT.2.ne') j)
      (fun T hT => h_loc_12020 T hT.1 hT.2.ne' j) ⟨hT, hlt⟩ ⟨h_monic_25, hpre⟩
  have h_lt_606 : ∀ T ∈ ball β r, T.re < β.re → ∀ i,
      base (S.M u a b h i) ∈ connectedComponentIn E (T, S.Y i (u, T.re, T.im)) := by
    intro T hT hlt i
    set local_property_of_uniform_presentations : ℂ := ⟨β.re - r / 2, β.im - r / 2⟩ with hpL
    set exists_bounded_power_majorant : ℂ := ⟨β.re + r / 2, β.im - r / 2⟩ with h_loc_18163
    have rea_104 : (r / 2) ^ 2 + (r / 2) ^ 2 < r ^ 2 := by nlinarith
    have h_mem_912 : local_property_of_uniform_presentations ∈ ball β r := mem_ball_of_sq_dist_lt hr.le (by simp only [hpL]; ring_nf; ring_nf at rea_104; linarith)
    have h_mem_559 : exists_bounded_power_majorant ∈ ball β r := mem_ball_of_sq_dist_lt hr.le (by simp only [h_loc_18163]; ring_nf; ring_nf at rea_104; linarith)
    have h_lt_416 : local_property_of_uniform_presentations.re < β.re := by show β.re - r / 2 < β.re; linarith
    have h_lt_462 : β.re < exists_bounded_power_majorant.re := by show β.re < β.re + r / 2; linarith
    have h1 : (local_property_of_uniform_presentations, S.Y i (u, local_property_of_uniform_presentations.re, local_property_of_uniform_presentations.im)) ∈ connectedComponentIn E (T, S.Y i (u, T.re, T.im)) := by
      have h_loc_1738 : IsPreconnected (ball β r ∩ {T : ℂ | T.re < β.re}) :=
        ((convex_ball _ _).inter (convex_halfSpace_re_lt β.re)).isPreconnected
      exact graph_mem_connected_component h_loc_1738
        (h_loc_17814 _ (fun T hT => hT.1) (fun T hT => hT.2.ne) i)
        (fun T hT => h_loc_12020 T hT.1 hT.2.ne i) ⟨hT, hlt⟩ ⟨h_mem_912, h_lt_416⟩
    obtain ⟨h_loc_5708, hM⟩ := equivariant_strip_regularity hC S u hk twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at hreg (x₁ := local_property_of_uniform_presentations.re) (x₂ := exists_bounded_power_majorant.re)
      (t := β.im - r / 2) (height_bound_scaled_monomial local_property_of_uniform_presentations h_mem_912).1.1.le h_lt_416 h_lt_462 (height_bound_scaled_monomial exists_bounded_power_majorant h_mem_559).1.2.le
      (height_bound_scaled_monomial local_property_of_uniform_presentations h_mem_912).2.1.le (by linarith)
    obtain ⟨η, h_cont_70, h_loc_13140, hη₁, hη₂⟩ := S.cross u local_property_of_uniform_presentations.re exists_bounded_power_majorant.re (β.im - r / 2) i h_loc_5708
    set finite_place_sum := (fun x : ℝ => (⟨x, β.im - r / 2⟩ : ℂ)) '' Icc local_property_of_uniform_presentations.re exists_bounded_power_majorant.re
    have hHs : ∀ T ∈ finite_place_sum, T ∈ ball β r \ {β} := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨mem_ball_of_sq_dist_lt hr.le ?_, fun h_loc_8422 => ?_⟩
      · have hx1 := hx.1; have hx2 := hx.2
        simp only [hpL, h_loc_18163] at hx1 hx2
        have : (x - β.re) ^ 2 ≤ (r / 2) ^ 2 := by nlinarith
        show (x - β.re) ^ 2 + (β.im - r / 2 - β.im) ^ 2 < r ^ 2
        nlinarith
      · have := congrArg Complex.im (mem_singleton_iff.mp h_loc_8422)
        simp at this; linarith
    have h2 : (exists_bounded_power_majorant, η exists_bounded_power_majorant.re) ∈ connectedComponentIn E (local_property_of_uniform_presentations, η local_property_of_uniform_presentations.re) :=
      graph_mem_connected_component (f := fun T => η T.re)
        (isPreconnected_Icc.image _ (h_loc_5359 _).continuousOn)
        (h_cont_70.comp Complex.continuous_re.continuousOn (by rintro _ ⟨x, hx, rfl⟩; exact hx))
        (by rintro _ ⟨x, hx, rfl⟩; exact (h_loc_11649 _).2 ⟨hHs _ ⟨x, hx, rfl⟩, hsep _ (hHs _ ⟨x, hx, rfl⟩), h_loc_13140 x hx⟩)
        ⟨local_property_of_uniform_presentations.re, left_mem_Icc.mpr (by linarith), rfl⟩ ⟨exists_bounded_power_majorant.re, right_mem_Icc.mpr (by linarith), rfl⟩
    rw [hη₁, hη₂, hM] at h2
    exact h_loc_5323 h1 (h_loc_5323 h2 (h_lt_76 exists_bounded_power_majorant h_mem_559 h_lt_462 _))
  have hcover : ∀ z ∈ E, ∃ j, base j ∈ connectedComponentIn E z := by
    intro z hz
    obtain ⟨q, ε, hε, hB, g, mem_bot_of_is_algebraic, h_ne_zero_105, hgr, hR, hL⟩ := number_field_polynomial_4 z hz
    have h_loc_1276 : ∀ T ∈ ball z.1 ε, (T, g T) ∈ connectedComponentIn E z := by
      intro T hT
      have := graph_mem_connected_component (convex_ball z.1 ε).isPreconnected mem_bot_of_is_algebraic
        (fun T hT => (h_loc_11649 _).2 ⟨hB hT, hsep T (hB hT), hgr T hT⟩) (mem_ball_self hε) hT
      rwa [h_ne_zero_105] at this
    by_cases h_loc_484 : β.re ≤ z.1.re
    · set T : ℂ := ⟨z.1.re + ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε :=
        hsq _ _ _ _ hε (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
      have h_lt_590 : β.re < T.re := by show β.re < z.1.re + ε / 2; linarith
      obtain ⟨j, hj, -⟩ := hR T hT h_lt_590
      have := h_loc_1276 T hT
      rw [hj] at this
      exact ⟨j, h_loc_5323 this (h_lt_76 T (hB hT).1 h_lt_590 j)⟩
    · rw [not_le] at h_loc_484
      set T : ℂ := ⟨z.1.re - ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε := hsq _ _ _ _ hε
        (by rw [show z.1.re - ε / 2 - z.1.re = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
            linarith) rfl
      have h_lt_590 : T.re < β.re := by show z.1.re - ε / 2 < β.re; linarith
      obtain ⟨i, hi, -⟩ := hL T hT h_lt_590
      have := h_loc_1276 T hT
      rw [hi] at this
      exact ⟨_, h_loc_5323 this (h_lt_606 T (hB hT).1 h_lt_590 i)⟩
  exact NatEventually.connected_components_quotient_criterion c hloc base hbase h_loc_9795 exists_square_parameter_configuration hcover

private theorem eventually_ball_subset_rectangle {a b h h' : ℝ} {β : ℂ} (twisted_real_part_cosine_bound : β.re ∈ Ioo a b)
    (has_fderiv_at_im_of_has_deriv_at : β.im ∈ Ioo h h') :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h' := by
  have h₀ : 0 < min (min (β.re - a) (b - β.re)) (min (β.im - h) (h' - β.im)) := by
    simp only [lt_min_iff, sub_pos]; exact ⟨⟨twisted_real_part_cosine_bound.1, twisted_real_part_cosine_bound.2⟩, has_fderiv_at_im_of_has_deriv_at.1, has_fderiv_at_im_of_has_deriv_at.2⟩
  filter_upwards [Ioo_mem_nhdsGT h₀] with r ⟨hr, hr₀⟩
  refine ⟨hr, fun T hT => ?_⟩
  have hd : dist T β < r := mem_ball.mp hT
  have h1 : |T.re - β.re| ≤ dist T β := by
    rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have h2 : |T.im - β.im| ≤ dist T β := by
    rw [dist_eq_norm, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have hm := lt_min_iff.mp hr₀
  have hm1 := lt_min_iff.mp hm.1
  have par_101 := lt_min_iff.mp hm.2
  obtain ⟨h_le_8729, h1b⟩ := abs_sub_lt_iff.mp (h1.trans_lt hd)
  obtain ⟨h_loc_13632, h2b⟩ := abs_sub_lt_iff.mp (h2.trans_lt hd)
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem continuous_polynomial_bound_6 : uniform_bound_condition_10 := by
  intro hP hC k d S u a b h h' β hk twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at hreg
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_ball_subset_rectangle twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at] with r ⟨hr, height_bound_scaled_monomial⟩
    exact residue_comparison_rectangle hP hC S u hk twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at hreg hr height_bound_scaled_monomial
  · filter_upwards [eventually_ball_subset_rectangle twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at] with r ⟨hr, height_bound_scaled_monomial⟩
    intro x t j j' hT hx hj
    split_ifs at hj with hlt
    · exact FiniteGroupActions.regularity_on_punctured_rectangle hC S u hk twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at hreg height_bound_scaled_monomial hlt hT hj
    · exact FiniteGroupActions.equivariant_map_across_rectangle hC S u hk twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at hreg height_bound_scaled_monomial
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx)) hT hj

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
