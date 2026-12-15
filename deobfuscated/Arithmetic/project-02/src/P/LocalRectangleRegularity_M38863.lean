import P.GraphMemConnectedComponent_M20512

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.FiniteGroupActions

open SeparableRootFrame

variable {k d : ℕ}

private theorem perm_apply_inv {α : Type*} (f : Equiv.Perm α) (x : α) : f (f⁻¹ x) = x := by simp

private theorem continuous_horizontal_line (τ : ℝ) : Continuous fun y : ℝ => (⟨y, τ⟩ : ℂ) := by
  have : (fun y : ℝ => (⟨y, τ⟩ : ℂ)) = fun y : ℝ => ((y : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I := by
    funext y; apply Complex.ext <;> simp
  rw [this]
  exact Complex.continuous_ofReal.add continuous_const

private theorem continuous_vertical_line (y : ℝ) : Continuous fun τ : ℝ => (⟨y, τ⟩ : ℂ) := by
  have : (fun τ : ℝ => (⟨y, τ⟩ : ℂ)) = fun τ : ℝ => ((y : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I := by
    funext τ; apply Complex.ext <;> simp
  rw [this]
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

private theorem rectangle_mem_ball {β : ℂ} {r ε s y τ : ℝ} (hr : 0 ≤ r) (h_loc_8476 : ε ^ 2 + s ^ 2 < r ^ 2)
    (hy : |y - β.re| ≤ ε) (hτ : |τ - β.im| ≤ s) : (⟨y, τ⟩ : ℂ) ∈ ball β r := by
  apply mem_ball_of_sq_dist_lt hr
  have h1 : (y - β.re) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h2 : (τ - β.im) ^ 2 ≤ s ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hτ 2
  show (y - β.re) ^ 2 + (τ - β.im) ^ 2 < r ^ 2
  linarith

private theorem exists_vertical_margin_of_mem_ball {β : ℂ} {r x t : ℝ} (hT : (⟨x, t⟩ : ℂ) ∈ ball β r) :
    ∃ s, |t - β.im| < s ∧ (x - β.re) ^ 2 + s ^ 2 < r ^ 2 := by
  have h : (x - β.re) ^ 2 + (t - β.im) ^ 2 < r ^ 2 := sq_re_add_sq_im_lt_of_mem_ball hT
  have h' : |t - β.im| < √(r ^ 2 - (x - β.re) ^ 2) := by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]; linarith
  obtain ⟨s, hs1, det_eq_weight_two_minor⟩ := exists_between h'
  refine ⟨s, hs1, ?_⟩
  have hs0 : 0 ≤ s := (abs_nonneg _).trans hs1.le
  have := (Real.lt_sqrt hs0).mp det_eq_weight_two_minor
  linarith

private theorem relation_of_same_cycle_1 {α : Type*} {R : α → α → Prop} (hR : Equivalence R) (σ : Equiv.Perm α)
    (exists_square_parameter_configuration : ∀ i, R i (σ i)) {i i' : α} (h : σ.SameCycle i i') : R i i' := by
  obtain ⟨n, rfl⟩ := h
  induction n using Int.induction_on with
  | zero => simpa using hR.refl i
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact hR.trans ih (exists_square_parameter_configuration _)
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have := exists_square_parameter_configuration (σ⁻¹ ((σ ^ (-(n : ℤ))) i))
    rw [perm_apply_inv] at this
    exact hR.trans ih (hR.symm this)

private theorem ball_rectangle_bounds {u : GaloisEquivariantPlaneData k d} {a b h h' r : ℝ} {β : ℂ}
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → EquivariantDomainMap u x t)
    (height_bound_scaled_monomial : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {T y : ℂ} (hT : T ∈ ball β r)
    (eva_108 : T ≠ β) (hy : (u.F T).IsRoot y) : (T, y) ∈ u.has_100 (ball β r \ {β}) := by
  refine ⟨⟨hT, eva_108⟩, ?_, hy⟩
  obtain ⟨twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at⟩ := height_bound_scaled_monomial T hT
  have := hreg T.re (Ioo_subset_Icc_self twisted_real_part_cosine_bound) T.im (by
    by_cases hx : T.re = β.re
    · exact Or.inr ⟨Ioo_subset_Icc_self has_fderiv_at_im_of_has_deriv_at, fun hi => eva_108 (Complex.ext hx hi)⟩
    · exact Or.inl hx)
  simpa [EquivariantDomainMap] using this

private theorem local_rectangle_regularity (S : Frame k d) {u : GaloisEquivariantPlaneData k d} {a b h h' r : ℝ} {β : ℂ}
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → EquivariantDomainMap u x t)
    (height_bound_scaled_monomial : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {y τ₁ τ₂ : ℝ} (hy : y ≠ β.re)
    (hτ : τ₁ ≤ τ₂) (h_loc_8607 : ∀ τ ∈ Icc τ₁ τ₂, (⟨y, τ⟩ : ℂ) ∈ ball β r) (i : Fin k) :
    connectedComponentIn (u.has_100 (ball β r \ {β})) (⟨y, τ₁⟩, S.Y i (u, y, τ₁)) =
      connectedComponentIn (u.has_100 (ball β r \ {β})) (⟨y, τ₂⟩, S.Y i (u, y, τ₂)) := by
  have h_mem_1005 : y ∈ Icc a b := Ioo_subset_Icc_self (height_bound_scaled_monomial _ (h_loc_8607 τ₁ ⟨le_rfl, hτ⟩)).1
  have hl : ∀ t, EquivariantDomainMap u y t := fun t => hreg y h_mem_1005 t (Or.inl hy)
  apply connectedComponentIn_eq
  have hP : IsPreconnected ((fun τ : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc τ₁ τ₂) :=
    isPreconnected_Icc.image _ (continuous_vertical_line y).continuousOn
  have hc : ContinuousOn (fun T : ℂ => S.Y i (u, T.re, T.im)) ((fun τ : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc τ₁ τ₂) := by
    rintro _ ⟨τ, -, rfl⟩
    exact (continuous_at_complex_parameter S u (T := ⟨y, τ⟩) hl i).continuousWithinAt
  have hm : ∀ T ∈ (fun τ : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc τ₁ τ₂,
      (T, S.Y i (u, T.re, T.im)) ∈ u.has_100 (ball β r \ {β}) := by
    rintro _ ⟨τ, hτ', rfl⟩
    exact ball_rectangle_bounds hreg height_bound_scaled_monomial (h_loc_8607 τ hτ') (fun he => hy (congrArg Complex.re he)) (branch_value_is_root S u hl i)
  exact graph_mem_connected_component hP hc hm ⟨τ₁, ⟨le_rfl, hτ⟩, rfl⟩ ⟨τ₂, ⟨hτ, le_rfl⟩, rfl⟩

private theorem horizontal_segment_bounds (S : Frame k d) {u : GaloisEquivariantPlaneData k d} {a b h h' r : ℝ} {β : ℂ}
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → EquivariantDomainMap u x t)
    (height_bound_scaled_monomial : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {x₁ x₂ τ : ℝ} (hadm : SmallRangeSequence u x₁ x₂ τ)
    (hτ : τ ≠ β.im) (h_loc_8607 : ∀ y ∈ Icc x₁ x₂, (⟨y, τ⟩ : ℂ) ∈ ball β r) (i : Fin k) :
    connectedComponentIn (u.has_100 (ball β r \ {β})) (⟨x₁, τ⟩, S.Y i (u, x₁, τ)) =
      connectedComponentIn (u.has_100 (ball β r \ {β})) (⟨x₂, τ⟩, S.Y (S.M u x₁ x₂ τ i) (u, x₂, τ)) := by
  obtain ⟨η, hη, scaled_root_bound, h₁, h₂⟩ := S.cross u x₁ x₂ τ i hadm
  apply connectedComponentIn_eq
  have hP : IsPreconnected ((fun y : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc x₁ x₂) :=
    isPreconnected_Icc.image _ (continuous_horizontal_line τ).continuousOn
  have hc : ContinuousOn (fun T : ℂ => η T.re) ((fun y : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc x₁ x₂) :=
    hη.comp Complex.continuous_re.continuousOn (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  have hm : ∀ T ∈ (fun y : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc x₁ x₂,
      (T, η T.re) ∈ u.has_100 (ball β r \ {β}) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ball_rectangle_bounds hreg height_bound_scaled_monomial (h_loc_8607 y hy) (fun he => hτ (congrArg Complex.im he)) (scaled_root_bound y hy)
  have key : ((⟨x₂, τ⟩ : ℂ), η x₂) ∈ connectedComponentIn (u.has_100 (ball β r \ {β})) (⟨x₁, τ⟩, η x₁) :=
    graph_mem_connected_component hP hc hm ⟨x₁, ⟨le_rfl, hadm.1⟩, rfl⟩ ⟨x₂, ⟨hadm.1, le_rfl⟩, rfl⟩
  rw [h₁, h₂] at key
  exact key

theorem regularity_on_punctured_rectangle (hC : small_range_local_constancy) (S : Frame k d)
    (u : GaloisEquivariantPlaneData k d) {a b h h' r : ℝ} {β : ℂ} (hk : 0 < k) (twisted_real_part_cosine_bound : β.re ∈ Ioo a b)
    (has_fderiv_at_im_of_has_deriv_at : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → EquivariantDomainMap u x t)
    (height_bound_scaled_monomial : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {x t : ℝ} (hx : x < β.re)
    (hT : (⟨x, t⟩ : ℂ) ∈ ball β r) {j j' : Fin k}
    (hj : ((S.M u a b h)⁻¹ * S.M u a b h').SameCycle j j') :
    (⟨x, t⟩, S.Y j' (u, x, t)) ∈ connectedComponentIn (u.has_100 (ball β r \ {β})) (⟨x, t⟩, S.Y j (u, x, t)) := by
  have hr : 0 ≤ r := (dist_nonneg.trans_lt (mem_ball.mp hT)).le
  obtain ⟨s, polynomial_criterion_of_level_bounds, h_loc_8476⟩ := exists_vertical_margin_of_mem_ball hT
  have hs : 0 < s := (abs_nonneg _).trans_lt polynomial_criterion_of_level_bounds
  have ht := abs_lt.mp polynomial_criterion_of_level_bounds
  set x₂ := 2 * β.re - x with hx₂
  have hmem : ∀ y ∈ Icc x x₂, ∀ τ ∈ Icc (β.im - s) (β.im + s), (⟨y, τ⟩ : ℂ) ∈ ball β r :=
    fun y hy τ hτ => rectangle_mem_ball (ε := β.re - x) (s := s) hr (by nlinarith)
      (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hb1 := height_bound_scaled_monomial _ (hmem x ⟨le_rfl, by linarith⟩ (β.im - s) ⟨le_rfl, by linarith⟩)
  have hb2 := height_bound_scaled_monomial _ (hmem x₂ ⟨by linarith, le_rfl⟩ (β.im + s) ⟨by linarith, le_rfl⟩)
  obtain ⟨hadm₁, hM₁⟩ := equivariant_strip_regularity hC S u hk twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at hreg (x₁ := x) (x₂ := x₂) (t := β.im - s)
    hb1.1.1.le hx (by linarith) hb2.1.2.le hb1.2.1.le (by linarith)
  obtain ⟨hadm₂, hM₂⟩ := regularity_on_punctured_rectangle_1 hC S u hk twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at hreg (x₁ := x) (x₂ := x₂) (t := β.im + s)
    hb1.1.1.le hx (by linarith) hb2.1.2.le (by linarith) hb2.2.2.le
  have h_loc_7303 : x ≠ β.re := hx.ne
  have h_ne_36 : x₂ ≠ β.re := by linarith
  have step : ∀ i, connectedComponentIn (u.has_100 (ball β r \ {β})) (⟨x, t⟩, S.Y i (u, x, t)) =
      connectedComponentIn (u.has_100 (ball β r \ {β}))
        (⟨x, t⟩, S.Y (((S.M u a b h')⁻¹ * S.M u a b h) i) (u, x, t)) := by
    intro i
    have e1 := local_rectangle_regularity S hreg height_bound_scaled_monomial h_loc_7303 (τ₁ := β.im - s) (τ₂ := t) (by linarith)
      (fun τ hτ => hmem x ⟨le_rfl, by linarith⟩ τ ⟨hτ.1, by linarith [hτ.2]⟩) i
    have e2 := horizontal_segment_bounds S hreg height_bound_scaled_monomial hadm₁ (by linarith)
      (fun y hy => hmem y hy _ ⟨le_rfl, by linarith⟩) i
    rw [hM₁] at e2
    have spe_100 := local_rectangle_regularity S hreg height_bound_scaled_monomial h_ne_36 (τ₁ := β.im - s) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x₂ ⟨by linarith, le_rfl⟩ τ hτ) (S.M u a b h i)
    have finite_prime_condition_of_max_valuation_diff := horizontal_segment_bounds S hreg height_bound_scaled_monomial hadm₂ (by linarith)
      (fun y hy => hmem y hy _ ⟨by linarith, le_rfl⟩) ((S.M u a b h')⁻¹ (S.M u a b h i))
    rw [hM₂, perm_apply_inv] at finite_prime_condition_of_max_valuation_diff
    have integral_polynomial_hypothesis_of_aux_conditions := local_rectangle_regularity S hreg height_bound_scaled_monomial h_loc_7303 (τ₁ := t) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x ⟨le_rfl, by linarith⟩ τ ⟨by linarith [hτ.1], hτ.2⟩)
      ((S.M u a b h')⁻¹ (S.M u a b h i))
    rw [← e1, e2, spe_100, ← finite_prime_condition_of_max_valuation_diff, ← integral_polynomial_hypothesis_of_aux_conditions]
    rfl
  have hj' : ((S.M u a b h')⁻¹ * S.M u a b h).SameCycle j j' := by
    rw [← Equiv.Perm.sameCycle_inv, mul_inv_rev, inv_inv]; exact hj
  have hR := relation_of_same_cycle_1 (R := fun i i' => connectedComponentIn (u.has_100 (ball β r \ {β}))
      (⟨x, t⟩, S.Y i (u, x, t)) = connectedComponentIn (u.has_100 (ball β r \ {β})) (⟨x, t⟩, S.Y i' (u, x, t)))
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ _ step hj'
  have hl : ∀ τ, EquivariantDomainMap u x τ := fun τ => hreg x (Ioo_subset_Icc_self hb1.1) τ (Or.inl h_loc_7303)
  rw [hR]
  exact mem_connectedComponentIn (ball_rectangle_bounds hreg height_bound_scaled_monomial hT (fun he => h_loc_7303 (congrArg Complex.re he))
    (branch_value_is_root S u hl j'))

theorem equivariant_map_across_rectangle (hC : small_range_local_constancy) (S : Frame k d)
    (u : GaloisEquivariantPlaneData k d) {a b h h' r : ℝ} {β : ℂ} (hk : 0 < k) (twisted_real_part_cosine_bound : β.re ∈ Ioo a b)
    (has_fderiv_at_im_of_has_deriv_at : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → EquivariantDomainMap u x t)
    (height_bound_scaled_monomial : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {x t : ℝ} (hx : β.re < x)
    (hT : (⟨x, t⟩ : ℂ) ∈ ball β r) {j j' : Fin k}
    (hj : (S.M u a b h' * (S.M u a b h)⁻¹).SameCycle j j') :
    (⟨x, t⟩, S.Y j' (u, x, t)) ∈ connectedComponentIn (u.has_100 (ball β r \ {β})) (⟨x, t⟩, S.Y j (u, x, t)) := by
  have hr : 0 ≤ r := (dist_nonneg.trans_lt (mem_ball.mp hT)).le
  obtain ⟨s, polynomial_criterion_of_level_bounds, h_loc_8476⟩ := exists_vertical_margin_of_mem_ball hT
  have hs : 0 < s := (abs_nonneg _).trans_lt polynomial_criterion_of_level_bounds
  have ht := abs_lt.mp polynomial_criterion_of_level_bounds
  set x₁ := 2 * β.re - x with hx₁
  have hmem : ∀ y ∈ Icc x₁ x, ∀ τ ∈ Icc (β.im - s) (β.im + s), (⟨y, τ⟩ : ℂ) ∈ ball β r :=
    fun y hy τ hτ => rectangle_mem_ball (ε := x - β.re) (s := s) hr (by nlinarith)
      (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hb1 := height_bound_scaled_monomial _ (hmem x₁ ⟨le_rfl, by linarith⟩ (β.im - s) ⟨le_rfl, by linarith⟩)
  have hb2 := height_bound_scaled_monomial _ (hmem x ⟨by linarith, le_rfl⟩ (β.im + s) ⟨by linarith, le_rfl⟩)
  obtain ⟨hadm₁, hM₁⟩ := equivariant_strip_regularity hC S u hk twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at hreg (x₁ := x₁) (x₂ := x) (t := β.im - s)
    hb1.1.1.le (by linarith) hx hb2.1.2.le hb1.2.1.le (by linarith)
  obtain ⟨hadm₂, hM₂⟩ := regularity_on_punctured_rectangle_1 hC S u hk twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at hreg (x₁ := x₁) (x₂ := x) (t := β.im + s)
    hb1.1.1.le (by linarith) hx hb2.1.2.le (by linarith) hb2.2.2.le
  have h_loc_7303 : x ≠ β.re := hx.ne'
  have h_ne_105 : x₁ ≠ β.re := by linarith
  have step : ∀ i, connectedComponentIn (u.has_100 (ball β r \ {β})) (⟨x, t⟩, S.Y i (u, x, t)) =
      connectedComponentIn (u.has_100 (ball β r \ {β}))
        (⟨x, t⟩, S.Y ((S.M u a b h' * (S.M u a b h)⁻¹) i) (u, x, t)) := by
    intro i
    have e1 := local_rectangle_regularity S hreg height_bound_scaled_monomial h_loc_7303 (τ₁ := β.im - s) (τ₂ := t) (by linarith)
      (fun τ hτ => hmem x ⟨by linarith, le_rfl⟩ τ ⟨hτ.1, by linarith [hτ.2]⟩) i
    have e2 := horizontal_segment_bounds S hreg height_bound_scaled_monomial hadm₁ (by linarith)
      (fun y hy => hmem y hy _ ⟨le_rfl, by linarith⟩) ((S.M u a b h)⁻¹ i)
    rw [hM₁, perm_apply_inv] at e2
    have spe_100 := local_rectangle_regularity S hreg height_bound_scaled_monomial h_ne_105 (τ₁ := β.im - s) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x₁ ⟨le_rfl, by linarith⟩ τ hτ) ((S.M u a b h)⁻¹ i)
    have finite_prime_condition_of_max_valuation_diff := horizontal_segment_bounds S hreg height_bound_scaled_monomial hadm₂ (by linarith)
      (fun y hy => hmem y hy _ ⟨by linarith, le_rfl⟩) ((S.M u a b h)⁻¹ i)
    rw [hM₂] at finite_prime_condition_of_max_valuation_diff
    have integral_polynomial_hypothesis_of_aux_conditions := local_rectangle_regularity S hreg height_bound_scaled_monomial h_loc_7303 (τ₁ := t) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x ⟨by linarith, le_rfl⟩ τ ⟨by linarith [hτ.1], hτ.2⟩)
      (S.M u a b h' ((S.M u a b h)⁻¹ i))
    rw [← e1, ← e2, spe_100, finite_prime_condition_of_max_valuation_diff, ← integral_polynomial_hypothesis_of_aux_conditions]
    rfl
  have hR := relation_of_same_cycle_1 (R := fun i i' => connectedComponentIn (u.has_100 (ball β r \ {β}))
      (⟨x, t⟩, S.Y i (u, x, t)) = connectedComponentIn (u.has_100 (ball β r \ {β})) (⟨x, t⟩, S.Y i' (u, x, t)))
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ _ step hj
  have hl : ∀ τ, EquivariantDomainMap u x τ := fun τ => hreg x (Ioo_subset_Icc_self hb2.1) τ (Or.inl h_loc_7303)
  rw [hR]
  exact mem_connectedComponentIn (ball_rectangle_bounds hreg height_bound_scaled_monomial hT (fun he => h_loc_7303 (congrArg Complex.re he))
    (branch_value_is_root S u hl j'))

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.FiniteGroupActions
