import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.ContinuousPolynomialEval
open _root_.w_arith.PolynomialLinearAlgebra_1.Order FiniteGroupBounds Complex

variable {k d : ℕ}

private theorem exists_local_continuous_branch (complex_real_eq : IndexedResidueComparison) (hk : 0 < k) (u₀ : GaloisEquivariantPlaneData k d)
    (z : ℂ × ℂ) (hsep : (u₀.F z.1).Separable) (scaled_root_bound : (u₀.F z.1).IsRoot z.2) :
    ∃ (g : ℂ → ℂ) (V : Set ℂ), IsOpen V ∧ z.1 ∈ V ∧ ContinuousOn g V ∧ g z.1 = z.2 ∧
      ∀ T ∈ V, (u₀.F T).IsRoot (g T) := by
  obtain ⟨hcov, -⟩ := complex_real_eq k d hk
  let p : {z : (GaloisEquivariantPlaneData k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} := ⟨((u₀, z.1), z.2), scaled_root_bound⟩
  obtain ⟨e, hpe, hfe⟩ := hcov.isLocalHomeomorphOn p (by exact hsep)
  have hep : e p = (u₀, z.1) := (congrFun hfe p).symm
  have h_loc_10773 : ∀ q ∈ e.target, (e.symm q).1.1 = q := fun q hq =>
    (congrFun hfe (e.symm q)).trans (e.right_inv hq)
  have uniform_intermediate_valuation_condition_1 : Continuous fun T : ℂ => (u₀, T) := continuous_const.prodMk continuous_id
  refine ⟨fun T => (e.symm (u₀, T)).1.2, (fun T => (u₀, T)) ⁻¹' e.target,
    e.open_target.preimage uniform_intermediate_valuation_condition_1, ?_, ?_, ?_, ?_⟩
  · show (u₀, z.1) ∈ e.target
    rw [← hep]
    exact e.map_source hpe
  · exact (continuous_snd.comp continuous_subtype_val).comp_continuousOn
      (e.continuousOn_symm.comp uniform_intermediate_valuation_condition_1.continuousOn fun T hT => hT)
  · show (e.symm (u₀, z.1)).1.2 = z.2
    rw [← hep, e.left_inv hpe]
  · intro T hT
    have com_102 := (e.symm (u₀, T)).2
    rw [h_loc_10773 _ hT] at com_102
    exact com_102

theorem separable_strip_estimate (complex_real_eq : IndexedResidueComparison) (polynomial_continuity_6 : same_cycle_connected_component)
    (S : Frame k d) (u₀ : GaloisEquivariantPlaneData k d) (A A' : ℝ) (B : ℂ) (b₀ : ℂ × ℂ → Fin k → ℂ) (hk : 0 < k)
    (hB : B.re ∈ Ioo A A') (hreg : ∀ T : ℂ, T.re ∈ Icc A A' → T ≠ B → (u₀.F T).Separable)
    (hb₀ : ∀ z ∈ u₀.has_100 univ, ContinuousAt b₀ z) (h' : ℝ) (hh' : B.im < h') (c ρ : ℝ) (hρ : 0 < ρ)
    (hsep : ∀ x y : ℝ, x ∈ Ioo A A' → x ≠ B.re → (⟨x, y⟩ : ℂ) ∈ ball B ρ → ∀ j j',
      ¬(S.M u₀ A A' h').SameCycle j j' →
        c ≤ ‖b₀ (⟨x, y⟩, S.Y j' (u₀, x, y)) - b₀ (⟨x, y⟩, S.Y j (u₀, x, y))‖) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ u₀.has_100 (ball B r \ {B}), ∀ z' ∈ u₀.has_100 (ball B r \ {B}),
      z'.1 = z.1 → z' ∉ connectedComponentIn (u₀.has_100 (ball B r \ {B})) z → c ≤ ‖b₀ z' - b₀ z‖ := by
  obtain ⟨N, hN⟩ := eventually_atBot.1 (S.low u₀)
  set h := min N (B.im - 1) with h_loc_9194
  have h_loc_16671 : h < B.im := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have h_ne_122 : ∀ x ∈ Icc A A', x ≠ B.re → ∀ y, EquivariantDomainMap u₀ x y := fun x hx hxB y =>
    hreg ⟨x, y⟩ hx fun hxy => hxB (by rw [← hxy])
  have hA : A ∈ Icc A A' := ⟨le_rfl, hB.1.le.trans hB.2.le⟩
  have hA' : A' ∈ Icc A A' := ⟨hB.1.le.trans hB.2.le, le_rfl⟩
  have hadm : SmallRangeSequence u₀ A A' h := ⟨hA.2, fun y => ⟨h_ne_122 A hA hB.1.ne y, h_ne_122 A' hA' hB.2.ne' y⟩,
    fun x hx => hreg ⟨x, h⟩ hx fun hxB => by
      have := congrArg Complex.im hxB
      simp only at this
      linarith⟩
  have hM : S.M u₀ A A' h = 1 := hN h (min_le_left _ _) A A' hadm
  obtain ⟨-, bounded_field_representation_one⟩ := polynomial_continuity_6 k d S u₀ A A' h h' B hk hB ⟨h_loc_16671, hh'⟩ fun x hx y hxy =>
    hreg ⟨x, y⟩ hx fun hxB => by
      subst hxB
      rcases hxy with hxy | hxy
      · exact hxy rfl
      · exact hxy.2 rfl
  have hr₀ : 0 < min ρ (min (B.re - A) (A' - B.re)) :=
    lt_min hρ (lt_min (by linarith [hB.1]) (by linarith [hB.2]))
  filter_upwards [bounded_field_representation_one, Ioo_mem_nhdsGT hr₀] with r hr hrs
  have h_lt_894 : r ≤ ρ := hrs.2.le.trans (min_le_left _ _)
  have hball : ∀ T ∈ ball B r, T.re ∈ Ioo A A' := by
    intro T hT
    have hle : |T.re - B.re| < r := by
      have := Complex.abs_re_le_norm (T - B)
      rw [mem_ball, dist_eq_norm] at hT
      simp only [Complex.sub_re] at this
      linarith
    have h1 : r ≤ B.re - A := hrs.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : r ≤ A' - B.re := hrs.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [abs_lt] at hle
    constructor <;> linarith
  have key : ∀ (x y : ℝ) (Y Y' : ℂ), x ≠ B.re → ((⟨x, y⟩ : ℂ), Y) ∈ u₀.has_100 (ball B r \ {B}) →
      ((⟨x, y⟩ : ℂ), Y') ∈ u₀.has_100 (ball B r \ {B}) →
      ((⟨x, y⟩ : ℂ), Y') ∉ connectedComponentIn (u₀.has_100 (ball B r \ {B})) ((⟨x, y⟩ : ℂ), Y) →
      c ≤ ‖b₀ ((⟨x, y⟩ : ℂ), Y') - b₀ ((⟨x, y⟩ : ℂ), Y)‖ := by
    intro x y Y Y' hx hY hY' hnot
    have hxs : x ∈ Ioo A A' := hball _ hY.1.1
    obtain ⟨hbij, -, -⟩ := S.line u₀ x y (h_ne_122 x (Ioo_subset_Icc_self hxs) hx)
    have hroots : ∀ Z, ((⟨x, y⟩ : ℂ), Z) ∈ u₀.has_100 (ball B r \ {B}) →
        Z ∈ (u₀.F ⟨x, y⟩).rootSet ℂ := fun Z int_109 =>
      (Polynomial.mem_rootSet_of_ne int_109.2.1.ne_zero).2 (by simpa using int_109.2.2)
    obtain ⟨j, -, hj⟩ := hbij.surjOn (hroots Y hY)
    obtain ⟨j', -, hj'⟩ := hbij.surjOn (hroots Y' hY')
    subst hj hj'
    by_cases hc : (S.M u₀ A A' h').SameCycle j j'
    · refine absurd (hr x y j j' hY.1.1 hx ?_) hnot
      rw [hM, inv_one, one_mul, mul_one, ite_self]
      exact hc
    · exact hsep x y hxs hx (ball_subset_ball h_lt_894 hY.1.1) j j' hc
  rintro ⟨⟨x, y⟩, Y⟩ hz ⟨T', Y'⟩ hz' heq hnot
  simp only at heq
  subst heq
  by_cases twisted_real_part_cosine_bound : x ≠ B.re
  · exact key x y Y Y' twisted_real_part_cosine_bound hz hz' hnot
  rw [not_ne_iff] at twisted_real_part_cosine_bound
  set T : ℂ := ⟨x, y⟩ with hT
  obtain ⟨g, V, hVo, h_loc_11000, mem_bot_of_is_algebraic, h_loc_1514, hgr⟩ :=
    exists_local_continuous_branch complex_real_eq hk u₀ (T, Y) hz.2.1 hz.2.2
  obtain ⟨g', V', h_arg_4212, h_subset_29, h_arg_2893, h_arg_6397, h_loc_20411⟩ :=
    exists_local_continuous_branch complex_real_eq hk u₀ (T, Y') hz'.2.1 hz'.2.2
  have hUo : IsOpen (ball B r \ {B}) := isOpen_ball.sdiff isClosed_singleton
  obtain ⟨ε₀, hε₀, hsub⟩ := Metric.isOpen_iff.1 ((hVo.inter h_arg_4212).inter hUo) T ⟨⟨h_loc_11000, h_subset_29⟩, hz.1⟩
  have h_loc_1276 : ∀ (f : ℂ → ℂ) (W : Set ℂ) (Z : ℂ), ball T ε₀ ⊆ W → ContinuousOn f W → f T = Z →
      (∀ S ∈ W, (u₀.F S).IsRoot (f S)) → ∀ S ∈ ball T ε₀,
        (S, f S) ∈ connectedComponentIn (u₀.has_100 (ball B r \ {B})) (T, Z) := by
    intro f W Z hW hf h_loc_21738 hfr S hS
    have hpre : IsPreconnected ((fun S => (S, f S)) '' ball T ε₀) :=
      (convex_ball T ε₀).isPreconnected.image _ ((continuousOn_id.prodMk hf).mono hW)
    refine hpre.subset_connectedComponentIn ⟨T, mem_ball_self hε₀, by simp [h_loc_21738]⟩ ?_ ⟨S, hS, rfl⟩
    rintro _ ⟨S', hS', rfl⟩
    have hSU := (hsub hS').2
    exact ⟨hSU, hreg S' (Ioo_subset_Icc_self (hball S' hSU.1)) hSU.2, hfr S' (hW hS')⟩
  have hbound : ∀ ε ∈ Ioo (0 : ℝ) ε₀, c ≤ ‖b₀ (T + ε, g' (T + ε)) - b₀ (T + ε, g (T + ε))‖ := by
    intro ε hε
    have hmem : T + (ε : ℂ) ∈ ball T ε₀ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hε.1]
      exact hε.2
    have h1 := h_loc_1276 g V Y (fun S hS => (hsub hS).1.1) mem_bot_of_is_algebraic h_loc_1514 hgr _ hmem
    have h2 := h_loc_1276 g' V' Y' (fun S hS => (hsub hS).1.2) h_arg_2893 h_arg_6397 h_loc_20411 _ hmem
    have h_loc_17865 : T + (ε : ℂ) = ⟨x + ε, y⟩ := by apply Complex.ext <;> simp [hT]
    rw [h_loc_17865] at h1 h2 ⊢
    refine key (x + ε) y _ _ (by rw [twisted_real_part_cosine_bound]; linarith [hε.1]) (connectedComponentIn_subset _ _ h1)
      (connectedComponentIn_subset _ _ h2) fun combine_arithmetic_bounds => hnot ?_
    rw [connectedComponentIn_eq h1, connectedComponentIn_eq combine_arithmetic_bounds, ← connectedComponentIn_eq h2]
    exact mem_connectedComponentIn hz'
  have coefficient_linear_map_3 : Tendsto (fun ε : ℝ => T + (ε : ℂ)) (𝓝 0) (𝓝 T) := by
    have : Continuous fun ε : ℝ => T + (ε : ℂ) := continuous_const.add Complex.continuous_ofReal
    simpa using this.tendsto 0
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ (f : ℂ → ℂ) (W : Set ℂ) (Z : ℂ), IsOpen W → T ∈ W → ContinuousOn f W → f T = Z →
      (T, Z) ∈ u₀.has_100 univ → Tendsto (fun ε : ℝ => b₀ (T + ε, f (T + ε))) (𝓝 0) (𝓝 (b₀ (T, Z))) := by
    intro f W Z hW h_loc_15266 hf h_loc_21738 int_109
    subst h_loc_21738
    have period_pairing_add_left_1 : ContinuousAt (fun S => (S, f S)) T :=
      continuousAt_id.prodMk (hf.continuousAt (hW.mem_nhds h_loc_15266))
    have := (hb₀ _ int_109).tendsto.comp (period_pairing_add_left_1.tendsto.comp coefficient_linear_map_3)
    simpa [Function.comp_def] using this
  have htend : Tendsto (fun ε : ℝ => ‖b₀ (T + ε, g' (T + ε)) - b₀ (T + ε, g (T + ε))‖) (𝓝[>] 0)
      (𝓝 ‖b₀ (T, Y') - b₀ (T, Y)‖) :=
    (((exists_ad_nilpotent_eigenvector_of_row_pairings g' V' Y' h_arg_4212 h_subset_29 h_arg_2893 h_arg_6397 ⟨trivial, hz'.2⟩).sub
      (exists_ad_nilpotent_eigenvector_of_row_pairings g V Y hVo h_loc_11000 mem_bot_of_is_algebraic h_loc_1514 ⟨trivial, hz.2⟩)).norm).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (by filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε using hbound ε hε)

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.ContinuousPolynomialEval
