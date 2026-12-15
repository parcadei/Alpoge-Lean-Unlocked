module

public import P.FiltrationPairingAddEqIntegral_M74339

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 Con_101
namespace weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

namespace PolynomialIntegrals_3

structure Num_100 (x : IterateGrowthBounds Λ M) (f : ℕ) (𝔟 : SaturatedSiegelFamilyData M) (ε : ℝ) : Prop where
  fin : 𝔟.polynomial_measure_principle
  mab_100 : is_term_conditional_prod x (IterateGrowthBounds.gen Λ f 𝔟 fin) ≤ ε
  dg : 𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f ≤ x.coefficient_bound_of_algebraic_independence.toReal + ε

theorem Num_100.mono {x : IterateGrowthBounds Λ M} {f : ℕ} {𝔟 : SaturatedSiegelFamilyData M} {ε ε' : ℝ} (h : Num_100 x f 𝔟 ε) (le : ε ≤ ε') : Num_100 x f 𝔟 ε' :=
  ⟨h.fin, h.mab_100.trans le, h.dg.trans (add_le_add_right le _)⟩

theorem Num_100.pull {x : IterateGrowthBounds Λ M} {f : ℕ} {𝔟 : SaturatedSiegelFamilyData M} {ε : ℝ} (h : Num_100 x f 𝔟 ε) : Num_100 x (f + 1) (𝔟.pull Λ) ε where
  fin := (𝔟.pull_invariants_and_degree Λ).2.1.2 h.fin
  mab_100 := by rw [IterateGrowthBounds.gen_pull_succ f h.fin]; exact h.mab_100
  dg := by
    have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
    have hQ : (Λ.Q (f + 1) : ℝ) = Λ.q * Λ.Q f := by simp [ThresholdIndexedPath.Q, pow_succ']
    rw [(𝔟.pull_invariants_and_degree Λ).2.2, hQ, mul_div_mul_left _ _ hq]
    exact h.dg

theorem weierstrass_derivative_nonvanishing {x : IterateGrowthBounds Λ M} (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ 𝔟, Num_100 x f 𝔟 ε := by
  obtain ⟨f₀, -, 𝔟, mab_100, dg⟩ := IterateGrowthBounds.integral_polynomial_extension_lemma x hx hε 0
  refine eventually_atTop.2 ⟨f₀, Nat.le_induction ⟨𝔟, mab_100.1, ?_, dg⟩ fun f _ ⟨𝔠, h⟩ => ⟨_, h.pull⟩⟩
  exact (IterateGrowthBounds.product_bound_iff x (IterateGrowthBounds.gen Λ f₀ 𝔟 mab_100.1) ε).2 mab_100.2

omit [Infinite K] in
theorem generate_constant_model (f : ℕ) (S : M.Sub Unit) (h) : (IterateGrowthBounds.gen Λ f (SaturatedSiegelFamilyData.const S) h).1 = fun _ => S :=
  funext fun _ => SaturatedSiegelFamilyData.const_fiber S _

theorem prime_power_window_algebra_map (f : ℕ) (S : M.Sub Unit) {ε : ℝ} (hε : 0 ≤ ε) : Num_100 (IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S) f (SaturatedSiegelFamilyData.const S) ε where
  fin := (SaturatedSiegelFamilyData.const_condition_and_bound S).1
  mab_100 := by rwa [show IterateGrowthBounds.gen Λ f (SaturatedSiegelFamilyData.const S) _ = IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S from Subtype.ext (generate_constant_model f S _), controlled_product_self]
  dg := by rw [(SaturatedSiegelFamilyData.const_condition_and_bound S).2, IterateGrowthBounds.coefficient_bound_eq_zero]; simpa using hε

theorem exists_ratio_near_bound {x : IterateGrowthBounds Λ M} (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ f 𝔡 (h : 𝔡.polynomial_measure_principle),
    is_term_conditional_prod x (IterateGrowthBounds.gen Λ f 𝔡 h) ≤ η → x.coefficient_bound_of_algebraic_independence.toReal - ε ≤ 𝔡.coefficient_bound_of_algebraic_independence / Λ.Q f := by
  have nonneg : ∀ f (𝔡 : SaturatedSiegelFamilyData M), 0 ≤ 𝔡.coefficient_bound_of_algebraic_independence / Λ.Q f := fun f 𝔡 => div_nonneg 𝔡.algebraic_independence_coefficient_bound_nonneg (Λ.Q f).coe_nonneg
  rcases le_or_gt (x.coefficient_bound_of_algebraic_independence.toReal - ε) 0 with h₀ | h₀
  · exact ⟨1, one_pos, fun f 𝔡 _ _ => h₀.trans (nonneg f 𝔡)⟩
  have lt : ENNReal.ofReal (x.coefficient_bound_of_algebraic_independence.toReal - ε) < x.coefficient_bound_of_algebraic_independence := (ENNReal.ofReal_lt_iff_lt_toReal h₀.le hx).2 (by linarith)
  obtain ⟨η, lt⟩ := lt_iSup_iff.1 lt
  obtain ⟨hη, lt⟩ := lt_iSup_iff.1 lt
  refine ⟨η, hη, fun f 𝔡 h mab_100 => (ENNReal.ofReal_le_ofReal_iff (nonneg f 𝔡)).1 (lt.le.trans ?_)⟩
  exact iInf₂_le_of_le f 𝔡 (iInf_le _ ⟨h, (IterateGrowthBounds.product_bound_iff x (IterateGrowthBounds.gen Λ f 𝔡 h) η).1 mab_100⟩)

theorem formally_etale_derivation_extension {x y : IterateGrowthBounds Λ M} (le : y ≤ x) (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) (hy : y.coefficient_bound_of_algebraic_independence ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ f in atTop, ∀ 𝔠, Num_100 x f 𝔠 δ → ∃ 𝔟 ≤ 𝔠, Num_100 y f 𝔟 ε := by
  obtain ⟨η, hη, env⟩ := exists_ratio_near_bound hx (ε := ε / 3) (by positivity)
  have hδ : 0 < min (ε / 3) (η / 2) := by positivity
  have δ₁ := min_le_left (ε / 3) (η / 2)
  have δ₂ := min_le_right (ε / 3) (η / 2)
  refine ⟨_, hδ, (weierstrass_derivative_nonvanishing hy hδ).mono fun f ⟨𝔟, h_loc_701⟩ 𝔠 h_arg_218 => ?_⟩
  have both := indicator_product_subadditivity y (IterateGrowthBounds.gen Λ f 𝔟 h_loc_701.fin) x (IterateGrowthBounds.gen Λ f 𝔠 h_arg_218.fin)
  rw [sup_eq_right.2 le, inf_eq_left.2 le, ← IterateGrowthBounds.gen_eq_inf, ← IterateGrowthBounds.gen_union_eq_sup] at both
  have singleton_le_lift_box := h_loc_701.mab_100
  have lift_le_scaled_window := h_arg_218.mab_100
  refine ⟨𝔟.log_quadratic_bound 𝔠, fun _ => inf_le_right, h_loc_701.fin.log_quadratic_bound h_arg_218.fin, ?_, ?_⟩
  · linarith [controlled_product_nonneg_1 x (IterateGrowthBounds.gen Λ f (𝔟.polynomial_matrix_induction_step 𝔠) (h_loc_701.fin.polynomial_matrix_induction_step h_arg_218.fin))]
  · have join := env f _ (h_loc_701.fin.polynomial_matrix_induction_step h_arg_218.fin)
      (by linarith [controlled_product_nonneg_1 y (IterateGrowthBounds.gen Λ f (𝔟.log_quadratic_bound 𝔠) (h_loc_701.fin.log_quadratic_bound h_arg_218.fin))])
    have sub := div_le_div_of_nonneg_right (SaturatedSiegelFamilyData.drop h_loc_701.fin h_arg_218.fin ∅) (Λ.Q f).coe_nonneg
    rw [Finset.sum_empty, add_zero, add_div, add_div] at sub
    linarith [h_loc_701.dg, h_arg_218.dg]

theorem exists_monotone_window (s : Finset (IterateGrowthBounds Λ M)) (chain : IsChain (· ≤ ·) (s : Set (IterateGrowthBounds Λ M))) (hs : ∀ x ∈ s, x.coefficient_bound_of_algebraic_independence ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : IterateGrowthBounds Λ M → SaturatedSiegelFamilyData M, MonotoneOn F s ∧ ∀ x ∈ s, Num_100 x f (F x) ε := by
  classical
  induction s using Finset.induction_on_min_value (val : IterateGrowthBounds Λ M → ℝ) generalizing ε with
  | empty => exact .of_forall fun f => ⟨fun _ => SaturatedSiegelFamilyData.const ⊤, monotoneOn_const, by simp⟩
  | insert y s hy low ih =>
    have hs' : ∀ x ∈ s, x.coefficient_bound_of_algebraic_independence ≠ ∞ := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have fderiv_eval_eq_sum_pderiv_1 : IsChain (· ≤ ·) (s : Set (IterateGrowthBounds Λ M)) := chain.mono (by simp)
    have cmp : ∀ x ∈ insert y s, ∀ x' ∈ insert y s, val x ≤ val x' → x ≤ x' := fun x hx x' hx' h =>
      (chain.total hx hx').elim id fun h' => (eq_of_le_of_val_ge h' h).ge
    obtain ⟨x, hx, le, least⟩ : ∃ x : IterateGrowthBounds Λ M, x.coefficient_bound_of_algebraic_independence ≠ ∞ ∧ y ≤ x ∧ ∀ f δ (F : IterateGrowthBounds Λ M → SaturatedSiegelFamilyData M), 0 ≤ δ →
        MonotoneOn F s → (∀ x ∈ s, Num_100 x f (F x) δ) → ∃ 𝔠, Num_100 x f 𝔠 δ ∧ ∀ x' ∈ s, 𝔠 ≤ F x' := by
      rcases s.eq_empty_or_nonempty with rfl | ne
      · exact ⟨IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ ⊤, by simp [IterateGrowthBounds.coefficient_bound_eq_zero], le_top.trans IterateGrowthBounds.map_top_unit.ge,
          fun f δ F hδ _ _ => ⟨_, prime_power_window_algebra_map f ⊤ hδ, by simp⟩⟩
      · obtain ⟨x, hx, min⟩ := s.exists_min_image val ne
        exact ⟨x, hs' x hx, cmp _ (by simp) _ (by simp [hx]) (low x hx), fun f δ F _ mono good =>
          ⟨F x, good x hx, fun x' hx' => mono hx hx' (cmp _ (by simp [hx]) _ (by simp [hx']) (min x' hx'))⟩⟩
    obtain ⟨δ, hδ, ext⟩ := formally_etale_derivation_extension le hx (hs y (by simp)) hε
    filter_upwards [ext, ih fderiv_eval_eq_sum_pderiv_1 hs' (lt_min hδ hε)] with f ext ⟨F, mono, good⟩
    obtain ⟨𝔠, h_arg_218, below⟩ := least f δ F hδ.le mono fun x hx => (good x hx).mono (min_le_left _ _)
    obtain ⟨𝔟, h_arg_3364, h_loc_701⟩ := ext 𝔠 h_arg_218
    have padic_complex_valuation_partial_deriv : ∀ x ∈ s, Function.update F y 𝔟 x = F x := fun x hx =>
      Function.update_of_ne (ne_of_mem_of_not_mem hx hy) _ _
    refine ⟨Function.update F y 𝔟, fun a ha b hb hab => ?_, fun a ha => ?_⟩
    · rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact le_rfl
      · rw [padic_complex_valuation_partial_deriv b hb', Function.update_self]; exact h_arg_3364.trans (below b hb')
      · rw [hab.antisymm (cmp _ hb _ ha (low a ha'))]
      · rw [padic_complex_valuation_partial_deriv a ha', padic_complex_valuation_partial_deriv b hb']; exact mono ha' hb' hab
    · rcases Finset.mem_insert.1 ha with rfl | ha'
      · rwa [Function.update_self]
      · rw [padic_complex_valuation_partial_deriv a ha']; exact (good a ha').mono (min_le_right _ _)

omit [Infinite K] in
theorem model_le_const_top (𝔟 : SaturatedSiegelFamilyData M) : 𝔟 ≤ SaturatedSiegelFamilyData.const ⊤ := fun e => le_top.trans (SaturatedSiegelFamilyData.const_top_apply e).ge
omit [Infinite K] in
theorem const_bot_le (𝔟 : SaturatedSiegelFamilyData M) : SaturatedSiegelFamilyData.const ⊥ ≤ 𝔟 := fun e => (SaturatedSiegelFamilyData.const_bot_apply e).le.trans bot_le

theorem exists_monotone_window_with_bound (s : Finset (IterateGrowthBounds Λ M)) (chain : IsChain (· ≤ ·) (s : Set (IterateGrowthBounds Λ M)))
    (hs : ∀ x ∈ s, x.coefficient_bound_of_algebraic_independence ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : IterateGrowthBounds Λ M → SaturatedSiegelFamilyData M, MonotoneOn F s ∧
      (∀ x ∈ s, Num_100 x f (F x) ε) ∧ F ⊤ = SaturatedSiegelFamilyData.const ⊤ ∧ F ⊥ = SaturatedSiegelFamilyData.const ⊥ := by
  classical
  filter_upwards [exists_monotone_window s chain hs hε] with f ⟨F, mono, good⟩
  let G : IterateGrowthBounds Λ M → SaturatedSiegelFamilyData M := fun x => if x = ⊤ ∨ x = ⊥ then SaturatedSiegelFamilyData.const (x.1 OnePoint.infty) else F x
  have top : G ⊤ = SaturatedSiegelFamilyData.const ⊤ := by simp [G, IterateGrowthBounds.top_filtration_apply]
  have bot : G ⊥ = SaturatedSiegelFamilyData.const ⊥ := by simp [G, IterateGrowthBounds.bot_apply_1]
  refine ⟨G, fun a ha b hb hab => ?_, fun a ha => ?_, top, bot⟩
  · by_cases hb' : b = ⊤
    · rw [hb', top]; exact model_le_const_top _
    by_cases ha' : a = ⊥
    · rw [ha', bot]; exact const_bot_le _
    have h₁ : ¬(a = ⊤ ∨ a = ⊥) := not_or.2 ⟨fun e => hb' (top_le_iff.1 (e ▸ hab)), ha'⟩
    have h₂ : ¬(b = ⊤ ∨ b = ⊥) := not_or.2 ⟨hb', fun e => ha' (le_bot_iff.1 (e ▸ hab))⟩
    simpa only [G, ite_eq_right h₁, ite_eq_right h₂] using mono ha hb hab
  · by_cases h : a = ⊤ ∨ a = ⊥
    · rcases h with rfl | rfl
      · rw [top, ← IterateGrowthBounds.map_top_unit]; exact prime_power_window_algebra_map f ⊤ hε.le
      · rw [bot, ← IterateGrowthBounds.relation_bot_eq_bot]; exact prime_power_window_algebra_map f ⊥ hε.le
    · simpa only [G, ite_eq_right h] using good a ha

end PolynomialIntegrals_3
end weighted_atlas_transform
end Ari_102
