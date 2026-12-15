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

theorem Num_100.mono {x : IterateGrowthBounds Λ M} {f : ℕ} {𝔟 : SaturatedSiegelFamilyData M} {ε ε' : ℝ} (h : Num_100 x f 𝔟 ε) (le : ε ≤ ε') :
    Num_100 x f 𝔟 ε' :=
  ⟨h.fin, h.mab_100.trans le, by linarith [h.dg]⟩

theorem Num_100.pull {x : IterateGrowthBounds Λ M} {f : ℕ} {𝔟 : SaturatedSiegelFamilyData M} {ε : ℝ} (h : Num_100 x f 𝔟 ε) :
    Num_100 x (f + 1) (𝔟.pull Λ) ε := by
  refine ⟨(𝔟.pull_invariants_and_degree Λ).2.1.2 h.fin, by rw [IterateGrowthBounds.gen_pull_succ]; exact h.mab_100, le_of_eq_of_le ?_ h.dg⟩
  have hq : (0 : ℝ) < Λ.q := by exact_mod_cast Λ.q_pos
  rw [(𝔟.pull_invariants_and_degree Λ).2.2, show ((Λ.Q (f + 1) : ℝ≥0) : ℝ) =
      Λ.q * Λ.Q f by simp [ThresholdIndexedPath.Q, pow_succ, mul_comm],
    mul_div_mul_left _ _ hq.ne']

private theorem growth_indicator_le_iff_square_corner {x : IterateGrowthBounds Λ M} {f : ℕ} {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) {ε : ℝ} :
    is_term_conditional_prod x (IterateGrowthBounds.gen Λ f 𝔟 h) ≤ ε ↔ SquareCornerBounds Λ x.1 f 𝔟 ε :=
  (IterateGrowthBounds.product_bound_iff _ _ ε).trans ⟨fun H => ⟨h, H⟩, fun H => H.2⟩

theorem weierstrass_derivative_nonvanishing {x : IterateGrowthBounds Λ M} (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ 𝔟, Num_100 x f 𝔟 ε := by
  obtain ⟨f₀, -, 𝔟, hn, hd⟩ := IterateGrowthBounds.integral_polynomial_extension_lemma x hx hε 0
  refine eventually_atTop.2 ⟨f₀, fun f hf => ?_⟩
  induction f, hf using Nat.le_induction with
  | base => exact ⟨𝔟, hn.1, (growth_indicator_le_iff_square_corner hn.1).2 hn, hd⟩
  | succ f _ ih => obtain ⟨𝔠, h⟩ := ih; exact ⟨_, h.pull⟩

omit [Infinite K] in
theorem generate_constant_model (f : ℕ) (S : M.Sub Unit) (h) : (IterateGrowthBounds.gen Λ f (SaturatedSiegelFamilyData.const S) h).1 = fun _ => S :=
  funext fun _ => SaturatedSiegelFamilyData.const_fiber S _

theorem prime_power_window_algebra_map (f : ℕ) (S : M.Sub Unit) {ε : ℝ} (hε : 0 ≤ ε) :
    Num_100 (IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S) f (SaturatedSiegelFamilyData.const S) ε := by
  refine ⟨(SaturatedSiegelFamilyData.const_condition_and_bound S).1, ?_, ?_⟩
  · rw [show IterateGrowthBounds.gen Λ f _ _ = IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S from IterateGrowthBounds.ext fun s => congrFun (generate_constant_model f S _) s, controlled_product_self]
    exact hε
  · rw [(SaturatedSiegelFamilyData.const_condition_and_bound S).2, zero_div]
    exact add_nonneg ENNReal.toReal_nonneg hε

theorem exists_ratio_near_bound {x : IterateGrowthBounds Λ M} (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∃ η >
    0, ∀ f 𝔡 (h : 𝔡.polynomial_measure_principle),
    is_term_conditional_prod x (IterateGrowthBounds.gen Λ f 𝔡 h) ≤ η → x.coefficient_bound_of_algebraic_independence.toReal - ε ≤ 𝔡.coefficient_bound_of_algebraic_independence / Λ.Q f := by
  by_cases h0 : x.coefficient_bound_of_algebraic_independence.toReal - ε ≤ 0
  · exact ⟨1, one_pos, fun f 𝔡 _ _ => h0.trans (div_nonneg 𝔡.algebraic_independence_coefficient_bound_nonneg (NNReal.coe_nonneg _))⟩
  have lt : ENNReal.ofReal (x.coefficient_bound_of_algebraic_independence.toReal - ε) < x.coefficient_bound_of_algebraic_independence := by
    conv_rhs => rw [← ENNReal.ofReal_toReal hx]
    exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, by linarith⟩
  simp only [IterateGrowthBounds.coefficient_bound_of_algebraic_independence, lt_iSup_iff] at lt
  obtain ⟨η, hη, lt⟩ := lt
  refine ⟨η, hη, fun f 𝔡 h hd => ?_⟩
  have := lt.trans_le (iInf_le_of_le f (iInf_le_of_le 𝔡 (iInf_le _ ((growth_indicator_le_iff_square_corner h).1 hd))))
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 this).1.le

private theorem controlled_product_inf_le {L : Type*} [Lattice L] [Con_101 L] (a b c d : L) : is_term_conditional_prod (a ⊓ b) (c ⊓ d) ≤
    is_term_conditional_prod a c + is_term_conditional_prod b d := by
  have h := controlled_product_inf_le_1 b d c
  rw [inf_comm b c, inf_comm d c] at h
  exact (symm_rel_triangle _ (c ⊓ b) _).trans (add_le_add (controlled_product_inf_le_1 a c b) h)

private theorem controlled_product_sup_le {L : Type*} [Lattice L] [Con_101 L] (a b c d : L) : is_term_conditional_prod (a ⊔ b) (c ⊔ d) ≤
    is_term_conditional_prod a c + is_term_conditional_prod b d := by
  have h := join_contraction b d c
  rw [sup_comm b c, sup_comm d c] at h
  exact (symm_rel_triangle _ (c ⊔ b) _).trans (add_le_add (join_contraction a c b) h)

theorem formally_etale_derivation_extension {x y : IterateGrowthBounds Λ M} (le : y ≤ x) (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) (hy : y.coefficient_bound_of_algebraic_independence ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ f in atTop, ∀ 𝔠, Num_100 x f 𝔠 δ → ∃ 𝔟 ≤ 𝔠, Num_100 y f 𝔟 ε := by
  obtain ⟨η, hη, hx'⟩ := exists_ratio_near_bound hx (ε := ε / 3) (by positivity)
  have h1 := min_le_left η (ε / 3)
  have h2 := min_le_right η (ε / 3)
  have hδ : 0 < min η (ε / 3) / 2 := by positivity
  refine ⟨_, hδ, (weierstrass_derivative_nonvanishing hy hδ).mono fun f ⟨h_arg_10936, h₀⟩ 𝔠
      hc => ⟨h_arg_10936.log_quadratic_bound 𝔠, SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e => inf_le_right,
    h₀.fin.log_quadratic_bound hc.fin, ?_, ?_⟩⟩
  · have h := controlled_product_inf_le y x (IterateGrowthBounds.gen Λ f h_arg_10936 h₀.fin) (IterateGrowthBounds.gen Λ f 𝔠 hc.fin)
    rw [inf_eq_left.2 le, ← IterateGrowthBounds.gen_eq_inf f h₀.fin hc.fin] at h
    linarith [h₀.mab_100, hc.mab_100]
  have join : is_term_conditional_prod x (IterateGrowthBounds.gen Λ f (h_arg_10936.polynomial_matrix_induction_step 𝔠) (h₀.fin.polynomial_matrix_induction_step hc.fin)) ≤ η := by
    have h := controlled_product_sup_le y x (IterateGrowthBounds.gen Λ f h_arg_10936 h₀.fin) (IterateGrowthBounds.gen Λ f 𝔠 hc.fin)
    rw [sup_eq_right.2 le, ← IterateGrowthBounds.gen_union_eq_sup f h₀.fin hc.fin] at h
    linarith [h₀.mab_100, hc.mab_100]
  have bounded_complexity_of_uniform_implication := SaturatedSiegelFamilyData.drop h₀.fin hc.fin ∅
  rw [Finset.sum_empty, add_zero] at bounded_complexity_of_uniform_implication
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.re_quadratic_form_pos f
  have key : (h_arg_10936.log_quadratic_bound 𝔠).coefficient_bound_of_algebraic_independence / Λ.Q f ≤ h_arg_10936.coefficient_bound_of_algebraic_independence / Λ.Q f + 𝔠.coefficient_bound_of_algebraic_independence / Λ.Q f - (h_arg_10936.polynomial_matrix_induction_step 𝔠).coefficient_bound_of_algebraic_independence / Λ.Q f := by
    rw [← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hQ.le
  linarith [hx' f _ _ join, h₀.dg, hc.dg]

private theorem exists_integral_derivation_witness (s : Finset (IterateGrowthBounds Λ M)) (chain : IsChain (· ≤ ·) (s : Set (IterateGrowthBounds Λ M)))
    (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ z ∈ s, m ≤ z := by
  obtain ⟨m, hm, stable_subspace_of_commuting_span⟩ := s.exists_min_image IterateGrowthBounds.exi_111 hs
  exact ⟨m, hm, fun z hz => (chain.total hm hz).elim id fun h => h.eq_or_lt.elim
      (fun e => e.symm.le)
    fun lt => absurd (IterateGrowthBounds.strict_mono_growth_value lt) (not_lt.2 (stable_subspace_of_commuting_span z hz))⟩

theorem exists_monotone_window (s : Finset (IterateGrowthBounds Λ M)) (chain : IsChain (· ≤ ·) (s : Set (IterateGrowthBounds Λ M)))
    (hs : ∀ x ∈ s, x.coefficient_bound_of_algebraic_independence ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : IterateGrowthBounds Λ M → SaturatedSiegelFamilyData M, MonotoneOn F s ∧
        ∀ x ∈ s, Num_100 x f (F x) ε := by
  classical
  induction s using Finset.strongInduction generalizing ε with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | eva_108
  · exact .of_forall
      fun _ => ⟨fun _ => SaturatedSiegelFamilyData.const ⊥, fun _ h => by simp at h, fun _ h => by simp at h⟩
  obtain ⟨y, hy, h_arg_9376⟩ := exists_integral_derivation_witness s chain eva_108
  have tsub : s.erase y ⊂ s := Finset.erase_ssubset hy
  have h_le_2012 : IsChain (· ≤ ·) ((s.erase y : Finset _) : Set (IterateGrowthBounds Λ M)) :=
    chain.mono (Finset.coe_subset.2 (Finset.erase_subset y s))
  have ht : ∀ x ∈ s.erase y, x.coefficient_bound_of_algebraic_independence ≠ ∞ := fun x hx => hs x (Finset.mem_of_mem_erase hx)
  rcases (s.erase y).eq_empty_or_nonempty with cartan_sum_bracket_generators | product_function_ne_zero
  · refine (weierstrass_derivative_nonvanishing (hs y hy) hε).mono fun f
      ⟨𝔟, h_loc_701⟩ => ⟨fun _ => 𝔟, fun _ _ _ _ _ => le_rfl, fun x hx => ?_⟩
    obtain rfl : x = y := by_contra fun e => by simpa [cartan_sum_bracket_generators] using Finset.mem_erase.2 ⟨e, hx⟩
    exact h_loc_701
  obtain ⟨m, hm, h_arg_1760⟩ := exists_integral_derivation_witness _ h_le_2012 product_function_ne_zero
  obtain ⟨δ, hδ, ext⟩ := formally_etale_derivation_extension (h_arg_9376 m (Finset.mem_of_mem_erase hm)) (ht m hm) (hs y hy) hε
  refine ((ih _ tsub h_le_2012 ht (lt_min hε hδ)).and ext).mono fun f ⟨⟨F, Fmono, h_arg_8797⟩, E⟩ => ?_
  obtain ⟨𝔟, h_arg_12274, h_loc_701⟩ := E (F m) ((h_arg_8797 m hm).mono (min_le_right _ _))
  refine ⟨fun z => if z = y then 𝔟 else F z, fun a ha b hb hab => ?_, fun x hx => ?_⟩
  · by_cases ay : a = y <;> by_cases hby : b = y <;> simp only [ay, hby, ite_true, ite_false]
    · exact le_rfl
    · exact h_arg_12274.trans
        (Fmono hm (Finset.mem_erase.2 ⟨hby, hb⟩) (h_arg_1760 b (Finset.mem_erase.2 ⟨hby, hb⟩)))
    · exact absurd (le_antisymm (hby ▸ hab) (h_arg_9376 a ha)) ay
    · exact Fmono (Finset.mem_erase.2 ⟨ay, ha⟩) (Finset.mem_erase.2 ⟨hby, hb⟩) hab
  · by_cases e : x = y
    · simp only [e, ite_true]; exact h_loc_701
    · simp only [e, ite_false]; exact (h_arg_8797 x (Finset.mem_erase.2 ⟨e, hx⟩)).mono (min_le_left _ _)

omit [Infinite K] in
theorem model_le_const_top (𝔟 : SaturatedSiegelFamilyData M) : 𝔟 ≤ SaturatedSiegelFamilyData.const ⊤ :=
  SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e => by rw [SaturatedSiegelFamilyData.const_top_apply]; exact le_top
omit [Infinite K] in
theorem const_bot_le (𝔟 : SaturatedSiegelFamilyData M) : SaturatedSiegelFamilyData.const ⊥ ≤ 𝔟 :=
  SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e => by rw [SaturatedSiegelFamilyData.const_bot_apply]; exact bot_le

theorem exists_monotone_window_with_bound (s : Finset (IterateGrowthBounds Λ M)) (chain : IsChain (· ≤ ·) (s : Set (IterateGrowthBounds Λ M)))
    (hs : ∀ x ∈ s, x.coefficient_bound_of_algebraic_independence ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : IterateGrowthBounds Λ M →
        SaturatedSiegelFamilyData M, MonotoneOn F s ∧
      (∀ x ∈ s, Num_100 x f (F x) ε) ∧ F ⊤ = SaturatedSiegelFamilyData.const ⊤ ∧ F ⊥ = SaturatedSiegelFamilyData.const ⊥ := by
  classical
  have tb : (⊤ : IterateGrowthBounds Λ M) = ⊥ → SaturatedSiegelFamilyData.const (⊤ : M.Sub Unit) = SaturatedSiegelFamilyData.const ⊥ :=
      fun e => congrArg SaturatedSiegelFamilyData.const (by
    rw [← IterateGrowthBounds.top_filtration_apply (Λ := Λ) OnePoint.infty, e, IterateGrowthBounds.bot_apply_1])
  refine (exists_monotone_window s chain hs hε).mono fun f ⟨F, Fmono, h_arg_8797⟩ =>
    ⟨fun z => if z = ⊤ then SaturatedSiegelFamilyData.const ⊤ else if z =
        ⊥ then SaturatedSiegelFamilyData.const ⊥ else F z, fun a ha b hb hab => ?_,
      fun x hx => ?_, by simp, ?_⟩
  ·
    dsimp only
    split_ifs <;> first | exact model_le_const_top _ | exact const_bot_le _ | exact Fmono ha hb hab |
        simp_all
  · dsimp only
    split_ifs with matrix_lattice_of_coprime_level filtration_height_data
    · rw [matrix_lattice_of_coprime_level, ← IterateGrowthBounds.map_top_unit]; exact prime_power_window_algebra_map f ⊤ hε.le
    · rw [filtration_height_data, ← IterateGrowthBounds.relation_bot_eq_bot]; exact prime_power_window_algebra_map f ⊥ hε.le
    · exact h_arg_8797 x hx
  · by_cases h : (⊥ : IterateGrowthBounds Λ M) = ⊤
    · simp only [h, ite_true]; exact tb h.symm
    · simp only [h, ite_false, ite_true]

end PolynomialIntegrals_3
end weighted_atlas_transform
end Ari_102
