module
public import P.UniformSectionFrameBounds_M55377
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality
open AbcStatement_1 NumberField MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field
open Fintype (card)

private theorem effective_form_bound_mono {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptional_mono_1 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional_1 e t) : Exceptional_1 e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, effective_form_bound_mono h hb, hz⟩

private theorem polynomial_size_bounds_mono_5 {σ : Type} {S : RationalShadowApproximation σ} {g g' : ℕ} (h : g ≤ g') (hS : S.Pol_100 g) : S.Pol_100 g' :=
  ⟨hS.1.trans h, fun j => effective_form_bound_mono h (hS.2.1 j), fun i => effective_form_bound_mono h (hS.2.2 i)⟩

private theorem polynomial_size_bounds_mono_3 {X : AnalyticLocalSection} {g g' : ℕ} (h : g ≤ g') (hX : X.Pol_100 g) : X.Pol_100 g' where
  indep := hX.indep
  base := hX.base
  top := hX.top
  card_le := hX.card_le.trans h
  size := ⟨fun j => exceptional_mono_1 h (hX.size.1 j), fun l => exceptional_mono_1 h (hX.size.2.1 l),
    fun i => exceptional_mono_1 h (hX.size.2.2 i)⟩

private theorem genus_height_bound_mono {X : AnalyticLocalSection} {g g₁ : ℕ} {J : ℝ} (h : g ≤ g₁) (blo_104 : 0 ≤ J) (hX : X.genus_height_bound_2 g J) :
    X.genus_height_bound_2 g₁ J := by
  have hg : (g : ℝ) * J ≤ g₁ * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) blo_104
  exact ⟨fun l => (hX.1 l).trans hg, fun i => (hX.2 i).trans hg⟩

private theorem degree_radius_condition_mono {X : AnalyticLocalSection} {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (h : X.degree_radius_condition e r) :
    X.degree_radius_condition e' r' := by
  unfold AnalyticLocalSection.degree_radius_condition at h ⊢
  rcases h with h | ⟨H, h0, hd, hc, hz⟩
  · exact Or.inl (exceptional_mono_1 he h)
  · exact Or.inr ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem lie_word_height_nonneg (x : ℚ) : 0 ≤ ht x := by unfold ht; positivity

private theorem mul_one_add_le_div_of_bounds {q e m N J s : ℝ} (hN : 0 < N) (h_loc_8441 : N ≤ J) (hs : s * N ≤ m * J)
    (hq : 0 < q) (he : 0 ≤ e) (hA : q * e * (m + 1) ≤ N) : e * (1 + s) ≤ J / q := by
  rw [le_div_iff₀ hq]
  have blo_104 : 0 ≤ J := hN.le.trans h_loc_8441
  have h1 : e * (1 + s) * q * N ≤ J * N :=
    calc e * (1 + s) * q * N = q * e * (N + s * N) := by ring
      _ ≤ q * e * (J + m * J) := mul_le_mul_of_nonneg_left (add_le_add h_loc_8441 hs) (by positivity)
      _ = q * e * (m + 1) * J := by ring
      _ ≤ N * J := mul_le_mul_of_nonneg_right hA blo_104
      _ = J * N := mul_comm _ _
  exact le_of_mul_le_mul_right h1 hN

private def large_degree_power_bounds (G : ℕ → ℕ) (g i : ℕ) : ℕ := (G^[3])^[i] g

private theorem monotone_large_degree_power_bounds {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) : Monotone (large_degree_power_bounds G g) :=
  monotone_nat_of_le_succ fun n => by
    simp only [large_degree_power_bounds, Function.iterate_succ_apply']
    exact hG.le_iterate_of_growth 3 _

private theorem iterate_degree_le_jump {G : ℕ → ℕ} (hG : Num_100 G) {g i : ℕ} (d : ℕ) (hi : i ≤ g) :
    G^[99] (large_degree_power_bounds G g i + d) ≤ jump_1 G (g + d) := by
  refine hG.iterate_le_jump_1 (x := fun j => large_degree_power_bounds G g j + d) ?_ (hG.le_iterate_of_growth 99 (g + d)) fun j _ => ?_
  · have := hG.add_le_iterate_succ_of_le_iterate_2 97 (g + d)
    omega
  · simp only [large_degree_power_bounds, Function.iterate_succ_apply']
    have h₁ : G^[3] ((G^[3])^[j] g) ≤ G^[3] ((G^[3])^[j] g + d) :=
      hG.iterate_le_size_add_mul le_rfl (Nat.le_add_right _ _)
    have h₂ : d ≤ G^[3] ((G^[3])^[j] g + d) :=
      (Nat.le_add_left _ _).trans (hG.le_iterate_of_growth 3 _)
    exact hG.up (j := 99) (hG.lev_100 h₁ h₂) (by norm_num)

theorem intermediate_field_degree_estimate : number_field_extension_property_1 := by
  intro G G' blo_104 h_arg_2738 h_loc_7739 X g g' J τ _ ω S c hX hT hτ hω hS hA hgg' h_le_1859 hc
  have hG := blo_104.1
  have hJ' : ∀ b, jump_1 G b ≤ G' b := fun b => by simpa using blo_104.2 b
  obtain ⟨d, rfl⟩ : ∃ d, g' = g + d := ⟨g' - g, by omega⟩
  have h_loc_16021 : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans h_le_1859.1
  have hq : ((g + d : ℕ) : ℝ) + 1 ≤ G' (g + d) := by
    have := (hG.weight_lt_of_boundary_bound (g + d)).trans_le ((hG.le_jump_of_two_iterate_bounds _).trans (hJ' _))
    exact_mod_cast this
  have hN : (0 : ℝ) < G' (g + d) := lt_of_lt_of_le (by positivity) hq
  have h_loc_18716 : ∀ k, ((g + d : ℕ) + 1 : ℝ) * ht (c k) ≤ J := fun k =>
    (mul_le_mul_of_nonneg_right hq (lie_word_height_nonneg _)).trans (hc k)
  suffices key : ∀ m i (S₁ : RationalShadowApproximation (Fin X.s ⊕ τ)) (c₁ : S₁.γ → ℚ), S₁.U.card = m → S₁.U.card + i ≤ g →
      S₁.Pol_100 (large_degree_power_bounds G g i) → UniformSectionFrameBounds X ω S₁ c₁ → S₁.T = S.T → (∀ k', ∃ k, c₁ k' = c k) →
      X.degree_radius_condition (G' g) (J / ((g + d : ℕ) + 1)) ∨ X.rational_weight_growth_condition G ω g (G' g) J ∨
        ∃ (S' : RationalShadowApproximation (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.Pol_100 (G' g) ∧ UniformSectionFrameBounds X ω S' c' ∧
          (∀ k, ((g + d : ℕ) + 1 : ℝ) * ht (c' k) ≤ J) ∧ S'.T.card < S.T.card from
    key _ 0 S c rfl (by simpa using (Finset.card_le_univ S.U).trans hS.1) hS hA rfl fun k => ⟨k, rfl⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i S₁ c₁ hm hi hS₁ hA₁ hT₁ hc₁
  set s := large_degree_power_bounds G g i with h_arg_4937
  have hgs : g ≤ s := monotone_large_degree_power_bounds hG g (Nat.zero_le i)
  have hsg : G^[99] s ≤ G' g := by
    have := iterate_degree_le_jump hG (g := g) (i := i) 0 (by omega)
    simpa using this.trans (hJ' g)
  set b := s + d with h_arg_11181
  have hbg : G^[99] b ≤ G' (g + d) := (iterate_degree_le_jump hG d (by omega)).trans (hJ' _)
  have qua_113 : s ≤ b := Nat.le_add_right _ _
  have hgb : g + d ≤ b := by omega
  have hnext : large_degree_power_bounds G g (i + 1) = G (G (G s)) := by
    simp only [large_degree_power_bounds, h_arg_4937, Function.iterate_succ_apply']
    rfl
  have h3 : G (G (G s)) ≤ G^[3] b := hG.iterate_le_size_add_mul (i := 3) le_rfl qua_113
  have continuous_matrix_eq : G s ≤ G' g := (hG.iterate_le_size_add_mul (i := 1) (j := 99) (by norm_num) le_rfl).trans hsg
  have differential_eq : G (G s) ≤ G' g := (hG.iterate_le_size_add_mul (i := 2) (j := 99) (by norm_num) le_rfl).trans hsg
  have lift_compatibility_1 : G (G (G s)) ≤ G' g := (hG.iterate_le_size_add_mul (i := 3) (j := 99) (by norm_num) le_rfl).trans hsg
  have h_le_7478 : g ≤ G s := hgs.trans (hG.weight_lt_of_boundary_bound s).le
  have h_loc_12721 : G (G s + (g + d)) ≤ G' (g + d) := by
    have h₁ : G s ≤ G^[1] b := hG.iterate_le_size_add_mul (i := 1) (j := 1) le_rfl qua_113
    have h₂ : g + d ≤ G^[1] b := hgb.trans (hG.le_iterate_of_growth 1 b)
    exact (hG.up (hG.apply_le_iterate_succ (hG.lev_100 h₁ h₂)) (by norm_num : 3 ≤ 99)).trans hbg
  have h_le_5321 : card S₁.γ ≤ s := hS₁.1
  have height_bound_prod : ((g + d : ℕ) + 1) * G (G (G s)) * (card S₁.γ + 1) ≤ G' (g + d) := by
    have hb1 : b + 1 ≤ G^[1] b := hG.weight_lt_of_boundary_bound b
    have h₁ : (g + d) + 1 ≤ G^[3] b := hG.up (le_trans (by omega) hb1) (by norm_num)
    have h₂ : card S₁.γ + 1 ≤ G^[3] b := hG.up (le_trans (by omega) hb1) (by norm_num)
    have h₄ : ((g + d) + 1) * G (G (G s)) ≤ G^[4] b := hG.mat_101 h₁ h3
    have h₅ : card S₁.γ + 1 ≤ G^[4] b := hG.up h₂ (by norm_num)
    exact (hG.up (hG.mat_101 h₄ h₅) (by norm_num : 5 ≤ 99)).trans hbg
  have hXs : X.s + card τ ≤ G (G s) := by
    have h₁ : X.s ≤ s := (le_trans (by omega) hX.card_le).trans hgs
    have h₂ : X.s + card τ ≤ G^[1] s := hG.lev_100 (i := 0) h₁ (hτ.trans hgs)
    exact h₂.trans (hG.weight_lt_of_boundary_bound _).le
  obtain ⟨X', ε, hadj, hX', h_ne_126, h_le_641, h_loc_9104⟩ :=
    h_arg_2738 X s τ ω S₁ c₁ (polynomial_size_bounds_mono_3 hgs hX) (hτ.trans hgs) hS₁ hA₁
  by_cases hle_126 : X'.degree_radius_condition (G (G s)) (J / ((G s + (g + d) : ℕ) + 1))
  swap
  ·
    refine Or.inr (Or.inl ⟨X', ε, G s, hadj, h_le_7478, continuous_matrix_eq, hX', genus_height_bound_mono h_le_7478 h_loc_16021 (h_le_641 g J hT hω),
      G s + (g + d), by omega, ⟨?_, fun k' => ?_⟩, hle_126⟩)
    · exact (Nat.cast_le.mpr (h_loc_12721.trans le_rfl)).trans h_le_1859.1
    · have hr : ((G (G s + (g + d)) : ℕ) : ℝ) ≤ G' (g + d) := by exact_mod_cast h_loc_12721
      rcases h_ne_126 k' with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk]
        exact (mul_le_mul_of_nonneg_right hr (lie_word_height_nonneg _)).trans   (h_le_1859.2 k)
      · obtain ⟨k₀, hk₀⟩ := hc₁ k
        rw [hk, hk₀]
        exact (mul_le_mul_of_nonneg_right hr (lie_word_height_nonneg _)).trans   (hc k₀)
  have hnx := h_loc_7739 X (G (G s)) τ ω S₁ c₁ hXs (polynomial_size_bounds_mono_5 (hG.le_iterate_of_growth 2 s) hS₁) hA₁
  have hsize' : ∀ S' : RationalShadowApproximation (Fin X.s ⊕ τ), S'.Pol_100 (G (G (G s))) → S'.Pol_100 (G' g) := fun S' h =>
    polynomial_size_bounds_mono_5 lift_compatibility_1 h
  rcases h_loc_9104 _ _ hle_126 with hE | hR
  · rcases hnx.1 hE with hX₁ | ⟨S', c', hS', hA', hc', hT'⟩
    ·
      refine Or.inl (degree_radius_condition_mono differential_eq ?_ hX₁)
      refine mul_one_add_le_div_of_bounds hN h_le_1859.1 (m := card S₁.γ) ?_ (by positivity) (by positivity) ?_
      · rw [Finset.sum_mul]
        calc ∑ k, ht (c₁ k) * G' (g + d) ≤ ∑ _k : S₁.γ, J := Finset.sum_le_sum fun k _ => by
              obtain ⟨k₀, hk₀⟩ := hc₁ k
              rw [hk₀, mul_comm]
              exact hc k₀
          _ = card S₁.γ * J := by simp
      · exact_mod_cast height_bound_prod
    rcases hT' with hlt | ⟨h_loc_24518, h_lt_634⟩
    · refine Or.inr (Or.inr ⟨S', c', hsize' S' hS', hA', fun k => ?_, hT₁ ▸ hlt⟩)
      obtain ⟨k₁, hk₁⟩ := hc' k
      obtain ⟨k₀, hk₀⟩ := hc₁ k₁
      rw [hk₁, hk₀]
      exact h_loc_18716 k₀
    · refine ih S'.U.card (hm ▸ h_lt_634) (i + 1) S' c' rfl (by omega) (hnext ▸ hS') hA' (h_loc_24518.trans hT₁) ?_
      intro k'
      obtain ⟨k₁, hk₁⟩ := hc' k'
      obtain ⟨k₀, hk₀⟩ := hc₁ k₁
      exact ⟨k₀, hk₁.trans hk₀⟩
  · have height_ratio_le : J / ((G s + (g + d) : ℕ) + 1) ≤ J / ((g + d : ℕ) + 1) :=
      div_le_div_of_nonneg_left h_loc_16021 (by positivity) (by push_cast; linarith [(Nat.cast_nonneg (G s) : (0:ℝ) ≤ _)])
    rcases hnx.2 _ hR with hX₁ | ⟨S', c', hS', hA', hc', hlt⟩
    · exact Or.inl (degree_radius_condition_mono differential_eq height_ratio_le hX₁)
    · refine Or.inr (Or.inr ⟨S', c', hsize' S' hS', hA', fun k => ?_, hT₁ ▸ hlt⟩)
      rcases hc' k with ⟨k₁, hk₁⟩ | hk
      · obtain ⟨k₀, hk₀⟩ := hc₁ k₁
        rw [hk₁, hk₀]
        exact h_loc_18716 k₀
      · have tan_101 : (0 : ℝ) < ((g + d : ℕ) : ℝ) + 1 := by positivity
        calc ((g + d : ℕ) + 1 : ℝ) * ht (c' k) ≤ ((g + d :    ℕ) + 1 : ℝ) * (J / ((g + d : ℕ) + 1)) :=
              mul_le_mul_of_nonneg_left (hk.trans height_ratio_le) tan_101.le
          _ = J := by field_simp

end w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality
