module
public import P.UniformSectionFrameBounds_M55377
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality
open AbcStatement_1 NumberField MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.EffectiveHeightBounds
open Fintype (card)

private theorem effective_form_bound_mono {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded_1 e P) :
    Bounded_1 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨P, hP, hb, hz⟩ := ht
  exact ⟨P, hP, effective_form_bound_mono h hb, hz⟩

private theorem lie_word_height_nonneg (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem polynomial_size_bounds_mono_2 {X : AnalyticLocalSection} {g g' : ℕ} (h : g ≤ g') (hX : X.Pol_100 g) : X.Pol_100 g' := by
  have hX' : Sized_1 g X.toFieldWithFinitelyGeneratedSubfield X.y X.c X.w := hX
  exact ⟨hX'.indep, hX'.base, hX'.top, hX'.card_le.trans h, fun j => exceptional_mono_1 h (hX'.size.1 j),
    fun l => exceptional_mono_1 h (hX'.size.2.1 l), fun i => exceptional_mono_1 h (hX'.size.2.2 i)⟩

private theorem genus_height_bound_mono {X : AnalyticLocalSection} {g g' : ℕ} {J : ℝ} (h : g ≤ g') (blo_104 : 0 ≤ J) (hX : X.genus_height_bound_2 g J) :
    X.genus_height_bound_2 g' J := by
  have h_loc_14347 : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) blo_104
  exact ⟨fun l => (hX.1 l).trans h_loc_14347, fun i => (hX.2 i).trans h_loc_14347⟩

private theorem negligible_height_mono {X : AnalyticLocalSection} {N N' : ℕ} {J : ℝ} (h : N ≤ N') (hX : X.has_negligible_height N' J) : X.has_negligible_height N J :=
  ⟨le_trans (by exact_mod_cast h) hX.1, fun k =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (lie_word_height_nonneg _)) (hX.2 k)⟩

private theorem degree_radius_condition_mono {X : AnalyticLocalSection} {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (h : X.degree_radius_condition e r) :
    X.degree_radius_condition e' r' := by
  rcases h with h | ⟨P, hP, exists_weighted_homogeneous_monic_relation, hc, hz⟩
  · exact Or.inl (exceptional_mono_1 he h)
  · exact Or.inr ⟨P, hP, exists_weighted_homogeneous_monic_relation.trans he, fun α => (hc α).trans hr, hz⟩

private theorem rational_weight_growth_condition_mono {G : ℕ → ℕ} {X : AnalyticLocalSection} {τ : Type} {ω : τ → ℚ} {g g₀ e e₀ : ℕ} {J : ℝ}
    (hg : g ≤ g₀) (he : e₀ ≤ e) (h : X.rational_weight_growth_condition G ω g₀ e₀ J) : X.rational_weight_growth_condition G ω g e J := by
  obtain ⟨X', ε, g₁, hA, h₁, h₂, hD⟩ := h
  exact ⟨X', ε, g₁, hA, hg.trans h₁, h₂.trans he, hD⟩

private theorem iterate_window_lower_bound {H : ℕ → ℕ} (hH : Num_100 H) (b : ℕ) : 4 * b + 4 ≤ H^[99] b := by
  have h₁ : (b + 2) ^ 2 ≤ H b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hH.2 b)
  have h₂ : H b ≤ H^[99] b := by simpa using hH.iterate_le_size_add_mul (i := 1) (j := 99) (by norm_num) (le_refl b)
  nlinarith

private def extend_shadow_approximation (X : AnalyticLocalSection) (τ : Type) [Fintype τ] : RationalShadowApproximation (Fin X.s ⊕ τ) where
  γ := Fin X.m
  U := Finset.univ
  H := fun _ => 0
  T := Finset.univ
  R := fun _ => 0

private theorem size_bounds_extend_shadow (X : AnalyticLocalSection) (τ : Type) [Fintype τ] {g : ℕ} (h : X.m ≤ g) :
    (extend_shadow_approximation X τ).Pol_100 g :=
  ⟨by rw [Fintype.card_eq_nat_card]; simpa [extend_shadow_approximation] using h, fun _ => ⟨by simp [extend_shadow_approximation], by simp [extend_shadow_approximation]⟩,
    fun _ => ⟨by simp [extend_shadow_approximation], by simp [extend_shadow_approximation]⟩⟩

private theorem section_frame_bounds_of_shadow (X : AnalyticLocalSection) {τ : Type} [Fintype τ] (ω : τ → ℚ) :
    UniformSectionFrameBounds X ω (extend_shadow_approximation X τ) fun k => X.z.val (X.c (X.j k)) :=
  ⟨⟨⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ wed_100 _ => funext fun l => wed_100 l (Finset.mem_univ l)⟩,
      ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ wed_100 _ => funext fun l => wed_100 l (Finset.mem_univ l)⟩⟩,
    fun _ => Finset.mem_univ _, ⟨Function.Embedding.refl _, fun _ => ⟨Finset.mem_univ _, rfl⟩⟩⟩

theorem number_field_intermediate_result : section_frame_number_field_adjoin_condition := by
  intro G H G' blo_104 level X g J τ _ ω hτ hω hD
  have hH := blo_104.1
  have h_le_6230 : ∀ b, jump_1 H b ≤ G' b := fun b => by simpa using blo_104.2 b
  obtain ⟨hX, hT, g', hg', hS, hE⟩ := hD
  have h_loc_16021 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hS.1
  have hcard : X.m + X.s ≤ g := by
    have hc := (show Sized_1 g X.toFieldWithFinitelyGeneratedSubfield X.y X.c X.w from hX).card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  obtain ⟨E, h_loc_18443⟩ : ∃ E, E = g' + H^[2 * g + 1] g := ⟨_, rfl⟩
  have h_loc_2252 : ∀ d ≤ 2 * g, ∀ k, H^[d] g ≤ H^[k] E := fun d hd k =>
    ((hH.iterate_le_size_add_mul (by omega) le_rfl : H^[d] g ≤ H^[2 * g + 1] g).trans (by omega)).trans (hH.le_iterate_of_growth k E)
  have h_le_6264 : ∀ k, g' ≤ H^[k] E := fun k => (show g' ≤ E by omega).trans (hH.le_iterate_of_growth k E)
  have hsize : ∀ d ≤ 2 * g, H (H^[d] g) ≤ G' g := fun d hd => by
    rw [← Function.iterate_succ_apply' H d g]
    exact (hH.iterate_le_jump_2 (by have := iterate_window_lower_bound hH g; omega)).trans (h_le_6230 g)
  have h_loc_12721 : ∀ k ≤ 2 * g, H (H^[k] E) ≤ G' g' := fun k hk => by
    have h₁ : E ≤ H^[2 * g + 1 + 1] g' :=
      h_loc_18443 ▸ hH.lev_100 (hH.le_iterate_of_growth _ _) (hH.iterate_le_size_add_mul le_rfl hg')
    rw [← Function.iterate_succ_apply' H k E]
    refine (hH.iterate_le_iterate_add_1 (k + 1) h₁).trans ((hH.iterate_le_jump_2 ?_).trans (h_le_6230 g'))
    have := iterate_window_lower_bound hH g'
    omega
  have key : ∀ (k d : ℕ) (S : RationalShadowApproximation (Fin X.s ⊕ τ)) (c : S.γ → ℚ), S.T.card ≤ k → d + k ≤ 2 * g →
      S.Pol_100 (H^[d] g) → UniformSectionFrameBounds X ω S c → (∀ j, (H (H^[k] E) : ℝ) * ht (c j) ≤ J) →
      X.rational_weight_growth_condition G ω g (G' g) J := by
    intro k
    induction k with
    | zero =>
      intro d S c hk hd hSd hA hc
      have hgd := hH.le_iterate_of_growth d g
      rcases level X (H^[d] g) (H^[0] E) J τ ω S c (polynomial_size_bounds_mono_2 hgd hX) (genus_height_bound_mono hgd h_loc_16021 hT)
          (hτ.trans hgd) (fun t => (hω t).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hgd) h_loc_16021)) hSd hA
          (h_loc_2252 d (by omega) 0) (negligible_height_mono (h_loc_12721 0 (by omega)) hS) hc with
        hX' | hA' | ⟨S', c', -, -, -, hlt⟩
      · refine absurd (degree_radius_condition_mono (hsize d (by omega)) ?_ hX') hE
        exact div_le_div_of_nonneg_left h_loc_16021 (by positivity) (by exact_mod_cast Nat.add_le_add_right (h_le_6264 0) 1)
      · exact rational_weight_growth_condition_mono hgd (hsize d (by omega)) hA'
      · omega
    | succ k ih =>
      intro d S c hk hd hSd hA hc
      have hgd := hH.le_iterate_of_growth d g
      rcases level X (H^[d] g) (H^[k + 1] E) J τ ω S c (polynomial_size_bounds_mono_2 hgd hX) (genus_height_bound_mono hgd h_loc_16021 hT)
          (hτ.trans hgd) (fun t => (hω t).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hgd) h_loc_16021)) hSd hA
          (h_loc_2252 d (by omega) (k + 1)) (negligible_height_mono (h_loc_12721 (k + 1) (by omega)) hS) hc with
        hX' | hA' | ⟨S', c', hS', hA', hc', hlt⟩
      · refine absurd (degree_radius_condition_mono (hsize d (by omega)) ?_ hX') hE
        exact div_le_div_of_nonneg_left h_loc_16021 (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (h_le_6264 (k + 1)) 1)
      · exact rational_weight_growth_condition_mono hgd (hsize d (by omega)) hA'
      · refine ih (d + 1) S' c' (by omega) (by omega) (by rw [Function.iterate_succ_apply']; exact hS') hA' ?_
        intro j
        rw [← Function.iterate_succ_apply' H k E]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (lie_word_height_nonneg _)) (hc' j)
        linarith
  refine key (X.s + card τ) 0 (extend_shadow_approximation X τ) (fun k => X.z.val (X.c (X.j k)))
    (by simp [extend_shadow_approximation]) (by omega) (size_bounds_extend_shadow X τ (by simpa using (show X.m ≤ g by omega)))
    (section_frame_bounds_of_shadow X ω) fun j => ?_
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (lie_word_height_nonneg _)) (hS.2 (X.j j))
  exact_mod_cast h_loc_12721 _ (by omega)

end w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality
