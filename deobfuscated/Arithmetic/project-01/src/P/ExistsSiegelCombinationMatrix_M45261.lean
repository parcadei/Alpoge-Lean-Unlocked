import Mathlib
import P.ExistsIntermediateFieldWithIndepGenera_M07519
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.F
open MvPolynomial

variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}

private theorem frame_vanishing_iff_normalized_eval_zero {c₀ : κ} {W : Set A} {P : MvPolynomial κ ℂ} :
    P ∈ vanishing_of_homogeneous_saturation θ c₀ W ↔ ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (exists_intermediate_field_with_indep_generators θ c₀ τ) P = 0 := by
  simp only [vanishing_of_homogeneous_saturation, mem_vanishingIdeal_iff, Set.forall_mem_image, Set.mem_ofPred_eq, aeval_eq_eval,
    and_imp]

private theorem homogeneous_saturation_antitone {c₀ : κ} {W W' : Set A} (h : W ⊆ W') : vanishing_of_homogeneous_saturation θ c₀ W' ≤ vanishing_of_homogeneous_saturation θ c₀ W :=
  vanishingIdeal_anti_mono (Set.image_mono fun _ hτ => ⟨h hτ.1, hτ.2⟩)

private theorem zero_locus_antitone {P P' : Ideal (MvPolynomial κ ℂ)} (h : P ≤ P') : exists_homogenization X θ P' ⊆ exists_homogenization X θ P :=
  fun _ hτ => ⟨hτ.1, fun Q hQ k hk => hτ.2 Q (h hQ) k hk⟩

private theorem variable_not_mem_saturation_iff {c₀ c₁ : κ} {W : Set A} :
    MvPolynomial.X c₁ ∉ vanishing_of_homogeneous_saturation θ c₀ W ↔ ∃ τ ∈ W, θ τ c₀ ≠ 0 ∧ θ τ c₁ ≠ 0 := by
  rw [frame_vanishing_iff_normalized_eval_zero]
  push Not
  refine exists_congr fun τ => and_congr_right fun _ => ?_
  simp only [eval_X, exists_intermediate_field_with_indep_generators]
  exact ⟨fun ⟨h0, h1⟩ => ⟨h0, (div_ne_zero_iff.1 h1).1⟩, fun ⟨h0, h1⟩ => ⟨h0, div_ne_zero h1 h0⟩⟩

private theorem matrix_domain_subset {𝓕 : Set (A → ℂ)} {W : Set A} (h : matrix_domain_condition X 𝓕 W) :
    W ⊆ X := by
  obtain ⟨T, -, h⟩ := h.1
  exact h ▸ fun _ hτ => hτ.1

private theorem closed_coordinate_zero (c : κ) : Closed_1 X (exists_valuation_comparison_family θ) {τ ∈ X | θ τ c = 0} := by
  refine ⟨{fun τ => θ τ c}, ?_, ?_⟩
  · rintro f rfl
    exact ⟨1, MvPolynomial.X c, isHomogeneous_X ℂ c, fun _ => Set.mem_univ _, by funext τ; simp⟩
  · ext τ
    simp

private theorem exists_simultaneous_nonvanishing_1 {W : Set A} (hW : matrix_domain_condition X (exists_valuation_comparison_family θ) W) {c₀ c₁ : κ}
    (h₀ : ∃ τ ∈ W, θ τ c₀ ≠ 0) (h₁ : ∃ τ ∈ W, θ τ c₁ ≠ 0) :
    ∃ τ ∈ W, θ τ c₀ ≠ 0 ∧ θ τ c₁ ≠ 0 := by
  by_contra eva_108
  push Not at eva_108
  rcases hW.2.2 _ _ (closed_coordinate_zero c₀) (closed_coordinate_zero c₁) (fun τ hτ => by
      by_cases h : θ τ c₀ = 0
      · exact Or.inl ⟨matrix_domain_subset hW hτ, h⟩
      · exact Or.inr ⟨matrix_domain_subset hW hτ, eva_108 τ hτ h⟩) with h | h
  · obtain ⟨τ, hτ, h0⟩ := h₀
    exact h0 (h hτ).2
  · obtain ⟨τ, hτ, h1⟩ := h₁
    exact h1 (h hτ).2

private theorem exists_siegel_combination_matrix (hM : ProjectiveImageCriterion X θ 𝒯) {W : Set A} (hW : matrix_domain_condition X (exists_valuation_comparison_family θ) W) :
    ∃ c, ∃ τ ∈ W, θ τ c ≠ 0 := by
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (hM.ne τ (matrix_domain_subset hW hτ))
  exact ⟨c, τ, hτ, hc⟩

private theorem zero_locus_vanishing_ideal {Y : Set A} (hY : Closed_1 X (exists_valuation_comparison_family θ) Y) :
    exists_homogenization X θ (vanishingIdeal ℂ (θ '' Y)) = Y := by
  obtain ⟨S, hS, rfl⟩ := hY
  ext τ
  refine ⟨fun ⟨hX, h⟩ => ⟨hX, fun f hf => ?_⟩, fun hτ => ⟨hτ.1, fun Q hQ k _ => ?_⟩⟩
  · obtain ⟨k, P, hP, -, rfl⟩ := hS hf
    refine h P (mem_vanishingIdeal_iff.2 ?_) k hP
    rintro _ ⟨σ, hσ, rfl⟩
    simpa using hσ.2 _ hf
  · simpa using mem_vanishingIdeal_iff.1 hQ (θ τ) ⟨τ, hτ, rfl⟩

private theorem valuation_domain_cover_comparison [Fintype κ] (hK1 : coordinate_field) (hK2 : projective_image_homogenization_principle) (hM : ProjectiveImageCriterion X θ 𝒯) {W : Set A}
    (hW : matrix_domain_condition X (exists_valuation_comparison_family θ) W) {n : ℕ} {c : Fin (n + 1) → Set A} (hc : StrictMono c)
    (hci : ∀ i, matrix_domain_condition X (exists_valuation_comparison_family θ) (c i) ∧ c i ⊆ W) {c₁ : κ} (h0 : ∃ τ ∈ c 0, θ τ c₁ ≠ 0) :
    n ≤ exists_primitive_element_over_basis (vanishing_of_homogeneous_saturation θ c₁ W) := by
  have hK := (hK2 A κ X θ 𝒯 hM).2 c₁
  have h_loc_14297 : ∀ i, ∃ τ ∈ c i, θ τ c₁ ≠ 0 := fun i => by
    obtain ⟨τ, hτ, h⟩ := h0
    exact ⟨τ, hc.monotone (Fin.zero_le i) hτ, h⟩
  have hprime : ∀ i, (vanishing_of_homogeneous_saturation θ c₁ (c i)).IsPrime := fun i => (hK.1 _ (hci i).1 (h_loc_14297 i)).1
  have hlt : ∀ i j, i < j → vanishing_of_homogeneous_saturation θ c₁ (c j) < vanishing_of_homogeneous_saturation θ c₁ (c i) := by
    intro i j hij
    refine lt_of_le_of_ne (homogeneous_saturation_antitone (hc hij).le) fun heq => (hc hij).ne ?_
    rw [← (hK.1 _ (hci i).1 (h_loc_14297 i)).2.1, ← (hK.1 _ (hci j).1 (h_loc_14297 j)).2.1, heq]
  have hmono : StrictMono fun i => exists_primitive_element_over_basis (vanishing_of_homogeneous_saturation θ c₁ (c i)) := fun i j hij =>
    (hK1 κ _ (hprime j)).2.2.1 _ (hprime i) (hlt i j hij)
  have hle : ∀ i : Fin (n + 1), (i : ℕ) ≤ exists_primitive_element_over_basis (vanishing_of_homogeneous_saturation θ c₁ (c i)) := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have := hmono (Fin.castSucc_lt_succ (i := i))
      simp only [Fin.val_succ, Fin.val_castSucc] at ih this ⊢
      omega
  obtain ⟨τ, hτ, h1⟩ := h0
  have hWp := (hK.1 W hW ⟨τ, (hci 0).2 hτ, h1⟩).1
  have hlast := hle (Fin.last n)
  rw [Fin.val_last] at hlast
  rcases (homogeneous_saturation_antitone (hci (Fin.last n)).2 : vanishing_of_homogeneous_saturation θ c₁ W ≤ _).lt_or_eq with h | h
  · exact hlast.trans ((hK1 κ _ hWp).2.2.1 _ (hprime _) h).le
  · rw [h]
    exact hlast

private theorem exists_bounded_matrix_chain [Fintype κ] (hK1 : coordinate_field) (hK2 : projective_image_homogenization_principle) (hM : ProjectiveImageCriterion X θ 𝒯) {W : Set A}
    (hW : matrix_domain_condition X (exists_valuation_comparison_family θ) W) {c₀ c₁ : κ} (h₀ : ∃ τ ∈ W, θ τ c₀ ≠ 0)
    (h₁ : ∃ τ ∈ W, θ τ c₁ ≠ 0) :
    ∃ c : Fin (exists_primitive_element_over_basis (vanishing_of_homogeneous_saturation θ c₀ W) + 1) → Set A, StrictMono c ∧
      (∀ i, matrix_domain_condition X (exists_valuation_comparison_family θ) (c i) ∧ c i ⊆ W) ∧ ∃ τ ∈ c 0, θ τ c₁ ≠ 0 := by
  have hK := (hK2 A κ X θ 𝒯 hM).2 c₀
  obtain ⟨hWp, h_arg_6336, T, hT, hχ⟩ := hK.1 W hW h₀
  have h_le_2645 : vanishing_of_homogeneous_saturation θ c₀ X ≤ vanishing_of_homogeneous_saturation θ c₀ W := homogeneous_saturation_antitone (matrix_domain_subset hW)
  have key : ∀ P : Ideal (MvPolynomial κ ℂ), P.IsPrime → vanishing_of_homogeneous_saturation θ c₀ W ≤ P →
      MvPolynomial.X c₁ * ∏ i ∈ T, MvPolynomial.X i ∉ P →
      matrix_domain_condition X (exists_valuation_comparison_family θ) (exists_homogenization X θ P) ∧ vanishing_of_homogeneous_saturation θ c₀ (exists_homogenization X θ P) = P ∧ exists_homogenization X θ P ⊆ W ∧
        ∃ τ ∈ exists_homogenization X θ P, θ τ c₁ ≠ 0 := by
    intro P hP h_inj_58 hg
    have h_loc_8206 : ∏ i ∈ T, MvPolynomial.X i ∉ P := fun hm => hg (Ideal.mul_mem_left _ _ hm)
    have hX1 : MvPolynomial.X c₁ ∉ P := fun hm => hg (Ideal.mul_mem_right _ _ hm)
    obtain ⟨hsub, h_loc_18154⟩ := (hK.2 P (h_le_2645.trans h_inj_58)).2 hP ⟨T, hT, h_loc_8206⟩
    refine ⟨hsub, h_loc_18154, fun τ hτ => ?_, ?_⟩
    · rw [← h_arg_6336]
      exact zero_locus_antitone h_inj_58 hτ
    · rw [← h_loc_18154] at hX1
      obtain ⟨τ, hτ, -, h1⟩ := variable_not_mem_saturation_iff.1 hX1
      exact ⟨τ, hτ, h1⟩
  have step : ∀ m : ℕ, ∀ P : Ideal (MvPolynomial κ ℂ), P.IsPrime → vanishing_of_homogeneous_saturation θ c₀ W ≤ P →
      MvPolynomial.X c₁ * ∏ i ∈ T, MvPolynomial.X i ∉ P → exists_primitive_element_over_basis P = m →
      ∃ c : Fin (m + 1) → Set A, StrictAnti c ∧ (∀ i, matrix_domain_condition X (exists_valuation_comparison_family θ) (c i) ∧ c i ⊆ W) ∧
        c 0 = exists_homogenization X θ P ∧ ∃ τ ∈ c (Fin.last m), θ τ c₁ ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro P hP h_inj_58 hg _
      obtain ⟨hsub, -, h_ne_zero_245, h_loc_14297⟩ := key P hP h_inj_58 hg
      refine ⟨fun _ => exists_homogenization X θ P, fun i j hij => absurd hij ?_, fun _ => ⟨hsub, h_ne_zero_245⟩, rfl, h_loc_14297⟩
      rw [Subsingleton.elim (α := Fin 1) i j]
      exact lt_irrefl _
    | succ m ih =>
      intro P hP h_inj_58 hg hr
      obtain ⟨P', hP', hlt, hg', hr'⟩ := (hK1 κ P hP).2.2.2 _ hg m hr
      obtain ⟨c, hc, hci, hc0, hlast⟩ := ih P' hP' (h_inj_58.trans hlt.le) hg' hr'
      obtain ⟨hsub, h_loc_18154, h_ne_zero_245, -⟩ := key P hP h_inj_58 hg
      obtain ⟨-, h_arg_6624, -, -⟩ := key P' hP' (h_inj_58.trans hlt.le) hg'
      refine ⟨Matrix.vecCons (exists_homogenization X θ P) c, strictAnti_vecCons.2 ⟨?_, hc⟩, ?_, rfl, ?_⟩
      · rw [hc0]
        refine lt_of_le_of_ne (zero_locus_antitone hlt.le) fun heq => hlt.ne ?_
        rw [← h_loc_18154, ← h_arg_6624, heq]
      · intro i
        refine Fin.cases ⟨hsub, h_ne_zero_245⟩ (fun j => ?_) i
        simpa using hci j
      · rw [← Fin.succ_last, Matrix.cons_val_succ]
        exact hlast
  have hg : MvPolynomial.X c₁ * ∏ i ∈ T, MvPolynomial.X i ∉ vanishing_of_homogeneous_saturation θ c₀ W := by
    intro hm
    rcases hWp.mem_or_mem hm with h | h
    · exact variable_not_mem_saturation_iff.2 (exists_simultaneous_nonvanishing_1 hW h₀ h₁) h
    · exact hχ h
  obtain ⟨c, hc, hci, -, hlast⟩ := step _ _ hWp le_rfl hg rfl
  refine ⟨fun i => c i.rev, hc.comp Fin.rev_strictAnti, fun i => hci _, ?_⟩
  simpa using hlast

private theorem dimension_eq_chart_dimension [Fintype κ] (hK1 : coordinate_field) (hK2 : projective_image_homogenization_principle) (hM : ProjectiveImageCriterion X θ 𝒯) {W : Set A}
    (hW : matrix_domain_condition X (exists_valuation_comparison_family θ) W) {c₀ : κ} (h₀ : ∃ τ ∈ W, θ τ c₀ ≠ 0) :
    dim X (exists_valuation_comparison_family θ) W = exists_primitive_element_over_basis (vanishing_of_homogeneous_saturation θ c₀ W) := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨c, hc, hci, -⟩ := exists_bounded_matrix_chain hK1 hK2 hM hW h₀ h₀
    exact ⟨c, hc, hci⟩
  · rintro n ⟨c, hc, hci⟩
    obtain ⟨c₁, τ, hτ, h1⟩ := exists_siegel_combination_matrix hM (hci 0).1
    obtain ⟨d, hd, hdi, has_matrix_derivative_at_ratio⟩ := exists_bounded_matrix_chain hK1 hK2 hM hW ⟨τ, (hci 0).2 hτ, h1⟩ h₀
    exact (valuation_domain_cover_comparison hK1 hK2 hM hW hc hci ⟨τ, hτ, h1⟩).trans
      (valuation_domain_cover_comparison hK1 hK2 hM hW hd hdi has_matrix_derivative_at_ratio)

private theorem algebra_tower_comparison [Fintype κ] (hK1 : coordinate_field) (hK2 : projective_image_homogenization_principle) (hM : ProjectiveImageCriterion X θ 𝒯) : NoetherianHeightHypotheses X (exists_valuation_comparison_family θ) where
  empty := by
    refine ⟨{fun _ => 1}, ?_, ?_⟩
    · rintro f rfl
      exact ⟨0, C 1, isHomogeneous_C _ _, fun _ => Set.mem_univ _, by funext; simp⟩
    · ext
      simp
  union := by
    rintro Y Z ⟨S, hS, rfl⟩ ⟨S', hS', rfl⟩
    refine ⟨{f | ∃ a ∈ S, ∃ b ∈ S', f = a * b}, ?_, ?_⟩
    · rintro f ⟨a, ha, b, hb, rfl⟩
      obtain ⟨k, P, hP, -, rfl⟩ := hS ha
      obtain ⟨l, Q, hQ, -, rfl⟩ := hS' hb
      exact ⟨k + l, P * Q, hP.mul hQ, fun _ => Set.mem_univ _, by funext τ; simp⟩
    · ext τ
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨hX, h⟩ | ⟨hX, h⟩)
        · exact ⟨hX, by rintro f ⟨a, ha, b, hb, rfl⟩; simp [h a ha]⟩
        · exact ⟨hX, by rintro f ⟨a, ha, b, hb, rfl⟩; simp [h b hb]⟩
      · rintro ⟨hX, h⟩
        by_cases hY : ∀ a ∈ S, a τ = 0
        · exact Or.inl ⟨hX, hY⟩
        · push Not at hY
          obtain ⟨a, ha, hat⟩ := hY
          refine Or.inr ⟨hX, fun b hb => ?_⟩
          have hab := h _ ⟨a, ha, b, hb, rfl⟩
          simp only [Pi.mul_apply, mul_eq_zero] at hab
          exact hab.resolve_left hat
  wf := by
    intro 𝒞 h𝒞 nonvanishing_on_closed_ball_of_frequently
    obtain ⟨I, ⟨Y, hY, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2
      (inferInstance : IsNoetherian (MvPolynomial κ ℂ) (MvPolynomial κ ℂ))
      ((fun Y => vanishingIdeal ℂ (θ '' Y)) '' 𝒞) (h𝒞.image _)
    refine ⟨Y, hY, fun Y' hY' hle => ?_⟩
    have heq := (vanishingIdeal_anti_mono (Set.image_mono hle)).eq_of_not_lt
      (hmax _ ⟨Y', hY', rfl⟩)
    rw [← zero_locus_vanishing_ideal (nonvanishing_on_closed_ball_of_frequently Y hY), ← zero_locus_vanishing_ideal (nonvanishing_on_closed_ball_of_frequently Y' hY'), heq]
  bdd := by
    refine ⟨Fintype.card κ, ?_⟩
    rintro n ⟨c, hc, hci⟩
    obtain ⟨c₁, τ, hτ, h1⟩ := exists_siegel_combination_matrix hM (hci 0).1
    have hlast := (hci (Fin.last n)).1
    have h_loc_14297 : ∃ τ ∈ c (Fin.last n), θ τ c₁ ≠ 0 := ⟨τ, hc.monotone (Fin.zero_le _) hτ, h1⟩
    exact (valuation_domain_cover_comparison hK1 hK2 hM hlast hc
      (fun i => ⟨(hci i).1, hc.monotone (Fin.le_last i)⟩) ⟨τ, hτ, h1⟩).trans
      (hK1 κ _ ((hK2 A κ X θ 𝒯 hM).2 c₁ |>.1 _ hlast h_loc_14297).1).2.1

end SiegelGeometry.F

theorem SiegelGeometry.F.zilber_pink_of_coordinate_field_and_height : SiegelGeometry.F.coordinate_field → SiegelGeometry.F.projective_image_homogenization_principle → SiegelGeometry.F.zilber_pink_height_conjecture := by
  intro hK1 hK2 A κ inst X θ 𝒯 hM
  exact ⟨SiegelGeometry.F.algebra_tower_comparison hK1 hK2 hM, fun W c₀ hW h₀ => SiegelGeometry.F.dimension_eq_chart_dimension hK1 hK2 hM hW h₀⟩
