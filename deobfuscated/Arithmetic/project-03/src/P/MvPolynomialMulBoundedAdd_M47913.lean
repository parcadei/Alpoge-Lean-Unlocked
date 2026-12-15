module
public import P.FrameCoordinateRelation_M57687
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.Jump_M35996

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_polynomial_condition_2

open MvPolynomial Matrix w_arith.V.EffectiveForm_1 Fintype

section Laws
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

theorem mv_polynomial_mul_bounded_add (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_pow_1 (hP : Bounded_1 g P) (n : ℕ) : Bounded_1 (n * g) (P ^ n) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.2.2.2.1 hP n

theorem bounded_pderiv_3 [DecidableEq σ] (hP : Bounded_1 g P) (i : σ) : Bounded_1 (2 * g) (pderiv i P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem bounded_rename_of_le {τ : Type} (hP : Bounded_1 g P) (f : σ → τ) : Bounded_1 g (rename f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem bounded_neg (hP : Bounded_1 g P) : Bounded_1 g (-P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.1 hP

theorem bounded_of_variable_or_constant : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  simpa using (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.1 1 (Nat.one_le_two_pow)

theorem bounded_zero_1 : Bounded_1 g (0 : MvPolynomial σ ℤ) := (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.1

theorem degree_coeff_bound_variable (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) := (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 0 0).2.2.1 i

theorem bounded_sum_of_card_le_pow_two {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded_1 g (f i)) :
    Bounded_1 (g + s.card) (∑ i ∈ s, f i) :=
  ((bombieri_lang_height_conjecture_holds_1 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem bounded_finset_prod {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded_1 g (f i)) :
    Bounded_1 (s.card * g) (∏ i ∈ s, f i) :=
  ((bombieri_lang_height_conjecture_holds_1 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).2

theorem bounded_det_2 {τ : Type} [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded_1 g (M i j)) : Bounded_1 (card τ * (g + card τ)) M.det :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

end Laws

variable {G : ℕ → ℕ} (hG : Num_100 G) {𝒞 : Cone} {g s : ℕ} {𝓗 : ConePolynomialSystem 𝒞 g} (hS : 𝓗.Sized_1 s) {τ : Type}
  [DecidableEq τ] (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ} (col : Fin k → τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)
  (T : τ → 𝒞.θ) (projections_preserve_neg_eigenspace : 𝒞.θ → MvPolynomial (Option τ) ℤ) (α : 𝒞.A) (f : 𝒞.Φ)

omit [DecidableEq τ] in
theorem elliptic_relation_descent (hS : 𝓗.Sized_1 s) : card 𝒞.θ ≤ s ∧ card 𝒞.η ≤ s ∧ card 𝒞.Φ ≤ s ∧ card 𝓗.E ≤ s ∧ g ≤ s ∧ 𝒞.k₁ ≤ s := by
  have h := hS.deg_101
  rw [Fintype.card_sum] at h
  omega

include hG hS

theorem variable_substitution_bounded (j : Fin g) (q : τ × 𝓗.E) : Bounded_1 (G^[2] s) (variable_substitution_1 𝓗 a₀ E₀ j q) := by
  have h_loc_5629 : ∀ c ∈ (Finset.univ : Finset 𝒞.θ),
      Bounded_1 (s + 1) (rename Sum.inl (𝓗.R a₀ (E₀ j) q.2 c) * (X (.inr (q.1, .inl c)) : MvPolynomial (Base 𝒞 τ) ℤ)) :=
    fun c _ => mv_polynomial_mul_bounded_add (bounded_rename_of_le (hS.filtered_piece_le_homogeneous_image.2.2.1 _ _ _ _) _) (degree_coeff_bound_variable _)
  refine effective_form_bound_mono (bounded_sum_of_card_le_pow_two _ _ h_loc_5629) ?_
  rw [Finset.card_univ]
  exact hG.lev_100 (i := 1) (by simpa using hG.weight_lt_of_boundary_bound s) ((elliptic_relation_descent hS).1.trans (hG.le_iterate_of_growth 1 s))


theorem base_relation_bounded (hk : k ≤ g) : Bounded_1 (G^[4] s) (base_relation_polynomial 𝓗 a₀ E₀ col σ) := by
  have galois_compatibility_of_surjective_hom : k ≤ G^[2] s := hk.trans ((elliptic_relation_descent hS).2.2.2.2.1.trans (hG.le_iterate_of_growth 2 s))
  refine effective_form_bound_mono (bounded_det_2 _ fun i j => variable_substitution_bounded hG hS a₀ E₀ _ _) ?_
  rw [Fintype.card_fin]
  exact hG.mat_101 (i := 3) (hG.up galois_compatibility_of_surjective_hom (by norm_num)) (hG.lev_100 le_rfl galois_compatibility_of_surjective_hom)

theorem bounded_adjugate_entry (hk : k ≤ g) (i j : Fin k) :
    Bounded_1 (G^[4] s) ((selected_minor (variable_substitution_1 𝓗 a₀ E₀) col σ).adjugate i j) := by
  have galois_compatibility_of_surjective_hom : k ≤ G^[2] s := hk.trans ((elliptic_relation_descent hS).2.2.2.2.1.trans (hG.le_iterate_of_growth 2 s))
  rw [adjugate_apply]
  refine effective_form_bound_mono (bounded_det_2 (g := G^[2] s) _ fun a b => ?_) ?_
  · rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact bounded_of_variable_or_constant
      · exact bounded_zero_1
    · exact variable_substitution_bounded hG hS a₀ E₀ _ _
  · rw [Fintype.card_fin]
    exact hG.mat_101 (i := 3) (hG.up galois_compatibility_of_surjective_hom (by norm_num)) (hG.lev_100 le_rfl galois_compatibility_of_surjective_hom)

theorem bounded_complementary_minor_entry (hk : k ≤ g) (i : Fin (g - k)) (j : Fin g) :
    Bounded_1 (G^[6] s) (complementary_minor_entry (variable_substitution_1 𝓗 a₀ E₀) col σ i j) := by
  have galois_compatibility_of_surjective_hom : k ≤ G^[4] s := hk.trans ((elliptic_relation_descent hS).2.2.2.2.1.trans (hG.le_iterate_of_growth 4 s))
  unfold complementary_minor_entry
  rcases σ.symm j with i' | t
  · simp only [Sum.elim_inl]
    split_ifs
    · exact effective_form_bound_mono (base_relation_bounded hG hS a₀ E₀ col σ hk) (hG.iterate_le_size_add_mul (by norm_num) le_rfl)
    · exact bounded_zero_1
  · simp only [Sum.elim_inr, vecMul, dotProduct]
    refine bounded_neg (effective_form_bound_mono (bounded_sum_of_card_le_pow_two _ _ fun c _ => mv_polynomial_mul_bounded_add
      (variable_substitution_bounded hG hS a₀ E₀ _ _) (bounded_adjugate_entry hG hS a₀ E₀ col σ hk c t)) ?_)
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.lev_100 (i := 5) (hG.lev_100 (hG.up le_rfl (by norm_num)) le_rfl) (hG.up galois_compatibility_of_surjective_hom (by norm_num))

theorem bounded_indexed_polynomial_family (hk : k ≤ g) (I : Fin k → 𝓗.E) : Bounded_1 (G^[8] s) (indexed_polynomial_family 𝓗 a₀ E₀ col σ I) := by
  have hgs : g ≤ G^[6] s := (elliptic_relation_descent hS).2.2.2.2.1.trans (hG.le_iterate_of_growth 6 s)
  refine effective_form_bound_mono (bounded_det_2 (g := G^[6] s) _ fun a b => ?_) ?_
  · rcases a with i | i
    · exact bounded_complementary_minor_entry hG hS a₀ E₀ col σ hk i _
    · exact effective_form_bound_mono (bounded_rename_of_le (hS.filtered_piece_le_homogeneous_image.2.1 _) _) (hG.le_iterate_of_growth 6 s)
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.sub_add_cancel hk]
    exact hG.mat_101 (i := 7) (hG.up hgs (by norm_num)) (hG.lev_100 le_rfl hgs)

theorem bounded_mul_prod_erase (hk : k ≤ g) (j : Variants_1 𝓗 k) : Bounded_1 (G^[9] s) (indexed_auxiliary_polynomial 𝓗 a₀ E₀ col σ j) := by
  have h_le_6555 : s ≤ G^[8] s := hG.le_iterate_of_growth 8 s
  rcases j with ⟨i, j⟩ | I | q | c
  · exact effective_form_bound_mono (bounded_complementary_minor_entry hG hS a₀ E₀ col σ hk i j) (hG.iterate_le_size_add_mul (by norm_num) le_rfl)
  · exact effective_form_bound_mono (mv_polynomial_mul_bounded_add (bounded_rename_of_le (hS.filtered_piece_le_homogeneous_image.2.1 _) _) (bounded_indexed_polynomial_family hG hS a₀ E₀ col σ hk I))
      (hG.lev_100 h_le_6555 le_rfl)
  · have hr : g - k ≤ s := (Nat.sub_le g k).trans (elliptic_relation_descent hS).2.2.2.2.1
    refine effective_form_bound_mono (bounded_rename_of_le (mv_polynomial_mul_bounded_add (hS.filtered_piece_le_homogeneous_image.2.1 _) (bounded_pow_1 (hS.filtered_piece_le_homogeneous_image.1 _) _)) _) ?_
    have h1 : (g - k) * s ≤ G^[1] s := hG.mat_101 (i := 0) hr le_rfl
    exact hG.up (hG.lev_100 (i := 1) (hG.le_iterate_of_growth 1 s) h1) (by norm_num)
  · exact bounded_of_variable_or_constant

theorem bounded_variant_polynomial (hk : k ≤ g) (hPc : ∀ c, Bounded_1 (G s) (projections_preserve_neg_eigenspace c)) (j : Variants_1 𝓗 k) :
    Bounded_1 (G^[9] s) (weighted_chart_substitution 𝓗 a₀ E₀ col σ T projections_preserve_neg_eigenspace α f j) := by
  have hr : g - k ≤ s := (Nat.sub_le g k).trans (elliptic_relation_descent hS).2.2.2.2.1
  have galois_compatibility_of_surjective_hom : k ≤ s := hk.trans (elliptic_relation_descent hS).2.2.2.2.1
  rcases j with ⟨i, j⟩ | I | q | c | u
  · exact effective_form_bound_mono (base_relation_bounded hG hS a₀ E₀ col σ hk) (hG.iterate_le_size_add_mul (by norm_num) le_rfl)
  · refine effective_form_bound_mono (mv_polynomial_mul_bounded_add (bounded_pow_1 (base_relation_bounded hG hS a₀ E₀ col σ hk) _)
      (bounded_pow_1 (bounded_rename_of_le (hS.filtered_piece_le_homogeneous_image.2.1 _) _) _)) ?_
    have h1 : (g - k) * G^[4] s ≤ G^[5] s := hG.mat_101 (hr.trans (hG.le_iterate_of_growth 4 s)) le_rfl
    have h2 : k * s ≤ G^[5] s := hG.up (hG.mat_101 (i := 0) galois_compatibility_of_surjective_hom le_rfl) (by norm_num)
    exact hG.up (hG.lev_100 h1 h2) (by norm_num)
  · exact bounded_of_variable_or_constant
  · refine effective_form_bound_mono (bounded_rename_of_le (bounded_pderiv_3 (hPc c) _) _) ?_
    have h2 : 2 ≤ G^[1] s := by have := hG.add_two_le_majorant_1 s; simp only [Function.iterate_one]; omega
    exact hG.up (hG.mat_101 (i := 1) h2 le_rfl) (by norm_num)
  · refine effective_form_bound_mono (bounded_rename_of_le (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (hS.filtered_piece_le_homogeneous_image.2.2.2 _) (hS.filtered_piece_le_homogeneous_image.1 _))
      (hS.filtered_piece_le_homogeneous_image.2.1 _)) _) ?_
    have h1 : s + s ≤ G^[1] s := hG.lev_100 (i := 0) le_rfl le_rfl
    exact hG.up (hG.lev_100 (i := 1) h1 (hG.le_iterate_of_growth 1 s)) (by norm_num)

end w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_polynomial_condition_2
