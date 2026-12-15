module
public import P.CutOutInWeight_M70309

public section

namespace w_arith.V.EffectiveForm_1.polynomial_relation_condition_1
open AbcStatement_1 NumberField Height MvPolynomial Module

variable {G : ℕ → ℕ}

private theorem linear_le_window_iterate (hG : Num_100 G) (b : ℕ) : 2 * b + 2 ≤ G b := by
  have h : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem le_iterate_of_growth (hG : Num_100 G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (show b ≤ G b by have := linear_le_window_iterate hG b; omega).trans (ih _)

private theorem maj_100 (hG : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (le_iterate_of_growth hG m b'))

private theorem iterate_le_majorant {G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') {n b : ℕ} (hn : n ≤ 2 * b + 2) :
    G^[n] b ≤ G' b := by
  have h_loc_21002 : G^[1] b ≤ G^[99] b := maj_100 blo_104.1 (by norm_num) le_rfl
  have h1 : 2 * b + 2 ≤ G^[1] b := linear_le_window_iterate blo_104.1 b
  exact (maj_100 blo_104.1 (hn.trans (h1.trans h_loc_21002)) le_rfl).trans (blo_104.2 b)

private theorem effective_form_bound_mono {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem polynomial_size_bounds_mono_2 {σ : Type} {S : RationalShadowApproximation σ} {g g' : ℕ} (h : g ≤ g') (hS : S.Pol_100 g) :
    S.Pol_100 g' :=
  ⟨hS.1.trans h, fun j => effective_form_bound_mono h (hS.2.1 j), fun i => effective_form_bound_mono h (hS.2.2 i)⟩

private theorem exceptional_mono_1 {σ F : Type} [CommRing F] {t : σ → F} {e e' : ℕ} (h : e ≤ e')
    (hE : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := hE
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

private theorem coset_condition_change_genus {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} {g g' : ℕ} (h : g ≤ g') (hV : coset_condition_genus g x v) :
    coset_condition_genus g' x v := by
  obtain ⟨a, b, ha, hb, hlt⟩ := hV
  refine ⟨a, b, ha, hb, lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ ?_) hlt⟩
  · exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  · exact Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _

private theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem le_mul_of_reciprocal_bound_1 {R r h s : ℝ} (hR : 1 ≤ R * r) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hs : R * h ≤ s) : h ≤ r * s :=
  calc h ≤ R * r * h := le_mul_of_one_le_left hh hR
    _ = r * (R * h) := by ring
    _ ≤ r * s := mul_le_mul_of_nonneg_left hs hr

theorem generator_index : finite_log_condition_2 := by
  intro G G' blo_104 next step g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c h_loc_17045 h_loc_14065 hV hdisc hc
  have hG := blo_104.1
  have h_le_1908 : Fintype.card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
  have hgg' : g ≤ g' := by omega
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have hr0 : 0 < r := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have h_loc_15205 : 1 ≤ (G' g' : ℝ) * r := hr.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (le_iterate_of_growth hG 1 g').trans (iterate_le_majorant blo_104 (by omega))) hr0.le)
  have valuation_transfer_of_weights : ∀ y : F, (G' g' : ℝ) * ht y ≤ ∑ l, ht (x l) → ht y ≤ r * ∑ l, ht (x l) :=
    fun y hy => le_mul_of_reciprocal_bound_1 h_loc_15205 hr0.le (ht_nonneg_of_number_field y) hy
  have exists_square_parameter_configuration : G (G^[2 * g + 1] g') ≤ G' g' := by
    rw [← Function.iterate_succ_apply' G]
    exact iterate_le_majorant blo_104 (by omega)
  have h_loc_3723 : ((G (G^[2 * g + 1] g') : ℕ) : ℝ) ≤ G' g' := by exact_mod_cast exists_square_parameter_configuration
  have hfin : ∀ k ≤ g, G^[2 * k] g + finrank ℚ F ≤ G^[2 * g + 1] g' := by
    intro k hk
    have h1 : G^[2 * k] g ≤ G^[2 * g] g' := maj_100 hG (by omega) hgg'
    have h2 : g' ≤ G^[2 * g] g' := le_iterate_of_growth hG _ _
    have h3 := linear_le_window_iterate hG (G^[2 * g] g')
    rw [Function.iterate_succ_apply']
    omega
  have hr₁ : 1 ≤ ((G^[2 * g + 1] g' : ℕ) : ℝ) * r :=
    hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_iterate_of_growth hG _ g') hr0.le)
  have round : ∀ k (S : RationalShadowApproximation σ) (c : S.γ → F), k ≤ g → S.Pol_100 (G^[2 * k] g) →
      S.EtaleSolution c (x ∘ .inl) → (∀ j, (G' g' : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      (Exceptional_1 (G' g) (x ∘ .inl) ∨ ∃ (S' : RationalShadowApproximation σ) (c' : S'.γ → F), S'.Pol_100 (G' g) ∧
          S'.EtaleSolution c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card) ∨
        ∃ (S' : RationalShadowApproximation σ) (c' : S'.γ → F), S'.Pol_100 (G^[2 * (k + 1)] g) ∧ S'.EtaleSolution c' (x ∘ .inl) ∧
          (∀ j, (G' g' : ℝ) * ht (c' j) ≤ ∑ l, ht (x l)) ∧ S'.T = S.T ∧ S'.U.card < S.U.card := by
    intro k S c hk hS h_loc_14065 hc
    have hgk : g ≤ G^[2 * k] g := le_iterate_of_growth hG _ _
    have h_loc_16545 : G^[2 * k] g ≤ G (G^[2 * k] g) := le_iterate_of_growth hG 1 _
    have h_loc_11426 : G (G^[2 * k] g) ≤ G' g := by
      rw [← Function.iterate_succ_apply' G]
      exact iterate_le_majorant blo_104 (by omega)
    have h_loc_14887 : G (G (G^[2 * k] g)) = G^[2 * (k + 1)] g := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
    have h_le_6930 : G^[2 * (k + 1)] g ≤ G' g := iterate_le_majorant blo_104 (by omega)
    have hnext := next (G (G^[2 * k] g)) σ F S c (x ∘ .inl) (h_le_1908.trans (hgk.trans h_loc_16545))
      (polynomial_size_bounds_mono_2 h_loc_16545 hS) h_loc_14065
    rcases step (G^[2 * k] g) σ ν ρ S (hcard.trans hgk) (fun i => effective_form_bound_mono hgk (hρ i)) hS F
        (G^[2 * g + 1] g') r (hfin k hk) hr₁ x v c h_loc_17045 h_loc_14065 (coset_condition_change_genus hgk hV)
        ((mul_le_mul_of_nonneg_right h_loc_3723 has_matrix_derivative_at_ratio).trans hdisc)
        (fun j => (mul_le_mul_of_nonneg_right h_loc_3723 (ht_nonneg_of_number_field _)).trans (hc j)) with
      hx | hx | hx
    · exact Or.inl (Or.inl (exceptional_mono_1 h_loc_11426 hx))
    · obtain ⟨S', c', hS', h_loc_8503, hc', hT | ⟨hT, hU⟩⟩ := hnext.1 hx
      · refine Or.inl (Or.inr ⟨S', c', polynomial_size_bounds_mono_2 (h_loc_14887 ▸ h_le_6930) hS', h_loc_8503, fun j' => ?_, hT⟩)
        obtain ⟨j, hj⟩ := hc' j'
        rw [hj]
        exact valuation_transfer_of_weights _ (hc j)
      · refine Or.inr ⟨S', c', h_loc_14887 ▸ hS', h_loc_8503, fun j' => ?_, hT, hU⟩
        obtain ⟨j, hj⟩ := hc' j'
        rw [hj]
        exact hc j
    · obtain ⟨S', c', hS', h_loc_8503, hc', hT⟩ := hnext.2 _ hx
      refine Or.inl (Or.inr ⟨S', c', polynomial_size_bounds_mono_2 (h_loc_14887 ▸ h_le_6930) hS', h_loc_8503, fun j' => ?_, hT⟩)
      rcases hc' j' with ⟨j, hj⟩ | hj
      · rw [hj]
        exact valuation_transfer_of_weights _ (hc j)
      · exact hj
  have key : ∀ m k (S : RationalShadowApproximation σ) (c : S.γ → F), S.U.card ≤ m → k + m ≤ g →
      S.Pol_100 (G^[2 * k] g) → S.EtaleSolution c (x ∘ .inl) → (∀ j, (G' g' : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      Exceptional_1 (G' g) (x ∘ .inl) ∨ ∃ (S' : RationalShadowApproximation σ) (c' : S'.γ → F), S'.Pol_100 (G' g) ∧
        S'.EtaleSolution c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card := by
    intro m
    induction m with
    | zero =>
      intro k S c hU hk hS h_loc_14065 hc
      rcases round k S c (by omega) hS h_loc_14065 hc with h | ⟨_, _, _, _, _, _, hU'⟩
      · exact h
      · omega
    | succ m ih =>
      intro k S c hU hk hS h_loc_14065 hc
      rcases round k S c (by omega) hS h_loc_14065 hc with h | ⟨S', c', hS', h_loc_8503, hc', hT, hU'⟩
      · exact h
      · rw [← hT]
        exact ih (k + 1) S' c' (by omega) (by omega) hS' h_loc_8503 hc'
  have hU : S.U.card ≤ g := (Finset.card_le_univ _).trans hS.1
  exact key _ 0 S c le_rfl (by omega) (by simpa using hS) h_loc_14065 hc

end w_arith.V.EffectiveForm_1.polynomial_relation_condition_1
