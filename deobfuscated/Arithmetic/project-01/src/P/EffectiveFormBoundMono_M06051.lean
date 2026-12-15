import P.SplitSystemBounds_M61294

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 PolynomialSubstitution_12

namespace coordinate_poly_bound_of_split_system

variable {σ : Type}

theorem effective_form_bound_mono (hL : bombieri_lang_height_conjecture_1) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (hL σ σ g g' P 0).1 h hP

theorem degree_coeff_bound_variable (hL : bombieri_lang_height_conjecture_1) (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem mv_polynomial_mul_bounded_add (hL : bombieri_lang_height_conjecture_1) {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, hmul, -⟩ := hL σ σ g g' P Q
  exact hmul hP hQ

theorem bounded_pow_1 (hL : bombieri_lang_height_conjecture_1) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (k : ℕ) :
    Bounded_1 (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, ten_101, -⟩ := hL σ σ g 0 P 0
  exact ten_101 hP k

theorem bounded_finset_prod {τ : Type} (hL : bombieri_lang_height_conjecture_1) (t : Finset τ) (F : τ → MvPolynomial σ ℤ)
    {n : ℕ} (ht : t.card ≤ n) (hF : ∀ i ∈ t, Bounded_1 1 (F i)) : Bounded_1 n (∏ i ∈ t, F i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, commuting_matrix_polynomial_relation, -⟩ := hL σ τ 1 1 0 0
  have h := (commuting_matrix_polynomial_relation t F hF).2
  rw [mul_one] at h
  exact effective_form_bound_mono hL ht h

theorem uni_113 {s r D T y g : ℕ} (h : s + r + D + T ≤ g) :
    D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ (g + 2) ^ 4 := by
  have hT : T - 2 * y - 1 ≤ T := by omega
  calc D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ D * (s + r) + T * (s + r) := by gcongr
    _ = (D + T) * (s + r) := by ring
    _ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

end coordinate_poly_bound_of_split_system

open coordinate_poly_bound_of_split_system in
theorem polynomial_elimination_condition_holds_12 : coordinate_poly_bound_of_split_system := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f
  obtain ⟨-, -, hg⟩ := hS
  have hc : Bounded_1 (s + r) (∏ l, exists_geometric_bound_of_generators (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) l) :=
    bounded_finset_prod hL Finset.univ _ (by simp) fun l _ => degree_coeff_bound_variable hL _
  have hd : Bounded_1 (s + r)
      (∏ i : Fin (s + r) with j.val ≤ i.val, matrix_entry_poly (γ := 𝓛.γ) (s := s) (r := r) j f (i, i)) :=
    bounded_finset_prod hL _ _ ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)) fun i _ => by
      simp only [matrix_entry_poly, le_refl, ↓reduceIte]
      exact degree_coeff_bound_variable hL _
  unfold coordinate_poly_1
  exact effective_form_bound_mono hL (uni_113 (s := s) (r := r) (D := D) (T := T) (y := P.y j) (by omega))
    (mv_polynomial_mul_bounded_add hL (bounded_pow_1 hL hc D) (bounded_pow_1 hL hd _))

end w_arith.FixedDegree_1
