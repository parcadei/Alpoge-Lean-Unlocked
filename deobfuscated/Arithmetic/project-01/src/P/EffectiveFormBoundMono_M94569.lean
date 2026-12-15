import P.SplitSystemBounds_M61294

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12
open Fintype (card)

namespace quadratic_polynomial_bound

variable {σ : Type}

theorem effective_form_bound_mono (hL : bombieri_lang_height_conjecture_1) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (hL σ σ g g' P P).1 h hP

theorem bounded_zero_1 (hL : bombieri_lang_height_conjecture_1) (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g g 0 0).2.1

theorem degree_coeff_bound_variable (hL : bombieri_lang_height_conjecture_1) (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem bounded_of_variable_or_constant (hL : bombieri_lang_height_conjecture_1) : Bounded_1 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (hL σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)

theorem bounded_pderiv_3 (hL : bombieri_lang_height_conjecture_1) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (i : σ) :
    Bounded_1 (2 * g) (pderiv i P) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem bounded_rename_of_le {τ : Type} (hL : bombieri_lang_height_conjecture_1) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (f : σ → τ) : Bounded_1 g (rename f P) :=
  (hL σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem bounded_det_2 (hL : bombieri_lang_height_conjecture_1) {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded_1 g (M i j)) : Bounded_1 (n * (g + n)) M.det := by
  simpa using (hL σ (Fin n) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem nested_polynomial_eval_iterate (hL : bombieri_lang_height_conjecture_1) {s r : ℕ} {φ γ : Type} (P : SplitIndexSystem s r φ) (j : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    Bounded_1 1 (P.valuation_comparison_of_linear_forms (polynomial_level_representation (γ := γ) (φ := φ)) j l k) := by
  unfold SplitIndexSystem.valuation_comparison_of_linear_forms
  split_ifs
  · exact degree_coeff_bound_variable hL _
  · exact bounded_of_variable_or_constant hL
  · exact bounded_zero_1 hL 1

theorem split_index_bounded (hL : bombieri_lang_height_conjecture_1) {s r : ℕ} {φ γ : Type} (P : SplitIndexSystem s r φ) (j : ℕ) :
    Bounded_1 ((s + r) * (1 + (s + r))) (split_index_polynomial_1 (γ := γ) (φ := φ) P j) :=
  bounded_det_2 hL _ fun _ _ => nested_polynomial_eval_iterate hL P j _ _

theorem etale_jacobian_bounded (hL : bombieri_lang_height_conjecture_1) {s r g : ℕ} {φ : Type} (𝓛 : PointedFieldExtension (Fin s) r)
    (h : 𝓛.Pol_100 g) : Bounded_1 (r * (2 * g + r)) (etale_jacobian_matrix (φ := φ) 𝓛) := by
  unfold etale_jacobian_matrix complement_jacobian
  refine bounded_rename_of_le hL (bounded_det_2 hL _ fun i j => ?_) _
  exact bounded_pderiv_3 hL (bounded_rename_of_le hL (h.2.2 i) _) _

end quadratic_polynomial_bound

open quadratic_polynomial_bound in
theorem quadratic_polynomial_bound_holds : quadratic_polynomial_bound := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hS i
  obtain ⟨-, hsize, hg⟩ := hS
  have hsr : s + r ≤ g := by omega
  have h1 : 1 ≤ 3 * (g + 2) ^ 2 := by nlinarith
  rcases i with l | a | u | j | q | u
  · exact effective_form_bound_mono hL h1 (degree_coeff_bound_variable hL _)
  · exact effective_form_bound_mono hL h1 (degree_coeff_bound_variable hL _)
  · exact effective_form_bound_mono hL h1 (by simpa [split_index_polynomial, size] using degree_coeff_bound_variable hL _)
  · refine effective_form_bound_mono hL ?_ (split_index_bounded hL P j)
    nlinarith
  · refine effective_form_bound_mono hL h1 ?_
    show Bounded_1 1 (matrix_entry_poly _ _ _)
    simpa [matrix_entry_poly] using degree_coeff_bound_variable hL _
  · refine effective_form_bound_mono hL ?_ (etale_jacobian_bounded hL 𝓛 hsize)
    have hr : r ≤ g := by omega
    nlinarith

end w_arith.FixedDegree_1
