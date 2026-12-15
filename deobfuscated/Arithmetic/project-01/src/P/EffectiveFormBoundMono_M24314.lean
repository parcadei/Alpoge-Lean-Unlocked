module
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

namespace w_arith.number_field_absolute_value_condition_33.PolynomialSubstitution_2
open MvPolynomial w_arith.V.EffectiveForm_1

variable {σ τ : Type}

theorem effective_form_bound_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 hg hP

theorem bounded_zero_1 (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.1

theorem mv_polynomial_mul_bounded_add {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_pderiv_3 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (i : σ) :
    Bounded_1 (2 * g) (pderiv i P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem bounded_rename_of_le {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ) (hP : Bounded_1 g P) :
    Bounded_1 g (rename f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

end w_arith.number_field_absolute_value_condition_33.PolynomialSubstitution_2
