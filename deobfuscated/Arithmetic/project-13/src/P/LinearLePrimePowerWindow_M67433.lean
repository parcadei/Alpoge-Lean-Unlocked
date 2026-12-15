import P.ExistsGeometricBoundOfGenerators_M29086

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12

namespace coordinate_complexity_bound

lemma mono (hB : bombieri_lang_height_conjecture_1) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (hB σ σ g g' P P).1 h hP

lemma bounded_var (hB : bombieri_lang_height_conjecture_1) {σ : Type} (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (hB σ σ 0 0 0 0).2.2.1 i

lemma bounded_mul_of_bounded (hB : bombieri_lang_height_conjecture_1) {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) :=
  (hB σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

lemma bounded_pderiv_1 (hB : bombieri_lang_height_conjecture_1) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded_1 g P) (i : σ) : Bounded_1 (2 * g) (pderiv i P) :=
  (hB σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

lemma bounded_rename_of_bounded (hB : bombieri_lang_height_conjecture_1) {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded_1 g P) (f : σ → τ) : Bounded_1 g (rename f P) :=
  (hB σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

lemma bounded_finset_sum_add_card (hB : bombieri_lang_height_conjecture_1) {σ τ : Type} {g : ℕ} (s : Finset τ)
    (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded_1 g (f i)) :
    Bounded_1 (g + s.card) (∑ i ∈ s, f i) :=
  ((hB σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

lemma linear_le_prime_power_window_1 (g : ℕ) : 3 * g + 2 ≤ (g + 2) ^ 20 := by
  have h : (g + 2) ^ 2 ≤ (g + 2) ^ 20 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

end coordinate_complexity_bound

open coordinate_complexity_bound in
theorem coordinate_complexity_bound_holds : coordinate_complexity_bound := by
  intro hB s r D W T θ e t g φ _ _ P 𝓛 hS i
  obtain ⟨-, ⟨-, -, hρ⟩, hcard⟩ := hS
  have key := linear_le_prime_power_window_1 g
  rcases i with ⟨i, _ | a⟩
  · exact mono hB (by omega) (bounded_rename_of_bounded hB (hρ i) _)
  · simp only [universal_bounded_polynomial, Option.elim]
    refine mono hB ?_ (bounded_finset_sum_add_card hB (g := 2 * g + (1 + 1)) _ _ fun l _ =>
      bounded_mul_of_bounded hB (bounded_rename_of_bounded hB (bounded_pderiv_1 hB (hρ i) _) _)
        (bounded_mul_of_bounded hB (bounded_var hB _) (bounded_var hB _)))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
