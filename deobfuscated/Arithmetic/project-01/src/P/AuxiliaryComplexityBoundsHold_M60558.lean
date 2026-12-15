import P.SplitSystemBounds_M61294

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12

namespace auxiliary_complexity_bounds

variable {σ : Type}

private lemma mono (hL : bombieri_lang_height_conjecture_1) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (hL σ σ g g' P P).1 h hP

private lemma bounded_variable (hL : bombieri_lang_height_conjecture_1) (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

private lemma bounded_zero_3 (hL : bombieri_lang_height_conjecture_1) (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g 0 0 0).2.1

private lemma bounded_one_2 (hL : bombieri_lang_height_conjecture_1) (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private lemma bounded_variable_pow (hL : bombieri_lang_height_conjecture_1) (i : σ) (k : ℕ) :
    Bounded_1 k ((X i : MvPolynomial σ ℤ) ^ k) := by
  simpa using (hL σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (bounded_variable hL i) k

private lemma bounded_variable_mul_pow (hL : bombieri_lang_height_conjecture_1) (i i' : σ) (k : ℕ) :
    Bounded_1 (1 + k) ((X i : MvPolynomial σ ℤ) * X i' ^ k) :=
  (hL σ σ 1 k (X i) (X i' ^ k)).2.2.2.2.2.2.1 (bounded_variable hL i) (bounded_variable_pow hL i' k)

end auxiliary_complexity_bounds

open auxiliary_complexity_bounds in
theorem auxiliary_complexity_bounds_hold : auxiliary_complexity_bounds := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 h
  obtain ⟨hN, -, hg⟩ := h
  have hW : ∀ f l, ((P.shape f).e l).natAbs ≤ g := fun f l =>
    ((hN.2.2.2.1 f).1 l).trans (by omega)
  have h4 : g + 2 ≤ (g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hX : ∀ i, Bounded_1 ((g + 2) ^ 4) (X i : Poly 𝓛.γ s r φ) := fun i =>
    mono hL (by omega) (bounded_variable hL i)
  have h0 : Bounded_1 ((g + 2) ^ 4) (0 : Poly 𝓛.γ s r φ) := bounded_zero_3 hL _
  refine ⟨fun l => hX _, fun l k => hX _, fun a => hX _, fun a => ?_, fun j f q => ?_,
    fun j f i => ?_, fun f l => ?_, fun f l => ?_, fun f => ?_⟩
  · unfold size
    split_ifs
    · exact hX _
    · exact bounded_one_2 hL _
  · unfold matrix_entry_poly
    split_ifs
    · exact hX _
    · exact h0
  · unfold split_coordinate_poly
    split_ifs
    · exact hX _
    · exact h0
  · unfold source_coordinate_polynomial exists_geometric_bound_of_generators eventually_norm_sub_fderiv_le_second_variable
    have := hW f l
    exact mono hL (by omega) (bounded_variable_mul_pow hL _ _ _)
  · unfold target_coordinate_polynomial eventually_norm_sub_fderiv_le_second_variable
    have := hW f l
    exact mono hL (by split_ifs <;> omega) (bounded_variable_pow hL _ _)
  · unfold parameter_polynomial exists_geometric_bound_of_generators
    exact mono hL (by split_ifs <;> omega) (bounded_variable_pow hL _ _)

end w_arith.FixedDegree_1
