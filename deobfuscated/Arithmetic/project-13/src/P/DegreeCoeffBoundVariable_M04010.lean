import P.Jump_M80674
import P.HeightMulLe_M06796
import P.EffectiveFormBoundMono_M85575
import P.BoundedRenameOfLe_M12534

section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open MvPolynomial w_arith.V.is_adapted_family w_arith.V.is_adapted_family.ArithmeticSpecialization_2
open Pol_100.mv_polynomial_relation_condition_2 (bounded_add_2 mv_polynomial_mul_bounded_add effective_form_bound_mono)
open GeometricAuxiliaryHypotheses.bombieri_lang_height_bounds_1 (bounded_rename_of_le bounded_neg)

namespace AuxiliaryPolynomialBounds_1

abbrev multiindex_of_degree (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

instance {σ : Type} [Finite σ] (κ : ℕ) : Finite (multiindex_of_degree σ κ) :=
    (Finsupp.finite_of_degree_eq κ).to_subtype

noncomputable instance {σ : Type} [Finite σ] (κ : ℕ) : Fintype (multiindex_of_degree σ κ) :=
    Fintype.ofFinite _

theorem card_polynomial_index_space_le (σ : Type) [Fintype σ] (κ : ℕ) :
    Fintype.card (multiindex_of_degree σ κ) ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  have h := Fintype.card_le_of_injective
    (fun b : multiindex_of_degree σ κ => fun s : σ =>
      (⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩ : Fin (κ + 1)))
    (fun b b' h => Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s)))
  simpa [Fintype.card_fun, Fintype.card_fin] using h

theorem bounded_prod_var_pow {τ : Type} (s : τ →₀ ℕ) : Bounded_1 s.degree (monomial s (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial s one_ne_zero).trans_le (le_of_eq rfl), ?_⟩
  simpa [support_monomial] using Nat.one_le_two_pow

theorem degree_coeff_bound_variable {τ : Type} (i : τ) : Bounded_1 1 (X i : MvPolynomial τ ℤ) := by
  have h := bounded_prod_var_pow (Finsupp.single i 1)
  rw [Finsupp.degree_single] at h
  exact h

theorem bounded_sub_succ_1 {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded_1 g P)
    (hQ : Bounded_1 g Q) :
    Bounded_1 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact bounded_add_2 hP (bounded_neg hQ)

theorem bounded_rational_substitution_1 {γ α β σ μ : Type} (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) (a E g : ℕ) (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (hden : Bounded_1 g den)
    (hnum : ∀ l, Bounded_1 g (num l)) (ha : a ≤ g) (hE : E ≤ g) (h_monic_17 : ∀ i, (mon i).degree ≤ g)
    (q : β ⊕ Bool ⊕ μ × μ) : Bounded_1 (2 * g + 4) (auxiliary_relation_polynomials den num e u a E mon q) := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [auxiliary_relation_polynomials]
    exact effective_form_bound_mono (by omega) (bounded_sub_succ_1 (mv_polynomial_mul_bounded_add (bounded_rename_of_le _ hden) (degree_coeff_bound_variable _))
      (effective_form_bound_mono (by omega) (bounded_rename_of_le _ (hnum l))))
  · cases b
    · simp only [auxiliary_relation_polynomials]
      exact effective_form_bound_mono (by omega) (bounded_sub_succ_1 (effective_form_bound_mono (by omega : 1 ≤ 1 + g) (degree_coeff_bound_variable _))
        (mv_polynomial_mul_bounded_add (degree_coeff_bound_variable _) (bounded_rename_of_le _ hden)))
    · simp only [auxiliary_relation_polynomials]
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      have hm := bounded_prod_var_pow ((Finsupp.single
          (Sum.inr (Sum.inl (Sum.inl u)) : γ ⊕ parameter_index_type α β μ) a) +
        Finsupp.single (Sum.inr (Sum.inr (Sum.inl 1))) E)
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hm
      exact effective_form_bound_mono (by omega) (bounded_sub_succ_1
          (effective_form_bound_mono (by omega : 1 ≤ 2 * g + 3) (degree_coeff_bound_variable _))
        (effective_form_bound_mono (by omega : a + E ≤ 2 * g + 3) hm))
  · simp only [auxiliary_relation_polynomials]
    have h1 := mv_polynomial_mul_bounded_add (degree_coeff_bound_variable (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) :
        γ ⊕ parameter_index_type α β μ))
      (bounded_rename_of_le (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (bounded_prod_var_pow (mon i)))
    have h2 := mv_polynomial_mul_bounded_add (degree_coeff_bound_variable (Sum.inr (Sum.inr (Sum.inl 3)) : γ ⊕ parameter_index_type α β μ))
      (degree_coeff_bound_variable (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ parameter_index_type α β μ))
    have h3 := bounded_add_2 (effective_form_bound_mono (by have := h_monic_17 i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (effective_form_bound_mono (by omega : 1 + 1 ≤ g + 1) h2)
    exact effective_form_bound_mono (by omega) (bounded_sub_succ_1
        (effective_form_bound_mono (by omega : 1 ≤ g + 1 + 1) (degree_coeff_bound_variable _)) h3)

section FiltrationBreakpoints
variable {G : ℕ → ℕ} {b i j x y : ℕ}

end FiltrationBreakpoints

end AuxiliaryPolynomialBounds_1

end w_arith.V.EffectiveForm_1.FiniteIndexData
