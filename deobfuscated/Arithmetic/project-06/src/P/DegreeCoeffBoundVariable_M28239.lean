module
public import P.Jump_M35996
public import P.MapEvalNestedMvPolynomial_M31305
public import P.EffectiveFormBoundMono_M40388
public import P.ValuationComparisonOfLinearForms_M68225

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open MvPolynomial w_arith.V.is_adapted_family w_arith.V.is_adapted_family.ArithmeticSpecialization_2
open Pol_100.mv_polynomial_relation_condition_2 (bounded_add_2 mv_polynomial_mul_bounded_add effective_form_bound_mono)
open GeometricAuxiliaryHypotheses.bombieri_lang_height_bounds_1 (bounded_rename_of_le bounded_neg)

namespace AuxiliaryPolynomialBounds_1

abbrev multiindex_of_degree (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

instance {σ : Type} [Finite σ] (κ : ℕ) : Finite (multiindex_of_degree σ κ) := (Finsupp.finite_of_degree_eq κ).to_subtype

noncomputable instance {σ : Type} [Finite σ] (κ : ℕ) : Fintype (multiindex_of_degree σ κ) := Fintype.ofFinite _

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

theorem bounded_sub_succ_1 {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g Q) :
    Bounded_1 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact bounded_add_2 hP (bounded_neg hQ)

theorem bounded_rational_substitution_1 {γ α β σ μ : Type} (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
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
      have hm := bounded_prod_var_pow ((Finsupp.single (Sum.inr (Sum.inl (Sum.inl u)) : γ ⊕ parameter_index_type α β μ) a) +
        Finsupp.single (Sum.inr (Sum.inr (Sum.inl 1))) E)
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hm
      exact effective_form_bound_mono (by omega) (bounded_sub_succ_1 (effective_form_bound_mono (by omega : 1 ≤ 2 * g + 3) (degree_coeff_bound_variable _))
        (effective_form_bound_mono (by omega : a + E ≤ 2 * g + 3) hm))
  · simp only [auxiliary_relation_polynomials]
    have h1 := mv_polynomial_mul_bounded_add (degree_coeff_bound_variable (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) : γ ⊕ parameter_index_type α β μ))
      (bounded_rename_of_le (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (bounded_prod_var_pow (mon i)))
    have h2 := mv_polynomial_mul_bounded_add (degree_coeff_bound_variable (Sum.inr (Sum.inr (Sum.inl 3)) : γ ⊕ parameter_index_type α β μ))
      (degree_coeff_bound_variable (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ parameter_index_type α β μ))
    have h3 := bounded_add_2 (effective_form_bound_mono (by have := h_monic_17 i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (effective_form_bound_mono (by omega : 1 + 1 ≤ g + 1) h2)
    exact effective_form_bound_mono (by omega) (bounded_sub_succ_1 (effective_form_bound_mono (by omega : 1 ≤ g + 1 + 1) (degree_coeff_bound_variable _)) h3)

section FiltrationBreakpoints
variable {G : ℕ → ℕ} {b i j x y : ℕ}

theorem add_le_iterate_max_succ_1 (h : Num_100 G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  h.lev_100 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem mul_le_iterate_max_succ (h : Num_100 G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  h.mat_101 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem pow_le_window_iterate_2 (h : Num_100 G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  h.pow_le_span_bounded_monomials (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem apply_le_iterate_succ_1 (h : Num_100 G) (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := h.apply_le_iterate_succ hx

end FiltrationBreakpoints

theorem geometric_sum_le_quarter_term (A W r : ℝ) (d B Q : ℕ) (Γ : ℕ → ℕ) (hΓ : ∀ j, Γ j = B * Q ^ j)
    (hB : A ≤ r / 4 * B) (hQ : W * d ≤ r / 4 * ((Q : ℝ) - 1)) (j : ℕ) :
    A + W * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j := by
  simp only [hΓ]
  have h_loc_24468 : (∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1) = (Q : ℝ) ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, (Q : ℝ) ^ i := Finset.sum_nonneg fun i _ => by positivity
  push_cast
  rw [← Finset.mul_sum]
  have h_loc_16784 : (0 : ℝ) ≤ B := by positivity
  have hX : 0 ≤ (B : ℝ) * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i := by positivity
  calc A + W * d * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i)
      ≤ r / 4 * B + r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) := by
        have := mul_le_mul_of_nonneg_right hQ hX
        linarith
    _ = r / 4 * (B * (Q : ℝ) ^ j) := by
        rw [show r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) =
          r / 4 * B * ((∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1)) by ring, h_loc_24468]
        ring

theorem geometric_sum_le_length_mul_pow (B Q d : ℕ) (Γ : ℕ → ℕ) (hΓ : ∀ j, Γ j = B * Q ^ j) (hQ : 1 ≤ Q) :
    ∑ j ∈ Finset.range d, Γ j ≤ d * (B * Q ^ d) := by
  calc ∑ j ∈ Finset.range d, Γ j ≤ ∑ j ∈ Finset.range d, B * Q ^ d :=
        Finset.sum_le_sum fun j hj => by
          rw [hΓ]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hQ (Finset.mem_range.mp hj).le)
    _ = d * (B * Q ^ d) := by simp

theorem one_le_mul_min {c x y : ℝ} (hx : 1 ≤ c * x) (hy : 1 ≤ c * y) : 1 ≤ c * min x y := by
  rcases min_cases x y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption

theorem one_le_of_product_bounds {b g C E d N G : ℕ} {r ρ' : ℝ} (f1 : 1 ≤ b) (f2 : g * (4 * (C + 1)) ≤ b)
    (map_ring_bifiltration_exp_mul_exp : 8 * E * d ^ 2 + 1 ≤ b) (lie_bracket_matrix_intertwine : G * (N + 1) ≤ b) (hr : 1 ≤ g * r) (hr0 : 0 < r) (h_loc_17569 : 1 ≤ G * ρ')
    (h_lt_1294 : 0 < ρ') :
    1 ≤ (b : ℝ) * min (min 1 (r / (4 * (C + 1)))) (min (1 / (8 * E * d ^ 2 + 1)) (ρ' / (N + 1))) := by
  refine one_le_mul_min (one_le_mul_min ?_ ?_) (one_le_mul_min ?_ ?_)
  · have : (1 : ℝ) ≤ b := by exact_mod_cast f1
    linarith
  · have h2 : (g : ℝ) * (4 * (C + 1)) ≤ b := by exact_mod_cast f2
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right h2 hr0.le
    have h4 := mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ 4 * (C + 1))
    linarith
  · rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast map_ring_bifiltration_exp_mul_exp
  · have h2 : (G : ℝ) * (N + 1) ≤ b := by exact_mod_cast lie_bracket_matrix_intertwine
    rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
    have h5 := mul_le_mul_of_nonneg_right h2 h_lt_1294.le
    have abv_100 := mul_le_mul_of_nonneg_left h_loc_17569 (by positivity : (0 : ℝ) ≤ N + 1)
    linarith

end AuxiliaryPolynomialBounds_1

end w_arith.V.EffectiveForm_1.FiniteIndexData
