module
public import P.WeightedRingFiltration_M32676

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open MvPolynomial

variable {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} {J : Type}

private def monomial_weight_of_variable_weights (wt : J → M → ℤ) (β : J →₀ ℕ) : M → ℤ := β.sum fun j k => k • wt j

private theorem monomial_weight_add_1 (wt : J → M → ℤ) (β β' : J →₀ ℕ) :
    monomial_weight_of_variable_weights wt (β + β') = monomial_weight_of_variable_weights wt β + monomial_weight_of_variable_weights wt β' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

private theorem monomial_weight_zero (wt : J → M → ℤ) : monomial_weight_of_variable_weights wt (0 : J →₀ ℕ) = 0 :=
  Finsupp.sum_zero_index

private inductive WeightedPolynomialBound (S : WeightedRingFiltration R M L) (wt : J → M → ℤ) :
    (M → ℤ) → ℝ → ℕ → MvPolynomial J R → Prop
  | term (α : M → ℤ) (ρ : ℝ) (l : ℕ) (β : J →₀ ℕ) (c : R) :
      c ∈ S.V (α + monomial_weight_of_variable_weights wt β) ρ l → WeightedPolynomialBound S wt α ρ l (monomial β c)
  | add (α : M → ℤ) (ρ : ℝ) (l : ℕ) (a b : MvPolynomial J R) :
      WeightedPolynomialBound S wt α ρ l a → WeightedPolynomialBound S wt α ρ l b → WeightedPolynomialBound S wt α ρ (l + 1) (a + b)
  | mono (α : M → ℤ) (ρ ρ' : ℝ) (l l' : ℕ) (a : MvPolynomial J R) :
      ρ ≤ ρ' → l ≤ l' → WeightedPolynomialBound S wt α ρ l a → WeightedPolynomialBound S wt α ρ' l' a

variable {S : WeightedRingFiltration R M L} {wt : J → M → ℤ}

private theorem weighted_polynomial_bound_zero (α : M → ℤ) (ρ : ℝ) (l : ℕ) : WeightedPolynomialBound S wt α ρ l 0 := by
  simpa using WeightedPolynomialBound.term (S := S) (wt := wt) (α := α) ρ l 0 0 (S.zero_mem _ _ _)

private theorem weighted_polynomial_bound_neg {α : M → ℤ} {ρ : ℝ} {l : ℕ} {a : MvPolynomial J R}
    (h : WeightedPolynomialBound S wt α ρ l a) : WeightedPolynomialBound S wt α ρ l (-a) := by
  induction h with
  | term ρ l β c hc =>
    rw [← map_neg]
    exact WeightedPolynomialBound.term _ ρ l β (-c) (S.neg_mem _ _ _ _ hc)
  | add ρ l a b _ _ iha ihb =>
    rw [neg_add]
    exact WeightedPolynomialBound.add _ ρ l _ _ iha ihb
  | mono ρ ρ' l l' a hρ hl _ ih => exact WeightedPolynomialBound.mono _ ρ ρ' l l' _ hρ hl ih

private theorem weighted_polynomial_bound_mul_monomial {α β : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} {a : MvPolynomial J R}
    {γ : J →₀ ℕ} {c : R} (h : WeightedPolynomialBound S wt α ρ l a) (hc : c ∈ S.V (β + monomial_weight_of_variable_weights wt γ) ρ' l') :
    WeightedPolynomialBound S wt (α + β) (ρ + ρ') (l + l') (a * monomial γ c) := by
  induction h with
  | term ρ l δ d hd =>
    rw [monomial_mul_monomial]
    refine WeightedPolynomialBound.term _ _ _ _ _ ?_
    have hw : α + β + monomial_weight_of_variable_weights wt (δ + γ) = (α + monomial_weight_of_variable_weights wt δ) + (β + monomial_weight_of_variable_weights wt γ) := by
      rw [monomial_weight_add_1]; abel
    rw [hw]
    exact S.mul_mem _ _ _ _ _ _ _ _ hd hc
  | add ρ l a b _ _ iha ihb =>
    rw [add_mul, Nat.add_right_comm]
    exact WeightedPolynomialBound.add _ _ _ _ _ iha ihb
  | mono ρ ρ₁ l l₁ a hρ hl _ ih =>
    exact WeightedPolynomialBound.mono _ _ _ _ _ _ (by linarith) (by omega) ih

private theorem weighted_polynomial_bound_mul {α β : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} {a b : MvPolynomial J R}
    (ha : WeightedPolynomialBound S wt α ρ l a) (hb : WeightedPolynomialBound S wt β ρ' l' b) :
    WeightedPolynomialBound S wt (α + β) (ρ + ρ') (l + l') (a * b) := by
  induction hb with
  | term ρ' l' γ c hc => exact weighted_polynomial_bound_mul_monomial ha hc
  | add ρ' l' b₁ b₂ _ _ ih₁ ih₂ =>
    rw [mul_add, ← Nat.add_assoc]
    exact WeightedPolynomialBound.add _ _ _ _ _ ih₁ ih₂
  | mono ρ' ρ₁ l' l₁ b hρ hl _ ih =>
    exact WeightedPolynomialBound.mono _ _ _ _ _ _ (by linarith) (by omega) ih

private theorem coeff_mem_weight_filtration_1 {α : M → ℤ} {ρ : ℝ} {l : ℕ} {a : MvPolynomial J R}
    (h : WeightedPolynomialBound S wt α ρ l a) (β : J →₀ ℕ) : a.coeff β ∈ S.V (α + monomial_weight_of_variable_weights wt β) ρ l := by
  classical
  induction h with
  | term ρ l γ c hc =>
    rw [coeff_monomial]
    split_ifs with hγ
    · subst hγ; exact hc
    · exact S.zero_mem _ _ _
  | add ρ l a b _ _ iha ihb =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact S.add_mem _ _ _ _ _ iha ihb
  | mono ρ ρ' l l' a hρ hl _ ih => exact S.mono _ _ _ _ _ hρ hl ih

private theorem weighted_polynomial_bound_const {α : M → ℤ} {ρ : ℝ} {l : ℕ} {c : R} (hc : c ∈ S.V α ρ l) :
    WeightedPolynomialBound S wt α ρ l (C c) := by
  rw [C_apply]
  exact WeightedPolynomialBound.term α ρ l 0 c (by rwa [monomial_weight_zero, add_zero])

private def weighted_polynomial_filtration (S : WeightedRingFiltration R M L) (wt : J → M → ℤ) : WeightedRingFiltration (MvPolynomial J R) M L where
  V α ρ l := {a | WeightedPolynomialBound S wt α ρ l a}
  mono α ρ ρ' l l' hρ hl a ha := WeightedPolynomialBound.mono α ρ ρ' l l' a hρ hl ha
  zero_mem α ρ l := weighted_polynomial_bound_zero α ρ l
  one_mem := by
    rw [← C_1]
    exact weighted_polynomial_bound_const S.one_mem
  neg_mem _ _ _ _ ha := weighted_polynomial_bound_neg ha
  add_mem α ρ l a b ha hb := WeightedPolynomialBound.add α ρ l a b ha hb
  mul_mem _ _ _ _ _ _ _ _ ha hb := weighted_polynomial_bound_mul ha hb
  inv_mem j hj := by
    rw [MvPolynomial.algebraMap_apply]
    exact weighted_polynomial_bound_const (S.inv_mem j hj)

private theorem mem_filtration_iff_weighted_polynomial_bound {S : WeightedRingFiltration R M L} {wt : J → M → ℤ} {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    {a : MvPolynomial J R} : a ∈ (weighted_polynomial_filtration S wt).V α ρ l ↔ WeightedPolynomialBound S wt α ρ l a :=
  Iff.rfl

theorem multivariate_polynomial_condition_37 : multivariate_reduction_condition := by
  intro h_arg_1151 R M _ _ L S n J wt
  refine ⟨weighted_polynomial_filtration S wt, fun α ρ l a ha => weighted_polynomial_bound_const ha, fun j => ?_, ?_,
    fun α ρ l H hH β => coeff_mem_weight_filtration_1 hH β⟩
  · refine WeightedPolynomialBound.term _ _ _ _ _ ?_
    have hw : -wt j + monomial_weight_of_variable_weights wt (Finsupp.single j 1) = 0 := by
      simp [monomial_weight_of_variable_weights, Finsupp.sum_single_index]
    rw [hw]
    exact S.one_mem
  · intro α ρ l H hH hcard
    classical
    have hsum := (h_arg_1151 (MvPolynomial J R) M L (weighted_polynomial_filtration S wt)).1 (J →₀ ℕ) H.support
      (fun β => monomial β (H.coeff β)) α ρ l n hcard
      (fun β _ => mem_filtration_iff_weighted_polynomial_bound.2 (WeightedPolynomialBound.term α ρ l β _ (hH β)))
    rwa [← H.as_sum] at hsum

end Corollaries_1.Curves_1
