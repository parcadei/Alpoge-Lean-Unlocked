import P.ExistsBoundedAnnihilatorOfAeval_M86607

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
namespace PolynomialMethods.ArithmeticPolynomial_4
open finite_scale_index PolynomialMethods.Y
variable [LocalScaleSystem] {S : BoundedCoefficientFamily} {i n l b : ℕ} {α β : Type} [Fintype α] [Fintype β]
instance [has_normalized_inverse_data S (WeightedIrreducibilityBounds (Fintype.card α + Fintype.card β)) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (Fintype.card (α ⊕ β))) i :=
  .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds (Fintype.card α + Fintype.card β)) fun _ h => Fintype.card_sum.trans_le h
instance [has_normalized_inverse_data S (WeightedIrreducibilityBounds (Fintype.card α * Fintype.card β)) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (Fintype.card (α × β))) i :=
  .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds (Fintype.card α * Fintype.card β)) fun _ h => (Fintype.card_prod _ _).trans_le h
instance [DecidableEq α] [has_normalized_inverse_data S (WeightedIrreducibilityBounds (Fintype.card β ^ Fintype.card α)) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (Fintype.card (α → β))) i :=
  .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds (Fintype.card β ^ Fintype.card α)) fun _ h => Fintype.card_fun.trans_le h
omit [Fintype α] [Fintype β] in
theorem etale_solution_of_le {M : Matrix α β ℤ} (h : ∀ i j, (M i j).natAbs ≤ b) : EtaleSolution (WeightedIrreducibilityBounds b) (WeightedIrreducibilityBounds M) 0 := ⟨fun _ e i j => (h i j).trans e⟩
theorem scale_solution_zero {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} (σ : growth_subalgebra.Std H) : EtaleSolution (WeightedIrreducibilityBounds n) (WeightedIrreducibilityBounds H.wt) 0 := ⟨fun _ e i j => ((growth_subalgebra.pointed_extension_bound σ i).2 j).le.trans e⟩
theorem union_complexity_bound {j : ℕ} {α : Type 1} [Sized_1 α] {s : Set α} (f : s.Finite) (c : α → ℕ) (b : ∀ a ∈ s, has_normalized_inverse_data S (WeightedIrreducibilityBounds a) i)
    [h : ∀ a, has_normalized_inverse_data (S.eve_100 (WeightedIrreducibilityBounds a)) (WeightedIrreducibilityBounds (c a)) j] : determinant_product_equations S (Nat.add j i) WeightedIrreducibilityBounds fun z => z ∈ upperBounds (c '' s) :=
  .intro (f.toFinset.sup c) (b := ⟨fun R t => Finset.sup_le fun a m => ((h a).le _ ⟨S.mono t (le_expanded_bound_of_level_le i R),
    (b a (f.mem_toFinset.1 m)).le R t⟩).trans (iterate_add_2 j i R).ge⟩) fun _ ⟨_, m, e⟩ => e ▸ Finset.le_sup (f.mem_toFinset.2 m)
theorem determinant_equations_of_special_linear {k : ℕ} {β : Type 1} {F : β → BoundedCoefficientFamily} {P : β → Prop} (j : ℕ) (o : ∃ c, P c) (h : ∀ R, ContainsSpecialLinear_1 R → S.p R → ∃ c, (F c).p (A j R) ∧ P c)
    [Le (Nat.add j 2) k] : determinant_product_equations S k F P :=
  .reindex_bounded_family o fun R s => (h _ (root_coroot_comap_bound R) (S.mono s (le_expanded_bound_of_level_le 2 R))).imp fun c h => ⟨(F c).mono h.1 ((generated_subring_le j R).trans (valuation_bound_mono_3 Le.le le_rfl)), h.2⟩
omit [LocalScaleSystem] in
theorem weight_pairing_abs_le {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} (σ : growth_subalgebra.Std H) (k k') : (∑ a, H.wt a k * H.wt a k').natAbs ≤ n * (n * n) :=
  (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (n * n) fun a _ => (Int.natAbs_mul _ _).trans_le
    (Nat.mul_le_mul ((growth_subalgebra.pointed_extension_bound σ a).2 k).le ((growth_subalgebra.pointed_extension_bound σ a).2 k').le)).trans_eq (by simp))
end PolynomialMethods.ArithmeticPolynomial_4
