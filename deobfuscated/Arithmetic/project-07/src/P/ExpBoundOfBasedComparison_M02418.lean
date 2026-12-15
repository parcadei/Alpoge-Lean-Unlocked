module

public import P.HalfSupportIntegralDiff_M55600
public import P.FieldRangeLeOfRatiosGenerate_M66197

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1.WeightedIrreducibilityBounds
variable {H : FinitelyIndexedTypes} {K : Type} [Fintype K] {F : Flat} {h s G R c : ℝ}

omit [Fintype K] in
theorem comparison_add_swap (A B C : WeightedIrreducibilityBounds H K) : (A ⊞ B ⊞ C).BasedComparisonFamily (B ⊞ A ⊞ C) :=
  .based_comparison_of_weight_le (Sum.elim (.inr ∘ .inl) (Sum.map id .inr)) (Sum.elim (.inr ∘ .inl) (Sum.map id .inr))
    (by rintro (_ | _ | _) (_ | _ | _) <;> rfl) (by rintro (_ | _ | _) <;> exact le_rfl)

theorem Le.iterate {A B C : WeightedIrreducibilityBounds H K} (h₁ : Le F h s G c (A ⊞ C) (B ⊞ C)) (hc : 0 ≤ c) (hG : 0 < G) (n : ℕ) :
    Le F h s G (c ^ n) (weighted_product_bound_2 (Fin n) A ⊞ C) (weighted_product_bound_2 (Fin n) B ⊞ C) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (BasedComparisonFamily.leading_term_add_of_vanish (A := weighted_product_bound_2 (Fin 0) A) (B := weighted_product_bound_2 (Fin 0) B) (.based_comparison_of_weight_le (fun a => a.1.elim0)
      (fun b => b.1.elim0) (fun a => a.1.elim0)
      fun a => a.1.elim0) C).le hG
  | succ n ih =>
    have hn := pow_nonneg hc n
    have hn' := mul_nonneg hn hc
    have step : Le F h s G (c ^ n * c) (A ⊞ weighted_product_bound_2 (Fin n) A ⊞ C) (B ⊞ weighted_product_bound_2 (Fin n) B ⊞ C) :=
      (((ih.comparison_add_left A hn hG).comparison_trans_of_based_1 (comparison_add_swap _ _ _) hn hG).trans (h₁.comparison_add_left _ hc hG) hn).comparison_trans_of_based_1
        (comparison_add_swap _ _ _) hn' hG
    rw [pow_succ]
    refine ((product_comparison_of_injective A _ (finSuccEquiv n).injective).leading_term_add_of_vanish C).comparison_trans_of_based ?_ hG
    refine ((option_product_comparison A).leading_term_add_of_vanish C).comparison_trans_of_based ((sum_assoc_comparison _ _ _).comparison_trans_of_based ?_ hG) hG
    refine Le.comparison_trans_of_based_1 ?_ ((product_comparison_of_injective B _ (finSuccEquiv n).symm.injective).leading_term_add_of_vanish C) hn' hG
    exact (step.comparison_trans_of_based_1 (comparison_add_assoc _ _ _) hn' hG).comparison_trans_of_based_1 ((comparison_option_product B).leading_term_add_of_vanish C) hn' hG

variable [Nonempty K] {Y : WeightedIrreducibilityBounds H K} {ι : Type} [Fintype ι] {J : ι → Y.O} {g : ℝ}

theorem comparison_family_bound (k₀ : K) (hY : (relation_height_data H K).BasedComparisonFamily Y) (hg : Y.ex F h h h ≤ (Y.fg_adjoin_and_is_transcendence_basis J).ex F h h h + Real.exp (g / h))
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (weighted_product_le_of_bounds R G ^ 2) (relation_height_data H K ⊞ (Y.fg_adjoin_and_is_transcendence_basis J).homogeneous_span_bound_of_nullstellensatz K) ((Y.fg_adjoin_and_is_transcendence_basis J ⊞ (field_range_le_of_ratios_generate H k₀ g).homogeneous_span_bound_of_nullstellensatz K) ⊞ (Y.fg_adjoin_and_is_transcendence_basis J).homogeneous_span_bound_of_nullstellensatz K) := by
  have hc : 0 ≤ weighted_product_le_of_bounds R G ^ 2 := sq_nonneg _
  have h0 : (Y.finite_variable_family_of_weighted_bounds h h).T ≠ 0 := fun e =>
    (Real.exp_pos _).not_ge (((exponential_cardinality_lower_bound_1 F hh hh.le).trans (hY.ex_le_exp_mul F hh)).trans_eq (ite_eq_left e))
  have wed_100 : Y.ex F h h h ≤ (Y.fg_adjoin_and_is_transcendence_basis J ⊞ field_range_le_of_ratios_generate H k₀ g).ex F h h h :=
    hg.trans (exists_cone_preimage F k₀ g hh ▸ add_ex_le F (Y.fg_adjoin_and_is_transcendence_basis J) (field_range_le_of_ratios_generate H k₀ g) hh le_rfl)
  have h1 : Le F h s G (weighted_product_le_of_bounds R G ^ 2) (Y.homogeneous_span_bound_of_nullstellensatz K) ((field_range_le_of_ratios_generate H k₀ g).homogeneous_span_bound_of_nullstellensatz K ⊞ (Y.fg_adjoin_and_is_transcendence_basis J).homogeneous_span_bound_of_nullstellensatz K) :=
    ((homogeneous_span_comparison F h0 wed_100 hG hh hR hd).comparison_trans_of_based_1 (homogeneous_span_add _ _) hc hG).comparison_trans_of_based_1 (weighted_sum_commutes_up_to_comparison _ _) hc hG
  have h2 := (frobenius_scaling_of_pow_mem_subring Y J hG).trans (h1.leading_term_add_of_vanish (Y.fg_adjoin_and_is_transcendence_basis J) hc hG) zero_le_one
  rw [one_mul] at h2
  exact (hY.leading_term_add_of_vanish _).comparison_trans_of_based ((h2.comparison_trans_of_based_1 (weighted_sum_commutes_up_to_comparison _ _) hc hG).comparison_trans_of_based_1 (comparison_add_assoc _ _ _) hc hG) hG

theorem exp_bound_of_based_comparison (hY : (relation_height_data H K).BasedComparisonFamily Y) (hg : Y.ex F h h h ≤ (Y.fg_adjoin_and_is_transcendence_basis J).ex F h h h + Real.exp (g / h))
    (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) (hG : s + Real.pi * R ≤ G) (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤ (weighted_product_le_of_bounds R G ^ 2) ^ (n + 1) *
      (Real.exp (h * Real.log (n + 1) / G) *
        ((Y.fg_adjoin_and_is_transcendence_basis J).ex F h s G + Real.exp (g / G) * Real.exp ((s - h) * Real.log (Fintype.card K) / G)) +
        2 * ((Y.fg_adjoin_and_is_transcendence_basis J).ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G))) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have hne_106 : 0 < G := by nlinarith [Real.pi_pos]
  have hV := (H.valuation_extension_le hh.le hs hR hd).trans hG
  have key := (comparison_family_bound (s := s) k₀ hY hg hne_106 hh hR hd).iterate (sq_nonneg _) hne_106 (n + 1) ((Y.fg_adjoin_and_is_transcendence_basis J).homogeneous_span_bound_of_nullstellensatz K)
  have hcard : (Fintype.card (Fin (n + 1)) : ℝ) = n + 1 := by simp
  have low : Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤
      (weighted_product_bound_2 (Fin (n + 1)) (relation_height_data H K)).ex F h s G := by
    rw [product_exponential_factor F _ hne_106 hh.le, hcard]
    exact mul_le_mul_of_nonneg_left (exponential_cardinality_lower_bound_1 F hne_106 (hh.le.trans hs)) (Real.exp_pos _).le
  have hD := span_exponential_bound (K := K) F (Y.fg_adjoin_and_is_transcendence_basis J) hne_106 hs
  have hp := span_exponential_bound (K := K) F (field_range_le_of_ratios_generate H k₀ g) hne_106 hs
  rw [exists_cone_preimage F k₀ g hne_106] at hp
  have hX := (ex_add_le F (Y.fg_adjoin_and_is_transcendence_basis J) ((field_range_le_of_ratios_generate H k₀ g).homogeneous_span_bound_of_nullstellensatz K) hne_106 hV).trans (add_le_add le_rfl hp)
  have hC := mul_le_mul_of_nonneg_left hX (Real.exp_pos (h * Real.log (n + 1) / G)).le
  rw [← hcard, ← product_exponential_factor F _ hne_106 hh.le, hcard] at hC
  refine low.trans ((((transfer_of_based_comparison _ _).ex_le_exp_mul F hne_106).trans ((transfer_of_based_comparison _ _).ex_le_exp_mul F hne_106)).trans (key.trans ?_))
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sq_nonneg _) _)
  refine (ex_add_le F _ _ hne_106 hV).trans ((add_le_add (ex_add_le F _ _ hne_106 hV) le_rfl).trans ?_)
  linarith

end Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1.WeightedIrreducibilityBounds
