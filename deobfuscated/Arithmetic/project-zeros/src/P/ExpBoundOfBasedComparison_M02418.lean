module

public import P.HalfSupportIntegralDiff_M55600
public import P.FieldRangeLeOfRatiosGenerate_M66197

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1.WeightedIrreducibilityBounds
variable {H : FinitelyIndexedTypes} {K : Type} [Fintype K] {F : Flat} {h s G R c : ℝ}

private def exists_equivariant_coordinate_algebra {α β γ : Type} : α ⊕ β ⊕ γ → β ⊕ α ⊕ γ
  | .inl a => .inr (.inl a) | .inr (.inl b) => .inl b | .inr (.inr c) => .inr (.inr c)

omit [Fintype K] in
theorem comparison_add_swap (A B C : WeightedIrreducibilityBounds H K) : (A ⊞ B ⊞ C).BasedComparisonFamily (B ⊞ A ⊞ C) := by
  refine BasedComparisonFamily.based_comparison_of_weight_le exists_equivariant_coordinate_algebra exists_equivariant_coordinate_algebra ?_ ?_ <;> rintro (_ | _ | _) <;> (try rintro (_ | _ | _)) <;>
    first | rfl | exact le_rfl

theorem Le.iterate {A B C : WeightedIrreducibilityBounds H K} (h₁ : Le F h s G c (A ⊞ C) (B ⊞ C)) (hc : 0 ≤ c)
    (hG : 0 < G) (n : ℕ) :
    Le F h s G (c ^ n) (weighted_product_bound_2 (Fin n) A ⊞ C) (weighted_product_bound_2 (Fin n) B ⊞ C) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ((BasedComparisonFamily.based_comparison_of_weight_le (A := weighted_product_bound_2 (Fin 0) A) (B := weighted_product_bound_2 (Fin 0) B) (fun a => a.1.elim0)
      (fun b => b.1.elim0) (fun a => a.1.elim0) fun a => a.1.elim0).leading_term_add_of_vanish C).le hG
  | succ n ih =>
    have hn := pow_nonneg hc n
    have hm : 0 ≤ c ^ n * c := mul_nonneg hn hc
    have e := finSuccEquiv n
    have L := ((ih.comparison_add_left A hn hG).comparison_trans_of_based_1 (comparison_add_swap _ _ _) hn hG).trans
      (h₁.comparison_add_left (weighted_product_bound_2 (Fin n) B) hc hG) hn
    rw [pow_succ]
    refine ((product_comparison_of_injective A e e.injective).leading_term_add_of_vanish C).comparison_trans_of_based
      (((option_product_comparison A).leading_term_add_of_vanish C).comparison_trans_of_based ((sum_assoc_comparison _ _ _).comparison_trans_of_based ?_ hG) hG) hG
    exact (((L.comparison_trans_of_based_1 (comparison_add_swap _ _ _) hm hG).comparison_trans_of_based_1 (comparison_add_assoc _ _ _) hm hG).comparison_trans_of_based_1
      ((comparison_option_product (J := Fin n) B).leading_term_add_of_vanish C) hm hG).comparison_trans_of_based_1
      ((product_comparison_of_injective B e.symm e.symm.injective).leading_term_add_of_vanish C) hm hG

variable [Nonempty K] {Y : WeightedIrreducibilityBounds H K} {ι : Type} [Fintype ι] {J : ι → Y.O} {g : ℝ}

theorem comparison_family_bound (k₀ : K) (hY : (relation_height_data H K).BasedComparisonFamily Y)
    (hg : Y.ex F h h h ≤ (Y.fg_adjoin_and_is_transcendence_basis J).ex F h h h + Real.exp (g / h))
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (weighted_product_le_of_bounds R G ^ 2) (relation_height_data H K ⊞ (Y.fg_adjoin_and_is_transcendence_basis J).homogeneous_span_bound_of_nullstellensatz K)
      ((Y.fg_adjoin_and_is_transcendence_basis J ⊞ (field_range_le_of_ratios_generate H k₀ g).homogeneous_span_bound_of_nullstellensatz K) ⊞ (Y.fg_adjoin_and_is_transcendence_basis J).homogeneous_span_bound_of_nullstellensatz K) := by
  have hP : (Y.finite_variable_family_of_weighted_bounds h h).T ≠ 0 := fun h0 => by
    obtain ⟨P, Q, hT, -⟩ := hY
    have h1 : ∀ a b, Y.T a b k₀ H.blank = 0 := fun a b =>
      congrFun h0 (MarkedLabel.assemble_indexed_family a b k₀ H.blank)
    simpa [relation_height_data, h1] using hT k₀ () k₀ H.blank
  have wed_100 : Y.ex F h h h ≤ (Y.fg_adjoin_and_is_transcendence_basis J ⊞ field_range_le_of_ratios_generate H k₀ g).ex F h h h := by
    have := add_ex_le F (s := h) (Y.fg_adjoin_and_is_transcendence_basis J) (field_range_le_of_ratios_generate H k₀ g) hh le_rfl
    rw [exists_cone_preimage F k₀ g hh] at this
    linarith
  have hp : (0 : ℝ) ≤ 1 * weighted_product_le_of_bounds R G ^ 2 := by positivity
  rw [← one_mul (weighted_product_le_of_bounds R G ^ 2)]
  exact (hY.leading_term_add_of_vanish _).comparison_trans_of_based ((((((frobenius_scaling_of_pow_mem_subring Y J hG).trans
    ((homogeneous_span_comparison F hP wed_100 hG hh hR hd).leading_term_add_of_vanish (Y.fg_adjoin_and_is_transcendence_basis J) (sq_nonneg _)
    hG) zero_le_one).comparison_trans_of_based_1 ((homogeneous_span_add _ _).leading_term_add_of_vanish _) hp hG).comparison_trans_of_based_1 (weighted_sum_commutes_up_to_comparison _ _) hp
    hG).comparison_trans_of_based_1 (comparison_add_swap _ _ _) hp hG).comparison_trans_of_based_1 (weighted_sum_commutes_up_to_comparison _ _) hp hG) hG

theorem exp_bound_of_based_comparison (hY : (relation_height_data H K).BasedComparisonFamily Y)
    (hg : Y.ex F h h h ≤ (Y.fg_adjoin_and_is_transcendence_basis J).ex F h h h + Real.exp (g / h))
    (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) (hG : s + Real.pi * R ≤ G)
    (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤
      (weighted_product_le_of_bounds R G ^ 2) ^ (n + 1) *
      (Real.exp (h * Real.log (n + 1) / G) *
        ((Y.fg_adjoin_and_is_transcendence_basis J).ex F h s G +
          Real.exp (g / G) * Real.exp ((s - h) * Real.log (Fintype.card K) / G)) +
        2 * ((Y.fg_adjoin_and_is_transcendence_basis J).ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G))) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have hne_106 : 0 < G := by linarith [mul_nonneg Real.pi_pos.le hR]
  have hV := (H.valuation_extension_le hh.le hs hR hd).trans hG
  set D := (Y.fg_adjoin_and_is_transcendence_basis J).homogeneous_span_bound_of_nullstellensatz K
  have L := (comparison_family_bound (s := s) k₀ hY hg hne_106 hh hR hd).iterate (sq_nonneg _) hne_106 (n + 1) D
  have c0 := product_exponential_factor F (relation_height_data H K) (J := Fin (n + 1)) (s := s) hne_106 hh.le
  set cp := weighted_product_bound_2 (Fin (n + 1)) (Y.fg_adjoin_and_is_transcendence_basis J ⊞ (field_range_le_of_ratios_generate H k₀ g).homogeneous_span_bound_of_nullstellensatz K)
  have c1 := product_exponential_factor F (Y.fg_adjoin_and_is_transcendence_basis J ⊞ (field_range_le_of_ratios_generate H k₀ g).homogeneous_span_bound_of_nullstellensatz K) (J := Fin (n + 1)) (s := s) hne_106 hh.le
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at c0 c1
  have eval_zero_combination_eq_sq := span_exponential_bound F (K := K) (field_range_le_of_ratios_generate H k₀ g) hne_106 hs
  rw [exists_cone_preimage F k₀ g hne_106] at eval_zero_combination_eq_sq
  have spe_100 := mul_le_mul_of_nonneg_left
    ((ex_add_le F (Y.fg_adjoin_and_is_transcendence_basis J) _ hne_106 hV).trans (add_le_add le_rfl eval_zero_combination_eq_sq))
    (Real.exp_pos (h * Real.log (n + 1) / G)).le
  calc _ ≤ (weighted_product_bound_2 (Fin (n + 1)) (relation_height_data H K)).ex F h s G := by
          rw [c0]
          exact mul_le_mul_of_nonneg_left (exponential_cardinality_lower_bound_1 F hne_106 (hh.le.trans hs)) (by positivity)
    _ ≤ ((weighted_product_bound_2 (Fin (n + 1)) (relation_height_data H K) ⊞ D) ⊞ D).ex F h s G :=
          ((transfer_of_based_comparison _ D).ex_le_exp_mul F hne_106).trans ((transfer_of_based_comparison _ D).ex_le_exp_mul F hne_106)
    _ ≤ _ := L
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
          linarith [ex_add_le F (cp ⊞ D) D hne_106 hV, ex_add_le F cp D hne_106 hV,
            span_exponential_bound F (K := K) (Y.fg_adjoin_and_is_transcendence_basis J) hne_106 hs]) (pow_nonneg (sq_nonneg _) _)

end Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1.WeightedIrreducibilityBounds
