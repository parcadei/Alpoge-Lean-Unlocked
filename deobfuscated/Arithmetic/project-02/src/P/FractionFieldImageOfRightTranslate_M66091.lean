import P.Core_M30414

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Val.ValuedSubfield_1

open w_arith.ValuedFieldExtensions_5 w_arith.ValuedFieldExtensions_5.Val Module IntermediateFieldIndependence_2 IntermediateField Polynomial
open scoped NNReal

variable {k : Type} [Field k]

theorem gauss_norm_prod_linear {β : Valuation k ℝ≥0} {c : k} {ρ : ℝ} (h : TaylorValuationEstimates β c ρ) {s : ℕ}
    (b : Fin s → k) :
    pow_dvd_of_mem_sup_span (hom_100 β) (∏ j, (Polynomial.X - C (b j))) c ρ = ∏ j, max ρ (hom_100 β (c - b j)) := by
  induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
  | empty => simpa using h.const 1
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, h.mul, h.lin, ih]

theorem fraction_field_image_of_right_translate {s : ℕ} (b r : Fin s → k) (c : k) (h : ∑ i, r i = 0) :
    exists_valuation_extension_adjoin b (fun i => r i * (b i - c)) = (Polynomial.X - C c) * exists_valuation_extension_adjoin b r := by
  have key : ∀ i, (Polynomial.X - C c) *
      (C (r i) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (b j))) =
      C (r i) * ∏ j, (Polynomial.X - C (b j)) +
        C (r i * (b i - c)) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (b j)) := by
    intro i
    rw [← Finset.mul_prod_erase Finset.univ (fun j => Polynomial.X - C (b j)) (Finset.mem_univ i)]
    simp only [map_mul, map_sub]
    ring
  rw [exists_valuation_extension_adjoin, exists_valuation_extension_adjoin, Finset.mul_sum]
  simp_rw [key]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,
    show ∑ i, C (r i) = C (∑ i, r i) from (map_sum C _ _).symm,
    h, map_zero, zero_mul, zero_add]

end w_arith.ValuedFieldExtensions_5.Val.ValuedSubfield_1

namespace w_arith.ValuedFieldExtensions_5.Val

open ValuedSubfield_1 Module IntermediateFieldIndependence_2 IntermediateField Polynomial
open scoped NNReal

open scoped Classical in
theorem intermediate_field_absolute_value_comparison : vanishing_bound_abs_value_normalization_condition := by
  intro hPL h_loc_5865 hRS h_mem_1883 h_arg_10252 k K _ _ _ _ X s b hb β η hη c ρ hρ
  have h_loc_14536 := hPL k β c ρ hρ
  obtain ⟨-, -, exists_weighted_homogeneous_monic_relation, -⟩ := h_loc_5865 k K X s b hb
  obtain ⟨hsum, -⟩ := hRS k K X s b hb η hη
  obtain ⟨-, -, trace_bound_of_entry_bounds, -⟩ := h_mem_1883 k K X s b hb η hη
  set r : Fin s → k := fun i => derivation_residue_set X (b i) η with hr
  set P : ℝ := ∏ j, max ρ (hom_100 β (c - b j)) with h_loc_20177
  set G : ℝ := pow_dvd_of_mem_sup_span (hom_100 β) (exists_valuation_extension_adjoin b r) c ρ with hG
  have hP : 0 < P := Finset.prod_pos fun j _ => lt_max_of_lt_left hρ
  have h0 : G * P ≤ ⨆ i : Fin (finrank_adjoin_le_card_of_galois_labels X), pow_dvd_of_mem_sup_span (hom_100 β) (trdeg_of_independent_coordinate_polynomials X ((η * exists_real_invertible_intertwiner X b ^ 2) ^ (i.1 + 1))) c ρ ^
      (1 / (i.1 + 1 : ℝ)) := by
    have := le_ciSup (f := fun i : Fin (finrank_adjoin_le_card_of_galois_labels X) =>
      pow_dvd_of_mem_sup_span (hom_100 β) (trdeg_of_independent_coordinate_polynomials X ((η * exists_real_invertible_intertwiner X b ^ 2) ^ (i.1 + 1))) c ρ ^
      (1 / (i.1 + 1 : ℝ))) (Set.finite_range _).bddAbove ⟨0, exists_weighted_homogeneous_monic_relation⟩
    simp only [Nat.cast_zero, zero_add, div_one, Real.rpow_one, pow_one] at this
    rwa [trace_bound_of_entry_bounds, h_loc_14536.mul, gauss_norm_prod_linear h_loc_14536] at this
  have hgs : G * ρ ^ 2 / P ≤ integral_and_residue_independent (hom_100 β) X b 2 η c ρ := by
    have e : G * ρ ^ 2 / P = G * P * (ρ / P) ^ 2 := by field_simp
    rw [e, integral_and_residue_independent]
    exact mul_le_mul_of_nonneg_right h0 (sq_nonneg _)
  have hM := h_arg_10252 k β s b r c ρ hρ
  constructor
  · calc (β (∑ i with β (b i - c) < ρ, r i) : ℝ) * ρ
        = (β (∑ i with β (b i - c) < ρ, r i) * P) * ρ / P := by field_simp
      _ ≤ (ρ * G) * ρ / P := by
        rw [div_le_div_iff_of_pos_right hP]
        exact mul_le_mul_of_nonneg_right hM hρ.le
      _ = G * ρ ^ 2 / P := by ring
      _ ≤ _ := hgs
  · have hM' := h_arg_10252 k β s b (fun i => r i * (b i - c)) c ρ hρ
    rw [fraction_field_image_of_right_translate b r c hsum, h_loc_14536.mul, h_loc_14536.lin, sub_self, map_zero, NNReal.coe_zero,
      max_eq_left hρ.le] at hM'
    calc (β (∑ i with β (b i - c) < ρ, r i * (b i - c)) : ℝ)
        = (β (∑ i with β (b i - c) < ρ, r i * (b i - c)) * P) / P := by field_simp
      _ ≤ (ρ * (ρ * G)) / P := by
        rw [div_le_div_iff_of_pos_right hP]
        exact hM'
      _ = G * ρ ^ 2 / P := by ring
      _ ≤ _ := hgs

end w_arith.ValuedFieldExtensions_5.Val
