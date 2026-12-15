import P.FgAdjoinAndIsTranscendenceBasis_M69477

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Inter

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem matrix_subfield_estimate : valuation_extension_comparison_1 := by
  intro k hF hA hN hG hR hI hV L Ω F _ _ _ _ _ _ t ht ι _ s hs0 Φ σ₀ hs h_ne_zero_819 hd
  have hC := k.has_100
  have h := k.valuation_matrix_of_block_normal_form ht
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := hG L Ω F t ht ι s hs0 Φ ∅ hs
  obtain ⟨l, l1, -, exists_square_decomposition_of_quartic⟩ := hR L Ω F t ht ι s hs0 Z map_zeta_ratio_inv_action
  have hσ := (determinant_product_equations_of_fintype l l1).1
  have h1 := fun b => (hA L Ω F t ht ι s hs0 b).1 l
  generalize filtered_span_power_bound Ω s l = σ at hσ exists_square_decomposition_of_quartic h1
  rw [(hI L Ω F t ht ι s hs0 ι s Φ Φ σ₀ σ hs hs hs hs h_ne_zero_819).2 hσ]
  have p := (((hF L Ω F t ht ι s hs0).2.2.2.1 σ hσ.1).2).1 hσ.2.1
  have hz : ∀ y ∈ (homogeneous_pullback_vanishing Ω s σ).support, homogeneous_pullback_vanishing Ω s σ y = 1 := fun y hy => by
    have h2 := Finsupp.mem_support_iff.1 hy
    have h3 := exists_square_decomposition_of_quartic y
    have h4 : (0 : ℤ) ≤ _ := p y
    omega
  have e1 : ∑ y ∈ (homogeneous_pullback_vanishing Ω s σ).support, Finsupp.single y 1 = homogeneous_pullback_vanishing Ω s σ :=
    (Finset.sum_congr rfl fun y hy => by rw [hz y hy]).trans (Finsupp.sum_single _)
  have h0 : ∀ b : AbsoluteValueExtensionPoint L t, valuation_at_level s 1 b.1 σ ≠ 0 := fun b => by
    obtain ⟨c, c1, c2, -⟩ := (((hA L Ω F t ht ι s hs0 b).2 1).2 σ (by simpa using hσ.2.1)).1 hσ.1
    exact c2 ▸ (map_ne_zero _).2 c1
  have hm := polynomial_size_valuation_family k hN ht hs0 hσ.1 hσ.2.1
  have wed_100 := (weighted_extension_bound.exists_bounded_local_ideal_expansion h).le h hm fun b => multiplier_one ▸ fin_104 (pos_iff_ne_zero.2 (h0 b)) (h1 b)
  have step : ∀ n : ℕ, weighted_subspace_height (fun b : AbsoluteValueExtensionPoint L t => valuation_at_level s (n + 1) b.1) (galois_double_theta_translate Ω ((n + 1) • exists_linear_derivation_matrix Ω s)) ≤
      weighted_subspace_height (fun b : AbsoluteValueExtensionPoint L t => valuation_at_level s n b.1) (galois_double_theta_translate Ω (n • exists_linear_derivation_matrix Ω s)) + (n + 1) * exists_exponential_counting_parameters L t s s σ := fun n => by
    have a1 := hV L Ω F t ht ι s hs0 (n + 1) (homogeneous_pullback_vanishing Ω s σ).support
    rw [e1] at a1
    have hi : ∀ φ, σ * φ ∈ galois_double_theta_translate Ω ((n + 1) • exists_linear_derivation_matrix Ω s - homogeneous_pullback_vanishing Ω s σ) ↔ φ ∈ galois_double_theta_translate Ω (n • exists_linear_derivation_matrix Ω s) := fun φ => by
      rcases eq_or_ne φ 0 with rfl | hφ
      · simp
      rw [hC.algebraic_extension_condition_1, hC.algebraic_extension_condition_1]
      refine forall_congr' fun x => ?_
      rw [x.filtration_iff_le_valuation hφ, x.filtration_iff_le_valuation (mul_ne_zero hσ.1 hφ), hC.intermediate_field_polynomial_condition_holds_6 Ω F x _ _ hσ.1 hφ, succ_nsmul, homogeneous_pullback_vanishing,
        Finsupp.sub_apply, Finsupp.add_apply, Finsupp.add_apply, holomorphic_order_eq_valuation_exponent hC.algebraic_relation hσ.1]
      omega
    have hW : (galois_double_theta_translate Ω ((n + 1) • exists_linear_derivation_matrix Ω s - homogeneous_pullback_vanishing Ω s σ)).map (LinearMap.mulLeft Ω σ⁻¹) = galois_double_theta_translate Ω (n • exists_linear_derivation_matrix Ω s) := by
      ext φ
      refine ⟨?_, fun hφ => ⟨_, (hi φ).2 hφ, by simp [hσ.1]⟩⟩
      rintro ⟨v, wed_100, rfl⟩
      exact (hi _).1 (by simpa [hσ.1] using wed_100)
    have hD := k.valuation_group_data.degree L Ω t ht F F F
    have valuation_test_element := hD.sub _ _ _ (hN L Ω F t ht ι s hs0 (n + 1)) (theta_translate_mono hC.algebraic_extension_condition_1 (sub_le_self _ p))
    have a2 := hD.map_le _ (fun b : AbsoluteValueExtensionPoint L t => valuation_at_level s n b.1) (LinearMap.mulLeft Ω σ⁻¹) _
      (fun b => (valuation_at_level s 1 b.1 σ)⁻¹) valuation_test_element (hW ▸ hN L Ω F t ht ι s hs0 n)
      (fun b => pos_iff_ne_zero.2 (inv_ne_zero (h0 b))) (by simpa only [val_102] using (hm.exi_106 h).1) fun b v wed_100 => by
        have := (((hA L Ω F t ht ι s hs0 b).2 n).2 _ (hW ▸ Submodule.mem_map_of_mem wed_100)).2.2 Φ σ hs hσ
        rw [LinearMap.mulLeft_apply, mul_inv_cancel_left₀ hσ.1] at this
        rw [this, inv_mul_cancel_left₀ (h0 b), LinearMap.mulLeft_apply]
    rw [hW, LinearMap.ker_eq_bot.2 (mul_right_injective₀ (inv_ne_zero hσ.1)), inf_bot_eq,
      (k.height_subgroup_condition L Ω t ht F _ _ 0 valuation_test_element).1] at a2
    simp only [val_102, (hm.exi_106 h).2] at a2
    have a3 := hC.field_algebra_condition_13 Ω F (n • exists_linear_derivation_matrix Ω s) (by rw [← natCast_zsmul, CartierDivisor.integral_relation_over_fraction_field]; positivity)
    rw [← natCast_zsmul (exists_linear_derivation_matrix Ω s) n, CartierDivisor.integral_relation_over_fraction_field, natCast_zsmul] at a3
    have le_one_sub_inv_mul : (finrank Ω (galois_double_theta_translate Ω (n • exists_linear_derivation_matrix Ω s)) : ℝ) ≤ (n + 1) * (exists_linear_derivation_matrix Ω s).finrank_adjoin_le_card_of_galois_labels := by
      have : (finrank Ω (galois_double_theta_translate Ω (n • exists_linear_derivation_matrix Ω s)) : ℤ) ≤ (n + 1) * (exists_linear_derivation_matrix Ω s).finrank_adjoin_le_card_of_galois_labels := by linarith
      exact_mod_cast this
    have iterate_two_pow_le_ack := mul_le_mul_of_nonneg_right le_one_sub_inv_mul wed_100
    rw [exists_exponential_counting_parameters, Finsupp.sum, Finset.sum_congr rfl (g := fun y => affineHeight_1 L s t y) fun y hy => by simp [hz y hy]]
    push_cast at a1
    linarith
  generalize exists_exponential_counting_parameters L t s s σ = r at step
  have key : ∀ n : ℕ, weighted_subspace_height (fun b : AbsoluteValueExtensionPoint L t => valuation_at_level s n b.1) (galois_double_theta_translate Ω (n • exists_linear_derivation_matrix Ω s)) ≤
      weighted_subspace_height (fun b : AbsoluteValueExtensionPoint L t => valuation_at_level s 0 b.1) (galois_double_theta_translate Ω ((0 : ℕ) • exists_linear_derivation_matrix Ω s)) + n * (n + 1) / 2 * r := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := step n
      push_cast
      linarith
  generalize weighted_subspace_height (fun b : AbsoluteValueExtensionPoint L t => valuation_at_level s 0 b.1) (galois_double_theta_translate Ω ((0 : ℕ) • exists_linear_derivation_matrix Ω s)) = a at key
  refine ⟨|a| + |r|, fun n => (key n).trans ?_⟩
  have := Nat.cast_nonneg (α := ℝ) n
  nlinarith [le_abs_self a, le_abs_self r, abs_nonneg a, abs_nonneg r]

end w_arith.ValuedFieldExtensions_5.Inter
