import P.EvalTwoRelationOfAlgebraicCoefficients_M94263

noncomputable section
namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V Module WithZero LaurentSpan
open scoped Classical LaurentSeries

theorem ideal_character_of_graded_span (h : GradedSpanHypotheses) : FiniteSpanBounds.ideal_character_condition := by
  intro K L _ _ _ _ _ _ x u J blo_104 d C hd hC k a ha
  obtain ⟨e1, e2⟩ := h.finite_span_bound_2 K L x u
  have hu := e1.2 ⟨J, blo_104⟩
  have e := fun z => (e2 J blo_104 z).1
  let T : galois_double_theta_translate (k • field_range_le_of_ratios_generate x) →ₗ[K] (Fin k → K) := .pi fun i => eval_two_relation_of_algebraic_coefficients J 1 _ (-i - 1)
  let S : galois_double_theta_translate C →ₗ[K] Dual K (Fin k → K) := ∑ i : Fin k, (eval_two_relation_of_algebraic_coefficients J (d u) C i).smulRight (.proj i)
  have hT : ∀ z i, T z i = (J z).coeff (-i - 1) := fun z i => by simp [T, expansion_eq_div_coeff]
  have hS : ∀ φ b, S φ b = ∑ i, b i * (J (φ / d u)).coeff i := fun φ b => by
    simp [S, expansion_eq_div_coeff, LinearMap.sum_apply, mul_comm]
  have p1 : ∀ z : galois_double_theta_translate (k • field_range_le_of_ratios_generate x), ∀ l < -(k : ℤ), (J z).coeff l = 0 := fun z => (e z k).1 (by simpa using z.2 x)
  have p2 : ∀ φ : galois_double_theta_translate C, ∀ l < 0, (J (φ / d u)).coeff l = 0 := fun φ => by
    simpa using (e _ 0).1 ((gram_form_of_unit_bounds hd hC hu φ 0).2 (by simpa using φ.2 x))
  have shifted_commutator_sandwich_eq_zero : finrank K T.ker ≤ lie_residual_commutes (0 : Isr_100 K L) := finrank_span_le_of_generic_relations _ fun z hz P => by
    rcases eq_or_ne P x with rfl | ne
    · refine (e z 0).2 fun l hl => ?_
      rcases lt_or_ge l (-k) with t | t
      · exact p1 z l t
      · have := (hT z ⟨(-l - 1).toNat, by omega⟩).symm.trans (congrFun hz _)
        rwa [show -(((⟨(-l - 1).toNat, by omega⟩ : Fin k) : ℕ) : ℤ) - 1 = l by simp only; omega] at this
    · simpa [ne] using mem_divisor_space_iff.1 z.2 P
  have mul_106 : finrank K S.ker ≤ lie_residual_commutes (C - k • field_range_le_of_ratios_generate x) := finrank_span_le_of_generic_relations _ fun φ hφ => mem_divisor_space_iff.2 fun P => by
    rcases eq_or_ne P x with rfl | ne
    · have : P.1 φ ≤ exp (C P + -k) := (gram_form_of_unit_bounds hd hC hu φ _).1 <| (e _ _).2 fun l hl => by
        rcases lt_or_ge l 0 with t | t
        · exact p2 φ l t
        · have := (hS φ (Pi.single ⟨l.toNat, by omega⟩ 1)).symm.trans (LinearMap.congr_fun hφ _)
          rw [Finset.sum_eq_single ⟨l.toNat, by omega⟩ (fun j _ hj => by simp [hj]) (by simp)] at this
          simpa [max_eq_left t] using this
      simpa [sub_eq_add_neg] using this
    · simpa [ne] using mem_divisor_space_iff.1 φ.2 P
  have c := hC.iff_exists_bounded_block_data hd
  obtain ⟨z, hz⟩ := dual_pairing_dimension_bound T S (fun z φ => by
    have := h.graded_coefficient_system_1 K L x u J blo_104 d C hd hC (z * φ) fun P ne => by
      simpa [ne] using mem_divisor_space_iff.1 (mul_mem_divisor_space_add z.2 φ.2) P
    rw [mul_div_assoc, map_mul, laurent_product_coefficients k _ _ (p1 z) (p2 φ)] at this
    simpa only [hS, hT] using this) (v := a) (by
      have c1 := c (k • field_range_le_of_ratios_generate x)
      have c2 := c.finrank_adjoin_le_card_of_galois_labels.2
      have curve_point_vanishing_of_fiber_hypotheses : (k • field_range_le_of_ratios_generate x).degree = k := by simp
      rw [lie_residual_zero_eq_one] at shifted_commutator_sandwich_eq_zero
      rw [finrank_fin_fun]
      change _ ≤ lie_residual_commutes (k • field_range_le_of_ratios_generate x) + lie_residual_commutes C
      omega) fun φ => (hS φ a).trans (ha φ φ.2)
  exact ⟨z, z.2, fun i => (hT z i).symm.trans (congrFun hz i)⟩

end w_arith.UniformTestBounds.FiniteSpanBounds
