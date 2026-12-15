import P.NumberFieldCoordinateConditions_M09847

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 Polynomial Val
open scoped NNReal Classical

theorem arithmetic_polynomial_estimate_9 : polynomial_height_of_modulus_approximation := by
  intro T h1 h2 h3 K _ _ _ X s b hb v N m wed_100 hN φ hφ hL Q hQ ρ hρ hd
  obtain ⟨β, hβ⟩ := T.valuation_compatibility_16 base_field v fun n => wed_100.apply_natCast_le_one (by simp) (by simp)
  obtain ⟨-, e, e0, e1, e2⟩ := h2 K X s b hb m φ hφ Q hQ (by
    rintro ⟨j, hj⟩
    simpa [hj, hρ.not_ge] using hd j)
  obtain ⟨μ, m1, dot_product_singleton_words⟩ := T.valuation_condition_5 base_field K X s b hb β m φ hφ (Q.val X.x) ρ hρ
  obtain ⟨l1, -, exists_square_decomposition_of_quartic⟩ := h3 K X s b hb v β N hβ hN _ ρ hρ μ m1
  have exi_119 := (exists_square_decomposition_of_quartic m φ).1 (hL _ l1)
  rw [integral_and_residue_independent] at dot_product_singleton_words
  obtain ⟨t, ht⟩ : ∃ t, t = ⨆ i : Fin (finrank_adjoin_le_card_of_galois_labels X),
    pow_dvd_of_mem_sup_span (hom_100 β) (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ m) ^ (i.1 + 1))) (Q.val X.x) ρ ^ (1 / (i.1 + 1 : ℝ)) := ⟨_, rfl⟩
  have symmetric_shear_conjugation : ∀ p, v (p.eval (Q.val X.x)) ≤ pow_dvd_of_mem_sup_span (hom_100 β) p (Q.val X.x) ρ := fun p => by
    simpa [hβ] using (T.poly base_field β _ ρ hρ).coeff p 0
  have t0 : 0 ≤ t := ht ▸ Real.iSup_nonneg fun i => Real.rpow_nonneg ((v.nonneg _).trans (symmetric_shear_conjugation _)) _
  have k := (h1 v e (fun i => (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ m) ^ i)).eval (Q.val X.x)) _ _ t t0 e0 e1 e2 fun i hi => by
    have := (le_ciSup (Finite.bddAbove_range _) (⟨i, hi⟩ : Fin (finrank_adjoin_le_card_of_galois_labels X))).trans ht.ge
    rw [one_div, Real.rpow_inv_le_iff_of_pos ((v.nonneg _).trans (symmetric_shear_conjugation _)) t0 (by positivity)] at this
    exact (symmetric_shear_conjugation _).trans (mod_cast this)).2 wed_100
  obtain ⟨j, hj⟩ := Nat.factorial_dvd_factorial hN
  have shifted_commutator_sandwich_eq_zero : v N.factorial ≤ v (finrank_adjoin_le_card_of_galois_labels X).factorial := by
    rw [hj, Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) (wed_100.apply_natCast_le_one (by simp) (by simp))
  have p1 : ∏ j, max ρ (hom_100 β (Q.val X.x - b j)) = v (∏ j, (Q.val X.x - b j)) := by
    rw [map_prod, ← hβ]
    exact Finset.prod_congr rfl fun j _ => max_eq_right (hd j)
  have p0 : 0 < v (∏ j, (Q.val X.x - b j)) := p1 ▸ Finset.prod_pos fun j _ => lt_max_of_lt_left hρ
  rw [← ht, p1] at dot_product_singleton_words
  rw [map_mul, map_pow] at k
  rw [pow_succ, mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ dot_product_singleton_words) (by positivity)) exi_119
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right shifted_commutator_sandwich_eq_zero (by positivity)).trans k)
    (by positivity))
  rw [div_pow]
  field_simp

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
