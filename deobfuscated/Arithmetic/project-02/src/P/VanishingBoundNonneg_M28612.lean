import P.Core_M30414

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Val

open Module IntermediateFieldIndependence_2 IntermediateField Polynomial
open scoped NNReal Classical

namespace ValuationFieldExtension_1

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem vanishing_bound_nonneg (hP : valuation_extension_compatibility_4) (β : Valuation k ℝ≥0) (p : k[X]) (c : k) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ pow_dvd_of_mem_sup_span (hom_100 β) p c ρ := by
  obtain ⟨j, hj⟩ := (hP k β c ρ hρ).exists_strip_exp_power p
  rw [hj]
  exact mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)

end ValuationFieldExtension_1

open ValuationFieldExtension_1 in
theorem weil_of_discs_of_sharp_mordell : absolute_value_restriction_3 := by
  intro hP hS hO hF k K _ _ _ _ X s b hb β N w hN hβ φ hφ c ρ hρ ν hν
  obtain ⟨-, hfd, -, -⟩ := hO k K X s b hb
  have hk : CharZero k := IsCurveFunctionField.field_identity_eq (F := K)
  have hkx : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  have trace_bound_of_entry_bounds := fun i => ((hF k K X s b hb) w φ hφ i).1
  set ψ := φ * exists_real_invertible_intertwiner X b ^ w with hψ
  set G : ℝ := ⨆ i : Fin (finrank_adjoin_le_card_of_galois_labels X), pow_dvd_of_mem_sup_span (hom_100 β) (trdeg_of_independent_coordinate_polynomials X (ψ ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))
  have hne_106 : 0 ≤ G := Real.iSup_nonneg fun i => Real.rpow_nonneg (vanishing_bound_nonneg hP β _ c hρ) _
  have com_102 : ∀ p : k[X],
      (ν (algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) p)) : ℝ) = pow_dvd_of_mem_sup_span (hom_100 β) p c ρ := by
    intro p
    rw [← Polynomial.aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    exact hν p
  have hle : ν ψ ≤ G.toNNReal := by
    refine hS k⟮X.x⟯ K ℝ≥0 ν ψ _ N hN ?_ ?_
    · have h1 := hν (C (N.factorial : k))
      rw [aeval_C, (hP k β c ρ hρ).const, map_natCast] at h1
      have h2 : (β (N.factorial : k) : ℝ) = 1 := by exact_mod_cast hβ
      exact_mod_cast h1.trans h2
    · intro i hi
      rw [← trace_bound_of_entry_bounds (i + 1)]
      rw [← NNReal.coe_le_coe, NNReal.coe_pow, com_102, Real.coe_toNNReal _ hne_106]
      have hg := vanishing_bound_nonneg hP β (trdeg_of_independent_coordinate_polynomials X (ψ ^ (i + 1))) c hρ
      have hi' : pow_dvd_of_mem_sup_span (hom_100 β) (trdeg_of_independent_coordinate_polynomials X (ψ ^ (i + 1))) c ρ ^ (1 / (i + 1 : ℝ)) ≤ G :=
        le_ciSup (f := fun j : Fin (finrank_adjoin_le_card_of_galois_labels X) =>
          pow_dvd_of_mem_sup_span (hom_100 β) (trdeg_of_independent_coordinate_polynomials X (ψ ^ (j.1 + 1))) c ρ ^ (1 / (j.1 + 1 : ℝ))) (Finite.bddAbove_range _) ⟨i, hi⟩
      calc pow_dvd_of_mem_sup_span (hom_100 β) (trdeg_of_independent_coordinate_polynomials X (ψ ^ (i + 1))) c ρ
          = (pow_dvd_of_mem_sup_span (hom_100 β) (trdeg_of_independent_coordinate_polynomials X (ψ ^ (i + 1))) c ρ ^ (1 / (i + 1 : ℝ))) ^ (i + 1) := by
            rw [one_div, show (i + 1 : ℝ) = ((i + 1 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_inv_natCast_pow hg (Nat.succ_ne_zero i)]
        _ ≤ G ^ (i + 1) := pow_le_pow_left₀ (Real.rpow_nonneg hg _) hi' _
  have coefficient_linear_map_3 : ∀ j, (ν (X.x - algebraMap k K (b j)) : ℝ) = max ρ (β (c - b j)) := by
    intro j
    have h1 := hν (Polynomial.X - C (b j))
    rwa [map_sub, aeval_X, aeval_C, (hP k β c ρ hρ).lin] at h1
  have h_lt_117 : 0 < ∏ j, max ρ (β (c - b j) : ℝ) :=
    Finset.prod_pos fun j _ => lt_of_lt_of_le hρ (le_max_left _ _)
  have h_loc_3471 : (ν φ : ℝ) * (∏ j, max ρ (β (c - b j) : ℝ)) ^ w ≤ G := by
    have h1 : (ν ψ : ℝ) ≤ G := by
      have h2 := NNReal.coe_le_coe.mpr hle
      rwa [Real.coe_toNNReal _ hne_106] at h2
    rw [hψ, map_mul, map_pow, exists_real_invertible_intertwiner, map_prod, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_prod] at h1
    simpa only [coefficient_linear_map_3] using h1
  show (ν φ : ℝ) * ρ ^ w ≤ G * (ρ / ∏ j, max ρ (β (c - b j) : ℝ)) ^ w
  calc (ν φ : ℝ) * ρ ^ w
      = ((ν φ : ℝ) * (∏ j, max ρ (β (c - b j) : ℝ)) ^ w) * (ρ / ∏ j, max ρ (β (c - b j) : ℝ)) ^ w := by
        rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero _ h_lt_117.ne')]
    _ ≤ G * (ρ / ∏ j, max ρ (β (c - b j) : ℝ)) ^ w :=
        mul_le_mul_of_nonneg_right h_loc_3471 (pow_nonneg (div_nonneg hρ.le h_lt_117.le) _)

end w_arith.ValuedFieldExtensions_5.Val
