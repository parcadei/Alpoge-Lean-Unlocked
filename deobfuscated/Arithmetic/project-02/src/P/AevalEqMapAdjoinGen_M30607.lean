import P.Core_M30414

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Val

open Module IntermediateFieldIndependence_2 IntermediateField Polynomial
open scoped NNReal Classical

namespace IntermediateFieldAdjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aeval_eq_map_adjoin_gen (x : K) (p : k[X]) :
    aeval x p = algebraMap k⟮x⟯ K (aeval (AdjoinSimple.gen k x) p) := by
  rw [← Polynomial.aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem root_le_of_le_power {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) (h : g ≤ t ^ (n + 1)) :
    g ^ (1 / (n + 1 : ℝ)) ≤ t := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc g ^ (1 / (n + 1 : ℝ)) ≤ (t ^ (n + 1)) ^ (1 / (n + 1 : ℝ)) :=
        Real.rpow_le_rpow hg h (by positivity)
    _ = t := by
        rw [one_div, show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
        exact Real.pow_rpow_inv_natCast ht (by omega)

end IntermediateFieldAdjoin

open IntermediateFieldAdjoin in
theorem valuation_absolute_value_criterion_1 : vanishing_bound_valuation_extension_condition := by
  intro hP hD hT hO hF k K _ _ _ _ X s b hb β w φ hφ c ρ hρ
  obtain ⟨trace_bound_of_entry_bounds, hfin, -⟩ := hO k K X s b hb
  have : CharZero k := IsCurveFunctionField.field_identity_eq (k := k) (F := K)
  have : FiniteDimensional k⟮X.x⟯ K := hfin
  have : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  obtain ⟨finset_spec, h_lt_557⟩ := (hD k K β X.x c).1 ρ hρ trace_bound_of_entry_bounds inferInstance
  obtain ⟨ν, h_loc_981, h_loc_24643⟩ := hT k⟮X.x⟯ K finset_spec (φ * exists_real_invertible_intertwiner X b ^ w)
  have h_le_7493 : PowerSeriesFrobeniusLift β X.x c ρ ν := by
    intro p
    rw [← h_lt_557 p, aeval_eq_map_adjoin_gen, h_loc_981]
  refine ⟨ν, h_le_7493, ?_⟩
  have hpos : ∀ j, 0 < max ρ (hom_100 β (c - b j)) := fun j => lt_of_lt_of_le hρ (le_max_left _ _)
  have h_lt_117 : 0 < ∏ j, max ρ (hom_100 β (c - b j)) := Finset.prod_pos fun j _ => hpos j
  have h_loc_11417 : (ν (exists_real_invertible_intertwiner X b) : ℝ) = ∏ j, max ρ (hom_100 β (c - b j)) := by
    unfold exists_real_invertible_intertwiner
    rw [map_prod, NNReal.coe_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 := h_le_7493 (Polynomial.X - C (b j))
    simp only [map_sub, aeval_X, aeval_C] at h1
    rw [h1, (hP k β c ρ hρ).lin (b j)]
  have hsup : (⨆ i : Fin (finrank_adjoin_le_card_of_galois_labels X), pow_dvd_of_mem_sup_span (hom_100 β) (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ (i.1 + 1))) c ρ ^
      (1 / (i.1 + 1 : ℝ))) ≤ ν (φ * exists_real_invertible_intertwiner X b ^ w) := by
    refine Real.iSup_le (fun i => ?_) (NNReal.coe_nonneg _)
    have htrace := (hF k K X s b hb w φ hφ (i.1 + 1)).1
    have hg : pow_dvd_of_mem_sup_span (hom_100 β) (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ (i.1 + 1))) c ρ =
        finset_spec (algebraMap k⟮X.x⟯ K (Algebra.trace k⟮X.x⟯ K ((φ * exists_real_invertible_intertwiner X b ^ w) ^ (i.1 + 1)))) := by
      rw [← h_lt_557, aeval_eq_map_adjoin_gen]
      unfold frame_function_condition at htrace
      rw [htrace]
    refine root_le_of_le_power (by rw [hg]; exact NNReal.coe_nonneg _) (NNReal.coe_nonneg _) i.1 ?_
    rw [hg, ← NNReal.coe_pow]
    exact_mod_cast h_loc_24643 (i.1 + 1)
  have hψ : (ν (φ * exists_real_invertible_intertwiner X b ^ w) : ℝ) = ν φ * (∏ j, max ρ (hom_100 β (c - b j))) ^ w := by
    rw [map_mul, map_pow, NNReal.coe_mul, NNReal.coe_pow, h_loc_11417]
  unfold integral_and_residue_independent
  calc _ ≤ (ν (φ * exists_real_invertible_intertwiner X b ^ w) : ℝ) * (ρ / ∏ j, max ρ (hom_100 β (c - b j))) ^ w :=
        mul_le_mul_of_nonneg_right hsup (by positivity)
    _ = ν φ * ρ ^ w := by
        rw [hψ, div_pow, mul_assoc, mul_div_assoc', mul_comm (_ ^ w) (ρ ^ w), mul_div_assoc,
          div_self (pow_ne_zero _ h_lt_117.ne'), mul_one]

end w_arith.ValuedFieldExtensions_5.Val
