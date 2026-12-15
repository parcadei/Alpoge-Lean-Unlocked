import P.Core_M30414

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Val

open Module IntermediateFieldIndependence_2 IntermediateField Polynomial
open scoped NNReal Classical

namespace ValuationExtensions_2

theorem valuation_eq_one_of_off_boundary {K : Type} [Field K] (V : ValuationSubring K) {y : K} (hy : y ≠ 0)
    (h1 : y ∈ V) (h2 : y⁻¹ ∈ V) : V.valuation y = 1 := by
  have a := (V.valuation_le_one_iff y).mpr h1
  have c := (V.valuation_le_one_iff y⁻¹).mpr h2
  rw [map_inv₀] at c
  have eva_108 : V.valuation y ≠ 0 := by simpa using hy
  exact le_antisymm a ((inv_le_one₀ (zero_lt_iff.mpr eva_108)).mp c)

theorem homogeneous_valuation_entry_bound {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ}
    (b : Fin s → k) (hb : Function.Injective b) (β : Valuation k ℝ≥0) (w : ℕ) (φ : K)
    (height_comparison_of_auxiliary_hypotheses : first_factor_relation_of_product (hom_100 β) X b w φ ≤ 1) (i j' : Fin s) (hj' : j' ≠ i) (j : Fin (finrank_adjoin_le_card_of_galois_labels X)) :
    pow_dvd_of_mem_sup_span (hom_100 β) (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ (j.1 + 1))) (b i) (β (b i - b j')) ≤
      ((∏ l ∈ Finset.univ.erase i, max (β (b i - b j')) (β (b i - b l)) : ℝ≥0) ^ (w * (j.1 + 1)) : ℝ≥0) := by
  set ρ : ℝ := (β (b i - b j') : ℝ) with hρ
  have h_lt_112 : 0 < ρ := by
    rw [hρ, NNReal.coe_pos, pos_iff_ne_zero, Ne, Valuation.zero_iff, sub_eq_zero]
    exact fun h => hj' (hb h).symm
  set g := pow_dvd_of_mem_sup_span (hom_100 β) (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ (j.1 + 1))) (b i) ρ with hg
  have hg0 : 0 ≤ g := Real.iSup_nonneg fun _ => mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg h_lt_112.le _)
  set M : ℝ := ∏ l ∈ Finset.univ.erase i, max ρ (β (b i - b l)) with hM
  have h_lt_1269 : 0 < M := Finset.prod_pos fun l _ => lt_max_of_lt_left h_lt_112
  have height_bound_prod : ∏ l, max ρ (hom_100 β (b i - b l)) = ρ * M := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [hom_100, sub_self, map_zero, NNReal.coe_zero, max_eq_left h_lt_112.le, hM]
  have hgs : integral_and_residue_independent (hom_100 β) X b w φ (b i) ρ ≤ 1 := by
    refine le_trans ?_ height_comparison_of_auxiliary_hypotheses
    exact le_ciSup (f := fun π : Fin s × Fin s => integral_and_residue_independent (hom_100 β) X b w φ (b π.1) (hom_100 β (b π.1 - b π.2)))
      (Set.finite_range _).bddAbove (i, j')
  have hsup : g ^ (1 / ((j.1 : ℝ) + 1)) ≤
      ⨆ i' : Fin (finrank_adjoin_le_card_of_galois_labels X), pow_dvd_of_mem_sup_span (hom_100 β) (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ (i'.1 + 1))) (b i) ρ ^ (1 / ((i'.1 : ℝ) + 1)) :=
    le_ciSup (f := fun i' : Fin (finrank_adjoin_le_card_of_galois_labels X) =>
      pow_dvd_of_mem_sup_span (hom_100 β) (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ (i'.1 + 1))) (b i) ρ ^ (1 / ((i'.1 : ℝ) + 1)))
      (Set.finite_range _).bddAbove j
  unfold integral_and_residue_independent at hgs
  rw [height_bound_prod, div_mul_cancel_left₀ h_lt_112.ne'] at hgs
  have scaled_root_bound : g ^ (1 / ((j.1 : ℝ) + 1)) ≤ M ^ w := by
    have h := le_trans (mul_le_mul_of_nonneg_right hsup (by positivity)) hgs
    rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)] at h
    exact h
  have h_loc_15441 : ((j.1 + 1 : ℕ) : ℝ)⁻¹ = 1 / ((j.1 : ℝ) + 1) := by push_cast; rw [one_div]
  have key : g = (g ^ (1 / ((j.1 : ℝ) + 1))) ^ (j.1 + 1) := by
    rw [← h_loc_15441, Real.rpow_inv_natCast_pow hg0 (Nat.succ_ne_zero _)]
  rw [key]
  calc (g ^ (1 / ((j.1 : ℝ) + 1))) ^ (j.1 + 1) ≤ (M ^ w) ^ (j.1 + 1) :=
        pow_le_pow_left₀ (by positivity) scaled_root_bound _
    _ = _ := by rw [← pow_mul, hM]; push_cast; rfl

theorem trace_power_specialization {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ}
    (b : Fin s → k) (hx : ∀ c, X.x ≠ algebraMap k K c) (w : ℕ) (φ : K) (i : Fin s) (n : ℕ)
    (trace_bound_of_entry_bounds : frame_function_condition X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ n)) :
    algebraMap k⟮X.x⟯ K (Algebra.trace k⟮X.x⟯ K ((φ * (X.x - algebraMap k K (b i)) ^ w) ^ n)) =
      aeval X.x (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ n)) /
        (∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l))) ^ (w * n) := by
  set Q : k⟮X.x⟯ := ∏ l ∈ Finset.univ.erase i, (AdjoinSimple.gen k X.x - algebraMap k k⟮X.x⟯ (b l))
    with hQ
  have h_ne_zero_467 : algebraMap k⟮X.x⟯ K Q = ∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l)) := by
    simp only [hQ, map_prod, map_sub, AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply]
  have h_ne_zero_718 : (∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ => sub_ne_zero.mpr (hx (b l))
  have hψ : (φ * (X.x - algebraMap k K (b i)) ^ w) ^ n = (Q ^ (w * n))⁻¹ • (φ * exists_real_invertible_intertwiner X b ^ w) ^ n := by
    rw [Algebra.smul_def, map_inv₀, map_pow, h_ne_zero_467, exists_real_invertible_intertwiner,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    generalize ∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l)) = P at h_ne_zero_718 ⊢
    generalize X.x - algebraMap k K (b i) = t
    field_simp
    ring
  rw [hψ, LinearMap.map_smul, smul_eq_mul, map_mul, map_inv₀, map_pow, h_ne_zero_467, ← trace_bound_of_entry_bounds,
    ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, div_eq_inv_mul]

end ValuationExtensions_2

theorem homogeneous_absolute_value_estimate : vanishing_bound_valuation_abs_value_compatibility := by
  intro _ hPow h_loc_5865 formHeight_1 h_loc_22129 k K _ _ _ _ X s b hB β N w V hN h_loc_23878 hV φ hφ height_comparison_of_auxiliary_hypotheses
  have : CharZero k := IsCurveFunctionField.field_identity_eq (F := K)
  obtain ⟨h_loc_5323, hfin, -⟩ := h_loc_5865 k K X s b hB
  have hx : ∀ c, X.x ≠ algebraMap k K c := fun c h => h_loc_5323 (by rw [h]; exact isAlgebraic_algebraMap c)
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => V.valuation (X.x - algebraMap k K (b j)))
    ⟨⟨0, by have := hB.two; omega⟩, Finset.mem_univ _⟩
  refine ⟨i, (V.valuation_le_one_iff _).mp ?_⟩
  have : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  have analytic_extension_condition_14 : V.valuation (N.factorial : K) = 1 := by
    have matrix_comparison_of_local_data : (N.factorial : k) ≠ 0 := fun h => by rw [h, map_zero] at h_loc_23878; exact zero_ne_one h_loc_23878
    rw [← map_natCast (algebraMap k K)]
    refine ValuationExtensions_2.valuation_eq_one_of_off_boundary V ((_root_.map_ne_zero _).mpr matrix_comparison_of_local_data) ((hV _).mpr h_loc_23878.le) ?_
    rw [← map_inv₀, hV, map_inv₀, h_loc_23878, inv_one]
  refine hPow k⟮X.x⟯ K V.ValueGroup V.valuation (φ * (X.x - algebraMap k K (b i)) ^ w) 1 N hN analytic_extension_condition_14 ?_
  intro j hj
  rw [one_pow, V.valuation_le_one_iff]
  obtain ⟨trace_bound_of_entry_bounds, exists_weighted_homogeneous_monic_relation⟩ := formHeight_1 k K X s b hB w φ hφ (j + 1)
  rw [ValuationExtensions_2.trace_power_specialization X b hx w φ i (j + 1) trace_bound_of_entry_bounds]
  refine h_loc_22129 k K β V X.x s (w * (j + 1)) b i _ hV hB.inj hB.two hx ?_
    (fun l => hi l (Finset.mem_univ l)) ?_
  · refine exists_weighted_homogeneous_monic_relation.trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro j' hj'
    exact ValuationExtensions_2.homogeneous_valuation_entry_bound X b hB.inj β w φ height_comparison_of_auxiliary_hypotheses i j' hj' ⟨j, hj⟩

end w_arith.ValuedFieldExtensions_5.Val
