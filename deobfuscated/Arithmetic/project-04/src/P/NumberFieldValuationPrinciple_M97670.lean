import P.TransferOfSurjectiveReindexing_M53535

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open AbcStatement_1 NumberField w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition

theorem number_field_valuation_principle_2 : auxiliary_sum_condition := by
  intro present exists_finsupp_finite_place_exponents G G' hL exists_bihomogeneous_coordinates values pair regular s n m X b E _ _ z w hs hm hz
  have hG := hL.1
  obtain ⟨r, x, T, h₀, hx, top, hT, extended_function_family⟩ := present.witt_level_evaluation X hs
  have h₁ : s ≤ G^[2] s := hG.le_iterate_of_growth 2 s
  have h₂ : 2 * s + 2 ≤ G^[2] s := linear_le_window_iterate hG s
  have h₃ : G (G^[2] s) ≤ G' s := hL.le (hG.apply_le_iterate_succ le_rfl) (by norm_num)
  obtain ⟨hP, hD⟩ := Mie_100.unit_decomposition_admissible h₀ hx top hT (s := G^[2] s) ⟨extended_function_family.1.trans h₂, fun b => alg_111 h₂ (extended_function_family.2 b)⟩
  have gen : EffectiveHeightBounds.point_complexity_bound (G (G^[2] s)) (x ∘ T) (⟨z.A, z.φ⟩ : FieldValuedPoint X.K E) := fun f hf =>
    hz f (alg_111 h₃ (hT ▸ hf))
  have val := (values (G^[2] s) n X E z (hs.2.1.trans h₁) fun f hf => hz f (alg_111 h₃ hf)).2.1 b
  have inv : Alg_102 s X.τ b → Alg_102 (G^[2] s) (x ∘ T) b⁻¹ := fun hb => hT ▸ alg_111
    (hG.up (i := 1) le_rfl (by norm_num)) (exists_bihomogeneous_coordinates.1 ⟨X.K, Fin n, X.τ, X.basis.1⟩ s b b hb hb).2.2.2.1
  have le : ∀ (O : ValuationSubring X.K) u, b ≠ 0 → X.Le O m b u → 1 ≤ O.valuation (b⁻¹ * derivation_height X.D u ^ m) :=
    fun O u hb h => by
      rwa [← div_eq_inv_mul, map_div₀, map_pow, one_le_div₀ (zero_lt_iff.2 ((map_ne_zero _).2 hb))]
  obtain ⟨norm, bound, -⟩ := exists_finsupp_finite_place_exponents E
  have mono : Real.log (w.bound (counting_profile_condition_factorial (G (G^[2] s)))) ≤ Real.log (w.bound (counting_profile_condition_factorial (G' s))) := by
    obtain ⟨c, hc⟩ : counting_profile_condition_factorial (G (G^[2] s)) ∣ counting_profile_condition_factorial (G' s) := PNat.dvd_iff.2 (Nat.factorial_dvd_factorial h₃)
    have a := (bound w (counting_profile_condition_factorial (G (G^[2] s))) c).1
    rw [hc, (bound w _ c).2.1]
    exact Real.log_le_log (zero_lt_one.trans_le a) (le_mul_of_one_le_right (zero_le_one.trans a) (bound w c c).1)
  refine ⟨fun ⟨hb, hsize, k, t, ht, hw, exh_100⟩ => ?_, fun ⟨hb, hsize, k, t, ht, hw, hreg⟩ => ?_⟩ <;>
    obtain ⟨wed_100, hinv⟩ := val hb (alg_111 h₁ hsize)
  · obtain ⟨u, i, hu, blo_104, h⟩ := pair _ (X.unit_torsion_decomposition x h₀ hx top) T k 1 m t (fun _ => b⁻¹) hP hD (ht.1.trans h₁) (by omega)
      (hm.trans h₁) (fun j => hT ▸ alg_111 h₁ (ht.2 j)) (fun _ => inv hsize) ⟨0, inv_ne_zero hb⟩
      (fun O hO h_loc_20009 => (exh_100 O hO h_loc_20009).imp fun u hu => ⟨0, by rw [Mie_100.jacobian_eq_derivation_height]; exact le O u hb hu⟩)
      E ⟨z.A, z.φ⟩ w gen fun j => by simpa only [algebraic_root_basis_bound, dist_term_neg_sq, transfer_of_surjective_reindexing] using (hw j).trans (bound w _ 1).1
    simp only [Mie_100.jacobian_eq_derivation_height, algebraic_root_basis_bound, dist_term_neg_sq, transfer_of_surjective_reindexing, factorial_growth_bound_eq] at blo_104 h
    refine ⟨u, ⟨fun l => alg_111 h₃ (hT ▸ hu l), blo_104⟩, ?_⟩
    have hpos : 0 < w.norm (z.val b) := (norm w _ 0).2.2.1.lt_of_ne' (mt (norm w _ 0).2.2.2.1.1 wed_100)
    rw [hinv, (norm w _ 0).2.1, mul_left_comm, ← div_eq_inv_mul, one_le_div hpos] at h
    have eva_108 := (hpos.trans_le h).ne'
    have hl := Real.log_le_log hpos h
    rw [Real.log_mul (left_ne_zero_of_mul eva_108) (right_ne_zero_of_mul eva_108), Real.log_pow] at hl
    have hc : w.local_height_1 (z.val ∘ u) ≤ w.log_residue_norm := by
      unfold Place_1.local_height_1
      split_ifs
      exacts [le_rfl, (bound w 1 1).2.2.1]
    have := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    unfold Mie_100.place_vector_norm
    linarith
  · obtain ⟨u, hu, h⟩ := regular _ (X.unit_torsion_decomposition x h₀ hx top) T m k t b⁻¹ ⟨hP, hD, ht.1.trans h₁, hm.trans h₁,
      fun j => hT ▸ alg_111 h₁ (ht.2 j), inv hsize, inv_ne_zero hb, fun O hO h_loc_20009 => (hreg O hO h_loc_20009).imp
        fun u hu => ⟨hu.1, by rw [Mie_100.jacobian_eq_derivation_height]; exact le O u hb hu.2⟩⟩ E ⟨z.A, z.φ⟩ w gen
      fun j => by simpa only [algebraic_root_basis_bound, transfer_of_surjective_reindexing] using hw j
    refine ⟨u, ⟨fun l => alg_111 h₃ (hT ▸ hu.1 l), Mie_100.jacobian_eq_derivation_height h₀ hx top u ▸ hu.2⟩, ?_⟩
    have hτ : ∀ l, x (T l) = X.τ l := congrFun hT
    simp only [Mie_100.jacobian_eq_derivation_height, algebraic_root_basis_bound, dist_term_neg_sq, local_height_eq, transfer_of_surjective_reindexing, factorial_growth_bound_eq, hτ] at h
    rw [hinv, (norm w _ 0).2.1, Real.log_inv, neg_neg, inv_inv] at h
    have hp : 0 ≤ X.evaluation_at_injective_places z w m b := add_nonneg Real.posLog_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.posLog_nonneg))
    exact h.trans (add_le_add (add_le_add le_rfl mono)
      (div_le_div_of_nonneg_left hp (by positivity) (by exact_mod_cast Nat.succ_le_succ h₁)))

end w_arith.PolynomialLinearAlgebra_1.Cone
