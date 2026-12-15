import P.ValuationEqOneOfOffBoundary_M78846

open KaehlerDifferential Polynomial

namespace w_arith.dyadic_derivation_condition.ValuationFamily_1

variable {k E : Type} [Field k] [Field E] [Algebra k E]

private theorem kaehler_deriv_aeval {K : Type} [Field K] [Algebra K E] (u : E) (p : K[X]) :
    D k E (aeval u p) = aeval u (derivative p) • D k E u +
      p.sum fun i c => u ^ i • D k E (algebraMap K E c) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, derivative_add, map_add, add_smul,
      Polynomial.sum_add_index _ _ _ (fun i => by simp) (fun i a b => by simp [smul_add])]
    abel
  | monomial n c =>
    rw [aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, derivative_monomial, aeval_monomial,
      sum_monomial_index _ _ (by simp)]
    congr 1
    rw [map_mul, map_natCast, ← Nat.cast_smul_eq_nsmul E, smul_smul, smul_smul]

theorem quotient_mem_of_valuation_lt {K : Type} [Field K] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (O : ValuationSubring E) {u : E} (hu : O.valuation u = 1)
    (hconj : ∀ σ : E ≃ₐ[K] E, σ u = u ∨ O.valuation (σ u) < 1) :
    derivation_eval_quotient k u ∈ dis_101 k O (Set.range (algebraMap K E)) := by
  classical
  set P := minpoly K u
  have hint : IsIntegral K u := Algebra.IsIntegral.isIntegral u
  have h_monic_17 : P.Monic := minpoly.monic hint
  have hsplit : (P.map (algebraMap K E)).Splits := IsGalois.splits K u
  have hsep : P.Separable := Algebra.IsSeparable.isSeparable K u
  have h_mem_540 : u ∈ O := (O.valuation_le_one_iff u).1 hu.le
  have scaled_root_bound : ∀ r ∈ (P.map (algebraMap K E)).roots, r = u ∨ O.valuation r < 1 := by
    intro r hr
    have hr' : aeval r P = 0 := by
      rw [mem_roots (h_monic_17.map _).ne_zero, IsRoot, eval_map_algebraMap] at hr
      exact hr
    have stable_subspace_of_commuting_span : P = minpoly K r := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hr' h_monic_17
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) E).1 stable_subspace_of_commuting_span.symm
    subst hσ
    exact hconj σ
  have h_mem_272 : ∀ r ∈ (P.map (algebraMap K E)).roots, r ∈ O := by
    intro r hr
    rcases scaled_root_bound r hr with h | h
    · exact h ▸ h_mem_540
    · exact (O.valuation_le_one_iff r).1 h.le
  have h_loc_16179 : ∀ i, algebraMap K E (P.coeff i) ∈ O := by
    have hl := hsplit.mem_lift_of_roots_mem_range (h_monic_17.map _) O.subtype
      (fun r hr => ⟨⟨r, h_mem_272 r hr⟩, rfl⟩)
    intro i
    obtain ⟨x, hx⟩ := (lifts_iff_coeff_lifts _).1 hl i
    rw [← coeff_map, ← hx]
    exact x.2
  set Q := aeval u (derivative P) with hQ
  have h_loc_3705 : O.valuation Q = 1 := by
    have nonvanishing_on_closed_ball_of_preconnected : u ∈ (P.map (algebraMap K E)).roots := by
      rw [mem_roots (h_monic_17.map _).ne_zero, IsRoot, eval_map_algebraMap]
      exact minpoly.aeval K u
    have hnd : (P.map (algebraMap K E)).roots.Nodup := nodup_roots (hsep.map)
    have e : Q = (((P.map (algebraMap K E)).roots.erase u).map (u - ·)).prod := by
      rw [hQ, ← hsplit.eval_root_derivative (h_monic_17.map _) nonvanishing_on_closed_ball_of_preconnected, derivative_map, eval_map_algebraMap]
    rw [e, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    rw [hnd.mem_erase_iff] at hr
    have hlt : O.valuation r < O.valuation u := by
      rcases scaled_root_bound r hr.2 with h | h
      · exact absurd h hr.1
      · rwa [hu]
    simp only [Function.comp_apply]
    rw [Valuation.map_sub_eq_of_lt_left _ hlt, hu]
  set S := P.sum fun i c => u ^ i • D k E (algebraMap K E c) with hS
  have h_mem_1565 : S ∈ dis_101 k O (Set.range (algebraMap K E)) := by
    rw [hS, Polynomial.sum]
    exact Submodule.sum_mem _ fun i _ => prime_tower_comparison (O.pow_mem h_mem_540 i) (derivation_algebra_map_mem (h_loc_16179 i))
  have house_zero_2 : Q • D k E u + S = 0 := by
    rw [hQ, hS, ← kaehler_deriv_aeval, minpoly.aeval, map_zero]
  have h_ne_zero_368 : Q ≠ 0 := by
    intro h
    rw [h, map_zero] at h_loc_3705
    exact zero_ne_one h_loc_3705
  have h_loc_14607 : D k E u = Q⁻¹ • (-S) := by
    calc D k E u = Q⁻¹ • (Q • D k E u) := by rw [smul_smul, inv_mul_cancel₀ h_ne_zero_368, one_smul]
      _ = Q⁻¹ • (-S) := by rw [eq_neg_of_add_eq_zero_left house_zero_2]
  have h_loc_13940 : ∀ x : E, O.valuation x = 1 → x⁻¹ ∈ O := fun x hx =>
    (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hx, inv_one])
  rw [derivation_eval_quotient, h_loc_14607]
  exact prime_tower_comparison (h_loc_13940 u hu) (prime_tower_comparison (h_loc_13940 Q h_loc_3705) (Submodule.neg_mem _ h_mem_1565))

end w_arith.dyadic_derivation_condition.ValuationFamily_1
