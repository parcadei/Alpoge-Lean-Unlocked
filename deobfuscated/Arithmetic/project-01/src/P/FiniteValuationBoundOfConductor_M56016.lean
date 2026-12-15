import P.SharpConductorHypotheses_M17918
set_option autoImplicit false

namespace ProjectiveVarieties_1.C
open Filter SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 ProjectiveVarieties_1.E

theorem finite_valuation_bound_of_conductor : SharpConductorHypotheses → number_field_integrality_hypothesis_2 → ideal_norm_hypothesis := by
  intro o ce ι K _ _ _ p m y τ π top definable_formula_forall_of_reindex h_loc_21154 h
  obtain ⟨q, c, z, Ξ, t, h1, h2, h3⟩ := ce ι K p m y τ π definable_formula_forall_of_reindex h
  obtain ⟨δ, e2⟩ := (o.smooth_hypersurface_condition_1 ℚ K).2.1 p τ definable_formula_forall_of_reindex
  have exists_uniform_adjoint_residual_bound : ∀ (O : ValuationSubring K) (x : K), x ≠ 0 → x⁻¹ ∈ O → 1 ≤ O.valuation x := fun O x n a =>
    (inv_le_one₀ ((O.valuation.pos_iff).2 n)).1 ((map_inv₀ O.valuation x).ge.trans ((O.valuation_le_one_iff _).2 a))
  have ist_101 : ∀ (O : ValuationSubring K), ∀ x ∈ O, 1 ≤ O.valuation (ordered_iso_mul_inv x) := fun O x a => by
    unfold ordered_iso_mul_inv
    split_ifs with n
    · exact (map_one _).ge
    exact exists_uniform_adjoint_residual_bound O _ (inv_ne_zero n) ((inv_inv x).symm ▸ a)
  have first_factor_relation_of_product : ∀ (O : ValuationSubring K) h, (∀ i (I : Fin m → Fin p), tendsto_of_flat_valuation_transfer τ i * sum_bilinear_columns_mul_transpose π (t h ∘ I) ∈ O) → (∀ u, Ξ h u ∈ O) → ∀ u, 1 ≤ O.valuation (one_le_valuation_of_integral_ratios τ π (Ξ h) (t h) u) := by
    rintro O h a b (⟨_ | i, I⟩ | u)
    exacts [ist_101 O _ (a 0 I), ist_101 O _ (a i.succ I), ist_101 O _ (b u)]
  have commuting_span_involution_bound : ∀ᶠ k in atTop, field_coordinate_relations k y τ π z Ξ t := (o.finite_valuation_condition_30 Unit _ K c _ _ _ fun O v _ => (h3 O v).imp fun h r k _ => first_factor_relation_of_product O h r.1 (fun u => (r.2 u).1) k).and
    (o.finite_valuation_condition_30 ι _ K c y _ _ fun O v w => (h3 O v).imp fun h r k => by
      rcases k with k | u
      · exact fun _ => first_factor_relation_of_product O h r.1 (fun u => (r.2 u).1) k
      intro a
      show 1 ≤ O.valuation (tuple_eval _ _)
      unfold tuple_eval
      split_ifs with n
      · exact (map_one _).ge
      have e := ((r.2 _).2 w).resolve_right (exists_uniform_adjoint_residual_bound O _ (fun e => n (by simp [e])) a).not_gt
      rcases u with u | u
      · exact e.ge
      · exact ((map_inv₀ _ _).trans ((congrArg _ e).trans inv_one)).ge)
  have le_pow_of_exponent_le := fun t => (o.sized ι K y t).1 (top.ge IntermediateField.mem_top)
  have definable_coordinate_bounds := fun l => ((o.sized _ K τ (z l)).2 (isAlgebraic_algebraMap (⟨z l, (h1 l).2⟩ : IntermediateField.adjoin ℚ (Set.range τ)))).2 δ e2
  filter_upwards [commuting_span_involution_bound, eventually_ge_atTop q, eventually_ge_atTop c, eventually_ge_atTop m, eventually_all.2 fun I => le_pow_of_exponent_le (π I), eventually_all.2 fun a => le_pow_of_exponent_le (τ a),
    eventually_all.2 fun l => (le_pow_of_exponent_le (z l)).and (definable_coordinate_bounds l), eventually_all.2 fun h => (eventually_all.2 fun u => le_pow_of_exponent_le (Ξ h u)).and
      (eventually_all.2 fun a => eventually_all.2 fun b => le_pow_of_exponent_le (t h a b))] with b a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 iterate_ack_six_le_ack_eight E
  exact ⟨q, a2, c, a3, m, le_one_sub_inv_mul, z, fun l a => δ a (z l), Ξ, t, π, fun P _ w => (definable_formula_forall_of_reindex.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero P w,
    h_loc_21154, iterate_two_pow_le_ack, fun a => ⟨definable_formula_forall_of_reindex.ne_zero a, iterate_ack_le_higher_ack a⟩, fun l => ⟨(h1 l).1, a7 l⟩, fun h => ⟨(iterate_ack_six_le_ack_eight h).1, fun a i => ⟨(iterate_ack_six_le_ack_eight h).2 a i, (h2 h (δ i) a).symm.trans (e2 i a)⟩⟩, a1⟩

end ProjectiveVarieties_1.C
