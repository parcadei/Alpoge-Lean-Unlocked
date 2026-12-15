module
public import P.UniformBoxBounds_M87300

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
open NumberField

private lemma finite_rational_nonunit_places (finite_place_sum_bound : intermediate_field_iteration_condition) {x : ℚ} (hx : x ≠ 0) :
    {q : Nat.Primes | rational_place_norm (some q) x ≠ 1}.Finite := by
  obtain ⟨e, he⟩ := finite_place_sum_bound
  have h : (Function.mulSupport fun w : FinitePlace ℚ => w x).Finite := FinitePlace.hasFiniteMulSupport hx
  have h_loc_4613 : {q : Nat.Primes | rational_place_norm (some q) x ≠ 1} = e.symm ⁻¹' Function.mulSupport fun w : FinitePlace ℚ => w x := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.mem_mulSupport, (he (e.symm q)).2 x,
      Equiv.apply_symm_apply]
  rw [h_loc_4613]
  exact h.preimage e.symm.injective.injOn

theorem prime_subfield_estimate : intermediate_field_extension_bound := by
  classical
  intro finite_place_sum_bound B τ _ _ j u hu b
  obtain ⟨e, he⟩ := finite_place_sum_bound
  have hfin : (Function.support fun q : Nat.Primes =>
      Real.log (rational_place_norm (some q) (j (b (some q)))) - (some q).elim 0 fun q =>
        if ∃ k, rational_place_norm (some q) (u (b (some q)) k) ≠ 1 then Real.log (q : ℕ) else 0).Finite := by
    have hS : ∀ β : B, {q : Nat.Primes | j β ≠ 0 ∧ rational_place_norm (some q) (j β) ≠ 1}.Finite := fun β => by
      by_cases h0 : j β = 0
      · simp [h0]
      · exact (finite_rational_nonunit_places ⟨e, he⟩ h0).subset fun q hq => hq.2
    refine (Set.finite_iUnion fun β : B => (hS β).union
      (Set.finite_iUnion fun k : τ => finite_rational_nonunit_places ⟨e, he⟩ (hu β k))).subset ?_
    intro q hq
    by_contra hq'
    apply hq
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_and, not_not] at hq'
    obtain ⟨h1, h2⟩ := hq' (b (some q))
    have exh_100 : Real.log (rational_place_norm (some q) (j (b (some q)))) = 0 := by
      by_cases h0 : j (b (some q)) = 0
      · simp [h0, rational_place_norm]
      · rw [h1 h0, Real.log_one]
    simp [exh_100, h2]
  have key := finsum_option (M := ℝ) (f := fun w : Option Nat.Primes =>
    Real.log (rational_place_norm w (j (b w))) - w.elim 0 fun q =>
      if ∃ k, rational_place_norm w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0) hfin
  refine ⟨fun _ => b none, fun w => b (some (e w)), ?_⟩
  rw [key]
  unfold adelic_height
  congr 1
  · simp [Rat.infinitePlace_apply, rational_place_norm]
  · rw [← finsum_comp_equiv e]
    refine finsum_congr fun w => ?_
    simp only [(he w).1, (he w).2, Option.elim_some]

end w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
