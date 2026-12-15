import P.IntegralValuationPresentation_M93984
import P.ExistsIntermediateFieldWithIndepGenera_M21623
set_option autoImplicit false

open Polynomial

namespace ProjectiveVarieties_1.B
open LieComparisonWitness

theorem valuation_level_of_polynomial_condition : ArithmeticAtlasHypotheses → derivation_maps_subring_into_valuation_ring → valuation_level_condition := fun _ ad K Ω _ _ _ _ _ _ p τ E f definable_formula_forall_of_reindex hE σ _ _ O u i B ι _ s fg exists_monic_division_degree_bound hs => by
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : IsAlgClosed E := by
    rw [show E = (algebraicClosure (IntermediateField.adjoin ℚ (Set.range (algebraMap K Ω ∘ τ))) Ω).restrictScalars ℚ from
      IntermediateField.ext fun z => (hE z).trans mem_algebraicClosure_iff.symm]
    exact (algebraicClosure.isAlgClosure _ Ω).isAlgClosed
  rcases ad K Ω p τ E f definable_formula_forall_of_reindex hE σ O u i exists_monic_division_degree_bound with h | ⟨q, w, θ, V, χ, ev, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7, iterate_ack_six_le_ack_eight, hierarchy_le_of_domain_vector, evr_100, blm_100⟩
  · obtain ⟨φ⟩ := minimal_prime_eq_ker_aeval (B.fg_iff_finiteType.1 fg)
    refine ⟨φ, fun a => ?_⟩
    generalize φ (s a) = e
    have i := ((hE e).1 e.2).isIntegral
    have l : ∀ y : IntermediateField.adjoin ℚ (Set.range (algebraMap K Ω ∘ τ)), algebraMap _ Ω y ∈ E := fun y =>
      (hE _).2 (isAlgebraic_algebraMap y)
    exact ⟨h e.2, fun D k => aev_100 D (fun y => k _ (IntermediateField.adjoin_le_iff (T := (algebraMap K Ω).toRatAlgHom.fieldRange).2
      (Set.range_comp_subset_range τ _) y.2) (h (l y))) (h e.2) (minpoly.aeval _ _)
      ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)) (h (inv_mem (pm l e.2 _)))⟩
  have := Fintype.ofFinite ι
  choose k hk using fun a => (hs a).2
  choose a b c1 c2 using fun j => evr_100 (k j) (hk j ▸ (hs j).1)
  obtain ⟨φ, ρ, x, d1, d2, ⟨d3, analytic_complexity_bound⟩, valuation_bound_of_zero_free_polydisc⟩ := exists_rescaled_parameter_bounds (g := χ.derivative * ∏ j, b j) (fun n => by
    by_cases z : n = 0
    · simp [z]
    simpa using (ValuationSubring.valuation_le_one_iff _ _).1 (exists_monic_division_degree_bound.2.2 (MvPolynomial.C (n : ℚ)⁻¹) (by simpa using z) (by simp)).le)
    a1 a2 a3 (fun P => (le_one_sub_inv_mul P).2) iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 iterate_ack_six_le_ack_eight (by simp only [eval₂_mul, eval₂_finsetProd, map_mul, map_prod, hierarchy_le_of_domain_vector, c1]; simp) fg
  have h_mem_443 : ∀ P, ρ P ∈ O := d1 O.toSubring a3
  have mem_valuation_subring := mem_valuation_subring_of_is_integral_3 h_mem_443 iterate_ack_le_higher_ack d2
  have exists_continuous_polynomial_divided_difference : ∀ y, y ∣ χ.derivative * ∏ j, b j → y.eval₂ ρ x ≠ 0 ∧ (y.eval₂ ρ x)⁻¹ ∈ O := fun y ⟨y', e⟩ => by
    rw [e, eval₂_mul] at d3 analytic_complexity_bound
    have := mul_mem analytic_complexity_bound (pm h_mem_443 mem_valuation_subring y')
    rw [mul_inv, inv_mul_cancel_right₀ (right_ne_zero_of_mul d3)] at this
    exact ⟨left_ne_zero_of_mul d3, this⟩
  refine ⟨φ, fun j => ?_⟩
  obtain ⟨n, m⟩ := exists_continuous_polynomial_divided_difference (b j) ((Finset.dvd_prod_of_mem b (Finset.mem_univ j)).mul_left _)
  rw [show (φ (s j) : Ω) = _ from (eq_mul_inv_iff_mul_eq₀ n).2 (valuation_bound_of_zero_free_polydisc (s j) (a j) (b j) (hk j ▸ c2 j))]
  refine ⟨mul_mem (pm h_mem_443 mem_valuation_subring _) m, fun D valuation_specialization_of_integral_generator => ?_⟩
  let S : Subring Ω :=
    { carrier := {y | y ∈ O ∧ D y ∈ O}
      mul_mem' := fun {y z} p q => ⟨mul_mem p.1 q.1, D.leibniz y z ▸ add_mem (mul_mem p.1 q.2) (mul_mem q.1 p.2)⟩
      one_mem' := ⟨one_mem _, by simp⟩
      add_mem' := fun {y z} p q => ⟨add_mem p.1 q.1, map_add D y z ▸ add_mem p.2 q.2⟩
      zero_mem' := ⟨zero_mem _, by simp⟩
      neg_mem' := fun {y} p => ⟨neg_mem p.1, map_neg D y ▸ neg_mem p.2⟩ }
  have h_loc_16305 := d1 S fun v => ⟨a3 v, blm_100 D valuation_specialization_of_integral_generator v⟩
  have row_state_condition : x ∈ S := ⟨mem_valuation_subring, aev_100 D (fun P => (h_loc_16305 P).2) mem_valuation_subring d2 (exists_continuous_polynomial_divided_difference _ (dvd_mul_right _ _)).1 (exists_continuous_polynomial_divided_difference _ (dvd_mul_right _ _)).2⟩
  refine (S.mul_mem (pm h_loc_16305 row_state_condition _) ⟨m, ?_⟩).2
  rw [Derivation.leibniz_inv]
  exact mul_mem (neg_mem (pow_mem m 2)) (pm h_loc_16305 row_state_condition _).2

end ProjectiveVarieties_1.B
