import P.PolynomialParameterBoundOfPowLe_M82316
import P.PullbackPlaceIff_M33241
import P.ValuationEqExpNegOrder_M32220
import P.OrderSubConstIff_M18351

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem polynomial_valuation_extension_criterion : valued_extension_bound_4 := by
  intro hP hG hK hD hB L Ω F _ _ _ _ _ _ b S V hb hV f a hf ha
  have k := hK L Ω F b S V hb hV
  have exists_integral_regular_representation := hP L Ω b hb
  have g : ∀ i, IntegralValuationPresentation b (V.v i) f := fun i => (hf _).2 ⟨i, rfl⟩
  have gp := fun i => hG L Ω F b hb _ f (g i)
  have f1 := fun i => (k.pow_dvd_of_mem_sup_span i f).1 (g i)
  obtain ⟨d, e, e1, ind, co, bounded_decomposition_of_component_bounds, h_exists_141⟩ := hB L Ω F b S V hb hV f hf
  have ne : ∀ q, adjoin_image_eq_top_of_base_change b q = 1 → q ≠ 0 := fun q h h0 => by simp [(exists_integral_regular_representation.zero q).2 h0] at h
  obtain ⟨p, q, bracket_quadratic_form_le, h⟩ := co (Fin d) fun j => a * e j
  have p1 := fun j l => ((h j).2 l).trans (valuation_aggregate_le_iff.2 fun i => hV.valuation_mul_le_one_1 (ha i) (e1 i j))
  choose p' hp using fun j l => exists_integral_regular_representation.red _ (p1 j l)
  obtain ⟨q', hq⟩ := exists_integral_regular_representation.red q bracket_quadratic_form_le.le
  have q0 : q' ≠ 0 := fun h0 => ((exists_integral_regular_representation.size _ _ hq).2.1 h0).ne bracket_quadratic_form_le
  have tr := (gp S.pos.some).2.1
  obtain ⟨P₀, Q₀, u1, mem_subfield_of_algebraic_sequence⟩ := hD Ω Unit (fun _ => F) (fun _ => f) (fun _ => a) d (fun j _ => e j)
    (Matrix.of fun l j => p j l) q (fun _ => tr) (fun p h => ind p (h ())) (fun u => by
      obtain ⟨p, q, bracket_quadratic_form_le, h⟩ := co Unit u
      exact ⟨p (), q, ne q bracket_quadratic_form_le, fun _ => (h ()).1⟩) (ne q bracket_quadratic_form_le) fun j _ => by rw [mul_assoc, (h j).1]; rfl
  obtain ⟨P, Q, d1, d2⟩ := hD L S.ι S.K (fun i => V.red i f) (fun i => V.red i a) d (fun j i => V.red i (e j))
    (Matrix.of fun l j => p' j l) q' (fun i => transcendental_of_ne_constants (f1 i).2) bounded_decomposition_of_component_bounds h_exists_141 q0 fun j i => by
      have h1 : ∀ l, V.v i (aeval f (p j l)) ≤ 1 := fun l => ((gp i).1 _).trans_le (p1 j l)
      have := congrArg (V.red i) (h j).1
      rw [hV.reduce_prime_pow_mul _ _ _ (((gp i).1 q).trans bracket_quadratic_form_le).le (hV.valuation_mul_le_one_1 (ha i) (e1 i j)), hV.reduce_prime_pow_mul _ _ _ (ha i) (e1 i j),
        k.poly i f _ _ (f1 i).1 hq, k.sum _ _ _ _ fun l _ => hV.valuation_mul_le_one_1 (h1 l) (e1 i l), ← mul_assoc] at this
      exact this.trans (Finset.sum_congr rfl fun l _ => by
        rw [hV.reduce_prime_pow_mul _ _ _ (h1 l) (e1 i l), k.poly i f _ _ (f1 i).1 (hp j l)]; rfl)
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ n : ℕ, LocalPolynomialReduction b (q ^ n) (q' ^ n) := fun n => by
    induction n with
    | zero => simpa using exists_integral_regular_representation.lift 1
    | succ n ih => rw [pow_succ, pow_succ]; exact exists_integral_regular_representation.reduce_prime_pow_mul _ _ _ _ ih hq
  refine ⟨_, _, _, _, P, Q, exists_integral_regular_representation.det_approx_eq d (Matrix.of fun l j => p j l) _ fun l j => hp j l, exists_uniform_valuation_bound_of_is_algebraic d, pow_ne_zero _ q0, ?_,
    d1, d2⟩
  simp only [Finset.univ_unique, Finset.prod_singleton] at u1
  refine mul_right_cancel₀ (b := aeval f (Q₀ default)) (fun h0 => tr ⟨_, (mem_subfield_of_algebraic_sequence _).1, h0⟩) ?_
  rw [← map_mul, u1, map_mul, ← (mem_subfield_of_algebraic_sequence _).2]
  ring

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
