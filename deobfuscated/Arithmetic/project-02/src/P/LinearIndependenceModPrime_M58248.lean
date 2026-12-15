import P.PolynomialParameterBoundOfPowLe_M82316
import P.PullbackPlaceIff_M33241
import P.ValuationEqExpNegOrder_M32220
import P.OrderSubConstIff_M18351

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem linear_independence_mod_prime_2 : modular_basis_lifting_condition := by
  intro hC hP hI hG hA hO hK L Ω F _ _ _ _ _ _ b S V hb hV f hf
  have k := hK L Ω F b S V hb hV
  have exists_integral_regular_representation := hP L Ω b hb
  obtain ⟨i₀⟩ := S.pos
  have g : ∀ i, IntegralValuationPresentation b (V.v i) f := fun i => (hf _).2 ⟨i, rfl⟩
  have gp := fun i => hG L Ω F b hb _ f (g i)
  have f1 := fun i => ((k.pow_dvd_of_mem_sup_span i f).1 (g i)).1
  obtain ⟨d, e, hs, on⟩ := hO L Ω F b hb f S.ι V.v i₀ (hC.divisor_degree_1 Ω F f ((hI L Ω F b hb _ f).2 (g i₀)).2.2.1).1 hf
  have nm : ∀ p : Fin d → Polynomial Ω, valuation_aggregate V.v (∑ j, aeval f (p j) * e j) = Finset.univ.sup fun j => adjoin_image_eq_top_of_base_change b (p j) :=
    fun p => by
      have := on fun j => aeval (AdjoinSimple.gen Ω f) (p j)
      simpa only [Algebra.smul_def, Valuation.comap_apply, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen,
        (gp i₀).1] using this
  have le : ∀ (p : Fin d → Polynomial Ω) j, adjoin_image_eq_top_of_base_change b (p j) ≤ valuation_aggregate V.v (∑ j, aeval f (p j) * e j) := fun p j =>
    nm p ▸ Finset.le_sup (f := fun j => adjoin_image_eq_top_of_base_change b (p j)) (Finset.mem_univ j)
  have e1 : ∀ i j, V.v i (e j) ≤ 1 := fun i j => by
    have := on (Pi.single j 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    refine (valuation_le_aggregate _ _ i).trans (this.trans_le (Finset.sup_le fun l _ => ?_))
    split_ifs <;> simp
  have co : ∀ (J : Type) [Finite J] (a : J → F), ∃ (p : J → Fin d → Polynomial Ω) (q : Polynomial Ω), adjoin_image_eq_top_of_base_change b q = 1 ∧
      ∀ k, aeval f q * a k = ∑ j, aeval f (p k j) * e j ∧ ∀ j, adjoin_image_eq_top_of_base_change b (p k j) ≤ valuation_aggregate V.v (a k) := fun J _ a => by
    choose r hr using fun k => (Submodule.mem_span_range_iff_exists_fun _).1 (hs.ge (Submodule.mem_top (x := a k)))
    obtain ⟨p, q, bracket_quadratic_form_le, h⟩ := (gp i₀).2.2 (J × Fin d) fun x => r x.1 x.2
    refine ⟨fun k j => p (k, j), q, bracket_quadratic_form_le, fun k => ⟨?_, fun j => ?_⟩⟩
    · rw [← hr k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← (h (k, j)).2, Algebra.smul_def, ← mul_assoc, mul_comm (aeval f q)]; rfl
    · rw [← hr k, on, ← (h (k, j)).1]
      exact Finset.le_sup (f := fun j => V.v i₀ (r k j)) (Finset.mem_univ j)
  have pow_100 : ∀ (p : Fin d → Polynomial Ω) (p' : Fin d → Polynomial L), (∀ j, LocalPolynomialReduction b (p j) (p' j)) → ∀ i,
      V.red i (∑ j, aeval f (p j) * e j) = ∑ j, aeval (V.red i f) (p' j) * V.red i (e j) ∧
        V.v i (∑ j, aeval f (p j) * e j) ≤ 1 := fun p p' h i => by
    have h1 : ∀ j, V.v i (aeval f (p j)) ≤ 1 := fun j => ((gp i).1 _).trans_le (exists_integral_regular_representation.size _ _ (h j)).1
    have := hV.residue_sum_smul_2 Finset.univ _ fun j _ => hV.valuation_mul_le_one_1 (h1 j) (e1 i j)
    exact ⟨this.1.trans (Finset.sum_congr rfl fun j _ => by
      rw [hV.reduce_prime_pow_mul _ _ _ (h1 j) (e1 i j), k.poly i f _ _ (f1 i) (h j)]), this.2⟩
  refine ⟨d, e, e1, fun p h => funext fun j => (exists_integral_regular_representation.zero _).1 ?_, co, fun p h => funext fun j => ?_, fun u => ?_⟩
  · exact nonpos_iff_eq_zero.1 ((le p j).trans (valuation_aggregate_le_iff.2 fun i => by simp [h]))
  · have := pow_100 _ p fun j => exists_integral_regular_representation.lift (p j)
    exact (exists_integral_regular_representation.size _ _ (exists_integral_regular_representation.lift (p j))).2.2 ((le (fun j => (p j).map (algebraMap L Ω)) j).trans_lt
      ((valuation_aggregate_lt_iff zero_lt_one).2 fun i => (hV.ad_mul_vec_eq_zero_map _ _ (this i).2).1 ((this i).1.trans (h i))))
  · choose c c1 c2 using fun i => hV.exists_at_valuation i (u i)
    obtain ⟨a, ha⟩ := hA L Ω F b hb S.ι V.v hV.inj k.valuation_condition_9 c 1 zero_lt_one
    have a1 : ∀ i, V.v i a ≤ 1 := fun i => by simpa using hV.valuation_add_le_one_1 (ha i).le (c1 i)
    obtain ⟨p, q, bracket_quadratic_form_le, h⟩ := co Unit fun _ => a
    choose p' hp using fun j => exists_integral_regular_representation.red _ (((h ()).2 j).trans (valuation_aggregate_le_iff.2 a1))
    obtain ⟨q', hq⟩ := exists_integral_regular_representation.red q bracket_quadratic_form_le.le
    refine ⟨p', q', fun h0 => ((exists_integral_regular_representation.size _ _ hq).2.1 h0).ne bracket_quadratic_form_le, fun i => ?_⟩
    rw [← (pow_100 _ p' hp i).1, ← (h ()).1, hV.reduce_prime_pow_mul _ _ _ (((gp i).1 q).trans bracket_quadratic_form_le).le (a1 i), k.poly i f _ _ (f1 i) hq,
      (hV.witt_reduction_eq_iff (a1 i) (c1 i)).2 (ha i), c2]

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
