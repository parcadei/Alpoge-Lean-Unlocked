import P.PolynomialParameterBoundOfPowLe_M82316
import P.PullbackPlaceIff_M33241
import P.ValuationEqExpNegOrder_M32220
import P.OrderSubConstIff_M18351

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem valuation_polynomial_reduction_2 : valuation_field_extension_condition_1 := by
  intro hC hG hK h_le_3895 L Ω F _ _ _ _ _ _ b S V hb hV f hf g hg
  have k := hK L Ω F b S V hb hV
  have ch := h_le_3895 L Ω F b S V hb hV f hf
  have hf' : is_valid_search_procedure b V.v f⁻¹ := fun w => by
    rw [← hf w]
    exact ⟨fun h => by simpa using ((hG L Ω F b hb w _).2 h).2.1, fun h => ((hG L Ω F b hb w _).2 h).2.1⟩
  have ch' := h_le_3895 L Ω F b S V hb hV _ hf'
  have pair_eq_code_of_equality : f ≠ 0 := by simpa using ch.valuation_section_criterion 0
  have u1 : ∀ i, V.v i f = 1 := fun i => ((hG L Ω F b hb _ _).2 (ch.pow_dvd_of_mem_sup_span i)).1
  obtain ⟨n, hn⟩ := regular_mul_pow hC (inv_ne_zero pair_eq_code_of_equality) (a := g) (by simpa using hg.1)
  obtain ⟨R, hR⟩ := ch.ring
  obtain ⟨R', hR'⟩ := ch'.ring
  refine ⟨n + 1, fun ν => ?_⟩
  have g1 : algebraic_relation_of_cofinite_specializations Ω ν * g ∈ V.A Ω f := hR.le (R.mul_mem (hR.ge (ch.const _ (hb.pol_103 ν))) (hR.ge hg))
  have g2 : algebraic_relation_of_cofinite_specializations Ω ν * g * f⁻¹ ^ n ∈ V.A Ω f⁻¹ := by
    rw [mul_assoc]
    exact hR'.le (R'.mul_mem (hR'.ge (ch'.const _ (hb.pol_103 ν))) (hR'.ge ⟨hn, fun i => by simpa [u1] using hg.2 i⟩))
  generalize algebraic_relation_of_cofinite_specializations Ω ν * g = h at g1 g2
  have s1 : f ^ (n + 1) + h ∈ V.A Ω f := hR.le (R.add_mem (R.pow_mem (hR.ge ch.self) _) (hR.ge g1))
  have weierstrass_invariants_and_torsion_mem : ∀ β, V.EquivariantDomainMap (f ^ (n + 1) + h) β ↔ V.EquivariantDomainMap f β := fun β => by
    have h2 := ch'.reg _ g2 β
    unfold ResidueValuationFamily.EquivariantDomainMap at h2 ⊢
    rw [hV.reduce_prime_pow_mul _ _ _ (g1.2 _) (by simp [u1]), hV.reduction_pow (by simp [u1]), hV.red_inv_of_valuation_one (u1 _)] at h2
    rw [hV.residue_reduction_add _ _ _ (by simp [u1]) (g1.2 _), hV.reduction_pow (u1 _).le]
    exact regular_pow_add_iff hC _ ((hV.valuation_eq_one_iff_red_ne_zero (u1 _).le).1 (u1 _)) n (ch.reg h g1 β) h2
  refine ⟨fun w => ⟨fun hw => (hf w).1 ?_, ?_⟩, fun x => regular_pow_add_iff hC x pair_eq_code_of_equality n (g1.1 x) (g2.1 x), weierstrass_invariants_and_torsion_mem⟩
  · have he := fun c => (hw c).1
    have h1 := ((hG L Ω F b hb w _).1 he).1 hw
    have h2 : w f ≤ 1 := not_lt.1 fun h2 => by
      have h3 : w f⁻¹ ≤ 1 := by rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ h2).le
      have h4 : w ((f ^ (n + 1) + h) * f⁻¹ ^ n) ≤ 1 := by
        rw [map_mul, map_pow]; exact mul_le_one' h1.1 (pow_le_one₀ zero_le h3)
      refine h2.not_ge ?_
      convert w.map_sub_le h4 (ch'.val _ g2 w he h3).1 using 2
      rw [inv_pow]
      field_simp
      ring
    exact ((hG L Ω F b hb w _).1 he).2 ⟨h2, fun l hl => ((ch.val _ s1 w he h2).2 l hl).elim h1.2⟩
  · rintro ⟨i, rfl⟩
    refine (k.pow_dvd_of_mem_sup_span i _).2 ⟨s1.2 i, fun l hl => ?_⟩
    obtain ⟨P, hP⟩ := exists_of_prescribed_valuation hC ((k.pow_dvd_of_mem_sup_span i f).1 (ch.pow_dvd_of_mem_sup_span i)).2
    exact hP ((weierstrass_invariants_and_torsion_mem ⟨i, P⟩).1 (by unfold ResidueValuationFamily.EquivariantDomainMap; rw [hl]; exact P.constant_regular_at_place hC.field_algebra_condition l))

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
