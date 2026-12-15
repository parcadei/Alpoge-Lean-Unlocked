import P.OperatorMulEqOfCommutators_M10058
import P.ParameterizedPolynomialEval_M87274
noncomputable section
namespace w_arith.EffectiveForm_1
open MvPolynomial IntermediateFieldIndependence_2 IntegralPolynomialRelations_2

theorem polynomial_substitution_over_subfield : intermediate_field_degree_condition_28 := by
  intro _ hL hT
  refine ⟨fun p D h => polynomial_from_coefficients p D h, fun D y => total_degree_le_twice D y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C p
    refine ⟨fun h a ha => ha p h, fun h => ?_⟩
    let I := RingHom.ker (aeval C.z : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] C.K).toRingHom
    have hI : I.IsPrime := RingHom.ker_isPrime _
    have hp : p ∈ vanishingIdeal ℂ (zeroLocus ℂ I) := by
      rw [mem_vanishingIdeal_iff]
      intro a ha
      rw [mem_zeroLocus_iff] at ha
      change eval a p = 0
      exact h a fun q hq => ha q (RingHom.mem_ker.2 hq)
    rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical] at hp
    exact RingHom.mem_ker.1 hp
  · intro C G hne_106 h0
    let I := RingHom.ker (aeval C.z : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] C.K).toRingHom
    have hI : I.IsPrime := RingHom.ker_isPrime _
    obtain ⟨f, hf, hfG⟩ := WfDvdMonoid.exists_factors G hne_106
    obtain ⟨u, hu⟩ := hfG.symm
    have hmem : f.prod ∈ I := by
      rw [← hu]; exact I.mul_mem_right _ (RingHom.mem_ker.2 h0)
    obtain ⟨b, hb, h_loc_14671⟩ := (hI.multiset_prod_mem_iff_exists_mem f).1 hmem
    exact ⟨b, hf b hb, (Multiset.dvd_prod hb).trans hfG.dvd, RingHom.mem_ker.1 h_loc_14671⟩
  · intro C G hG h0 a
    refine ⟨fun h => h G h0, fun h p hp => ?_⟩
    obtain ⟨r, rfl⟩ := dvd_of_aeval_eq_zero C hG h0 hp
    rw [map_mul, h, zero_mul]
  · intro G hG
    exact ⟨fixed_pair_of_finite_monotone G hG, canonical_pair_aeval_zero G hG⟩
  · intro Γ D y a hD hy ha
    exact parameterized_polynomial_eval hT hD hy ha
  · intro Γ D y hD hy
    exact exists_polynomial_total_degree_bound hL hT hD hy

end w_arith.EffectiveForm_1
