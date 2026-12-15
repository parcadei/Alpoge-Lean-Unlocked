module
public import P.ExistsPolynomialCommonDenominator_M56321

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace valuation_tuple_compatibility
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem aeval_eq_zero_of_specialises_1 {γ K F : Type} [Field K] [CharZero K] [Field F] [CharZero F]
    {w : γ → K} {w' : γ → F} (h : Specialises_1 w w') (q : MvPolynomial γ ℚ) (hq : aeval w q = 0) :
    aeval w' q = 0 := by
  obtain ⟨N, q', hN, hq'⟩ := exists_polynomial_common_denominator q
  have h1 : aeval w q' = 0 := by
    have := congrArg (aeval w) hq'
    rwa [aeval_map_algebraMap, map_mul, aeval_C, map_intCast, hq, mul_zero] at this
  have h2 := congrArg (aeval w') hq'
  rw [aeval_map_algebraMap, h q' h1, map_mul, aeval_C, map_intCast] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (by exact_mod_cast hN)

theorem exists_ring_hom_of_transcendence {γ k L : Type} [Field k] [CharZero k] [Field L] [CharZero L] {c : γ → k} (hc : gen c = ⊤)
    {W : γ → L} (h₁ : Specialises_1 c W) (h₂ : Specialises_1 W c) : ∃ ψ : k →+* L, ∀ j, ψ (c j) = W j := by
  let trace_mul_nilpotent_eq_zero : MvPolynomial γ ℚ →ₐ[ℚ] k := aeval c
  let h_loc_5420 : MvPolynomial γ ℚ →ₐ[ℚ] L := aeval W
  let T := trace_mul_nilpotent_eq_zero.range
  let f : MvPolynomial γ ℚ →+* T := trace_mul_nilpotent_eq_zero.rangeRestrict.toRingHom
  have hf : Function.Surjective f := trace_mul_nilpotent_eq_zero.rangeRestrict_surjective
  have exists_det_difference_representation : RingHom.ker f ≤ RingHom.ker h_loc_5420.toRingHom := by
    intro q hq
    rw [RingHom.mem_ker] at hq ⊢
    exact aeval_eq_zero_of_specialises_1 h₁ q (congrArg Subtype.val hq)
  let h_loc_16503 : T →+* L := f.liftOfSurjective hf ⟨h_loc_5420.toRingHom, exists_det_difference_representation⟩
  have h_loc_20390 : ∀ q, h_loc_16503 (f q) = h_loc_5420 q := fun q => f.liftOfSurjective_comp_apply hf _ q
  have hinj : Function.Injective h_loc_16503 := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨q, rfl⟩ := hf t
    rw [h_loc_20390] at ht
    exact Subtype.ext (aeval_eq_zero_of_specialises_1 h₂ q ht)
  haveI : IsFractionRing T k := IsFractionRing.of_field T k fun z => by
    have hz : z ∈ gen c := hc ▸ IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  refine ⟨IsFractionRing.lift hinj, fun j => ?_⟩
  have hj : c j = algebraMap T k (f (X j)) := by simp [f, trace_mul_nilpotent_eq_zero]
  rw [hj, IsFractionRing.lift_algebraMap, h_loc_20390]
  simp [h_loc_5420]

end valuation_tuple_compatibility
end Corollaries_1.LogCotangent_1
