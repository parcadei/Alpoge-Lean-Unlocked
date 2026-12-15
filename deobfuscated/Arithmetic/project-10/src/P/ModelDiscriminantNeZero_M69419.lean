module

public import P.PadicCurveRelation_M58766

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open WeierstrassCurve

private theorem model_discriminant_ne_zero {p : ℕ} [Fact p.Prime] {E : WeierstrassCurve ℚ_[p]}
    {W : WeierstrassCurve ℤ_[p]} (hE : E.Δ ≠ 0) (hW : IsModelOf_1 W E) : W.Δ ≠ 0 := by
  obtain ⟨C, hC⟩ := hW
  have h := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, baseChange, map_Δ] at h
  intro h0
  rw [h0, map_zero] at h
  exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hE h

theorem weierstrass_prime_model_condition : prime_invariant_condition := by
  intro h_arg_921 h_loc_17475 p _ E hE W κ hW hκ
  have hbound := h_loc_17475 p W κ (model_discriminant_ne_zero hE hW) hκ
  have h_loc_7336 : oggValues_1 E = {W.Δ.valuation + 1 - κ.reduction_multiplicity} := by
    ext f
    refine ⟨?_, fun hf => ⟨W, κ, hW, hκ, by rw [Set.mem_singleton_iff.mp hf]; omega⟩⟩
    rintro ⟨W', κ', hW', hκ', hf⟩
    obtain ⟨rfl, wed_100⟩ := h_arg_921 p E hE W W' κ κ' hW hW' hκ hκ'
    rw [Set.mem_singleton_iff]
    omega
  rw [conductorExponent_1, h_loc_7336, csInf_singleton]
  omega

end Corollaries_1.ConductorCount_1
