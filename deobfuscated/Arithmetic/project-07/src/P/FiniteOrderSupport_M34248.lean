module
public import P.NumberFieldBoundParameters_M94702

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

theorem finite_order_support {L : Type} [Field L] [NumberField L] (x : L) :
    {v : HeightOneSpectrum (𝓞 L) | finite_place_order v x ≠ 0}.Finite := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · convert Set.finite_empty
    ext v
    simp [finite_place_order]
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) x).union
    (HeightOneSpectrum.Support.finite (𝓞 L) x⁻¹)).subset ?_
  intro v wed_100
  simp only [Set.mem_ofPred_eq] at wed_100
  have h1 : v.valuation L x ≠ 1 := by
    intro h
    apply wed_100
    simp [finite_place_order, h]
  have h0 : v.valuation L x ≠ 0 := by simpa using hx
  rcases lt_or_gt_of_ne h1 with h | h
  · right
    change 1 < v.valuation L x⁻¹
    rw [map_inv₀]
    exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, h⟩
  · left
    exact h

end Corollaries_1
