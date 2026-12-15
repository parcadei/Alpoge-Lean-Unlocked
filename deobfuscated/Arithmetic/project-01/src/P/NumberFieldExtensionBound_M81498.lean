module
public import P.IntegralityOverSet_M07734

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Neron_1.dedekind_number_field_condition_57

open NumberField

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def relative_order_submonoid (B O : Subalgebra (𝓞 L) K) : Submonoid B where
  carrier := {s | (s : K) ≠ 0 ∧ (s : K)⁻¹ ∈ O}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by simpa using mul_ne_zero ha hb, ?_⟩
    simpa [mul_inv] using O.mul_mem hb' ha'
  one_mem' := ⟨by simp, by simpa using O.one_mem⟩

public theorem number_field_extension_bound_3 : ess_finite_type_and_smooth_of_integrality := by
  intro L K _ _ _ _ B O hB h_loc_21923 hfr
  obtain ⟨-, -, hft, eval2_smul_of_is_homogeneous⟩ := hB
  letI : Algebra B O := (Subalgebra.inclusion h_loc_21923).toRingHom.toAlgebra
  haveI : IsScalarTower (𝓞 L) B O := IsScalarTower.of_algebraMap_eq fun r => rfl
  haveI : IsLocalization (relative_order_submonoid B O) O := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s, hs0, h_loc_7349⟩
      exact isUnit_iff_exists_inv.mpr ⟨⟨_, h_loc_7349⟩, Subtype.ext (show (s : K) * (s : K)⁻¹ = 1 from
        mul_inv_cancel₀ hs0)⟩
    · rintro ⟨z, hz⟩
      obtain ⟨b, hb, s, hs, hs0, h_loc_7349, rfl⟩ := hfr z hz
      exact ⟨(⟨b, hb⟩, ⟨⟨s, hs⟩, hs0, h_loc_7349⟩), Subtype.ext (show b * s⁻¹ * s = b by
        rw [mul_assoc, inv_mul_cancel₀ hs0, mul_one])⟩
    · intro x y h
      exact ⟨1, by rw [Subalgebra.inclusion_injective h_loc_21923 h]⟩
  have h1 : Algebra.EssFiniteType B O := Algebra.EssFiniteType.of_isLocalization (S := O) (relative_order_submonoid B O)
  have h2 : Algebra.FormallySmooth B O := Algebra.FormallySmooth.of_isLocalization (Rₘ := O) (relative_order_submonoid B O)
  exact ⟨Algebra.EssFiniteType.comp (R := 𝓞 L) (S := B) (T := O),
    Algebra.FormallySmooth.comp (R := 𝓞 L) (A := B) (B := O)⟩

end w_arith.AbelianHeights_1.Neron_1.dedekind_number_field_condition_57
