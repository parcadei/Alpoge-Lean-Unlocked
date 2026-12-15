module
public import P.WeierstrassLevelStructure_M66912

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField

theorem valuation_restrict_prime_index {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] (a : F →+* L) (w : HeightOneSpectrum (𝓞 L)) (P : HeightOneSpectrum (𝓞 F))
    (h_loc_18871 : ∀ x : 𝓞 F, x ∈ P.asIdeal ↔ w.valuation L (a x) < 1) (x : F) :
    (prime_ideal_index_1 (F := ℚ) w : ℤ) * finite_place_order P x =
      (P.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ) * finite_place_order w (a x) := by
  let := a.toAlgebra
  have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hlo : w.asIdeal.LiesOver P.asIdeal := by
    refine ⟨Ideal.ext fun y => ?_⟩
    rw [h_loc_18871 y, Ideal.under_def, Ideal.mem_comap,
      ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L)]
    rfl
  have com_102 := HeightOneSpectrum.valuation_liesOver L P w x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx P.asIdeal w.asIdeal P.ne_bot] at com_102
  have h_le_893 : w.asIdeal.ramificationIdx (𝓞 ℚ) =
      P.asIdeal.ramificationIdx (𝓞 ℚ) * w.asIdeal.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx_tower _ _
  have hax : algebraMap F L x = a x := rfl
  unfold finite_place_order prime_ideal_index_1
  rw [← hax, ← com_102, WithZero.log_pow, h_le_893]
  push_cast
  simp only [nsmul_eq_mul]
  ring

end Corollaries_1.SubspaceDegree
