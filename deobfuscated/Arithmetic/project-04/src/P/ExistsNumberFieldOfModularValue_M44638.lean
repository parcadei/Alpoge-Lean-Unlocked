module
public import P.IsScalarMatrix_M39924
public import P.SymplecticValuationWeierstrassBound_M62728
import P.CombinedArithmeticConditions_M53852
import P.ModularDiscriminantEqJInv_M29589

@[expose] public section

namespace Corollaries_1.SubspaceDegree


open AbcStatement_1 UpperHalfPlane
open scoped MatrixGroups

private lemma level_structure_modular_value_eq_j {F M : Type} [Field F] [Field M] [Algebra F M]
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} {κ : M →+* ℂ} {ζ : M}
    (P : WeierstrassLevelStructure F M W p κ ζ) :
    modular_discriminant P.τ = κ (algebraMap F M (jInv_1 W)) := by
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have h_loc_21985 : (W.map (κ.comp (algebraMap F M))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  rw [modular_discriminant_eq_j_inv combined_arithmetic_conditions.2.2.2.1 _ h_loc_21985 Λ hΛ P.τ hτ]
  simp [jInv_1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

theorem exists_number_field_of_modular_value {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (p : ℕ)
    [Fact p.Prime] (hp : 1000 ≤ p) (τ : ℍ) (j : L) (hj : ι j = modular_discriminant τ) (h0 : j ≠ 0)
    (h1728 : j ≠ 1728) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (_ : FiniteDimensional L M)
      (_ : IsGalois L M) (κ : M →+* ℂ) (ζ : M) (W : WeierstrassCurve L)
      (P : WeierstrassLevelStructure L M W p κ ζ) (γ : SL(2, ℤ)),
      κ.comp (algebraMap L M) = ι ∧ IsPrimitiveRoot ζ p ∧ W.Δ ≠ 0 ∧ jInv_1 W = j ∧ P.τ = γ • τ := by
  have hjm : j - 1728 ≠ 0 := sub_ne_zero.2 h1728
  have hΔ : (WeierstrassCurve.ofJNe0Or1728 j).Δ ≠ 0 := by
    rw [WeierstrassCurve.ofJNe0Or1728_Δ]
    exact mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ hjm)
  have h_le_3896 : jInv_1 (WeierstrassCurve.ofJNe0Or1728 j) = j := by
    rw [jInv_1, WeierstrassCurve.ofJNe0Or1728_c₄, WeierstrassCurve.ofJNe0Or1728_Δ]
    field_simp
  obtain ⟨M, h_loc_19442, iN, iA, finite_configuration_data, h_mem_2255, κ, ζ, CompatibleLieCongruences, e, τ', h_ne_zero_699, -, hζ, hκ, -, he, h_loc_3002, hcyc, -⟩ :=
    number_field_bound_parameters L _ _ ι p hΔ hΔ hp
  let P : WeierstrassLevelStructure L M (CompatibleLieCongruences 0) p κ ζ :=
    { e := e 0
      emi_100 := (he 0).1
      condition_at_zero := (he 0).2
      τ := τ' 0
      lattice := h_loc_3002 0
      cyclotomic := fun σ A hA => hcyc σ 0 A hA }
  have h_ne_zero_829 : (CompatibleLieCongruences 0).Δ ≠ 0 := by rw [h_ne_zero_699]; exact hΔ
  have h_loc_1105 : modular_discriminant τ = modular_discriminant P.τ := by
    rw [level_structure_modular_value_eq_j h_ne_zero_829 P, h_ne_zero_699, h_le_3896, ← RingHom.comp_apply, hκ, hj]
  obtain ⟨γ, hγ⟩ := (combined_arithmetic_conditions.1.2 τ P.τ).1 h_loc_1105
  exact ⟨M, h_loc_19442, iN, iA, finite_configuration_data, h_mem_2255, κ, ζ, CompatibleLieCongruences 0, P, γ, hκ, hζ, h_ne_zero_829, by rw [h_ne_zero_699]; exact h_le_3896, hγ.symm⟩

end Corollaries_1.SubspaceDegree
