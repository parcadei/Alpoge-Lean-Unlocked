module
public import P.ExistsAnnihilatorModPrincipal_M62182

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem countable_slash_zeros {M : ℕ} (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ}
    (ha : a 1 ≠ 0) (hf : has_fourier_coefficients f a) (σ : SL(2, ℤ)) :
    {z : ℂ | 0 < z.im ∧ ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) (ofComplex z) = 0}.Countable := by
  set g : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] σ with h_arg_11927
  have hg := (ModularFormClass.holo f).slash 2 (σ : GL (Fin 2) ℝ)
  rw [← ModularForm.SL_slash, ← h_arg_11927] at hg
  have hg0 : g ≠ 0 := by
    intro h
    have hlo_120 : g ∣[(2 : ℤ)] σ⁻¹ = (f : ℍ → ℂ) := by
      rw [h_arg_11927, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    have eq_zero_of_rat_mul_integral : (f : ℍ → ℂ) = 0 := by
      rw [← hlo_120, h, SlashAction.zero_slash]
    have h1 := hf 1
    rw [eq_zero_of_rat_mul_integral, qExpansion_zero, map_zero] at h1
    exact ha (by exact_mod_cast h1.symm)
  have hS : {τ : ℍ | g τ = 0}.Countable := by
    have : DiscreteTopology {τ : ℍ | g τ = 0} := by
      rw [discreteTopology_subtype_iff]
      intro τ _
      refine Filter.inf_principal_eq_bot.mpr ?_
      by_contra eva_108
      refine hg0 (eq_zero_of_frequently hg (τ := τ) ?_)
      exact eva_108
    exact Set.countable_coe_iff.mp countable_of_Lindelof_of_discrete
  refine (hS.image ((↑) : ℍ → ℂ)).mono ?_
  rintro z ⟨hz, h_loc_8439⟩
  exact ⟨ofComplex z, h_loc_8439, by rw [ofComplex_apply_of_im_pos hz]⟩

end Corollaries_1
