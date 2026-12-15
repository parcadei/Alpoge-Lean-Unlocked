module
public import P.ResidueFourierCoefficient_M33339

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 AbcStatement_1 Real UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace galois_action_on_q_expansion

private theorem level_mem_strict_periods (p : ℕ) :
    (p : ℝ) ∈ (Gamma p : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [strictPeriods_Gamma]
  exact AddSubgroup.mem_zmultiples _

theorem eisenstein_series_residue_expansion (hE : residue_eisenstein_fourier_expansion) {p k : ℕ} [Fact p.Prime] (hk : 3 ≤ k)
    (a : Fin 2 → ZMod p) (g : ModularForm (Gamma p) k)
    (hg : ∀ τ, (2 * π * Complex.I) ^ k * g τ = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0) (m : ℕ) :
    (qExpansion p g).coeff m = residue_fourier_coefficient p k a m := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have eva_108 : (2 * π * Complex.I) ^ k ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  refine (ModularFormClass.qExpansion_coeff_unique hp (level_mem_strict_periods p) (fun τ => ?_) m).symm
  have hτ : g τ = ((2 * π * Complex.I) ^ k)⁻¹ * ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0 := by
    rw [← hg τ, inv_mul_cancel_left₀ eva_108]
  rw [hτ]
  simpa only [smul_eq_mul] using hE p k a τ hk

end galois_action_on_q_expansion

theorem galois_action_on_q_expansion_1 : galois_action_on_q_expansion := by
  intro hF hE hG p k _ hk
  choose g hg using hF p k hk
  refine ⟨g, hg, fun σ t ht a m => ?_⟩
  rw [galois_action_on_q_expansion.eisenstein_series_residue_expansion hE hk a (g a) (hg a) m,
    galois_action_on_q_expansion.eisenstein_series_residue_expansion hE hk _ (g _) (hg _) m]
  exact hG p k σ t ht a m

end w_arith.Variants_1.is_surjective_mod_prime
