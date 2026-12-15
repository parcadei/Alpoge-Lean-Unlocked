module
public import P.IntegralScalingAvoidPrimes_M52032
public import P.ValuationBoundOfLocalConditions_M58279

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1

namespace nonarchimedean_place_bound

theorem mem_iff_pow_apply_mem {M : Type} [AddCommGroup M] (f : Module.End ℤ M) (H : AddSubgroup M)
    (hH : ∀ b, b ∈ H ↔ f b ∈ H) (j : ℕ) (b : M) : b ∈ H ↔ (f ^ j) b ∈ H := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Module.End.mul_apply, ← hH, ih]

end nonarchimedean_place_bound

open nonarchimedean_place_bound in
theorem nonarchimedean_estimate_1 : nonarchimedean_place_bound := by
  intro h_loc_17145 h_arg_13460 G G' G'' blo_104 hJ' hT h_loc_23519 h_loc_2340 h_ne_zero_522 submodule_integrality h_loc_3734 S g θ hS Ω _ _ _ _ _ _ P o ξ T Ψ σ Φ x w h_le_1695 hΦ hΦs
    hxw hgen h_diff_47
  have hH : ∀ b, b ∈ Ψ.H ↔ S.arithmeticAction_1 σ b ∈ Ψ.H := fun b => (Ψ.polynomial_condition_of_descent σ h_le_1695 b).2
  obtain ⟨Φ₁, hn, h0, hs₁, hΦ₁⟩ := integral_scaling_avoid_primes (S.arithmeticAction_1 σ) Ψ.H hH hΦ hΦs
  obtain ⟨q, N, hxq, hN, h_loc_1758, hq⟩ := valuation_bound_of_local_conditions h_loc_17145 h_arg_13460 blo_104 hJ' hT h_loc_23519 h_loc_2340 h_ne_zero_522 submodule_integrality h_loc_3734 S g θ hS Ω P
    o ξ T Ψ σ h_le_1695 Φ₁ hn h0 hs₁ x w hxw hgen (hΦ₁ x h_diff_47)
  obtain ⟨c, hc⟩ := h_loc_1758
  have h_loc_19743 : (S.arithmeticAction_1 σ ^ (G'' g).factorial) q = q := by
    rw [hc, pow_mul]
    clear hc
    induction c with
    | zero => simp
    | succ c ih => rw [pow_succ, Module.End.mul_apply, hq, ih]
  have h_loc_6271 := (mem_iff_pow_apply_mem (S.arithmeticAction_1 σ) Ψ.H hH (G'' g).factorial (x - q)).1 hxq
  have key : (S.arithmeticAction_1 σ ^ (G'' g).factorial) x - x =
      (S.arithmeticAction_1 σ ^ (G'' g).factorial) (x - q) - (x - q) := by
    rw [map_sub, h_loc_19743]
    abel
  rw [key]
  exact Ψ.H.sub_mem h_loc_6271 hxq

end Corollaries_1.LogCotangent_1
