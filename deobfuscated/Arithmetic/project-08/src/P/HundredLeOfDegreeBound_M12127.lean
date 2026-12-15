module
public import P.ResidueClassWeight_M04603
public import P.LogHeightNatCastLeFinrankMulLog_M29282

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Real UpperHalfPlane Corollaries_1

private theorem hundred_le_of_degree_bound {p : ℕ} (hp : weierstrass_degree_bound_1 ≤ p) : 100 ≤ p := by
  have h := modular_form_estimates.large_prime_power_lower_bound hp
  have h2 : (100 : ℝ) ≤ p := le_trans (by norm_num) h
  exact_mod_cast h2

theorem real_prime_residue_bound : modular_residue_hypothesis := by
  intro hN hW p _ c τ hp hτ
  exact ⟨hN p c τ (hundred_le_of_degree_bound hp) hτ,
    fun h => hW p c τ (modular_form_estimates.large_prime_power_lower_bound hp) hτ h⟩

end w_arith.Variants_1.is_surjective_mod_prime
