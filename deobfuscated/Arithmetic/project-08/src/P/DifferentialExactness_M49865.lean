module
public import P.PolynomialOrderTransfer_M90796

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness
open MvPolynomial

theorem finsupp_weight_eq_sum {ι : Type} (d : ι → ℕ) (b : ι →₀ ℕ) :
    Finsupp.weight d b = ∑ v ∈ b.support, d v * b v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ => by rw [smul_eq_mul, mul_comm]

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness

open MvPolynomial in
theorem w_arith.exists_symplectic_action_with_shift.DifferentialExactness.differential_exactness : w_arith.exists_symplectic_action_with_shift.DifferentialExactness.weighted_homogenization_eval2_identity := by
  intro R A ι κ _ _ f d N q y G z i₀ hq hG
  rw [eval₂_eq, Finset.mul_sum]
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_prod]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hz : z i₀ ^ N = z i₀ ^ (N - Finsupp.weight d b) * ∏ v ∈ b.support, (z i₀ ^ d v) ^ b v := by
    rw [Finset.prod_congr rfl (fun v _ => (pow_mul (z i₀) (d v) (b v)).symm), Finset.prod_pow_eq_pow_sum,
      ← w_arith.exists_symplectic_action_with_shift.DifferentialExactness.finsupp_weight_eq_sum, ← pow_add, Nat.sub_add_cancel (hq b hb)]
  have hG' : ∏ v ∈ b.support, eval₂ f z (G v) ^ b v =
      (∏ v ∈ b.support, (z i₀ ^ d v) ^ b v) * ∏ v ∈ b.support, y v ^ b v := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => by rw [← hG v, mul_pow]
  rw [hG', hz]
  ring
