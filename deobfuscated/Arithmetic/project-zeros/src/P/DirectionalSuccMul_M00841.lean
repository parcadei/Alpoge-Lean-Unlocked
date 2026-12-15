module
public import P.ExistsRightInverseMinorBound_M48473

@[expose] public section

open scoped BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

namespace PrimeBoundParameters
variable (L : PrimeBoundParameters)

theorem adjoint_residual_range {q : ℕ} [NeZero q] (X : characteristic_locus → ZMod q) (ω : characteristic_locus) : 0 ≤ exists_uniform_adjoint_residual_bound X ω ∧ exists_uniform_adjoint_residual_bound X ω < q := by
  simp only [exists_uniform_adjoint_residual_bound]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt (X ω)⟩

private theorem directional_succ_mul {k : ℕ} (hk : k < L.n) : (L.M k : ℤ) = (L.s : ℤ) * (L.M (k + 1) : ℤ) := by
  simp only [M, s]
  push_cast
  rw [← pow_add]
  congr 1
  have : L.n - k = (L.n - (k + 1)) + 1 := by omega
  rw [this]
  ring

theorem residual_reduction_iterate (j : ℕ) (hj : j ≤ L.n) (ω : characteristic_locus) :
    L.recursive_residue_lift_1 j ω = (∑ i ∈ Finset.range j, (L.s : ℤ) ^ i * exists_uniform_adjoint_residual_bound (L.X (L.n - j + i)) ω +
      (L.s : ℤ) ^ j * exists_uniform_adjoint_residual_bound L.Z ω) % (L.M (L.n - j) : ℤ) := by
  induction j with
  | zero =>
    simp only [recursive_residue_lift_1, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add, Nat.sub_zero]
    have h1 : (L.M L.n : ℤ) = (((L.q₀ : ℕ) ^ L.b₀ : ℕ) : ℤ) := by simp [M]
    rw [h1]
    have h2 := adjoint_residual_range L.Z ω
    exact (Int.emod_eq_of_lt h2.1 h2.2).symm
  | succ j ih =>
    have hj' : j ≤ L.n := by omega
    have hlt : L.n - (j + 1) < L.n := by omega
    simp only [recursive_residue_lift_1]
    rw [ZMod.val_intCast, ih hj']
    have hM : (L.M (L.n - (j + 1)) : ℤ) = (L.s : ℤ) * (L.M (L.n - j) : ℤ) := by
      rw [L.directional_succ_mul hlt]
      congr 3
      omega
    rw [hM]
    set S := ∑ i ∈ Finset.range j, (L.s : ℤ) ^ i * exists_uniform_adjoint_residual_bound (L.X (L.n - j + i)) ω + (L.s : ℤ) ^ j * exists_uniform_adjoint_residual_bound L.Z ω
    have twisted_real_part_cosine_bound : exists_uniform_adjoint_residual_bound (L.X (L.n - (j + 1))) ω + (L.s : ℤ) * (S % (L.M (L.n - j) : ℤ)) =
        (exists_uniform_adjoint_residual_bound (L.X (L.n - (j + 1))) ω + (L.s : ℤ) * S) +
          ((L.s : ℤ) * (L.M (L.n - j) : ℤ)) * (-(S / (L.M (L.n - j) : ℤ))) := by
      rw [Int.emod_def]
      ring
    rw [twisted_real_part_cosine_bound, Int.add_mul_emod_self_left]
    congr 1
    rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.add_zero]
    have hidx : ∀ i ∈ Finset.range j, (L.s : ℤ) ^ (i + 1) * exists_uniform_adjoint_residual_bound (L.X (L.n - (j + 1) + (i + 1))) ω =
        (L.s : ℤ) * ((L.s : ℤ) ^ i * exists_uniform_adjoint_residual_bound (L.X (L.n - j + i)) ω) := by
      intro i _
      rw [show L.n - (j + 1) + (i + 1) = L.n - j + i by omega]
      ring
    rw [Finset.sum_congr rfl hidx, ← Finset.mul_sum]
    simp only [S, Nat.add_zero]
    ring

theorem residual_eq_of_congruent {a a' : ℕ} (h : a = a') (ω : characteristic_locus) : exists_uniform_adjoint_residual_bound (L.X a) ω = exists_uniform_adjoint_residual_bound (L.X a') ω := by
  subst h
  rfl

theorem residual_reduction_last (ω : characteristic_locus) :
    L.exi_138 0 ω = (∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * exists_uniform_adjoint_residual_bound (L.X k) ω + (L.s : ℤ) ^ L.n * exists_uniform_adjoint_residual_bound L.Z ω) %
      (L.M 0 : ℤ) := by
  unfold exi_138
  rw [Nat.sub_zero, L.residual_reduction_iterate L.n le_rfl ω]
  have hM : L.M (L.n - L.n) = L.M 0 := by rw [Nat.sub_self]
  rw [hM]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L.residual_eq_of_congruent (show L.n - L.n + i = i by omega) ω]

end PrimeBoundParameters
end com_125
