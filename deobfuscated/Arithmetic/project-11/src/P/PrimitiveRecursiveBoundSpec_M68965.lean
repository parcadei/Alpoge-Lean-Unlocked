import P.UniformCardinalityBoundForPrimeResidue_M51623
import P.HeightBoundOfDegreewiseEstimate_M26213
import P.FiniteFamilyBoundOfListBound_M74175

namespace ExplicitBounds_1
open w_arith w_arith.E

def natural_parameter_bound_1 (k : ℕ) : ℕ := 2 ^ (k + 2) ^ 80

theorem recursive_residue_bound_le {s n k : ℕ} (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) :
    PrimeSumEstimates.prime_residue_bound_of_binary_bound PrimeSumEstimates.log_count_bound k s n k ≤ natural_parameter_bound_1 k := by
  have mem_of_coordinate_extension : k + 2 ≤ (k + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
  have prod : k + 2 ≤ (k + 2) * n := Nat.le_mul_of_pos_right _ hn
  refine (PrimeSumEstimates.prime_residue_count_bound (P := k + 2) (by omega) (by omega) (by omega) hn
    (le_trans (by omega) Nat.lt_two_pow_self.le) (le_trans (by omega) Nat.lt_two_pow_self.le)).trans
    (Nat.pow_le_pow_right two_pos ?_)
  have h₁ : n ≤ k + 2 := by omega
  have h₂ : 2 ^ 85 ≤ (k + 2) ^ 70 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 3 ≤ k + 2 by omega) 70)
  generalize k + 2 = x at h₁ h₂
  exact (Nat.mul_le_mul h₂ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 2))
      h₁)).trans_eq (by ring)

theorem primitive_recursive_bound_spec : polynomial_bound_condition natural_parameter_bound_1 :=
  fun ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs =>
  (PrimeSumEstimates.uniform_cardinality_bound_for_prime_residue_bound ι κ φ n s k k hι hκ hφ (hn.trans_le hnk) le_rfl hn hnk hs).mono
    (recursive_residue_bound_le hn hnk hs) (recursive_residue_bound_le hn hnk hs)

theorem symplectic_action_condition : exists_symplectic_action_with_shift.Core.finite_family_finiteness_condition := fun ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs =>
  ⟨_, _, primitive_recursive_bound_spec ι κ φ n s k hι hκ hφ hn hnk hs⟩

theorem monotone_lift_bound : Monotone natural_parameter_bound_1 := fun _ _ h =>
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _)

theorem primrec_nat_bound : Primrec natural_parameter_bound_1 :=
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  pow.comp (.const 2) (pow.comp (Primrec.nat_add.comp .id (.const 2)) (.const 80))

theorem filtered_model_lift_succ_1 {h y k : ℕ} (hy : 20 ≤ y) (hk : finite_set_log_bound.rooted_direction_relation h y 0 k) :
    finite_set_log_bound.rooted_direction_relation (h + 1) y 130 (natural_parameter_bound_1 k) :=
  ((hk.add (finite_set_log_bound.nat_bound_of_large_parameter hy 2)).pow 80).exp.mono (by decide)

theorem filtered_model_lift_step {h y k : ℕ} (hy : 20 ≤ y) (hk : finite_set_log_bound.rooted_direction_relation h y 0 k) :
    finite_set_log_bound.rooted_direction_relation (h + 6) y 130 (natural_parameter_bound_1 k) :=
  (filtered_model_lift_succ_1 hy hk).up.up.up.up.up

end ExplicitBounds_1
