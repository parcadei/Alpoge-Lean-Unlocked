import Mathlib
import P.IntegralDifferentialTensorLattice_M98769
import P.NormRangeLeFixed_M30070

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace FiniteGroupCounting_1

variable {A : Type*} [AddCommGroup A]

private theorem card_quotient_mul_card_subgroup {B : Type*} [AddCommGroup B] [Finite B] (K R : AddSubgroup B)
    (h : R ≤ K) : Nat.card (K ⧸ R.addSubgroupOf K) * Nat.card R = Nat.card K := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (R.addSubgroupOf K)]
  rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv]

private theorem card_ker_mul_card_range {B : Type*} [AddCommGroup B] [Finite B] (f : AddMonoid.End B) :
    Nat.card f.ker * Nat.card f.range = Nat.card B := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, mul_comm]

theorem lattice_card_eq_fixed_point_card [Finite A] (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    Nat.card (integral_differential_tensor_lattice σ n) = Nat.card (iterate_fixed_points σ n) := by
  have h1 := card_quotient_mul_card_subgroup (1 - σ).ker (endomorphism_power σ n).range (norm_range_le_fixed σ n hσ)
  have h2 := card_quotient_mul_card_subgroup (endomorphism_power σ n).ker (1 - σ).range (difference_range_le_norm_ker σ n hσ)
  have h3 := card_ker_mul_card_range (1 - σ)
  have h4 := card_ker_mul_card_range (endomorphism_power σ n)
  have p1 : 0 < Nat.card (1 - σ).range := Nat.card_pos
  have p2 : 0 < Nat.card (endomorphism_power σ n).range := Nat.card_pos
  change Nat.card ((1 - σ).ker ⧸ (endomorphism_power σ n).range.addSubgroupOf (1 - σ).ker) =
    Nat.card ((endomorphism_power σ n).ker ⧸ (1 - σ).range.addSubgroupOf (endomorphism_power σ n).ker)
  have key : Nat.card ((1 - σ).ker ⧸ (endomorphism_power σ n).range.addSubgroupOf (1 - σ).ker) *
      (Nat.card (endomorphism_power σ n).range * Nat.card (1 - σ).range) =
      Nat.card ((endomorphism_power σ n).ker ⧸ (1 - σ).range.addSubgroupOf (endomorphism_power σ n).ker) *
      (Nat.card (endomorphism_power σ n).range * Nat.card (1 - σ).range) := by
    calc _ = Nat.card A := by rw [← mul_assoc, h1, h3]
      _ = _ := by rw [← h4, ← h2]; ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos p2 p1) key

theorem level_and_coeff_of_pow_eq_one [Finite A] (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    endomorphism_level_condition σ n ∧ endomorphism_coefficient σ n = 1 := by
  have pair_eq_code_of_equality : Finite (integral_differential_tensor_lattice σ n) :=
    inferInstanceAs (Finite ((1 - σ).ker ⧸ (endomorphism_power σ n).range.addSubgroupOf (1 - σ).ker))
  have f1 : Finite (iterate_fixed_points σ n) :=
    inferInstanceAs (Finite ((endomorphism_power σ n).ker ⧸ (1 - σ).range.addSubgroupOf (endomorphism_power σ n).ker))
  refine ⟨⟨pair_eq_code_of_equality, f1⟩, ?_⟩
  have p : 0 < Nat.card (integral_differential_tensor_lattice σ n) :=
    haveI : Nonempty (integral_differential_tensor_lattice σ n) := ⟨0⟩
    Nat.card_pos
  unfold endomorphism_coefficient
  rw [← lattice_card_eq_fixed_point_card σ n hσ]
  have : (Nat.card (integral_differential_tensor_lattice σ n) : ℚ) ≠ 0 := by exact_mod_cast p.ne'
  exact div_self this

end FiniteGroupCounting_1

end two_operator_vanishing_principle

end Deduction_1
