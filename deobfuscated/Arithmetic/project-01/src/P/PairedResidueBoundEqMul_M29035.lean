import P.ResidueDistLeSqrt_M44601

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace residue_dist_prime_residue_bound

variable {n : ℕ}

def paired_residue_bound (κ : ℝ) (a b : Bool × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * sum_100 Bool n κ x y * b y

def bool_coordinate_weight (q : Bool × Fin n) : Bool × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

theorem paired_residue_bound_add_left (κ : ℝ) (a a' b : Bool × Fin n → ℝ≥0) :
    paired_residue_bound κ (a + a') b = paired_residue_bound κ a b + paired_residue_bound κ a' b := by
  simp only [paired_residue_bound, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem paired_residue_add_right (κ : ℝ) (a b b' : Bool × Fin n → ℝ≥0) :
    paired_residue_bound κ a (b + b') = paired_residue_bound κ a b + paired_residue_bound κ a b' := by
  simp only [paired_residue_bound, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem paired_residue_bound_eq_mul (κ : ℝ) (q r : Bool × Fin n) :
    paired_residue_bound κ (bool_coordinate_weight q) (bool_coordinate_weight r) = sum_100 Bool n κ q r := by
  simp only [paired_residue_bound, bool_coordinate_weight, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem signed_coordinate_weight_zero (h : 0 < n) : signed_coordinate_weight_1 (⟨0, h⟩ : Fin n) = bool_coordinate_weight (false, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [signed_coordinate_weight_1, bool_coordinate_weight, Fin.ext_iff]

theorem signed_coordinate_weight_succ {k : ℕ} (h : k + 1 < n) :
    signed_coordinate_weight_1 (⟨k + 1, h⟩ : Fin n) = bool_coordinate_weight (false, ⟨k + 1, h⟩) + bool_coordinate_weight (true, ⟨k, by omega⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [signed_coordinate_weight_1, bool_coordinate_weight, Fin.ext_iff]

theorem pair_weight_zero (h : 0 < n) :
    pair_weight (⟨0, h⟩ : Fin n) = bool_coordinate_weight (false, ⟨0, h⟩) + bool_coordinate_weight (true, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [pair_weight, bool_coordinate_weight, Fin.ext_iff]

theorem pair_weight_succ {k : ℕ} (h : k + 1 < n) :
    pair_weight (⟨k + 1, h⟩ : Fin n) = (bool_coordinate_weight (false, ⟨k + 1, h⟩) + bool_coordinate_weight (true, ⟨k + 1, h⟩)) +
      (bool_coordinate_weight (false, ⟨k, by omega⟩) + bool_coordinate_weight (true, ⟨k, by omega⟩)) := by
  funext ⟨b, i⟩
  cases b <;> simp [pair_weight, bool_coordinate_weight, Fin.ext_iff]

end residue_dist_prime_residue_bound

open residue_dist_prime_residue_bound in
theorem prime_residue_bound_holds : residue_dist_prime_residue_bound := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j int_109 hw
  have key : ∀ a b, matrix_family_bilinear_form (ξ Z w a) (ξ Z w b) = paired_residue_bound κ a b := fun a b => hξ.gram Z w a b int_109 hw
  rw [← pairing_self_eq_norm_sq, key, key, key]
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    rw [signed_coordinate_weight_zero hj, pair_weight_zero hj]
    simp only [paired_residue_bound_add_left, paired_residue_add_right, paired_residue_bound_eq_mul]
    simp [sum_100]
    exact ⟨by ring, by ring⟩
  | succ k =>
    rw [signed_coordinate_weight_succ hj, pair_weight_succ hj]
    simp only [paired_residue_bound_add_left, paired_residue_add_right, paired_residue_bound_eq_mul]
    simp [sum_100]
    exact ⟨by ring, by ring, by ring⟩

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
