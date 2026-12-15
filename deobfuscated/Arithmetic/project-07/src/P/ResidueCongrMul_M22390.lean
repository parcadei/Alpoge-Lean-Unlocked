module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
open MvPolynomial

namespace MvPolynomialConstant

theorem mono {f : BinaryPolynomial_1} {S S' : Set (ℚ × ℚ)} (h : S ⊆ S') (hs : binary_value_condition_1 f S') : binary_value_condition_1 f S := by
  obtain ⟨H, δ, C, hH, hδ, hT⟩ := hs
  exact ⟨H, δ, C, hH, hδ, fun N hN T hTS => hT N hN T fun z hz =>
    ⟨h (hTS z hz).1, (hTS z hz).2.1, (hTS z hz).2.2⟩⟩

theorem residue_congr_mul (H H' : BinaryPolynomial_1) (z : ℤ × ℤ) : val (H * H') z = val H z * val H' z := by
  simp [val, ev]

theorem homogeneous_ideal_linear_specialization {f : BinaryPolynomial_1} {S S' : Set (ℚ × ℚ)} (hs : binary_value_condition_1 f S) (hs' : binary_value_condition_1 f S') :
    binary_value_condition_1 f (S ∪ S') := by
  classical
  obtain ⟨H, δ, C, hH, hδ, hT⟩ := hs
  obtain ⟨H', δ', C', h_le_7456, prime_measure_eq_3, hT'⟩ := hs'
  refine ⟨H * H', min δ δ', max C 0 + max C' 0, mul_ne_zero hH h_le_7456, lt_min hδ prime_measure_eq_3,
    fun N hN T hTS => ?_⟩
  let P : ℤ × ℤ → Prop := fun z => ((z.1 : ℚ), (z.2 : ℚ)) ∈ S
  have h₁ := hT N hN (T.filter P) fun z hz => by
    rw [Finset.mem_filter] at hz
    obtain ⟨-, h₂, h₃⟩ := hTS z hz.1
    rw [residue_congr_mul] at h₂
    exact ⟨hz.2, left_ne_zero_of_mul h₂, h₃⟩
  have h₂ := hT' N hN (T.filter fun z => ¬ P z) fun z hz => by
    rw [Finset.mem_filter] at hz
    obtain ⟨h₁, h₂, h₃⟩ := hTS z hz.1
    rw [residue_congr_mul] at h₂
    exact ⟨h₁.resolve_left hz.2, right_ne_zero_of_mul h₂, h₃⟩
  have hc := Finset.card_filter_add_card_filter_not (s := T) P
  have hN₀ : (0 : ℝ) ≤ N := by linarith
  have hp : N ^ (1 - δ) ≤ N ^ (1 - min δ δ') :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_left δ δ'])
  have hp' : N ^ (1 - δ') ≤ N ^ (1 - min δ δ') :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_right δ δ'])
  calc (T.card : ℝ) = ((T.filter P).card : ℝ) + ((T.filter fun z => ¬ P z).card : ℝ) := by
        rw [← hc]; push_cast; ring
    _ ≤ C * N ^ (1 - δ) + C' * N ^ (1 - δ') := add_le_add h₁ h₂
    _ ≤ max C 0 * N ^ (1 - min δ δ') + max C' 0 * N ^ (1 - min δ δ') := by
        apply add_le_add
        · exact (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hN₀ _)).trans
            (mul_le_mul_of_nonneg_left hp (le_max_right C 0))
        · exact (mul_le_mul_of_nonneg_right (le_max_left C' 0) (Real.rpow_nonneg hN₀ _)).trans
            (mul_le_mul_of_nonneg_left hp' (le_max_right C' 0))
    _ = (max C 0 + max C' 0) * N ^ (1 - min δ δ') := by ring

theorem binary_value_of_vanishing_polynomial {f H : BinaryPolynomial_1} {S : Set (ℚ × ℚ)} (hH : H ≠ 0)
    (h : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z = 0) : binary_value_condition_1 f S := by
  refine ⟨H, 1, 0, hH, one_pos, fun N _ T hT => ?_⟩
  have : T = ∅ := Finset.eq_empty_of_forall_notMem fun z hz => (hT z hz).2.1 (h z (hT z hz).1)
  simp [this]

def binary_coordinate_shift (i : Fin 2) (A : ℚ) : BinaryPolynomial_1 := ∏ n ∈ Finset.Icc (-⌈A⌉) ⌈A⌉, (X i - C (n : ℚ))

theorem grid_polynomial_ne_zero (i : Fin 2) (A : ℚ) : binary_coordinate_shift i A ≠ 0 := by
  rw [binary_coordinate_shift, Finset.prod_ne_zero_iff]
  intro n _ h
  have := congrArg (eval fun _ => (n : ℚ) + 1) h
  simp at this

theorem eval_grid_polynomial_eq_zero {i : Fin 2} {A : ℚ} {x : Fin 2 → ℚ} {n : ℤ} (hx : x i = n)
    (hn : |(n : ℚ)| ≤ A) :
    eval x (binary_coordinate_shift i A) = 0 := by
  rw [binary_coordinate_shift, map_prod]
  refine Finset.prod_eq_zero (i := n) ?_ (by simp [hx])
  have h₁ : (n : ℚ) ≤ (⌈A⌉ : ℤ) := (le_abs_self _).trans (hn.trans (Int.le_ceil A))
  have h₂ : (-n : ℚ) ≤ (⌈A⌉ : ℤ) := (neg_le_abs _).trans (hn.trans (Int.le_ceil A))
  have h₁' : n ≤ ⌈A⌉ := by exact_mod_cast h₁
  have h₂' : -n ≤ ⌈A⌉ := by exact_mod_cast h₂
  rw [Finset.mem_Icc]
  constructor <;> omega

end MvPolynomialConstant

open MvPolynomialConstant in
theorem polynomial_values_condition_1 : homogeneous_polynomial_values_condition := fun f =>
  ⟨fun _ _ h hs => mono h hs, fun _ _ hs hs' => homogeneous_ideal_linear_specialization hs hs', fun A =>
    ⟨binary_value_of_vanishing_polynomial (grid_polynomial_ne_zero 0 A) fun z hz => eval_grid_polynomial_eq_zero (by simp) hz,
      binary_value_of_vanishing_polynomial (grid_polynomial_ne_zero 1 A) fun z hz => eval_grid_polynomial_eq_zero (by simp) hz⟩⟩

end w_arith.Deduction_1.BinaryValues_1
