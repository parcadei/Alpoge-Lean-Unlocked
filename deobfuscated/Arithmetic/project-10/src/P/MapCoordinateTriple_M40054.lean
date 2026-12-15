module
public import P.ExistsValuationAdaptedCoordinates_M25699

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

theorem perm_pow_factorial_eq_one {d : ℕ} (π : Equiv.Perm (Fin d)) : π ^ d.factorial = 1 := by
  have h := pow_card_eq_one (G := Equiv.Perm (Fin d)) (x := π)
  rwa [Fintype.card_perm, Fintype.card_fin] at h

theorem map_coordinate_triple {L : Type} [Field L] [NumberField L] (γ : L ≃ₐ[ℚ] L) (c : Fin 3) (z : L) :
    γ (coordinate_transform_triple c z) = coordinate_transform_triple c (γ z) := by
  fin_cases c <;> simp [coordinate_transform_triple, map_sub, map_one, map_inv₀]

theorem automorphism_weighted_sum_identity {L : Type} [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L)
    (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (c : Fin 3) (i₀ : Fin d) (k : ℕ)
    (hζ : IsPrimitiveRoot ζ d.factorial) (hγ : ContinuousAutomorphismLift ζ x γ π) :
    ζ ^ k * γ (∑ j ∈ Finset.range d.factorial, ζ ^ (j * k) * coordinate_transform_triple c (x ((π ^ j) i₀))) =
      ∑ j ∈ Finset.range d.factorial, ζ ^ (j * k) * coordinate_transform_triple c (x ((π ^ j) i₀)) := by
  set f : ℕ → L := fun j => ζ ^ (j * k) * coordinate_transform_triple c (x ((π ^ j) i₀)) with hf
  have hp : ∀ j : ℕ, (π ^ (j + 1)) i₀ = π ((π ^ j) i₀) := fun j => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have h_loc_4771 : ∀ j, ζ ^ k * γ (f j) = f (j + 1) := by
    intro j
    simp only [hf, map_mul, map_pow, hγ.1, map_coordinate_triple, hγ.2, hp]
    ring
  have hfN : f d.factorial = f 0 := by
    simp only [hf, perm_pow_factorial_eq_one, pow_mul, hζ.pow_eq_one, one_pow, zero_mul, pow_zero,
      Equiv.Perm.one_apply]
  have h1 := Finset.sum_range_succ' f d.factorial
  have h2 := Finset.sum_range_succ f d.factorial
  calc ζ ^ k * γ (∑ j ∈ Finset.range d.factorial, f j)
      = ∑ j ∈ Finset.range d.factorial, ζ ^ k * γ (f j) := by rw [map_sum, Finset.mul_sum]
    _ = ∑ j ∈ Finset.range d.factorial, f (j + 1) := Finset.sum_congr rfl fun j _ => h_loc_4771 j
    _ = ∑ j ∈ Finset.range d.factorial, f j := by linear_combination -h1 + h2 + hfN

theorem number_field_automorphism_estimate : tensor_value_fixed_by_lift := by
  intro L _ _ d ζ x γ b hζ h_loc_1720 hγ
  have hsum := automorphism_weighted_sum_identity ζ x γ b.perm b.coord b.start (b.eventual_galois_of_transcendence_basis : ℕ) hζ hγ
  have hb : b.exists_valuation_adapted_coordinates ζ x = (∑ j ∈ Finset.range d.factorial,
      ζ ^ (j * (b.eventual_galois_of_transcendence_basis : ℕ)) * coordinate_transform_triple b.coord (x ((b.perm ^ j) b.start))) +
      (if b.shift then 1 else 0) := rfl
  cases hs : b.shift
  · simp only [TensorDensityOperator.val, hb, hs, Bool.false_eq_true, if_false, add_zero, map_pow]
    conv_rhs => rw [← hsum, mul_pow, ← pow_mul, mul_comm (b.eventual_galois_of_transcendence_basis : ℕ), pow_mul, hζ.pow_eq_one, one_pow,
      one_mul]
  · have hk : (b.eventual_galois_of_transcendence_basis : ℕ) = 0 := h_loc_1720 hs
    rw [hk, pow_zero, one_mul] at hsum
    simp only [TensorDensityOperator.val, hb, hs, if_true, map_pow, map_add, map_one, hk, hsum]
end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
