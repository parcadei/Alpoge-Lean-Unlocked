import P.ExistsRingMapsWithNilpotentImages_M58304
set_option autoImplicit false
namespace PolynomialMatrix_4
variable {j R g : ℕ}
theorem abs_le_iterate.bounded_projection_nat_cast {x : ℝ} (h : |x| ≤ 65536) : abs_le_iterate j R x := abs_le_iterate.exists_exponential_counting_parameters h
theorem Le.le_card_order_ideal_pair (h : Le j R g) : Le (j + 2) R (Fintype.card (SiegelGeometry.power_series_order_ideal g × SiegelGeometry.power_series_order_ideal g)) := by
  simpa using (h.add h).mul (h.add h)
theorem Le.le_card_order_ideal_quad (h : Le j R g) : Le (j + 3) R (Fintype.card ((SiegelGeometry.power_series_order_ideal g × SiegelGeometry.power_series_order_ideal g) × (SiegelGeometry.power_series_order_ideal g × SiegelGeometry.power_series_order_ideal g))) := by
  rw [Fintype.card_prod]; exact h.le_card_order_ideal_pair.mul h.le_card_order_ideal_pair
theorem exists_pow_bound (C : ℝ) (k : ℕ) : ∃ c : ℕ, c = ⌈C⌉₊ + k ∧ ∀ B : ℝ, 2 ≤ B → C * B ^ k ≤ B ^ c := by
  refine ⟨_, rfl, fun B hB => ?_⟩
  have h : C ≤ 2 ^ ⌈C⌉₊ := (Nat.le_ceil C).trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (h.trans (pow_le_pow_left₀ (by norm_num) hB _)) (by positivity)
end PolynomialMatrix_4
