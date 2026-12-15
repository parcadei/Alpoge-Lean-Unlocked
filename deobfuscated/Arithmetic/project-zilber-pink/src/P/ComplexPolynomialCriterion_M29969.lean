module
public import P.CoefficientField_M36851

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

private theorem complex_level_coefficient_eq_pow (M k : ℕ) :
    complex_level_coefficient M k = complex_level_coefficient M 1 ^ k := by
  unfold complex_level_coefficient
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem is_primitive_root_level_coefficient {M : ℕ} (hM : 0 < M) :
    IsPrimitiveRoot (complex_level_coefficient M 1) (M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (M ^ 2) (pow_ne_zero 2 hM.ne')
  unfold complex_level_coefficient
  convert h using 2
  push_cast
  ring

private theorem level_coefficient_one_mem (M : ℕ) :
    complex_level_coefficient M 1 ∈ coefficient_field M :=
  Subfield.subset_closure rfl

private theorem map_level_coefficient_mem {M : ℕ} (hM : 0 < M) (ψ : ℂ →+* ℂ) :
    ψ (complex_level_coefficient M 1) ∈ coefficient_field M := by
  have hω := is_primitive_root_level_coefficient hM
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have ten_101 : ψ (complex_level_coefficient M 1) ^ (M ^ 2) = 1 := by
    rw [← map_pow, hω.pow_eq_one, map_one]
  obtain ⟨i, -, hi⟩ := hω.eq_pow_of_pow_eq_one ten_101
  rw [← hi]
  exact Subfield.pow_mem _ (level_coefficient_one_mem M) i

private theorem map_mem_coefficient_field {M : ℕ} (hM : 0 < M) (ψ : ℂ →+* ℂ) {x : ℂ}
    (hx : x ∈ coefficient_field M) : ψ x ∈ coefficient_field M := by
  have hle : coefficient_field M ≤ (coefficient_field M).comap ψ := by
    refine Subfield.closure_le.mpr ?_
    rintro y rfl
    exact map_level_coefficient_mem hM ψ
  exact hle hx

private theorem rank_coefficient_eq_level_pow {g M : ℕ} (hM : 0 < M) (k : ℕ) (c : Der_100 g M) :
    rank_condition_coefficient M k c = complex_level_coefficient M 1 ^
      (M * ∑ j, (c.1 j : ℕ) * (k * (c.2 j : ℕ) / M)) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold rank_condition_coefficient complex_level_coefficient
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [← Finset.sum_div, Finset.mul_sum]
  field_simp
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem rank_coefficient_mem_coefficient_field {g M : ℕ} (hM : 0 < M) (k : ℕ) (c : Der_100 g M) :
    rank_condition_coefficient M k c ∈ coefficient_field M := by
  rw [rank_coefficient_eq_level_pow hM]
  exact Subfield.pow_mem _ (level_coefficient_one_mem M) _

theorem complex_polynomial_criterion : rank_coeff_mem_coefficient_field := fun _ _ hM =>
  ⟨fun ψ _ hx => map_mem_coefficient_field hM ψ hx, fun k c => rank_coefficient_mem_coefficient_field hM k c⟩

end w_arith.AbelianHeights_1
