module
public import P.ComplexLevelCoefficient_M43957

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Complex

private lemma complex_level_coefficient_one (M : ℕ) :
    complex_level_coefficient M 1 = exp (2 * Real.pi * I / ((M ^ 2 : ℕ) : ℂ)) := by
  simp [complex_level_coefficient]

private lemma level_coefficient_is_primitive_root {M : ℕ} (hM : 0 < M) :
    IsPrimitiveRoot (complex_level_coefficient M 1) (M ^ 2) := by
  rw [complex_level_coefficient_one]
  exact isPrimitiveRoot_exp _ (pow_ne_zero 2 hM.ne')

private lemma exists_primitive_root_map_level {M : ℕ} (hM : 0 < M) {L : Type} [Field L] (i : L →+* ℂ)
    {h_loc_4676 : L} (h_loc_21639 : IsPrimitiveRoot h_loc_4676 (M ^ 2)) :
    ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2) ∧ i ζ = complex_level_coefficient M 1 := by
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have hi : IsPrimitiveRoot (i h_loc_4676) (M ^ 2) := h_loc_21639.map_of_injective i.injective
  obtain ⟨j, -, hj⟩ :=
    hi.eq_pow_of_pow_eq_one (level_coefficient_is_primitive_root hM).pow_eq_one
  have is_unit_of_matrix_base_change : i (h_loc_4676 ^ j) = complex_level_coefficient M 1 := by rw [map_pow, hj]
  refine ⟨h_loc_4676 ^ j, ?_, is_unit_of_matrix_base_change⟩
  refine IsPrimitiveRoot.of_map_of_injective (f := i) ?_ i.injective
  rw [is_unit_of_matrix_base_change]
  exact level_coefficient_is_primitive_root hM

private lemma primitive_root_eq_level_coefficient {M : ℕ} (hM : 0 < M) {z : ℂ}
    (hz : IsPrimitiveRoot z (M ^ 2)) :
    ∃ k : ℕ, Nat.Coprime k M ∧ z = complex_level_coefficient M k := by
  obtain ⟨k, -, hk, h_loc_22265⟩ := (isPrimitiveRoot_iff z (M ^ 2) (pow_ne_zero 2 hM.ne')).1 hz
  refine ⟨k, Nat.Coprime.coprime_dvd_right (dvd_pow_self M two_ne_zero) hk, ?_⟩
  rw [← h_loc_22265, complex_level_coefficient, mul_div_assoc]

theorem complex_field_condition : primitive_root_embedding_coprime_power := by
  intro M hM L _ i s ⟨h_loc_4676, h_loc_21639⟩
  obtain ⟨ζ, hζ, h_arg_8074⟩ := exists_primitive_root_map_level hM i h_loc_21639
  obtain ⟨k, hk, h_arg_14493⟩ := primitive_root_eq_level_coefficient hM (hζ.map_of_injective s.injective)
  refine ⟨⟨ζ, h_arg_8074⟩, k, hk, fun ζ' hζ' => ?_⟩
  rw [i.injective (hζ'.trans h_arg_8074.symm), h_arg_14493]

end w_arith.AbelianHeights_1
