import P.FieldRangeLeOfRatiosGenerate_M86899
import P.VariableDegreeAndCoeffLe_M21286

set_option autoImplicit false
namespace UniformPoints_1.FieldSpecialization
open MvPolynomial SmoothHypersurfaces_1.EffectiveForm_1

theorem subadditive_iteration_bound (arithmetic_analytic_parametrization_base_change : SmoothHypersurfaces_1.EffectiveForm_1.primrec_computable_arithmetic_closure) (wd : SmoothHypersurfaces_1.EffectiveForm_1.dedekind_arithmetic_condition_11) (ch : SmoothHypersurfaces_1.EffectiveForm_1.primitive_recursive_relation_height_bound) (grw : UniformPoints_1.eventual_polynomial_data_of_algebraicity) : UniformPoints_1.differential_entries := by
  obtain ⟨E₀, p0, k, exists_integral_regular_representation, H⟩ := ch
  refine ⟨fun b => E₀ b + 3 ^ 2 ^ k b, ((arithmetic_analytic_parametrization_base_change _ _).2 p0.to_comp ((arithmetic_analytic_parametrization_base_change _ _).2 (Computable.const 3) ((arithmetic_analytic_parametrization_base_change _ _).2 (Computable.const 2) exists_integral_regular_representation).2.2.1).2.2.1).1, ?_⟩
  rintro b m p c τ u f ⟨p1, pb, valuation_det_le_of_span, combine_algebra_blocks, fr, pair_eq_code_of_equality, t0, v, wed_100, commuting_span_involution_bound⟩
  have evr_100 : 1 ≤ b := le_trans p1 pb
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ : ∃ q : Bool ⊕ Fin p ⊕ Fin c × Fin p → ℚ, q (.inl true) = f ∧ q (.inl false) = 1 ∧ (∀ a, q (.inr (.inl a)) = τ a) ∧
      ∀ j i, q (.inr (.inr (j, i))) = u j i := ⟨Sum.elim (cond · f 1) (Sum.elim τ fun x => u x.1 x.2), rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ : ∃ y : (Bool ⊕ Fin p ⊕ Fin c × Fin p) × Bool → ℤ, (∀ t, y (t, true) = (q t).num) ∧ ∀ t, y (t, false) = (q t).den :=
    ⟨fun x => cond x.2 (q x.1).num (q x.1).den, fun _ => rfl, fun _ => rfl⟩
  have level_coordinate_comparison : ∀ x, Val b (fun x => (y x : ℚ)) (y x) := fun x => ⟨X x, (wd _ _ b).1 (variable_degree_and_coeff_le x evr_100).1 (variable_degree_and_coeff_le x evr_100).2, aeval_X _ x⟩
  have le_pow_of_exponent_le : ∀ t, bounded_family_relation b (fun x => (y x : ℚ)) (q t) := fun t => by
    refine ⟨_, ?_, level_coordinate_comparison (t, false), ?_⟩
    · rw [y2]
      exact Int.cast_ne_zero.2 (Int.natCast_ne_zero.2 (q t).den_nz)
    · rw [y2, Int.cast_natCast, Rat.den_mul_eq_num, ← mixed_anticommutator_eq_scaled_delta]
      exact level_coordinate_comparison _
  have trace_mul_nilpotent_eq_zero : bounded_parameter_condition (E₀ b) b (fun x => (y x : ℚ)) τ := by
    refine ⟨c, valuation_det_le_of_span, m, combine_algebra_blocks, u, v, fun _ => 1, f, fun P w => fr P (((wd _ P _).2.2 w).1 _ (Nat.le_add_right _ _)), pair_eq_code_of_equality, bracket_quadratic_form_le ▸ le_pow_of_exponent_le _,
      fun a => ⟨t0 a, eva_104 a ▸ le_pow_of_exponent_le _⟩, fun j => ⟨one_ne_zero, (wed_100 j).1, definable_formula_exists_arrays ▸ le_pow_of_exponent_le _, fun i => ⟨definable_exists_finite_coefficient_data j i ▸ le_pow_of_exponent_le _, (wed_100 j).2 i⟩⟩,
      fun k => commuting_span_involution_bound fun j => .inl (k j), fun k => ?_⟩
    obtain ⟨N, n1, power_growth_estimate_of_le_pow, Q, h1, h2⟩ := commuting_span_involution_bound k
    simp only [mul_one]
    refine ⟨N, n1, power_growth_estimate_of_le_pow, Q, fun j => ?_, h2⟩
    obtain ⟨_, ⟨a, a1, rfl⟩, e⟩ := h1 j
    refine ((grw ℚ (Fin c) (fun j => exi_138 (exists_section_derivative_matrix (u j) (v j) ^ m / f) τ (u j) 1 (k j)) (Q j)).1 _ _
      (Function.Embedding.inl.trans Function.Embedding.inr) b b le_rfl rfl).1 ⟨_, ⟨fun w => a (Option.map
        (Function.Embedding.inl.trans Function.Embedding.inr : Fin c ↪ Unit ⊕ Fin c ⊕ Fin c) ∘ w), fun _ => a1 _, rfl⟩, Eq.trans ?_ e⟩
    refine map_coefficients_of_algebra_compatibility (Function.Embedding.inl.trans Function.Embedding.inr : Fin c ↪ Unit ⊕ Fin c ⊕ Fin c)
      (Sum.elim (fun _ => 0) (Sum.elim (fun j => exi_138 (exists_section_derivative_matrix (u j) (v j) ^ m / f) τ (u j) 1 (k j)) fun _ => 0)) ?_ a
    rintro (_ | i | _) n
    exacts [rfl, absurd ⟨i, rfl⟩ n, rfl]
  obtain ⟨P, d1, d2, z, n⟩ := rel τ ⟨0, p1⟩ (H b b p 1 _ ℚ _ τ le_rfl pb one_pos trace_mul_nilpotent_eq_zero (fun O _ i => intCast_mem O _) ⟨0, p1⟩)
    (Nat.le_add_left _ (E₀ b))
  exact n (fr P ((wd _ P _).1 d1 d2) z)

end UniformPoints_1.FieldSpecialization
