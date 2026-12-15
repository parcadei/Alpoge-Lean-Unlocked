import P.ExistsPositiveTraceRatio_M89270
import P.WeightedIrreducibilityBounds_M97843
import P.EvenHeightInequalities_M73985
import P.NormSqMulPowLeSumOfSquares_M35370
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.FiniteVariableFamily
open finite_scale_index Polynomial
variable {R : ℕ}
theorem exists_bounded_annihilator_rat {q : ℚ} (h : (WeightedIrreducibilityBounds q).p R) : is_dependent_over_set R q := by
  have d : 1 ≤ R := q.den_pos.trans_le h.2
  refine ⟨C (q.den : ℤ) * X - C q.num, fun e => ?_, ?_, fun i => ?_, ?_⟩
  · have := congrArg (coeff · 1) e
    simp only [coeff_sub, coeff_C_mul, coeff_X_one, coeff_C_ne_zero one_ne_zero, mul_one, sub_zero, coeff_zero] at this
    exact q.den_ne_zero (by exact_mod_cast this)
  · exact le_trans (by compute_degree) d
  · have a : (q.num.natAbs : ℤ) ≤ R := Nat.cast_le.2 h.1
    have b : (q.den : ℤ) ≤ R := Nat.cast_le.2 h.2
    rw [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> simp_all
  · simp [Rat.den_mul_eq_num]
theorem graded_fraction_filtration_bound {q : ℚ} (h : is_dependent_over_set R q) : (WeightedIrreducibilityBounds q).p R := ⟨by have := (finite_scale_index.PolynomialMatrixIntegrals.height_axioms_of_dependence_1 h).1; show q.num.natAbs ≤ R; omega, (finite_scale_index.PolynomialMatrixIntegrals.height_axioms_of_dependence_1 h).2⟩
theorem iterated_ideal_bounds_iff {σ τ : Type} {A : Matrix σ τ ℚ} : (WeightedIrreducibilityBounds A).p R ↔ IteratedIdealBounds R A := ⟨fun h i j => exists_bounded_annihilator_rat (h i j), fun h i j => graded_fraction_filtration_bound (h i j)⟩
theorem height_growth_bounds_iff {D : IsHypersurfacePresentation} : (WeightedIrreducibilityBounds D).p R ↔ HeightGrowthBounds D R := ⟨fun ⟨_, l, a, b, c⟩ => ⟨a.trans l, ⟨b.1.trans l, fun i j k => (b.2 i j k).trans (by exact_mod_cast l)⟩,
  (coordinate_coefficient_family _).mono c l⟩, fun h => ⟨R, le_rfl, h⟩⟩
theorem transport_matrix_bound {n : ℕ} {y : complex_coordinate_condition n ℝ} : (coordinate_coefficient_family y).p R ↔ dependent_automorphy_entries ℝ R y := ⟨fun h j => h j.1, fun h i => h (i, ())⟩
theorem is_dependent_over_set_mono_1 {K : Type} [CommRing K] {x : K} {R' : ℕ} (h : is_dependent_over_set R x) (l : R ≤ R') : is_dependent_over_set R' x := (coordinate_coefficient_family fun _ : Unit => x).mono (fun _ => h) l ()
theorem uniformizer_zpow_mem_iff {D : IsHypersurfacePresentation} : (complex_polynomial_condition_2 D).p R ↔ prime_finset_condition_6.valuation_differential_condition_1 R D := ⟨fun ⟨s, _, l, J, m, E, r, A, P, a, b, c, d, e, f⟩ => ⟨height_growth_bounds_iff.1 s, J, m, E, r, A, P, a, b, c, d,
  e.trans (IntermediateField.adjoin.mono _ _ _ fun _ h => ⟨h.1, is_dependent_over_set_mono_1 h.2 l⟩), fun i => ⟨(coordinate_coefficient_family _).mono (f i).1 l, (coordinate_coefficient_family _).mono (f i).2 l⟩⟩,
  fun h => ⟨height_growth_bounds_iff.2 h.1, R, le_rfl, h.2⟩⟩
theorem lattice_comparison_mem_coeff_family {D : IsHypersurfacePresentation} {y t} (h : prime_finset_condition_6.matrix_pair_coordinate_condition R D y t) : (hypersurface_coefficient_family D y t).p R := ⟨uniformizer_zpow_mem_iff.2 h.2.1, h.2.2.1, fun i => iterated_ideal_bounds_iff.2 (h.2.2.2 i)⟩
theorem matrix_candidate_of_transform_compatible {D H : IsHypersurfacePresentation} {t φ c} (h : prime_finset_condition_6.presentation_transform_compatible R D t H φ c) : (integral_matrix_candidates H φ c).p R := ⟨height_growth_bounds_iff.2 h.2.1, iterated_ideal_bounds_iff.2 h.2.2.1, h.2.2.2⟩
section
variable {D : IsHypersurfacePresentation} {m k : ℕ} {ρ : Fin D.n → transform_compatible m ℚ} {ψ a e : transform_compatible m ℚ} {y : complex_coordinate_condition D.n ℝ} {φ : Matrix (Fin D.n) (Fin k) ℚ}
theorem matrix_coefficient_family_bound (h : prime_finset_condition_6.compatible_coordinate_embedding R ρ ψ a y φ e) : (matrix_coefficient_family_1 ρ ψ a φ e).p R := ⟨iterated_ideal_bounds_iff.2 h.2.1, R, le_rfl, h.2.2⟩
theorem polynomial_condition_of_prime_bound (u : polynomial_differentiation_condition_1.EquivariantThetaMap ρ ψ a y φ e) (h : (matrix_coefficient_family_1 ρ ψ a φ e).p R) : prime_finset_condition_6.compatible_coordinate_embedding R ρ ψ a y φ e := let ⟨s, _, l, Ψ, p, q⟩ := h
  ⟨u, iterated_ideal_bounds_iff.1 s, Ψ, fun i j => ⟨(p i j).1.trans l, fun μ => is_dependent_over_set_mono_1 ((p i j).2 μ) l⟩, q⟩
end
theorem exists_bounded_lattice_comparison {D : IsHypersurfacePresentation} {y t} (h : prime_finset_condition_6.ValuationPullbackBounds R D y t) : polynomial_differentiation_condition_1.ValuationPullbackBounds D y t ∧ (IsSymplecticLatticeComparison D y t).p R := let ⟨m, ρ, ψ, a, z, e, d, s, u⟩ := h
  ⟨⟨m, ρ, ψ, a, z, e, d.1⟩, lattice_comparison_mem_coeff_family d.2, R, le_rfl, m, ρ, ψ, a, z, e, d.1, ⟨lattice_comparison_mem_coeff_family d.2, s.1, fun i => iterated_ideal_bounds_iff.2 (s.2.1 i), iterated_ideal_bounds_iff.2 s.2.2.1,
    iterated_ideal_bounds_iff.2 s.2.2.2.1, fun p => s.2.2.2.2.1 p.1 p.2, fun i => iterated_ideal_bounds_iff.2 (s.2.2.2.2.2 i)⟩, fun i => let ⟨H, φ, c, y', t', h1, h2, v⟩ := u i
      ⟨H, φ, c, y', t', h1.1, h2.1, ⟨lattice_comparison_mem_coeff_family h2, matrix_candidate_of_transform_compatible h1⟩, fun j => let ⟨H', φ', c', e', g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := v j
        ⟨H', φ', c', e', g1.1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial.1, matrix_candidate_of_transform_compatible g1, matrix_coefficient_family_bound level_subgroup_of_matrix_and_polynomial⟩⟩⟩
theorem even_height_inequalities_of_bound {D : IsHypersurfacePresentation} (h : (WeightedIrreducibilityBounds D).p R) : weighted_residue_bound.EvenHeightInequalities R D := ⟨(height_growth_bounds_iff.1 h).2.1.1, fun i j k => by
  simpa [ad, Pi.single_apply] using (height_growth_bounds_iff.1 h).2.1.2 i j k⟩
abbrev scaled_from_cols_weight_le {F : ℕ → ℕ} (g : GradedFractionGenerators F) : Sc := ⟨F, g.mono, fun R => (NumberFieldPolynomials_5.level_bound_mono (j := 1) (by decide)).trans (g.le R)⟩
theorem iterate_shift_le_ack (F : ℕ → ℕ) (i : ℕ) : mem_succ_of_bounded_iteration^[i] F = F^[99 ^ i] := by
  induction i with
  | zero => rfl
  | succ i h => rw [Function.iterate_succ_apply', h, pow_succ, Function.iterate_mul]; rfl
theorem pullback_height_le_iterate {F : ℕ → ℕ} (g : GradedFractionGenerators F) {h i : ℕ} (l : 7 * h ≤ i) (R : ℕ) : @complex_scalar_tuple_condition (scaled_from_cols_weight_le g) (arithmetic_function_family_of_intertwining h) R ≤ mem_succ_of_bounded_iteration^[i] F R := by
  rw [iterate_shift_le_ack]
  exact @valuation_bound_mono_3 (scaled_from_cols_weight_le g) _ _ _ _ ((Nat.pow_le_pow_left (show 10 ^ 12 ≤ 99 ^ 7 by norm_num) h).trans
    ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by decide) l))) le_rfl
variable [Sc]
theorem graded_fraction_generators_exist : GradedFractionGenerators (complex_scalar_tuple_condition 9) := ⟨fun _ _ => valuation_bound_mono_3 le_rfl, generated_subring_le 9⟩
theorem iterate_complex_tuple_eq (R : ℕ) : mem_succ_of_bounded_iteration (complex_scalar_tuple_condition 9) R = complex_scalar_tuple_condition 891 R := (congrFun (Function.iterate_mul Sc.F 9 99) R).symm
end PolynomialMethods.FiniteVariableFamily
