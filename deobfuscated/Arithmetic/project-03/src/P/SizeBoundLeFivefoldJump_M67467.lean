module
public import P.SizeIndexLeJump_M49734
public import P.PolynomialSolutionSizeLeIterate_M89147
public import P.WeightedSizeLe_M80595
public import P.PolynomialConditionOfGenusBound_M25857

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace LocalPolynomialData

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} {C : LocalPolynomialData la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}
  (hG : Num_100 G) (hs : s.UniformBasisBound b) (h : C.ArithmeticChartSizeBound J b)
  {A B : s.σ.Γ} {P : PrimitiveElementDerivationData X.F} (hP : C.PrimitiveFractionBounds A B P)
include hG hs h

theorem ArithmeticChartSizeBound.branch_polynomial_remainder_size {f : chart_finite_index s.σ.g → X.K} {t : BranchCoordinateData s X.F} (ht : C.GaloisRestrictionWitness f t)
    (hf : ∀ a, X.SmallSectionCondition J e (la s.σ.subfield_degree_condition_holds_1) a.1.1 b (f a)) (A : s.σ.Γ) (a : chart_finite_index s.σ.g) :
    (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size (t.auxiliary_variable_polynomial_transform A (s.basis a) %ₘ t.exists_local_hypersurface_presentation A) ≤ jump_1^[4] G b := by
  rw [ht.exists_local_hypersurface_presentation A]
  set N := t.auxiliary_variable_polynomial_transform A (s.basis a)
  have hu : aevalAeval (C.x_coord A) (C.affine_y A) N = (C.valuation_comparison_of_linear_forms (.inl A)).triv a.1.1 (f a) := by
    have h1 := ht.auxiliary_variable_polynomial_transform A a
    obtain ⟨-, hinv⟩ := C.normalized_derivation_mul_eq_one (.inl A)
    change _ = f a * (C.regular_away_from_pole_criterion A ^ s.σ.eight_times_genus_sub_one * rat_func_derivation X.F (C.x_coord A) X.x) ^ a.1.1
    change rat_func_derivation X.F (C.x_coord A) X.x * rat_func_derivation X.F X.x (C.x_coord A) = 1 at hinv
    calc aevalAeval (C.x_coord A) (C.affine_y A) N
        = aevalAeval (C.x_coord A) (C.affine_y A) N *
            (rat_func_derivation X.F (C.x_coord A) X.x * rat_func_derivation X.F X.x (C.x_coord A)) ^ a.1.1 := by
          rw [hinv, one_pow, mul_one]
      _ = (aevalAeval (C.x_coord A) (C.affine_y A) N * rat_func_derivation X.F X.x (C.x_coord A) ^ a.1.1) *
            rat_func_derivation X.F (C.x_coord A) X.x ^ a.1.1 := by ring
      _ = f a * C.regular_away_from_pole_criterion A ^ (a.1.1 * s.σ.eight_times_genus_sub_one) * rat_func_derivation X.F (C.x_coord A) X.x ^ a.1.1 := by rw [h1]
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm s.σ.eight_times_genus_sub_one]; ring
  have hk : a.1.1 ≤ G^[5] b := exponent_le_sum_exponent_of_injective hG (i := 0) hs.model.prime_matrix_condition_of_siegel_geometry a.1
  have h_le_8493 : b ≤ G^[5] b := hG.le_iterate_of_growth 5 b
  have standard_coordinate_data := ArithmeticChartSizeBound.triv hG (hs.mono h_le_8493) (h.mono h_le_8493) A (.inl A) hk ((hf a).mono h_le_8493)
  have hH := hG.prime_power_window_iterate_jump_1 3
  have h5 : G^[5] b ≤ jump_1^[3] G b := hG.le_jump_iterate_of_le (k := 1) (hG.le_jump_of_le_iterate (n := 5) (by norm_num) le_rfl) (by norm_num)
  have hmono : jump_1^[3] G (G^[5] b) ≤ (jump_1^[3] G)^[2] b := by
    exact hH.1 h5
  have h_loc_18716 : C.valuation_level J A ((jump_1^[3] G)^[2] b) (aevalAeval (C.x_coord A) (C.affine_y A) N) := by
    rw [hu]
    exact standard_coordinate_data.mono hmono
  have h_loc_10644 := ArithmeticChartSizeBound.filtration_size_le_jump hG (h.mono (hH.le_iterate_of_growth 2 b)) (C.bounded_representative_mod_monic A N) h_loc_18716
  exact hG.le_jump_succ_of_le_iterate (n := 3) (by norm_num) (hG.le_iterate_jump_succ (k := 1) (by norm_num) h_loc_10644)

include hP

theorem ArithmeticChartSizeBound.size_bound_le_fivefold_jump : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size P.size_le_1 ≤ jump_1^[5] G b := by
  have hH := hG.prime_power_window_iterate_jump_1 4
  have hn : (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.size P.n ≤ (jump_1^[4] G)^[1] b :=
    hG.le_jump_iterate_of_le (k := 1) (ArithmeticChartSizeBound.size_index_le_jump hG hs h hP) (by norm_num)
  have hpn : (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.size (P.auxiliary_poly ^ s.weighted_basis_size) ≤ (jump_1^[4] G)^[1] b :=
    ArithmeticChartSizeBound.auxiliary_pow_size_le hG hs h hP
  have hden : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size P.den ≤ (jump_1^[4] G)^[1] b :=
    hG.le_jump_iterate_of_le (k := 2) (ArithmeticChartSizeBound.denominator_size_le hG h hP) (by norm_num)
  have hnum : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size P.num ≤ (jump_1^[4] G)^[1] b :=
    hG.le_jump_iterate_of_le (k := 2) (ArithmeticChartSizeBound.numerator_size_le hG h hP) (by norm_num)
  have hE : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size (C.G A) ≤ (jump_1^[4] G)^[1] b := hG.le_iterate_jump 4 (h.exists_local_hypersurface_presentation A)
  have hW := (field_weight_filtration X.F J).size_scalar_extension_ternary_le hH hE hden hnum
  have hp := (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.mat_101 hH hn hpn
  have hx : algebraic_approximation_bound X.F J (C.x_coord A) (C.affine_y A) ((jump_1^[4] G)^[1 + 1] b) (C.x_coord A) :=
    algebraic_approximation_bound.left hH
  have ha := algebraic_approximation_bound.aeval hH hx hp
  have hw : algebraic_approximation_bound X.F J (C.x_coord A) (C.affine_y A) ((jump_1^[4] G)^[1 + 20] b)
      (aevalAeval (C.x_coord A) (C.affine_y A) (scalar_extension_ternary (C.G A) P.den P.num)) :=
    algebraic_approximation_bound.eval hW
  have hd := algebraic_approximation_bound.hol_100 hH (algebraic_approximation_bound.up hH ha (by norm_num : 1 + 1 + 5 ≤ 1 + 20)) hw
  have h_loc_10644 := ArithmeticChartSizeBound.filtration_size_le_jump hG (h.mono (hH.le_iterate_of_growth _ b)) hP.wronskian hd
  exact hG.le_jump_succ_of_le_iterate (n := 1 + 20 + 1 + 1) (by norm_num) (hG.le_iterate_jump_succ (k := 1) (by norm_num) h_loc_10644)

theorem ArithmeticChartSizeBound.solution_size_le_fivefold_jump (hm : (C.frame_polynomial A B).Monic) : (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.size P.a ≤ jump_1^[5] G b := by
  have hH := hG.prime_power_window_iterate_jump_1 4
  have h_monic_17 : (P.auxiliary_poly ^ s.weighted_basis_size).Monic := by
    rw [hP.auxiliary_poly_eq_frame]
    exact hm.pow _
  have hn : (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.size P.n ≤ (jump_1^[4] G)^[1] b :=
    hG.le_jump_iterate_of_le (k := 1) (ArithmeticChartSizeBound.size_index_le_jump hG hs h hP) (by norm_num)
  have hpn : (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.size (P.auxiliary_poly ^ s.weighted_basis_size) ≤ (jump_1^[4] G)^[1] b :=
    ArithmeticChartSizeBound.auxiliary_pow_size_le hG hs h hP
  exact hG.le_jump_succ_of_le_iterate (n := 1 + 16) (by norm_num) (filtration_solution_size_le hH h_monic_17 hP.degree_lt hP.exists_integer_of_power_basis_exists_root hpn hn)

end LocalPolynomialData

end w_arith.scalar_extension_condition_1
