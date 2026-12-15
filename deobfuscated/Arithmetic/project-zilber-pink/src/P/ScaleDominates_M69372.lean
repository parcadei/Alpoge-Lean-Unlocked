import P.ExistsUniformValuationBoundOfIsAlgebra_M50110
import P.DerivationFinsetProd_M31363
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.polynomial_base
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.K finite_scale_index.PadicLieComparison.Q Filter Topology IntermediateField
open multivariate_polynomial_analytic_hypothesis (Pad_200 sum_sq_norm_inner_matrix_mul_vec_eq)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open W (BoundedAlgebraicInteger LieFactorIsomorphism bounded_presentation_embedding BoundedArithmeticTheta)
open idempotent_component_hom.Q (theta_bound_apply abs_entry_le_row_bound small_conjugates_bound)
open PolynomialMethods (is_dependent_over_set)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {k R c : ℕ}

theorem period_invariance_over_finite_extension {z : ℂ} (h : is_dependent_over_set R z) : FiniteDimensional ℚ ℚ⟮z⟯ ∧ Module.finrank ℚ ℚ⟮z⟯ ≤ R := by
  obtain ⟨P, p0, d, -, e⟩ := h
  have n : P.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 p0
  have r : Polynomial.aeval z (P.map (algebraMap ℤ ℚ)) = 0 := (Polynomial.aeval_map_algebraMap ℚ z P).trans e
  have i : IsIntegral ℚ z := IsAlgebraic.isIntegral ⟨_, n, r⟩
  exact ⟨adjoin.finiteDimensional i, (adjoin.finrank i).trans_le
    ((Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z r) n).trans (Polynomial.natDegree_map_le.trans d))⟩
variable (C k) in
def ScaleDominates (ζ : ℂ) : Prop := IsAlgebraic ℚ ζ ∧
  ∀ σ x x' x'' u u'' α β, σ ζ = ζ → D.OrderedFamilyIso D α → D.OrderedFamilyIso D β → C.GaloisLevelCompatibility σ x x' u → C.GaloisLevelCompatibility σ (H.aeval_preserves_congruence D α x) x'' u'' → ScaledFiltrationCompatibility u u'' α β →
    ∀ i j, σ (C.θ 3 (H.aeval_preserves_congruence D α x) i / (D.automorphy_factor_pow_ne_zero_and_continuous (α.map Rat.cast) x ^ k * C.θ 3 x j)) =
      C.θ 3 (H.aeval_preserves_congruence D β x') i / (D.automorphy_factor_pow_ne_zero_and_continuous (β.map Rat.cast) x' ^ k * C.θ 3 x' j)
theorem exists_conjugate_weighted_pullback (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (fn : galois_level_hom_compatibility) (w : ∀ i, D.OrthogonalTripotentDecomposition 3 k fun y => C.θ 3 y i) {ζ : ℂ} (z : ScaleDominates C k ζ) (τ : ℂ ≃+* ℂ) (d β) (t : τ ζ = ζ)
    (t' : τ (C.ζ 3) = C.ζ 3) (h : WeightedPullbackData D D d β) : ∃ α, WeightedPullbackData D D d α ∧ ∀ y ∈ D.X, ∃ x ∈ D.X, ∀ i j,
      τ (Q.sq_le_sum_norm_pow_sq k β (C.θ 3 · i) y / C.θ 3 y j) = Q.sq_le_sum_norm_pow_sq k α (C.θ 3 · i) x / C.θ 3 x j := by
  obtain ⟨B, b⟩ := (weighted_pullback_self_iff.1 h).2.2.2.2.1
  have M0 : 0 < 3 * d ^ 2 := mul_pos three_pos (pow_pos h.1 2)
  obtain ⟨x₀, u, m, -⟩ := (C.ex 3 τ three_pos dvd_rfl t').1 _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients
  obtain ⟨A₀, -, l⟩ := C.lin _ _ _ _ _ M0 (dvd_mul_right _ _) m
  obtain ⟨u', -, i⟩ := C.inv _ _ _ _ m
  have k : ∀ y ∈ D.X, ∃ α A, WeightedPullbackData D D d α ∧ multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A = (d : ℚ) • α ∧ ConjugatePeriodLattice (3 * d ^ 2) A (u (3 * d ^ 2) * B * u' (3 * d ^ 2)) ∧ ∃ x ∈ D.X, ∀ i j,
      τ (Q.sq_le_sum_norm_pow_sq k β (C.θ 3 · i) y / C.θ 3 y j) = Q.sq_le_sum_norm_pow_sq k α (C.θ 3 · i) x / C.θ 3 x j := fun y q => by
    obtain ⟨x, s, s1, s2⟩ := (l y q).1
    obtain ⟨x', r, r1, r2⟩ := (l (trdeg_of_independent_coordinate_polynomials β y) (h.2.1.2 y q)).1
    obtain ⟨α, A, a1, a2, a3, le_one_sub_inv_mul⟩ := transcendence_basis_specialization_step fn h b s1 r1
    refine ⟨α, A, a1, a3, ?_, x, (C.wf _ _ _ _ s1).2.1, fun i j => by
      simp only [Q.sq_le_sum_norm_pow_sq, div_div]; exact z.2 τ y x x' s r β α t (ordered_family_iso_of_weighted_pullback h) (ordered_family_iso_of_weighted_pullback a1) s1 r1 a2 i j⟩
    have e1 := fib_100.local_conjugacy_of_period_lattice.1 (le_one_sub_inv_mul _ M0)
    have e2 := fib_100.local_conjugacy_of_period_lattice.1 (i _ M0)
    simp only [Matrix.map_mul, fib_100.local_conjugacy_of_period_lattice.1 s2, fib_100.local_conjugacy_of_period_lattice.1 r2, fib_100.local_conjugacy_of_period_lattice, Matrix.map_one _ (map_zero _) (map_one _)] at e1 e2 ⊢
    rw [e1, mul_assoc, mul_eq_one_comm.1 e2, mul_one]
  obtain ⟨α, A, a1, a2, a3, -⟩ := k _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients
  refine ⟨α, a1, fun y q => ?_⟩
  obtain ⟨α', A', c1, c2, curve_point_vanishing_of_fiber_hypotheses, x, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds⟩ := k y q
  obtain ⟨γ, g, rfl⟩ := mab_100 c1 a1 c2 a2 (fib_100.conjugate_period_lattice_trans curve_point_vanishing_of_fiber_hypotheses (fib_100.is_symm_congr a3))
  exact ⟨x, integer_ring_criterion_of_saturation, fun i j => by rw [curve_point_bound_of_auxiliary_bounds, weighted_pullback_invariant cn (w i) g a1 integer_ring_criterion_of_saturation]⟩

theorem exists_bounded_positive_weights (aut : SiegelGeometry.F.zilber_pink_height_bound_13) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (sl : fib_100.SL) (definable_vector_combination : polynomial_differential_condition_15.unit_valuation_locus_realization) (fn : galois_level_hom_compatibility) (galois_valuation_estimate : substitution_valuation_extension_condition)
    (exists_rational_intertwiner_of_weight_vanishing : ∃ e w w' : ℕ, 0 < e ∧ 0 < w ∧ 0 < w' ∧ e + w + w' ≤ c ∧ ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧
      BoundedAlgebraicInteger ((_root_.Real.log N + 2) ^ c) d ∧ ∀ α, bounded_presentation_embedding D D α N ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3) → (∀ i k, (α i k).den ∣ N) → ∃ j, D.DifferentiablePointGerm j ∧
        LieFactorIsomorphism D.X ((_root_.Real.log N + 2) ^ c) d w w' (fun y i => j y * C.θ 3 (W.aeval_eq_zero_iff_of_prime_relation α y) i ^ e) (C.θ 3))
    (unit_equation_ratio_height_le : is_dependent_over_set R (C.ζ 3)) (nm' : ∀ k, (∀ i, D.OrthogonalTripotentDecomposition 3 k fun y => C.θ 3 y i) → ∃ ζ, is_dependent_over_set R ζ ∧ ScaleDominates C k ζ)
    (p : ℕ) [Fact p.Prime] (v : Pad_200 p) (j : ℕ) (l : 2 < p) : finite_feature_condition C v j ((j * p + 2) ^ (2 * (R * R) + 2 + c)) := by
  obtain ⟨e₀, w, w', e0, wei_121, tez_100, -, t⟩ := exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨k, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨ζ, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := nm' k (differential_height_coordinate wt)
  obtain ⟨f1, n1⟩ := period_invariance_over_finite_extension map_zeta_ratio_inv_action
  obtain ⟨f2, power_growth_estimate_of_le_pow⟩ := period_invariance_over_finite_extension unit_equation_ratio_height_le
  have hn : (Module.finrank ℚ ↥(ℚ⟮ζ⟯ ⊔ ℚ⟮C.ζ 3⟯) : ℝ) ≤ R * R := by
    exact_mod_cast (finrank_sup_le _ _).trans (Nat.mul_le_mul n1 power_growth_estimate_of_le_pow)
  refine ⟨k, differential_height_coordinate wt, fun β h y m y' m' => ?_⟩
  obtain ⟨d, d1, d2, t⟩ := t _ h.1
  have projection_eq_of_bracket_eq_zero : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have num := exists_uniform_valuation_bound_of_is_algebraic (t := j * p + 2) (le_add_of_nonneg_left (by positivity)) 0 (2 * (R * R) + 2) c
  rw [Nat.cast_zero, add_zero, zero_add, one_mul] at num
  have hB : (_root_.Real.log (p ^ j : ℕ) + 2) ^ c ≤ (j * p + 2 : ℝ) ^ c :=
    pow_le_pow_left₀ (add_nonneg (_root_.Real.log_natCast_nonneg _) zero_le_two) (by
      rw [Nat.cast_pow, _root_.Real.log_pow]
      linarith [mul_le_mul_of_nonneg_left (_root_.Real.log_le_self p.cast_nonneg) (j.cast_nonneg (α := ℝ))]) c
  have vector_submodule_of_matrix : 1 ≤ (j * p + 2 : ℝ) ^ c := one_le_pow₀ (le_add_of_nonneg_of_le (by positivity) one_le_two)
  replace d2 := W.IntegralLinearIndependence.mono d2 hB
  generalize (j * p + 2 : ℝ) ^ c = B at num d2 vector_submodule_of_matrix
  obtain ⟨σ, s1, s2⟩ : ∃ σ : ℂ ≃+* ℂ, (∀ x ∈ ℚ⟮ζ⟯ ⊔ ℚ⟮C.ζ 3⟯, σ x = x) ∧ _root_.Real.exp (-(R * R * B + 1)) < v.ν (σ d) := by
    by_contra q
    have := small_conjugates_bound aut _ v d1 d2 fun σ a => not_lt.1 fun b => q ⟨σ, a, b⟩
    linarith [mul_le_mul_of_nonneg_right hn (zero_le_one.trans vector_submodule_of_matrix)]
  obtain ⟨v', wed_100⟩ := semilinear_degree_transfer v σ
  obtain ⟨α, a, sum_vanishes_iff_on_uniqueness_sets⟩ := exists_conjugate_weighted_pullback cn fn (differential_height_coordinate wt) determinant_product_equations_of_fintype σ.symm _ β
    (σ.symm_apply_eq.2 (s1 _ (le_sup_left (a := ℚ⟮ζ⟯) (mem_adjoin_simple_self _ _))).symm)
    (σ.symm_apply_eq.2 (s1 _ (le_sup_right (a := ℚ⟮ζ⟯) (mem_adjoin_simple_self _ _))).symm) h
  obtain ⟨x, q, e⟩ := sum_vanishes_iff_on_uniqueness_sets y m
  obtain ⟨x', q', e'⟩ := sum_vanishes_iff_on_uniqueness_sets y' m'
  obtain ⟨J, blo_104, t1, t2⟩ := t α (eval_eq_zero_of_aeval_eq_zero_of_indep a).1 (eval_eq_zero_of_aeval_eq_zero_of_indep a).2
  obtain ⟨A, hA⟩ := norm_sq_mul_pow_le_sum_of_squares (v := v') cn sl galois_valuation_estimate wt a
  have exists_injective_matrix_extension : ∀ (s : ℂ), ∀ y ∈ D.X, ⨆ i, v'.ν (s * C.θ 3 y i ^ e₀) = v'.ν s * sum_sq_norm_inner_matrix_mul_vec_eq C v' y ^ e₀ := fun s y m => by
    obtain ⟨-, i, r⟩ := coordinate_bound_pos_and_attained (C := C) v' m
    have : Nonempty (Fin (C.r 3)) := ⟨i⟩
    simp only [map_mul, map_pow]
    exact le_antisymm (ciSup_le fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v'.ν.nonneg _) (theta_value_le_factorial_bound v' y i) _) (v'.ν.nonneg _))
      (r ▸ le_ciSup (f := fun i => v'.ν s * v'.ν (C.θ 3 y i) ^ e₀) (Set.finite_range _).bddAbove i)
  have o : v'.ν d ^ 2 * valuation_filtration_piece C k α x v' ^ (e₀ * w) ≤ valuation_filtration_piece C k α x' v' ^ (e₀ * w) := factorial_bound_absorption (C := C) (v := v') definable_vector_combination
    (f := fun y => J y ^ w * D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) y ^ (k * (e₀ * w))) ((polynomial_differential_condition_15.K.period_comparison_family D).mul_mem
      ((polynomial_differential_condition_15.K.period_comparison_family D).pow_mem blo_104 _) ((polynomial_differential_condition_15.K.period_comparison_family D).pow_mem (analytic_on_complex_ball.P.automorphy_factor_mem cn _).1 _)) (R := fun y => valuation_filtration_piece C k α y v' ^ (e₀ * w)) (A := A ^ (e₀ * w))
    (e := e₀ * w) (e' := w') (v'.ν.pos d1) (fun y m => by
      have r := valuation_piece_pos (C := C) (k := k) (v := v') cn a m
      have ist_101 := frobenius_weight_comparison v' t1 wei_121 tez_100 m
      have ite_101 := frobenius_weight_comparison v' t2 tez_100 wei_121 m
      rw [exists_injective_matrix_extension _ (W.aeval_eq_zero_iff_of_prime_relation α y) (a.2.1.2 y m)] at ist_101 ite_101
      have eight_mul_sq_le_add_three_cube := v'.ν.pos (automorphy_factor_of_weighted_pullback cn a m).1
      have mixed_sum_le_cube := (coordinate_bound_pos_and_attained (C := C) v' m).1
      have e1 : v'.ν (J y ^ w * D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) y ^ (k * (e₀ * w))) * valuation_filtration_piece C k α y v' ^ (e₀ * w) * sum_sq_norm_inner_matrix_mul_vec_eq C v' y ^ (e₀ * w) =
          (v'.ν (J y) * sum_sq_norm_inner_matrix_mul_vec_eq C v' (trdeg_of_independent_coordinate_polynomials α y) ^ e₀) ^ w := by
        rw [valuation_filtration_piece, div_pow]
        simp only [map_mul, map_pow, mul_pow, ← pow_mul]
        field_simp
      rw [e1]
      exact ⟨pow_pos r _, pow_le_pow_left₀ r.le (hA y m).1 _, by rw [← mul_pow]; exact one_le_pow₀ (hA y m).2, ist_101, ite_101⟩) q q'
  have r1 := definable_coordinate_bounds (k := k) (v := v) (v' := v') cn h a m q fun i j => by rw [wed_100, ← e, σ.apply_symm_apply]
  have r2 := definable_coordinate_bounds (k := k) (v := v') (v' := v) cn a h q' m' fun i j => by rw [wed_100, ← e', σ.apply_symm_apply]
  have add_le_mul_add_div := valuation_piece_pos (C := C) (k := k) (v := v') cn a q'
  have exi_138 : 1 ≤ (p : ℝ) ^ (j * p + 2) ^ (2 * (R * R) + 2 + c) * v'.ν d ^ 2 := by
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (_root_.Real.exp_pos 1).le ((_root_.Real.exp_one_lt_d9.le.trans (by norm_num)).trans projection_eq_of_bracket_eq_zero) _)
      (pow_le_pow_left₀ (_root_.Real.exp_pos _).le (s2.le.trans_eq (wed_100 d).symm) 2) (by positivity) (by positivity))
    rw [← _root_.Real.exp_nat_mul, ← _root_.Real.exp_nat_mul, ← _root_.Real.exp_add]
    refine _root_.Real.one_le_exp ?_
    push_cast at num ⊢
    linarith
  have scaled_corrections_mem_valuation_subring := one_le_pow₀ (n := (j * p + 2) ^ (2 * (R * R) + 2 + c)) (show (1 : ℝ) ≤ p by linarith)
  generalize (p : ℝ) ^ (_ : ℕ) = P at exi_138 scaled_corrections_mem_valuation_subring ⊢
  have fin : valuation_filtration_piece C k α x v' ≤ P * valuation_filtration_piece C k α x' v' := le_of_pow_le_pow_left₀ (mul_pos e0 wei_121).ne' (by positivity) (by
    rw [mul_pow]
    refine (le_mul_of_one_le_left (pow_pos (valuation_piece_pos cn a q) _).le exi_138).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_self_pow₀ scaled_corrections_mem_valuation_subring (mul_pos e0 wei_121).ne') o (mul_pos (pow_pos (v'.ν.pos d1) _) (pow_pos (valuation_piece_pos cn a q) _)).le
      (by positivity))
  have := (r1.trans fin).trans (mul_le_mul_of_nonneg_left r2 (zero_le_one.trans scaled_corrections_mem_valuation_subring))
  rwa [valuation_filtration_piece, valuation_filtration_piece, ← mul_div_assoc, div_le_div_iff₀ (factorial_exponential_estimate cn h m) (factorial_exponential_estimate cn h m'), mul_assoc P] at this

end finite_scale_index.PadicLieComparison.polynomial_base
