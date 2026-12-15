import P.TraceSpanOfPairedScalars_M58463
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExistsUniqueAlgebraicCoordinateData_M58312
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.Q
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.K finite_scale_index.L Filter Topology finite_scale_index.fib_100 finite_scale_index.fib_100.int_102
open multivariate_polynomial_analytic_hypothesis (CommonFormallyEtaleHypersurfaceChart sum_sq_norm_inner_matrix_mul_vec_eq Ari_100 pairing_condition_of_abs_det_le)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ}
section
variable {s : HomogeneousMonomialCircuit} {E E' : DifferentialGeneratingSystem s D} {q : transform_compatible s.s.N ℂ} {Z : complex_coordinate_condition s.s.N ℂ} {y : complex_coordinate_condition D.n ℝ}
end
theorem prime_ideal_of_lie_reduction (pd : matrix_function_bound) (transfer_invariant_valuation_predicate : even_theta_number_field_differential_condition) (lp : analytic_polynomial_condition_17) (affine_lie_morphism_of_torsion_fixed : matrix_extension_hypothesis) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) : prime_ideal_condition_35 := fun ln galois_valuation_estimate witt_period_evaluation pos li D C g complexity_select_option => by
  obtain ⟨c₁, h, pos⟩ := pos D C g complexity_select_option
  obtain ⟨c₂, -, li⟩ := li D C g complexity_select_option
  refine ⟨c₁ + c₂, by omega, fun p _ e o c M k k' U U' Q Q' h h' y E y' E' d α Z x F x' F' m l l' a a' b e1 e2 s s' t t' r r' => ?_⟩
  obtain ⟨-, -, p2⟩ := pos p e o (by omega)
  replace li := li p e o (by omega) M
  have homogeneous_relation_matrix := ((p2 _ _ (((p2 U h l).2 _ (eventually_le_of_submodule_le (j := 1) s)).2 Q t).1).1 M _ _ _ r).1
  have h_loc_10280 := ((p2 _ _ (((p2 U' h' l').2 _ (eventually_le_of_submodule_le (j := 1) s')).2 Q' t').1).1 M _ _ _ r').1
  obtain ⟨Z, s₀, rfl⟩ := exists_rescaled_weighted_bound (j := 1) s
  obtain ⟨Z', s', z⟩ := exists_rescaled_weighted_bound (j := 1) s'
  rw [mulVec_smul] at z t'
  obtain rfl := smul_right_injective _ (pow_ne_zero 1 (Nat.cast_ne_zero.2 prod_vars_is_homogeneous.ne_zero)) z
  subst e1
  have zero_free_polydisc_iff_ring_bifiltration := (p2 U h l).1 M k y E a
  have spe_100 : h⁻¹ * E' * intermediate_field_of_polynomial_hypotheses α = h⁻¹ * E := (Matrix.mul_assoc _ _ _).trans (congrArg _ e2)
  have finite_prime_condition_of_max_valuation_diff : h'⁻¹ * h * (h⁻¹ * E') = h'⁻¹ * E' := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 l.1)]
  have q := automorphism_and_bifiltration_1 (q := h'⁻¹ * h) (zero_free_polydisc_of_transform zero_free_polydisc_iff_ring_bifiltration b spe_100) (by rw [finite_prime_condition_of_max_valuation_diff]; exact (p2 U' h' l').1 M k' _ E' a')
  obtain ⟨w, n⟩ := exists_branched_fiber_of_cube_zero ln zero_free_polydisc_iff_ring_bifiltration s₀.1
  obtain ⟨i, -, hS⟩ := li k U h y E Z w m l a s₀ n
  have n' : BranchedFiberData e.toHomogeneousMonomialCircuit (h'⁻¹ * E') ((h'⁻¹ * h) *ᵥ Z) fun z => trdeg_of_independent_coordinate_polynomials α (w z) := ⟨s'.1, n.2.mono fun z u =>
    (congrArg₂ (ZeroFreePolydisc e.toHomogeneousMonomialCircuit · · (trdeg_of_independent_coordinate_polynomials α (w z))) finite_prime_condition_of_max_valuation_diff (mulVec_smul _ z Z)).mp (zero_free_polydisc_left_mul (polydisc_transport u b spe_100) q.1 q.2)⟩
  obtain ⟨i', -, hS'⟩ := li k' U' h' _ E' _ _ m l' a' s' n'
  obtain ⟨k₀, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨κ, f, pair_eq_code_of_equality, f1⟩ := (galois_valuation_estimate D C p e.v k₀ M wt m.1 m.2.1).2.1 x homogeneous_relation_matrix
  obtain ⟨κ', f', h_loc_4499, h_le_5460⟩ := (galois_valuation_estimate D C p e.v k₀ M wt m.1 m.2.1).2.1 x' h_loc_10280
  choose S s1 s2 using fun a => hS κ _ (f1 a)
  choose S' s1' s2' using fun a => hS' κ' _ (h_le_5460 a)
  obtain ⟨v, wed_100⟩ := exists_power_series_eval_prime_pow witt_period_evaluation e.toLoc 0
  replace s2 := fun a => s2 a v Q x F (by rwa [wed_100]) r
  replace s2' := fun a => s2' a v Q' x' F' (by rwa [wed_100]) r'
  refine polynomial_relations_transfer (C := C) pd transfer_invariant_valuation_predicate lp affine_lie_morphism_of_torsion_fixed lie_normalizer_reduction_1 b m.1 m.2.1 homogeneous_relation_matrix h_loc_10280 fun j P derivation_coordinate_eq_sum u => ?_
  have sc : ∀ x x', MvPolynomial.eval (fun a : _ × _ => f x * C.θ M x a.1 / C.θ 3 x i ^ κ *
      (f' x' * C.θ M x' a.2 / C.θ 3 x' i' ^ κ')) P = (f x / C.θ 3 x i ^ κ * (f' x' / C.θ 3 x' i' ^ κ')) ^ j *
        MvPolynomial.eval (fun a => C.θ M x a.1 * C.θ M x' a.2) P := fun x x' => by
    rw [← homogeneous_eval_embedding_comparison derivation_coordinate_eq_sum]
    exact congrArg (MvPolynomial.eval · P) (funext fun a => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have := rel v (f := fun a z => f (w z) * C.θ M (w z) a.1 / C.θ 3 (w z) i ^ κ * (f' (trdeg_of_independent_coordinate_polynomials α (w z)) * C.θ M (trdeg_of_independent_coordinate_polynomials α (w z)) a.2 /
    C.θ 3 (trdeg_of_independent_coordinate_polynomials α (w z)) i' ^ κ')) (S := fun a => S a.1 * S' a.2) (fun a => by
      rw [map_mul]; exact taylor_map_mul (s1 a.1) (s1' a.2)) P (n.2.mono fun z c => by rw [sc, u _ c.1, mul_zero])
  simp only [map_mul, MulMemClass.coe_mul, ← fun a => (s2 a).2, ← fun a => (s2' a).2, sc] at this
  obtain ⟨a, -⟩ := Function.ne_iff.1 ((C.base M m.1 m.2.1).1.model.ne x homogeneous_relation_matrix)
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (mul_ne_zero (div_ne_zero pair_eq_code_of_equality (pow_ne_zero _ (s2 a).1.2.1))
    (div_ne_zero h_loc_4499 (pow_ne_zero _ (s2' a).1.2.1))))
end finite_scale_index.PadicLieComparison.Q
