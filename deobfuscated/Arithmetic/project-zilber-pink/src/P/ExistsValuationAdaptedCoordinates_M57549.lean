import P.IndependentResidueFamily_M16444
import P.Eval2SmulOfIsHomogeneous_M44642
import P.ExistsExponentialCountingParameters_M15206
import P.PadicComplexValuation_M14512

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomial_4
open Matrix Finset finite_scale_index finite_scale_index.RankedValueSpace finite_scale_index.PadicLieComparison finite_scale_index.PadicLieComparison.analytic_slice_decomposition

theorem sum_pow_le_power {X : ℝ} (h : 2 ≤ X) {a b c : ℕ} (e : a + b ≤ c) : a * X ^ b + 1 ≤ X ^ c :=
  (exists_uniform_valuation_bound_of_is_algebraic h a b).trans (pow_le_pow_right₀ (by linarith) (by omega))
theorem exists_valuation_adapted_coordinates {X : ℝ} (h : 2 ≤ X) {m c : ℕ} (e : m ≤ c) : m + 1 ≤ X ^ c := by simpa using sum_pow_le_power h (a := m) (b := 0) e
theorem Q.differential_elimination_bound {X : ℝ} (h : 2 ≤ X) {m j b c : ℕ} {z} (u : Q m (X ^ b) j z) (e : (2 * m + 3) ^ j + b ≤ c) : tangent_size (X ^ c) z :=
  algebra_bound_mono u (by have := sum_pow_le_power h e; push_cast at this; linarith)
theorem Q.reindex_bounded_family {X : ℝ} (h : 2 ≤ X) {m b c : ℕ} {z} (u : tangent_size (X ^ b) z) (e : b ≤ c) : Q m (X ^ c) 0 z :=
  algebra_bound_mono u (by rw [pow_zero, one_mul]; exact pow_le_pow_right₀ (by linarith) e)
theorem exists_bounded_annihilator_rat {R : ℕ} {z : ℂ} (h : is_dependent_over_set R z) : tangent_size (R + 1) z := by
  obtain ⟨P, p0, -, c, e⟩ := h
  refine root_size_le_coeff_bound_add_one ((Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).2 p0) (fun i => ?_) ((Polynomial.eval_map_algebraMap P z).trans e)
  rw [Polynomial.coeff_map]
  refine ⟨isIntegral_algebraMap, fun σ => ?_⟩
  rw [eq_intCast, map_intCast, Complex.norm_intCast]
  have : |(P.coeff i : ℝ)| ≤ R := by exact_mod_cast c i
  linarith [Real.add_one_le_exp (R : ℝ)]
theorem n746359 {R : ℕ} (b : ContainsSpecialLinear_1 R) : R + 1 ≤ 2 ^ R ^ 3 ∧ 2 ^ R ^ 3 ≤ 2 ^ R ^ 7 ∧ 4 * 2 ^ R ^ 7 ≤ A 1 R :=
  ⟨(iterated_power_bounds b).1, (iterated_power_bounds b).2.1, (iterated_power_bounds b).2.2.trans (PolynomialMethods.N.exi_138 R)⟩
theorem twice_bound_le_successor (k R : ℕ) : 2 * A k R ≤ A (k + 1) R := ((homogeneous_span_bound_of_nullstellensatz _).trans (PolynomialMethods.N.exi_138 _)).trans_eq (Function.iterate_succ_apply' _ k R).symm
theorem monotone_stage (R : ℕ) : Monotone (A · R) := monotone_nat_of_le_succ fun k => (Nat.le_mul_of_pos_left _ two_pos).trans (twice_bound_le_successor k R)
theorem aeval_eq_zero_iff_of_prime_relation : valuation_bound_apply_pair := fun σ τ _ _ R x z X b c h hx definable_coordinate_bounds i => by
  obtain ⟨P, zero_free_polydisc_iff_ring_bifiltration, e, t, n⟩ := definable_coordinate_bounds (i, ())
  have b' : 65536 ≤ R := b
  obtain ⟨r1, r2, add_le_mul_add_div⟩ := n746359 b
  have := eventually_cubic_difference_relation b
  have F := bounded_sum_of_degree_le (exists_valuation_adapted_coordinates h (le_refl (2 ^ R ^ 3)))
  have U := bounded_sum_filtration_reindex (σ := Unit) (k := R + 1) F (norm_sub_sq_le b (by omega) le_rfl)
  let y : σ × Unit ⊕ Unit → Polynomial ℂ := Sum.elim (fun a => .C (x a.1)) fun _ => .X
  have ev : ∀ t, (P.eval₂ Polynomial.C y).eval t = PolynomialMethods.ev (x, t) P := fun t =>
    (MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) _ _ _).trans (MvPolynomial.eval₂Hom_congr (RingHom.ext fun _ => Polynomial.eval_C)
      (funext (Sum.forall.2 ⟨fun _ => Polynomial.eval_C, fun _ => Polynomial.eval_X⟩)) rfl)
  have k := U.ev (j := 0) (PowerSeries.C (R := ℂ)) (x := Polynomial.coeToPowerSeries.ringHom ∘ y) zero_free_polydisc_iff_ring_bifiltration.1 (norm_sub_sq_le b le_rfl (by
    simpa [WeightedAutomorphyFactor.ι] using c)) (fun μ => monomial_of_coeff_property F 0 (.reindex_bounded_family h (algebra_bound_mono (exists_bounded_annihilator_rat (zero_free_polydisc_iff_ring_bifiltration.2 μ)) (exists_valuation_adapted_coordinates h le_rfl)) (by omega))) (Sum.forall.2
      ⟨fun a => (congrArg (T _ _ _) (Polynomial.coe_C (x a.1))).mpr (monomial_of_coeff_property F 0 (.reindex_bounded_family (b := 1) h ((pow_one X).symm ▸ hx _) (by omega))),
        fun _ => (congrArg (T _ _ _) Polynomial.coe_X).mpr (monomial_of_coeff_property F _ F.tendsto_of_flat_valuation_transfer)⟩)
  rw [← show Polynomial.coeToPowerSeries.ringHom.comp Polynomial.C = PowerSeries.C from RingHom.ext Polynomial.coe_C,
    ← MvPolynomial.eval₂_comp_left] at k
  have n1 := exists_exponential_counting_parameters b le_rfl (show 2 * (0 + 2 * R + 1) ≤ R ^ 3 by omega)
  refine algebra_bound_mono (coordinate_derivative_of_simple_root (P := P.eval₂ Polynomial.C y) (n := R + 1) (fun q => n (by rw [← ev, q, Polynomial.eval_zero])) (Nat.lt_succ_of_le
    ((MvPolynomial.aeval_natDegree_le P zero_free_polydisc_iff_ring_bifiltration.1 y (Sum.forall.2 ⟨fun _ => (Polynomial.natDegree_C _).trans_le zero_le_one,
      fun _ => Polynomial.natDegree_X_le⟩)).trans_eq (mul_one R))) (fun l => (congrArg (tangent_size _) (Polynomial.coeff_coe _ l.1)).mp
        ((k _ ((Finsupp.degree_single _ _).trans_lt l.2)).differential_elimination_bound h le_rfl))
    ((ev _).trans e)) (sum_pow_le_power h ?_)
  omega
theorem augmented_inverse_family (homogeneous_system_of_integral_extension : etale_solution_specialization_lift) : polynomial_extension_condition := fun D C s K N g R fd b c cont_diff_at_smul_fderiv_apply d J ⟨n, υ, _, dependent_pair_germ_bound, _, _, lie_generators_eq_smul, pr⟩ _ l X x ψ W h _ f hf i ν e => by
  have b' : 65536 ≤ R := b
  obtain ⟨r1, r2, add_le_mul_add_div⟩ := n746359 b
  have := eventually_cubic_difference_relation b
  have n1 := exists_exponential_counting_parameters b le_rfl (show 2 * ((J + 2) * (2 * R + 13)) ≤ R ^ 3 by
    have := Nat.mul_le_mul (show J + 2 ≤ 3 * R by omega) (show 2 * R + 13 ≤ 3 * R by omega)
    rw [mul_mul_mul_comm] at this; omega)
  have : A 1 R ≤ A 4 R ∧ A 4 R ≤ A 5 R ∧ 2 * A 5 R ≤ A 7 R := ⟨monotone_stage R (by omega), monotone_stage R (by omega), (twice_bound_le_successor 5 R).trans (monotone_stage R (by omega))⟩
  refine (polynomial_representation_bound_1 (J := J) (bounded_sum_of_degree_le (exists_valuation_adapted_coordinates h (show 2 ^ R ^ 3 ≤ A 5 R by omega))) (fun _ _ => representation_inv_mul) ⟨by have := cont_diff_at_smul_fderiv_apply.1; omega, fun i a b =>
    s.hH.2.1 ▸ (cont_diff_at_smul_fderiv_apply.2 i a b).trans (by omega)⟩ ((Nat.factorial_le_pow _).trans (norm_sub_sq_le b (cont_diff_at_smul_fderiv_apply.1.trans R.le_succ) (cont_diff_at_smul_fderiv_apply.1.trans R.le_succ)))
    (norm_sub_sq_le b (by omega) (by omega)) (norm_sub_sq_le b le_rfl (by have := dependent_pair_germ_bound.1; rw [Fintype.card_fin] at this; omega)) cont_diff_at_smul_fderiv_apply.1 (by omega) (fun _ => id) pr f
    (fun i => .reindex_bounded_family h (aeval_eq_zero_iff_of_prime_relation _ _ (A 4 R) _ _ X (show 65536 ≤ _ by omega) (by rw [Fintype.card_fin]; omega) h (fun j => (congrArg (tangent_size X) (f.pt.1 _)).mp (hf j 0 (by simp)))
      (homogeneous_system_of_integral_extension D C s K N g R fd b c cont_diff_at_smul_fderiv_apply n υ dependent_pair_germ_bound lie_generators_eq_smul x) i) (Function.iterate_add_apply _ 1 4 R).ge)
    (fun j ν l => .reindex_bounded_family (b := 1) h ((pow_one X).symm ▸ hf j ν (by omega)) (by omega)) i ν (by omega)).differential_elimination_bound h (by omega)
theorem exists_uniform_number_field_bound (s : HomogeneousMonomialCircuit) (d R : ℕ) (b : ContainsSpecialLinear_1 R) (cont_diff_at_smul_fderiv_apply : projective_point_field_condition s.s.L R) (X : ℝ) (W : complex_coordinate_condition s.s.N (MvPowerSeries (Fin d) ℂ)) (h : 2 ≤ X)
    (u : ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → tangent_size X ((W i).coeff ν)) : (∀ i j, tangent_size (X ^ A 1 R) (M₁ W i j)) ∧ ∀ i j, tangent_size (X ^ A 1 R) (M₂ W i j) := by
  have b' : 65536 ≤ R := b
  obtain ⟨r1, r2, add_le_mul_add_div⟩ := n746359 b
  have := eventually_cubic_difference_relation b
  have n1 := exists_exponential_counting_parameters (m := R) b (by omega) (show 18 ≤ R ^ 3 by omega)
  exact (small (bounded_sum_of_degree_le (exists_valuation_adapted_coordinates h (le_refl R))) (fun _ _ => representation_inv_mul) ⟨cont_diff_at_smul_fderiv_apply.1, s.hH.2.1 ▸ cont_diff_at_smul_fderiv_apply.2⟩ (by omega) fun i ν l =>
    .reindex_bounded_family (b := 1) h ((pow_one X).symm ▸ u i ν (by omega)) (by omega)).imp (fun k i j => (k i j).differential_elimination_bound h (by omega)) fun k i j => (k i j).differential_elimination_bound h (by omega)

end PolynomialMethods.ArithmeticPolynomial_4
