import P.FilteredRationalSection_M42829
import P.CoordinateExtensionality_M29533
import P.MapPowAndAevalOfMapMulRight_M29272
import P.MatrixBoundsOfEntrywiseApprox_M26085
import P.FilterTopologyCondition_M86483
import P.ExistsUniformValuationBoundOfIsAlgebra_M37443

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.PolynomialSpecialization_21
open Matrix Complex finite_scale_index ArithmeticMatrix Filter
open finite_scale_index.analytic_on_complex_ball (sum_100 local_parameter)
open finite_scale_index.analytic_on_complex_ball.P (valuation_subring_coordinate_criterion intertwining_condition)

theorem exists_exponential_counting_parameters {ε J F A T G g C : ℝ} {j k : ℕ} (eventually_eq_of_equal_invariants : j ≠ 0) (ε0 : 0 < ε) (complex_block_matrix : 0 ≤ J) (symmetric_shear_conjugation : 0 ≤ g) (period_function_space : 0 ≤ G) (h1 : ε * J ^ j ≤ F)
    (h2 : F ^ k ≤ A * T ^ j) (h3 : 1 ≤ G * (g * J ^ 2)) (h4 : 1 + G ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2 ≤ C) : 1 ≤ C * (T ^ 2 * g ^ k) := by
  have a := pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) h1 k).trans h2) 2
  have c : 1 ≤ G ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2 * (T ^ 2 * g ^ k) ^ j := by
    rw [div_mul_eq_mul_div, one_le_div (by positivity)]
    calc (ε ^ k) ^ 2 ≤ (ε ^ k) ^ 2 * (G * (g * J ^ 2)) ^ (j * k) := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h3)
      _ = (G * g) ^ (j * k) * ((ε * J ^ j) ^ k) ^ 2 := by ring
      _ ≤ (G * g) ^ (j * k) * (A * T ^ j) ^ 2 := mul_le_mul_of_nonneg_left a (by positivity)
      _ = _ := by ring
  have is_compatible_lie_extension : 0 ≤ T ^ 2 * g ^ k := by positivity
  have K0 : 0 ≤ G ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2 := by positivity
  rcases le_total 1 (T ^ 2 * g ^ k) with n | n
  · exact one_le_mul_of_one_le_of_one_le (by linarith) n
  · exact c.trans (mul_le_mul (by linarith) (pow_le_of_le_one is_compatible_lie_extension n eventually_eq_of_equal_invariants) (pow_nonneg is_compatible_lie_extension j) (by linarith))

theorem valuation_bound_of_derivation_stability (x : LieHeightHypotheses) (commuting_span_involution_bound : analytic_on_complex_ball.complex_intermediate_field_bound.filter_topology_condition) {D : IsHypersurfacePresentation} {M k b r : ℕ} {θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (M0 : 0 < M) (ad_cube_apply_eq_ad_apply : 3 ∣ M) (evr_100 : 1 ≤ b)
    (h : analytic_matrix_data.AnalyticParametrization M k θ) : DirectSumDecomposition.FilteredRationalSection D θ (D.norm_kronecker_eq_mul M) 1 k b 1 := by
  obtain ⟨⟨𝒯, bounded_aeval_int, one⟩, com_109, exists_valuation_comparison_family, -, full⟩ := h
  have weighted_projectors_mul_inverse : ∀ γ ∈ D.norm_kronecker_eq_mul M, finite_scale_index.real_matrix_condition D.L D.y₀ γ := fun γ u => (((x.lv D M).1 γ).1 u).1
  have ta : ∀ γ ∈ D.norm_kronecker_eq_mul M, ∀ y ∈ D.X, θ (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k • θ y := fun γ u y v => funext fun i => (exists_valuation_comparison_family i).2 γ u y v
  obtain ⟨C₀, c, transfer_invariant_valuation_predicate, -⟩ := (x.cone D).2.2.2.2
  refine ⟨⟨one_pos, com_109, (one_mem (intertwining_condition D)).1, fun i => (bounded_aeval_int.integral_of_derivation_valuation_bounds i).1⟩, fun δ u => ⟨weighted_projectors_mul_inverse δ u, fun y v => ⟨_, ta δ u y v, by simp⟩⟩, ?_,
    fun y₁ u => ?_⟩
  · obtain ⟨𝒞, group_action_of_lie_data, local_orbit_comparison, H⟩ := commuting_span_involution_bound D M M0 ad_cube_apply_eq_ad_apply
    obtain ⟨C, hC⟩ := ((eventually_all_finite (l := atTop) (p := fun (a : D.CompactDomainData) (C : ℝ) => ∀ y ∈ a.set,
      1 ≤ C * (‖θ y‖ ^ 2 * sum_100 D y ^ k)) group_action_of_lie_data).2 fun a u => by
      obtain ⟨j, f, eventually_eq_of_equal_invariants, admissible_weight_valuation_bound_1, ε, ε0, l⟩ := H a u
      obtain ⟨P, p, e⟩ := full j (f ^ k) ⟨(intertwining_condition D).pow_mem admissible_weight_valuation_bound_1.1 k, fun γ g y v => by
        rw [Pi.pow_apply, admissible_weight_valuation_bound_1.2 γ g y v, mul_pow, ← pow_mul, mul_comm j, Pi.pow_apply]⟩
      obtain ⟨A, -, hA⟩ := fib_100.PolynomialDifferential_1.exists_uniform_lattice_bound_1 p
      obtain ⟨R, hR⟩ := a.exists_finite_valuation_cover_2.1.isBounded.exists_norm_le
      filter_upwards [eventually_ge_atTop (1 + (|C₀| * (1 + R) ^ c) ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2)] with C hC
      rintro y ⟨t, t0, z, m, tr⟩
      have hz := a.exists_finite_valuation_cover_2.2 m
      have tendsto_inv_pow_at_top_zero := (norm_nonneg z).trans (hR z m)
      have i : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
      exact exists_exponential_counting_parameters eventually_eq_of_equal_invariants.ne' ε0 (norm_nonneg _) (transfer_invariant_valuation_predicate y tr.1).1.le (by positivity) (l z m _ y i tr)
        (((norm_pow _ _).symm.trans (congrArg norm (e y tr.1))).trans_le (hA _)) ((transfer_invariant_valuation_predicate z hz).2.2.2.1.trans (mul_le_mul (mul_le_mul
          (le_abs_self _) (pow_le_pow_left₀ (by positivity) (by linarith [hR z m]) c) (by positivity) (abs_nonneg _))
          (analytic_on_complex_ball.Y.low x.aut a x.cone i hz tr) (transfer_invariant_valuation_predicate z hz).1.le (by positivity))) hC).exists
    refine ⟨C, fun y v => ?_⟩
    obtain ⟨γ, g, a, u, m⟩ := local_orbit_comparison y v
    have := hC a u _ m
    rw [ta γ g y v, norm_smul, norm_pow] at this
    rw [← (valuation_subring_coordinate_criterion x.cone (weighted_projectors_mul_inverse γ g) v).2.2, Pi.one_apply, norm_one]
    exact this.trans_eq (by ring)
  · obtain ⟨T, t, n⟩ := bounded_aeval_int.model.exists_bounded_eliminant_of_invariant_family y₁ u
    obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.1 (one T t)
    refine ⟨1, evr_100, MvPolynomial.X i₀, MvPolynomial.isHomogeneous_X _ _, by simpa using n, fun m => ?_⟩
    choose C hC using fun i => RationalBoxApproximation.PadicComplexRealization.filtered_independent_frame x.lv x.h_arg_5161 (RationalBoxApproximation.exists_exponential_counting_parameters x.lv x.cone x.canonical_height_criterion) M0 bounded_aeval_int t (h := (θ · i) ^ m)
      ((RationalBoxApproximation.function_subring_on D.X ℂ).pow_mem (bounded_aeval_int.integral_of_derivation_valuation_bounds i).2 m) (w := k * (1 + m)) (f := fun y => θ y i₀ * θ y i ^ m)
      (fun γ g y v => by simp only [ta γ g y v, Pi.smul_apply, smul_eq_mul]; ring) fun _ => by simp
    refine ⟨∑ i, |C i|, fun y v => ?_⟩
    have : Nonempty (Fin r) := ⟨i₀⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖θ y i‖
    have := hC i y v
    rw [norm_mul, norm_pow] at this
    rw [MvPolynomial.eval_X, ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi).antisymm (norm_le_pi_norm _ i), Pi.one_apply, norm_one]
    exact le_of_eq_of_le (by ring) (this.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))))
end ArithmeticAlgebra.PolynomialSpecialization_21
