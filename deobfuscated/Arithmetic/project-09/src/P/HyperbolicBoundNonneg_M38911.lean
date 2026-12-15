import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.ExistsDiagonalSpecialization_M80560
import P.DifferentiableMvPolynomialEval_M19857
import P.EvalDividedDifference_M08112

noncomputable section

open Metric Set Filter Topology

namespace w_arith.Hyperbolic_1

open DifferentialIntegration.polynomial_bound_of_box_measure.BoundedPolynomialDerivative DifferentialIntegration.polynomial_bound_of_box_measure.PolynomialDifferentiation_5
  DifferentialIntegration.polynomial_bound_of_box_measure.ComplexRootSets

variable {n : ℕ}

private def polynomial_coefficient_transform (P : Polynomial (MvPolynomial (Fin n) ℂ)) (j : ℕ) : Polynomial (MvPolynomial (Fin n) ℂ) :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    if j < k then Polynomial.C (P.coeff k) * Polynomial.X ^ (k - 1 - j) else 0

private def specialize_coefficients_1 (P : Polynomial (MvPolynomial (Fin n) ℂ)) (ξ : Space_1 n) : Polynomial ℂ :=
  P.map (MvPolynomial.eval ξ)

private def root_embedding_sum (Z : SeparatingFormFamily n) (b : Polynomial (MvPolynomial (Fin n) ℂ)) (h : Space_1 n × ℂ → ℂ) (j : ℕ)
    (ξ : Space_1 n) : ℂ :=
  ∑ r ∈ (specialize_coefficients_1 Z.eqn ξ).roots.toFinset, h (ξ, r) * eval_nested_mv_polynomial b (ξ, r) * eval_nested_mv_polynomial (polynomial_coefficient_transform Z.eqn j) (ξ, r)

private theorem eval_nested_eq_specialized (P : Polynomial (MvPolynomial (Fin n) ℂ)) (j : ℕ) (ξ : Space_1 n) (r : ℂ) :
    eval_nested_mv_polynomial (polynomial_coefficient_transform P j) (ξ, r) = polynomial_expansion_term (specialize_coefficients_1 P ξ) P.natDegree j r := by
  simp only [eval_nested_mv_polynomial, polynomial_coefficient_transform, polynomial_expansion_term, specialize_coefficients_1, Polynomial.eval₂_finsetSum, Polynomial.coeff_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

private theorem nat_degree_specialize_eq (Z : SeparatingFormFamily n) (ξ : Space_1 n) :
    (specialize_coefficients_1 Z.eqn ξ).natDegree = Z.eqn.natDegree :=
  Z.monic.natDegree_map _

private theorem specialized_equations_ne_zero (Z : SeparatingFormFamily n) (ξ : Space_1 n) : specialize_coefficients_1 Z.eqn ξ ≠ 0 :=
  (Z.monic.map _).ne_zero

private theorem mem_system_of_mem_roots (Z : SeparatingFormFamily n) {ξ : Space_1 n} {r : ℂ} (hξ : MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral ≠ 0)
    (hr : r ∈ (specialize_coefficients_1 Z.eqn ξ).roots.toFinset) : (ξ, r) ∈ Z.homogeneous_system_of_integral_extension := by
  refine ⟨?_, hξ⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (specialized_equations_ne_zero Z ξ), Polynomial.IsRoot.def] at hr
  simpa [eval_nested_mv_polynomial, specialize_coefficients_1, Polynomial.eval_map] using hr

private theorem two_mem_specialized_roots (Z : SeparatingFormFamily n) {p : Space_1 n × ℂ} (hp : p ∈ Z.homogeneous_system_of_integral_extension) :
    p.2 ∈ (specialize_coefficients_1 Z.eqn p.1).roots.toFinset := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (specialized_equations_ne_zero Z p.1), Polynomial.IsRoot.def]
  simpa [eval_nested_mv_polynomial, specialize_coefficients_1, Polynomial.eval_map] using hp.1

private theorem sum_over_fiber_coefficients (Z : SeparatingFormFamily n) (a b : Polynomial (MvPolynomial (Fin n) ℂ))
    (hab : a * Z.eqn + b * Z.eqn.derivative = Polynomial.C Z.scaled_ball_mean_le_integral) (h : Space_1 n × ℂ → ℂ) (p : Space_1 n × ℂ)
    (hp : p ∈ Z.homogeneous_system_of_integral_extension) : ∑ j ∈ Finset.range Z.eqn.natDegree, root_embedding_sum Z b h j p.1 * p.2 ^ j =
      MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral * h p := by
  have scaled_root_bound : (specialize_coefficients_1 Z.eqn p.1).IsRoot p.2 := by
    have := two_mem_specialized_roots Z hp
    rwa [Multiset.mem_toFinset, Polynomial.mem_roots (specialized_equations_ne_zero Z p.1)] at this
  have hb : eval_nested_mv_polynomial b p * (specialize_coefficients_1 Z.eqn p.1).derivative.eval p.2 = MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral := by
    have := congrArg (fun q => (q.map (MvPolynomial.eval p.1)).eval p.2) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.map_C, Polynomial.eval_C, ← Polynomial.derivative_map] at this
    have h0 : (Z.eqn.map (MvPolynomial.eval p.1)).eval p.2 = 0 := scaled_root_bound
    rw [h0, mul_zero, zero_add] at this
    simpa [eval_nested_mv_polynomial, specialize_coefficients_1, Polynomial.eval_map] using this
  have key := eval_root_interpolation (nat_degree_specialize_eq Z p.1).le (specialized_equations_ne_zero Z p.1)
    (fun r => h (p.1, r) * eval_nested_mv_polynomial b (p.1, r)) scaled_root_bound
  simp only [root_embedding_sum, eval_nested_eq_specialized]
  rw [key, mul_assoc, Prod.mk.eta, hb, mul_comm]


private theorem hyperbolic_bound_nonneg (ξ : Space_1 n) : 0 ≤ exists_bounded_radical_certificate ξ :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem radical_certificate_le_card_cube (ξ : Space_1 n) : exists_bounded_radical_certificate ξ ≤ n * (1 + ‖ξ‖) ^ 2 := by
  have h1 : exists_bounded_radical_certificate ξ ≤ n * ‖ξ‖ ^ 2 := by
    unfold exists_bounded_radical_certificate
    calc ∑ i, ‖ξ i‖ ^ 2 ≤ ∑ _i : Fin n, ‖ξ‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm ξ i) 2
      _ = n * ‖ξ‖ ^ 2 := by simp
  have h2 : ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  calc exists_bounded_radical_certificate ξ ≤ n * ‖ξ‖ ^ 2 := h1
    _ ≤ n * (1 + ‖ξ‖) ^ 2 := by gcongr

private theorem exists_local_chart_through_point (hS : BoxMeasureSpace) (Z : SeparatingFormFamily n) : ∃ a₀ : ℕ, ∀ p ∈ Z.homogeneous_system_of_integral_extension,
    ‖p.2‖ ≤ (2 + exists_bounded_radical_certificate p.1) ^ a₀ ∧ ∃ t, Z.evaluation_chart_condition (ball p.1 (Z.field_tower_derivation_property_of_uniformity a₀ p.1)) t ∧ t p.1 = p.2 := by
  obtain ⟨-, -, exi_115⟩ := hS n 0 0 Z Fin.elim0
  obtain ⟨a₀, ha₀⟩ := exi_115.exists
  refine ⟨a₀, fun p hp => ⟨(ha₀ p hp).2.1, ?_⟩⟩
  obtain ⟨t, ht, ht₀, -⟩ := (ha₀ p hp).2.2
  exact ⟨t, ht, ht₀⟩

private theorem nested_polynomial_growth_bound (M : Polynomial (MvPolynomial (Fin n) ℂ)) (a₀ : ℕ) : ∃ (K : ℝ) (k : ℕ), 0 ≤ K ∧
    ∀ (ξ : Space_1 n) (r : ℂ), ‖r‖ ≤ (2 + exists_bounded_radical_certificate ξ) ^ a₀ → ‖eval_nested_mv_polynomial M (ξ, r)‖ ≤ K * (1 + ‖ξ‖) ^ k := by
  obtain ⟨C, k, hC⟩ := norm_eval_le_of_unit_polydisc M
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (by simpa using hC 0 0)
  refine ⟨C * (2 * (n + 2) ^ a₀) ^ k, k + 2 * a₀ * k, by positivity, fun ξ r hr => ?_⟩
  have hu : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have h2 : 2 + exists_bounded_radical_certificate ξ ≤ (n + 2) * (1 + ‖ξ‖) ^ 2 := by
    have := radical_certificate_le_card_cube ξ
    nlinarith [one_le_pow₀ (n := 2) hu]
  have h3 : (2 + exists_bounded_radical_certificate ξ) ^ a₀ ≤ ((n + 2) * (1 + ‖ξ‖) ^ 2) ^ a₀ :=
    pow_le_pow_left₀ (by linarith [hyperbolic_bound_nonneg ξ]) h2 a₀
  have h4 : 1 ≤ ((n + 2 : ℝ) * (1 + ‖ξ‖) ^ 2) ^ a₀ :=
    one_le_pow₀ (by nlinarith [one_le_pow₀ (n := 2) hu])
  have h5 : 1 + ‖r‖ ≤ 2 * (n + 2) ^ a₀ * (1 + ‖ξ‖) ^ (2 * a₀) := by
    rw [mul_pow, ← pow_mul] at h3 h4
    linarith
  calc ‖eval_nested_mv_polynomial M (ξ, r)‖ ≤ C * (1 + ‖ξ‖) ^ k * (1 + ‖r‖) ^ k := hC ξ r
    _ ≤ C * (1 + ‖ξ‖) ^ k * (2 * (n + 2) ^ a₀ * (1 + ‖ξ‖) ^ (2 * a₀)) ^ k := by gcongr
    _ = C * (2 * (n + 2) ^ a₀) ^ k * (1 + ‖ξ‖) ^ (k + 2 * a₀ * k) := by
      rw [mul_pow, ← pow_mul, pow_add]; ring

private theorem exists_polynomial_growth_bound_1 (hS : BoxMeasureSpace) (Z : SeparatingFormFamily n) (b : Polynomial (MvPolynomial (Fin n) ℂ))
    (h : Space_1 n × ℂ → ℂ) (hg : ∃ (B : ℝ) (a : ℕ), ∀ p ∈ Z.homogeneous_system_of_integral_extension, ‖h p‖ ≤ B * (1 + exists_bounded_radical_certificate p.1) ^ a) (j : ℕ) :
    ∃ (K : ℝ) (k : ℕ), ∀ ξ, MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral ≠ 0 → ‖root_embedding_sum Z b h j ξ‖ ≤ K * (1 + ‖ξ‖) ^ k := by
  obtain ⟨B, a, hB⟩ := hg
  obtain ⟨a₀, ha₀⟩ := exists_local_chart_through_point hS Z
  obtain ⟨padic_matrix_set_transform, analytic_growth_bound_of_local_estimates, h_arg_6605, h_le_5319⟩ := nested_polynomial_growth_bound b a₀
  obtain ⟨paired_coordinate_map_1, triple_iterate_le_of_ack_bound, h_arg_3008, h_le_7507⟩ := nested_polynomial_growth_bound (polynomial_coefficient_transform Z.eqn j) a₀
  set L : ℝ := |B| * (n + 1) ^ a * padic_matrix_set_transform * paired_coordinate_map_1
  refine ⟨Z.eqn.natDegree * L, 2 * a + analytic_growth_bound_of_local_estimates + triple_iterate_le_of_ack_bound, fun ξ hξ => ?_⟩
  have hu : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have h_loc_5629 : ∀ r ∈ (specialize_coefficients_1 Z.eqn ξ).roots.toFinset,
      ‖h (ξ, r) * eval_nested_mv_polynomial b (ξ, r) * eval_nested_mv_polynomial (polynomial_coefficient_transform Z.eqn j) (ξ, r)‖ ≤ L * (1 + ‖ξ‖) ^ (2 * a + analytic_growth_bound_of_local_estimates + triple_iterate_le_of_ack_bound) := by
    intro r hr
    have hp := mem_system_of_mem_roots Z hξ hr
    have hr₀ : ‖r‖ ≤ (2 + exists_bounded_radical_certificate ξ) ^ a₀ := (ha₀ _ hp).1
    have hh : ‖h (ξ, r)‖ ≤ |B| * (n + 1) ^ a * (1 + ‖ξ‖) ^ (2 * a) := by
      have h1 : 1 + exists_bounded_radical_certificate ξ ≤ (n + 1) * (1 + ‖ξ‖) ^ 2 := by
        have := radical_certificate_le_card_cube ξ
        nlinarith [one_le_pow₀ (n := 2) hu]
      calc ‖h (ξ, r)‖ ≤ B * (1 + exists_bounded_radical_certificate ξ) ^ a := hB _ hp
        _ ≤ |B| * (1 + exists_bounded_radical_certificate ξ) ^ a := by
          gcongr
          · exact pow_nonneg (by linarith [hyperbolic_bound_nonneg ξ]) a
          · exact le_abs_self B
        _ ≤ |B| * ((n + 1) * (1 + ‖ξ‖) ^ 2) ^ a := by
          gcongr
          linarith [hyperbolic_bound_nonneg ξ]
        _ = |B| * (n + 1) ^ a * (1 + ‖ξ‖) ^ (2 * a) := by rw [mul_pow, ← pow_mul]; ring
    rw [norm_mul, norm_mul]
    calc ‖h (ξ, r)‖ * ‖eval_nested_mv_polynomial b (ξ, r)‖ * ‖eval_nested_mv_polynomial (polynomial_coefficient_transform Z.eqn j) (ξ, r)‖
        ≤ (|B| * (n + 1) ^ a * (1 + ‖ξ‖) ^ (2 * a)) * (padic_matrix_set_transform * (1 + ‖ξ‖) ^ analytic_growth_bound_of_local_estimates) * (paired_coordinate_map_1 * (1 + ‖ξ‖) ^ triple_iterate_le_of_ack_bound) := by
          gcongr
          · exact h_le_5319 ξ r hr₀
          · exact h_le_7507 ξ r hr₀
      _ = L * (1 + ‖ξ‖) ^ (2 * a + analytic_growth_bound_of_local_estimates + triple_iterate_le_of_ack_bound) := by simp only [L, pow_add]; ring
  have hcard : ((specialize_coefficients_1 Z.eqn ξ).roots.toFinset.card : ℝ) ≤ Z.eqn.natDegree := by
    have := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (specialize_coefficients_1 Z.eqn ξ))
    rw [nat_degree_specialize_eq] at this
    exact_mod_cast this
  have hL : 0 ≤ L := by positivity
  calc ‖root_embedding_sum Z b h j ξ‖ ≤ ∑ r ∈ (specialize_coefficients_1 Z.eqn ξ).roots.toFinset,
        ‖h (ξ, r) * eval_nested_mv_polynomial b (ξ, r) * eval_nested_mv_polynomial (polynomial_coefficient_transform Z.eqn j) (ξ, r)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ (specialize_coefficients_1 Z.eqn ξ).roots.toFinset, L * (1 + ‖ξ‖) ^ (2 * a + analytic_growth_bound_of_local_estimates + triple_iterate_le_of_ack_bound) := Finset.sum_le_sum h_loc_5629
    _ = (specialize_coefficients_1 Z.eqn ξ).roots.toFinset.card * (L * (1 + ‖ξ‖) ^ (2 * a + analytic_growth_bound_of_local_estimates + triple_iterate_le_of_ack_bound)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Z.eqn.natDegree * (L * (1 + ‖ξ‖) ^ (2 * a + analytic_growth_bound_of_local_estimates + triple_iterate_le_of_ack_bound)) := by gcongr
    _ = Z.eqn.natDegree * L * (1 + ‖ξ‖) ^ (2 * a + analytic_growth_bound_of_local_estimates + triple_iterate_le_of_ack_bound) := by ring

private theorem separable_specialization_1 (Z : SeparatingFormFamily n) {ξ : Space_1 n} (hξ : MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral ≠ 0) :
    (specialize_coefficients_1 Z.eqn ξ).Separable := by
  obtain ⟨a, b, hab⟩ := Z.exists_integer_of_power_basis_exists_root
  have is_unit_of_matrix_base_change := congrArg (Polynomial.map (MvPolynomial.eval ξ)) hab
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map] at is_unit_of_matrix_base_change
  unfold Polynomial.Separable IsCoprime
  refine ⟨Polynomial.C (MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral)⁻¹ * a.map (MvPolynomial.eval ξ),
    Polynomial.C (MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral)⁻¹ * b.map (MvPolynomial.eval ξ), ?_⟩
  calc Polynomial.C (MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral)⁻¹ * a.map (MvPolynomial.eval ξ) * specialize_coefficients_1 Z.eqn ξ +
        Polynomial.C (MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral)⁻¹ * b.map (MvPolynomial.eval ξ) *
          Polynomial.derivative (specialize_coefficients_1 Z.eqn ξ)
      = Polynomial.C (MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral)⁻¹ * (a.map (MvPolynomial.eval ξ) * specialize_coefficients_1 Z.eqn ξ +
          b.map (MvPolynomial.eval ξ) * Polynomial.derivative (specialize_coefficients_1 Z.eqn ξ)) := by ring
    _ = Polynomial.C (MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral)⁻¹ * Polynomial.C (MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral) := by
      rw [specialize_coefficients_1, is_unit_of_matrix_base_change]
    _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hξ, Polynomial.C_1]

private theorem differentiable_at_regular_parameter (hS : BoxMeasureSpace) (Z : SeparatingFormFamily n) (b : Polynomial (MvPolynomial (Fin n) ℂ))
    (h : Space_1 n × ℂ → ℂ) (hh : Z.complex_kernel_condition h) (j : ℕ) (h_loc_13854 : Space_1 n) (hξ : MvPolynomial.eval h_loc_13854 Z.scaled_ball_mean_le_integral ≠ 0) :
    DifferentiableAt ℂ (root_embedding_sum Z b h j) h_loc_13854 := by
  obtain ⟨a₀, ha₀⟩ := exists_local_chart_through_point hS Z
  obtain ⟨R, hR⟩ : ∃ R, R = (specialize_coefficients_1 Z.eqn h_loc_13854).roots.toFinset := ⟨_, rfl⟩
  obtain ⟨ρ, h_loc_19799⟩ : ∃ ρ, ρ = Z.field_tower_derivation_property_of_uniformity a₀ h_loc_13854 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    have h1 : 0 < ‖MvPolynomial.eval h_loc_13854 Z.scaled_ball_mean_le_integral‖ := norm_pos_iff.2 hξ
    have h2 : 0 < 2 + exists_bounded_radical_certificate h_loc_13854 := by linarith [hyperbolic_bound_nonneg h_loc_13854]
    rw [h_loc_19799, SeparatingFormFamily.field_tower_derivation_property_of_uniformity]
    positivity
  have hcard : R.card = Z.eqn.natDegree := by
    rw [hR, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (separable_specialization_1 Z hξ)),
      IsAlgClosed.card_roots_eq_natDegree, nat_degree_specialize_eq]
  have hex : ∀ r : R, ∃ t, Z.evaluation_chart_condition (ball h_loc_13854 ρ) t ∧ t h_loc_13854 = r := fun r => by
    obtain ⟨t, h1, h2⟩ := (ha₀ (h_loc_13854, r.1) (mem_system_of_mem_roots Z hξ (hR ▸ r.2))).2
    exact ⟨t, h_loc_19799 ▸ h1, h2⟩
  choose t ht ht₀ using hex
  have hcont : ∀ r, ContinuousAt (t r) h_loc_13854 := fun r =>
    ((ht r).2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).continuousAt
  have eva_108 : ∀ᶠ ξ in 𝓝 h_loc_13854, ∀ r r' : R, r ≠ r' → t r ξ ≠ t r' ξ := by
    refine Filter.eventually_all.2 fun r => Filter.eventually_all.2 fun r' => ?_
    by_cases h_loc_5812 : r = r'
    · exact Filter.Eventually.of_forall fun _ h' => absurd h_loc_5812 h'
    · have : t r h_loc_13854 ≠ t r' h_loc_13854 := by
        rw [ht₀, ht₀]; exact fun e => h_loc_5812 (Subtype.ext e)
      exact ((hcont r).sub (hcont r')).eventually_ne (sub_ne_zero.2 this) |>.mono
        fun _ h' _ e => h' (sub_eq_zero.2 e)
  have hball : ∀ᶠ ξ in 𝓝 h_loc_13854, ξ ∈ ball h_loc_13854 ρ := isOpen_ball.mem_nhds (mem_ball_self hρ)
  have heq : root_embedding_sum Z b h j =ᶠ[𝓝 h_loc_13854] fun ξ => ∑ r : R,
      h (ξ, t r ξ) * eval_nested_mv_polynomial b (ξ, t r ξ) * eval_nested_mv_polynomial (polynomial_coefficient_transform Z.eqn j) (ξ, t r ξ) := by
    filter_upwards [eva_108, hball] with ξ h_ne_zero_915 h_mem_1352
    have hinj : Function.Injective fun r : R => t r ξ := fun r r' e => by
      by_contra h_loc_5812; exact h_ne_zero_915 r r' h_loc_5812 e
    have hsub : Finset.univ.image (fun r : R => t r ξ) ⊆ (specialize_coefficients_1 Z.eqn ξ).roots.toFinset := by
      intro s hs
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hs
      have hp : (ξ, t r ξ) ∈ Z.homogeneous_system_of_integral_extension := (ht r).2.2 ξ h_mem_1352
      show t r ξ ∈ (specialize_coefficients_1 Z.eqn ξ).roots.toFinset
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (specialized_equations_ne_zero Z ξ), Polynomial.IsRoot.def]
      simpa [eval_nested_mv_polynomial, specialize_coefficients_1, Polynomial.eval_map] using hp.1
    have h_loc_4613 : Finset.univ.image (fun r : R => t r ξ) = (specialize_coefficients_1 Z.eqn ξ).roots.toFinset := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hcard]
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (nat_degree_specialize_eq Z ξ).le)
    unfold root_embedding_sum
    rw [← h_loc_4613, Finset.sum_image fun r _ r' _ e => hinj e]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  refine DifferentiableAt.fun_sum fun r _ => ?_
  have htd : DifferentiableAt ℂ (t r) h_loc_13854 := (ht r).2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have h_le_545 : DifferentiableAt ℂ (fun ξ => h (ξ, t r ξ)) h_loc_13854 :=
    (hh _ _ (ht r)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  exact (h_le_545.mul (differentiable_at_nested_eval b htd)).mul (differentiable_at_nested_eval _ htd)

private theorem differentiable_cleared_function (f : Space_1 n → ℂ) (D : MvPolynomial (Fin n) ℂ)
    (hd : ∀ ξ, MvPolynomial.eval ξ D ≠ 0 → DifferentiableAt ℂ f ξ) (K : ℝ) (k : ℕ)
    (hK : ∀ ξ, MvPolynomial.eval ξ D ≠ 0 → ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ k) :
    Differentiable ℂ fun ξ => MvPolynomial.eval ξ D ^ 2 * f ξ := by
  intro h_loc_13854
  have hu := differentiable_mv_polynomial_eval D
  by_cases h₀ : MvPolynomial.eval h_loc_13854 D = 0
  · have hball : ∀ᶠ ξ in 𝓝 h_loc_13854, ‖MvPolynomial.eval ξ D * f ξ‖ ≤
        (|K| * (2 + ‖h_loc_13854‖) ^ k) * ‖MvPolynomial.eval ξ D‖ := by
      filter_upwards [Metric.ball_mem_nhds h_loc_13854 one_pos] with ξ hξ
      by_cases h_loc_7967 : MvPolynomial.eval ξ D = 0
      · simp [h_loc_7967]
      · rw [norm_mul, mul_comm]
        gcongr
        have hle : ‖ξ‖ ≤ ‖h_loc_13854‖ + 1 := by
          have := norm_le_norm_add_norm_sub' ξ h_loc_13854
          rw [mem_ball, dist_eq_norm] at hξ
          linarith
        calc ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ k := hK ξ h_loc_7967
          _ ≤ |K| * (1 + ‖ξ‖) ^ k := by gcongr; exact le_abs_self K
          _ ≤ |K| * (2 + ‖h_loc_13854‖) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) (abs_nonneg K)
    have h_loc_11790 : (fun ξ => MvPolynomial.eval ξ D * f ξ) =O[𝓝 h_loc_13854] fun ξ => MvPolynomial.eval ξ D :=
      Asymptotics.IsBigO.of_bound _ hball
    have ht : Tendsto (fun ξ => MvPolynomial.eval ξ D) (𝓝 h_loc_13854) (𝓝 0) := by
      simpa [h₀] using (hu h_loc_13854).continuousAt.tendsto
    have ho₁ : (fun ξ => MvPolynomial.eval ξ D) =o[𝓝 h_loc_13854] fun _ => (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 ht
    have h_loc_6777 : (fun ξ => MvPolynomial.eval ξ D) =O[𝓝 h_loc_13854] fun ξ => ‖ξ - h_loc_13854‖ := by
      simpa [h₀] using (hu h_loc_13854).hasFDerivAt.isBigO_sub.norm_right
    have h_loc_3471 : (fun ξ => MvPolynomial.eval ξ D ^ 2 * f ξ) =o[𝓝 h_loc_13854] fun ξ => ‖ξ - h_loc_13854‖ * 1 :=
      (h_loc_6777.mul_isLittleO (h_loc_11790.trans_isLittleO ho₁)).congr_left fun ξ => by ring
    have hfd : HasFDerivAt (fun ξ => MvPolynomial.eval ξ D ^ 2 * f ξ) (0 : Space_1 n →L[ℂ] ℂ) h_loc_13854 := by
      rw [hasFDerivAt_iff_isLittleO]
      simp only [h₀, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
        zero_apply]
      have h₂ : (fun ξ : Space_1 n => ‖ξ - h_loc_13854‖ * 1) =O[𝓝 h_loc_13854] fun ξ => ξ - h_loc_13854 := by
        simpa using (Asymptotics.isBigO_refl (fun ξ : Space_1 n => ξ - h_loc_13854) (𝓝 h_loc_13854)).norm_left
      simpa using h_loc_3471.trans_isBigO h₂
    exact hfd.differentiableAt
  · exact ((hu h_loc_13854).pow 2).mul (hd h_loc_13854 h₀)

private theorem exists_growth_bound_square_mul (f : Space_1 n → ℂ) (D : MvPolynomial (Fin n) ℂ) (K : ℝ) (k : ℕ)
    (hK : ∀ ξ, MvPolynomial.eval ξ D ≠ 0 → ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ k) :
    ∃ (K' : ℝ) (k' : ℕ), ∀ ξ, ‖MvPolynomial.eval ξ D ^ 2 * f ξ‖ ≤ K' * (1 + ‖ξ‖) ^ k' := by
  obtain ⟨C, m, hC⟩ := exists_boundary_eval_norm_le D
  refine ⟨C ^ 2 * |K|, 2 * m + k, fun ξ => ?_⟩
  have h1 : 0 ≤ 1 + ‖ξ‖ := by positivity
  by_cases hξ : MvPolynomial.eval ξ D = 0
  · simp only [hξ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, norm_zero]
    positivity
  · rw [norm_mul, norm_pow]
    have hf : ‖f ξ‖ ≤ |K| * (1 + ‖ξ‖) ^ k := (hK ξ hξ).trans (by gcongr; exact le_abs_self K)
    have hD : ‖MvPolynomial.eval ξ D‖ ^ 2 ≤ (C * (1 + ‖ξ‖) ^ m) ^ 2 := by
      gcongr
      exact hC ξ
    calc ‖MvPolynomial.eval ξ D‖ ^ 2 * ‖f ξ‖ ≤ (C * (1 + ‖ξ‖) ^ m) ^ 2 * (|K| * (1 + ‖ξ‖) ^ k) := by
          gcongr
      _ = C ^ 2 * |K| * (1 + ‖ξ‖) ^ (2 * m + k) := by ring

theorem polynomial_bound_from_box_measure : polynomial_bound_of_box_measure := by
  intro _ hS n Z
  obtain ⟨a, b, hab⟩ := Z.exists_integer_of_power_basis_exists_root
  refine ⟨3, fun h hh hg => ?_⟩
  have key : ∀ j, ∃ M : MvPolynomial (Fin n) ℂ, ∀ ξ,
      MvPolynomial.eval ξ M = MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral ^ 2 * root_embedding_sum Z b h j ξ := by
    intro j
    obtain ⟨K, k, hK⟩ := exists_polynomial_growth_bound_1 hS Z b h hg j
    obtain ⟨K', k', hK'⟩ := exists_growth_bound_square_mul _ Z.scaled_ball_mean_le_integral K k hK
    exact polynomial_of_entire_polynomial_growth _
      (differentiable_cleared_function _ Z.scaled_ball_mean_le_integral (differentiable_at_regular_parameter hS Z b h hh j) K k hK) K' k' hK'
  choose M hM using key
  refine ⟨∑ j ∈ Finset.range Z.eqn.natDegree, Polynomial.C (M j) * Polynomial.X ^ j, ?_, ?_⟩
  · have hd := Z.degree_pos
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := Z.eqn.natDegree - 1) ?_) (by omega)
    intro j hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by simp at hj; omega)
  · intro p hp
    have := sum_over_fiber_coefficients Z a b hab h p hp
    simp only [eval_nested_mv_polynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, hM]
    calc ∑ j ∈ Finset.range Z.eqn.natDegree, MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral ^ 2 * root_embedding_sum Z b h j p.1 * p.2 ^ j
        = MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral ^ 2 *
            ∑ j ∈ Finset.range Z.eqn.natDegree, root_embedding_sum Z b h j p.1 * p.2 ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [this]; ring

end w_arith.Hyperbolic_1
