import Mathlib
import P.BetaMemCompatiblePoints_M51130
import P.IsOpenMatrixCompatibility_M54433

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.P.PolynomialDifferentials_1

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

theorem exists_upper_bound_finset {α : Type*} (s : Finset α) (f : α → ℝ) : ∃ Y : ℝ, ∀ a ∈ s, f a ≤ Y :=
  ⟨∑ a ∈ s, |f a|, fun a ha =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun a => |f a|) (fun _ _ => abs_nonneg _) ha)⟩

theorem product_coefficient_factor_ne_zero (u : ℂ) : eval_product_coeff_relation u ≠ 0 := Complex.exp_ne_zero _

theorem differentiable_product_coeff : Differentiable ℂ eval_product_coeff_relation := fun u =>
  ((differentiableAt_id.const_mul (2 * Real.pi * Complex.I))).cexp

theorem exponential_nat_mul_add (e : ℕ) (u w : ℂ) : eval_product_coeff_relation ((e : ℂ) * u + w) = eval_product_coeff_relation u ^ e * eval_product_coeff_relation w := by
  unfold eval_product_coeff_relation
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

theorem product_relation_small_at_infinity {ε : ℝ} (hε : 0 < ε) : ∃ Y : ℝ, 0 ≤ Y ∧ ∀ u : ℂ, Y ≤ u.im → ‖eval_product_coeff_relation u‖ < ε := by
  refine ⟨|Real.log ε| + 1, by positivity, fun u hu => ?_⟩
  rw [norm_q_param_1]
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp (Real.log ε) := by
        apply Real.exp_lt_exp.mpr
        have h1 : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
        have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have h3 : 0 ≤ u.im := by linarith [abs_nonneg (Real.log ε)]
        nlinarith [mul_nonneg (sub_nonneg.mpr h2) h3]
    _ = ε := Real.exp_log hε

theorem exists_differential_factor_ne_1 (hJ1 : complex_sequence_estimate) (c : ℂ) : ∃ z ∈ matrix_point_compatibility, complex_differential_factor z ≠ c := by
  obtain ⟨pol_105, C, hY⟩ := hJ1.2.2.2.2.2
  have hm := le_max_right pol_105 (0 : ℝ)
  have hm' := le_max_left pol_105 (0 : ℝ)
  have ha := abs_nonneg C
  have hb := abs_nonneg (Real.log ‖c‖)
  set y : ℝ := max pol_105 0 + |C| + |Real.log ‖c‖| + 1 with hy
  have h_loc_6290 : (Complex.I * (y : ℂ)).im = y := by simp
  have hy0 : 0 < y := by linarith
  refine ⟨Complex.I * y, by show 0 < (Complex.I * (y : ℂ)).im; rw [h_loc_6290]; exact hy0, fun h => ?_⟩
  have hb2 := (hY (Complex.I * y) (by rw [h_loc_6290]; linarith)).2
  rw [h, h_loc_6290] at hb2
  have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  nlinarith [le_abs_self C, le_abs_self (Real.log ‖c‖), mul_nonneg (sub_nonneg.mpr h2) hy0.le]

theorem infinite_image_complex_differential_factor (hJ1 : complex_sequence_estimate) {U : Set ℂ} (hUo : IsOpen U) (h_subset_144 : U ⊆ matrix_point_compatibility)
    (eva_108 : U.Nonempty) : (complex_differential_factor '' U).Infinite := by
  intro hfin
  obtain ⟨w, hw⟩ := eva_108
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo w hw
  have hcont : ContinuousOn complex_differential_factor (ball w ε) := hJ1.1.1.continuousOn.mono (hball.trans h_subset_144)
  have hconst : ∀ x ∈ ball w ε, complex_differential_factor x = complex_differential_factor w := fun x hx =>
    (convex_ball w ε).isPreconnected.constant_of_mapsTo hfin.isDiscrete hcont
      (fun y hy => ⟨y, hball hy, rfl⟩) hx (mem_ball_self hε)
  have hA : AnalyticOnNhd ℂ (fun z => complex_differential_factor z - complex_differential_factor w) matrix_point_compatibility :=
    (hJ1.1.1.sub (differentiableOn_const _)).analyticOnNhd EllipticFunctionArithmetic.A.LogarithmicDerivative.is_open_matrix_compatibility
  have exi_115 : (fun z => complex_differential_factor z - complex_differential_factor w) =ᶠ[𝓝 w] 0 := by
    filter_upwards [ball_mem_nhds w hε] with x hx
    simp [hconst x hx]
  have heq := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    EllipticFunctionArithmetic.A.LogarithmicDerivative.is_preconnected_matrix_point_locus (h_subset_144 hw) exi_115
  obtain ⟨z, hz, eva_108⟩ := exists_differential_factor_ne_1 hJ1 (complex_differential_factor w)
  exact eva_108 (sub_eq_zero.mp (heq hz))

theorem meromorphic_at_polynomial_eval {n : ℕ} (m : Fin n → ℂ → ℂ) (hm : ∀ k, MeromorphicAt (m k) 0)
    (F : MvPolynomial (Fin n) ℂ) :
    MeromorphicAt (fun q => MvPolynomial.eval (fun k => m k q) F) 0 := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using MeromorphicAt.const a 0
  | add p r hp hr =>
    have h : (fun q => MvPolynomial.eval (fun k => m k q) (p + r)) =
        (fun q => MvPolynomial.eval (fun k => m k q) p) +
          (fun q => MvPolynomial.eval (fun k => m k q) r) := by
      funext q
      simp
    rw [h]
    exact hp.add hr
  | mul_X p k hp =>
    have h : (fun q => MvPolynomial.eval (fun k => m k q) (p * MvPolynomial.X k)) =
        (fun q => MvPolynomial.eval (fun k => m k q) p) * m k := by
      funext q
      simp
    rw [h]
    exact hp.mul (hm k)

theorem differentiable_on_mvpolynomial_eval {n : ℕ} {U : Set ℂ} (m : Fin n → ℂ → ℂ) (hm : ∀ k, DifferentiableOn ℂ (m k) U)
    (F : MvPolynomial (Fin n) ℂ) :
    DifferentiableOn ℂ (fun q => MvPolynomial.eval (fun k => m k q) F) U := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using differentiableOn_const a
  | add p r hp hr =>
    refine (hp.add hr).congr ?_
    intro x _
    simp
  | mul_X p k hp =>
    refine (hp.mul (hm k)).congr ?_
    intro x _
    simp

theorem differentiable_on_beta_factor (hJ1 : complex_sequence_estimate) {n : ℕ} (P : FinitePadicDifferentialData n) (k : Fin n) :
    DifferentiableOn ℂ (fun u => complex_differential_factor (P.β u k)) matrix_point_compatibility := by
  intro u hu
  have hφ : DifferentiableAt ℂ (P.φ k) (eval_product_coeff_relation u) :=
    (P.diff k).differentiableAt (isOpen_ball.mem_nhds (place_parameter_mem_unit_ball hu))
  have h1 : DifferentiableAt ℂ (fun u => (P.e k : ℂ) * u + P.φ k (eval_product_coeff_relation u)) u :=
    (differentiableAt_id.const_mul _).add (hφ.comp u (differentiable_product_coeff u))
  have h2 : DifferentiableAt ℂ complex_differential_factor (P.β u k) :=
    hJ1.1.1.differentiableAt (EllipticFunctionArithmetic.A.LogarithmicDerivative.is_open_matrix_compatibility.mem_nhds (beta_mem_compatible_points P hu k))
  exact (h2.comp u h1).differentiableWithinAt

theorem exists_meromorphic_cusp_expansion (hJ1 : complex_sequence_estimate) {n : ℕ} (P : FinitePadicDifferentialData n) (k : Fin n) :
    ∃ m : ℂ → ℂ, MeromorphicAt m 0 ∧ ∃ Y : ℝ, ∀ u : ℂ, Y ≤ u.im → complex_differential_factor (P.β u k) = m (eval_product_coeff_relation u) := by
  have hφ : AnalyticAt ℂ (P.φ k) 0 :=
    (P.diff k).analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  by_cases he : P.e k = 0
  · have hH : P.φ k 0 ∈ matrix_point_compatibility := lt_of_lt_of_le P.frame_residual_pos (P.residual_le_im k 0 h0)
    have hj : AnalyticAt ℂ complex_differential_factor (P.φ k 0) :=
      hJ1.1.1.analyticAt (EllipticFunctionArithmetic.A.LogarithmicDerivative.is_open_matrix_compatibility.mem_nhds hH)
    refine ⟨fun q => complex_differential_factor (P.φ k q), (hj.comp hφ).meromorphicAt, 0, fun u _ => ?_⟩
    simp [FinitePadicDifferentialData.β, he]
  · obtain ⟨pol_105, C, hY⟩ := hJ1.2.2.2.2.2
    have hee : AnalyticAt ℂ eval_product_coeff_relation (P.φ k 0) := differentiable_product_coeff.analyticAt _
    have combine_arithmetic_bounds : AnalyticAt ℂ (fun q => q ^ P.e k * eval_product_coeff_relation (P.φ k q)) 0 :=
      (analyticAt_id.pow _).mul (hee.comp hφ)
    have h_loc_2407 : (fun q : ℂ => q ^ P.e k * eval_product_coeff_relation (P.φ k q)) 0 = 0 := by simp [he]
    have hh : AnalyticAt ℂ (fun q => finite_point_modification (q ^ P.e k * eval_product_coeff_relation (P.φ k q))) 0 :=
      AnalyticAt.comp_of_eq (g := finite_point_modification) hJ1.2.2.2.1 combine_arithmetic_bounds h_loc_2407
    refine ⟨fun q => (finite_point_modification (q ^ P.e k * eval_product_coeff_relation (P.φ k q)))⁻¹, hh.meromorphicAt.inv, max pol_105 1,
      fun u hu => ?_⟩
    have hu1 : 1 ≤ u.im := le_trans (le_max_right _ _) hu
    have huH : u ∈ matrix_point_compatibility := show 0 < u.im by linarith
    have has_fderiv_at_im_of_has_deriv_at := imaginary_part_period_formula P huH k
    have hbe : (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (eval_product_coeff_relation u)).im := by
      simp [FinitePadicDifferentialData.β, Complex.add_im, Complex.mul_im]
    have he1 : (1 : ℝ) ≤ P.e k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
    have h_loc_2392 := P.residual_le_im k (eval_product_coeff_relation u) (place_parameter_mem_unit_ball huH)
    have has_independent_restrictions : pol_105 ≤ (P.β u k).im := by
      rw [hbe]
      nlinarith [le_max_left pol_105 1, P.frame_residual_pos, mul_le_mul_of_nonneg_right he1 (by linarith : (0:ℝ) ≤ u.im)]
    have h1 := (hY (P.β u k) has_independent_restrictions).1
    have h2 : eval_product_coeff_relation (P.β u k) = eval_product_coeff_relation u ^ P.e k * eval_product_coeff_relation (P.φ k (eval_product_coeff_relation u)) := exponential_nat_mul_add _ _ _
    rw [h2] at h1
    exact eq_inv_of_mul_eq_one_left h1

theorem eval_zero_or_eventually_ne_zero (hJ1 : complex_sequence_estimate) {n : ℕ} (P : FinitePadicDifferentialData n) (F : MvPolynomial (Fin n) ℂ) :
    (∀ u ∈ matrix_point_compatibility, MvPolynomial.eval (complex_coordinate_transform_1 (P.β u)) F = 0) ∨
      ∃ Y : ℝ, ∀ u : ℂ, Y ≤ u.im → MvPolynomial.eval (complex_coordinate_transform_1 (P.β u)) F ≠ 0 := by
  choose m hm h_mem_2325 h_le_4947 using exists_meromorphic_cusp_expansion hJ1 P
  obtain ⟨AnalyticPolynomials_1, h_le_6454⟩ := exists_upper_bound_finset Finset.univ h_mem_2325
  have key : ∀ u : ℂ, AnalyticPolynomials_1 ≤ u.im →
      MvPolynomial.eval (complex_coordinate_transform_1 (P.β u)) F = MvPolynomial.eval (fun k => m k (eval_product_coeff_relation u)) F := by
    intro u hu
    rw [show complex_coordinate_transform_1 (P.β u) = fun k => m k (eval_product_coeff_relation u) from
      funext fun k => h_le_4947 k u ((h_le_6454 k (Finset.mem_univ _)).trans hu)]
  rcases (meromorphic_at_polynomial_eval m hm F).eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    obtain ⟨DedekindArithmetic_10, _, hee⟩ := product_relation_small_at_infinity hε
    set Y := max (max AnalyticPolynomials_1 DedekindArithmetic_10) 1 with h_loc_21456
    have hz : ∀ u : ℂ, Y < u.im → MvPolynomial.eval (complex_coordinate_transform_1 (P.β u)) F = 0 := fun u hu => by
      have h1 : AnalyticPolynomials_1 ≤ u.im := by linarith [le_max_left AnalyticPolynomials_1 DedekindArithmetic_10, le_max_left (max AnalyticPolynomials_1 DedekindArithmetic_10) 1]
      have h2 : DedekindArithmetic_10 ≤ u.im := by linarith [le_max_right AnalyticPolynomials_1 DedekindArithmetic_10, le_max_left (max AnalyticPolynomials_1 DedekindArithmetic_10) 1]
      rw [key u h1]
      exact hball (by rw [dist_zero_right]; exact hee u h2)
        (Set.mem_compl_singleton_iff.mpr (product_coefficient_factor_ne_zero u))
    have hA : AnalyticOnNhd ℂ (fun u => MvPolynomial.eval (complex_coordinate_transform_1 (P.β u)) F) matrix_point_compatibility :=
      (differentiable_on_mvpolynomial_eval (fun k u => complex_differential_factor (P.β u k)) (fun k => differentiable_on_beta_factor hJ1 P k) F).analyticOnNhd
        EllipticFunctionArithmetic.A.LogarithmicDerivative.is_open_matrix_compatibility
    have h_loc_17185 : (1 : ℝ) ≤ Y := le_max_right _ _
    have hu0 : (Complex.I * ((Y + 1 : ℝ) : ℂ)).im = Y + 1 := by simp
    have exi_115 : (fun u => MvPolynomial.eval (complex_coordinate_transform_1 (P.β u)) F) =ᶠ[𝓝 (Complex.I * ((Y + 1 : ℝ) : ℂ))] 0 := by
      have hO : {u : ℂ | Y < u.im} ∈ 𝓝 (Complex.I * ((Y + 1 : ℝ) : ℂ)) :=
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by
          show Y < (Complex.I * ((Y + 1 : ℝ) : ℂ)).im
          rw [hu0]
          linarith)
      filter_upwards [hO] with u hu using hz u hu
    intro u hu
    exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero EllipticFunctionArithmetic.A.LogarithmicDerivative.is_preconnected_matrix_point_locus
      (show 0 < (Complex.I * ((Y + 1 : ℝ) : ℂ)).im by rw [hu0]; linarith) exi_115 hu
  · right
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    obtain ⟨DedekindArithmetic_10, _, hee⟩ := product_relation_small_at_infinity hε
    refine ⟨max AnalyticPolynomials_1 DedekindArithmetic_10, fun u hu => ?_⟩
    rw [key u (le_trans (le_max_left _ _) hu)]
    exact hball (by rw [dist_zero_right]; exact hee u (le_trans (le_max_right _ _) hu))
      (Set.mem_compl_singleton_iff.mpr (product_coefficient_factor_ne_zero u))

theorem complex_coordinate_mem_of_estimate (hJ1 : complex_sequence_estimate) {n : ℕ} (B : Finset (FinitePadicDifferentialData n))
    (G : Finset (MvPolynomial (Fin n) ℂ)) :
    ∃ Y : ℝ, ∀ P ∈ B, ∀ u : ℂ, Y ≤ u.im → complex_coordinate_transform_1 (P.β u) ∈ complex_polynomial_locus G →
      ∀ u' ∈ matrix_point_compatibility, complex_coordinate_transform_1 (P.β u') ∈ complex_polynomial_locus G := by
  have h : ∀ (P : FinitePadicDifferentialData n) (F : MvPolynomial (Fin n) ℂ), ∃ Y : ℝ,
      (∀ u ∈ matrix_point_compatibility, MvPolynomial.eval (complex_coordinate_transform_1 (P.β u)) F = 0) ∨
        ∀ u : ℂ, Y ≤ u.im → MvPolynomial.eval (complex_coordinate_transform_1 (P.β u)) F ≠ 0 := by
    intro P F
    rcases eval_zero_or_eventually_ne_zero hJ1 P F with h | ⟨Y, hY⟩
    exacts [⟨0, Or.inl h⟩, ⟨Y, Or.inr hY⟩]
  choose period_representation_condition_1 h_loc_17860 using h
  obtain ⟨Y, hY⟩ := exists_upper_bound_finset (B ×ˢ G) (fun p => period_representation_condition_1 p.1 p.2)
  refine ⟨Y, fun P hP u hu hV u' hu' F hF => ?_⟩
  rcases h_loc_17860 P F with h | h
  · exact h u' hu'
  · exact absurd (hV F hF) (h u ((hY (P, F) (Finset.mem_product.mpr ⟨hP, hF⟩)).trans hu))

theorem meromorphic_coordinate_criterion {n : ℕ} (V : FixedPairDecomposition n) (P : FinitePadicDifferentialData n) (i : Fin n)
    (hconst : ∀ k, k ∉ V.S → P.e k = 0 ∧ ∃ z : ℂ, ∀ u ∈ matrix_point_compatibility, P.β u k = z)
    (hinf : (complex_differential_factor '' ((fun u => P.β u i) '' matrix_point_compatibility)).Infinite)
    (hV : ∀ u ∈ matrix_point_compatibility, complex_coordinate_transform_1 (P.β u) ∈ V.V) : Over P V := by
  refine ⟨hV, hconst, fun k hk ⟨w, hw⟩ => hinf ?_⟩
  refine ((V.fibre k hk (complex_differential_factor w)).image (fun x => x i)).subset ?_
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨complex_coordinate_transform_1 (P.β u), ⟨hV u hu, by simp [complex_coordinate_transform_1, hw u hu]⟩, rfl⟩

end EllipticFunctionArithmetic.P.PolynomialDifferentials_1
