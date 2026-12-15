import P.IntegralFractionOfAdjoin_M73891

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.PolynomialCharts
open finite_scale_index Matrix MvPolynomial Filter Topology polynomial_differential_condition_15.K
open W (differential_anticommutes_with_action aeval_eq_zero_iff_of_prime_relation deriv_eval_eq_sum_linear_coeff_mul_deriv)
open analytic_matrix_data (analytic_at_point)
variable {D : IsHypersurfacePresentation} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ} {cd : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D) → ℂ} {y : complex_coordinate_condition D.n ℝ}
  {u : complex_coordinate_condition D.n ℝ → σ → ℂ} {η : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : complex_coordinate_condition D.n ℝ → ℂ}
theorem valuation_pow_mul_le (h : analytic_on_complex_ball.has_normalized_inverse_data D j f) (t : ℂ) (e : ∀ y ∈ D.X, g y = t * f y ^ w) : analytic_on_complex_ball.has_normalized_inverse_data D (w * j) g :=
  let ⟨C, c⟩ := h; ⟨‖t‖ ^ 2 * C ^ w, fun y m => by
    have : 0 ≤ analytic_on_complex_ball.sum_100 D y := norm_nonneg _
    rw [e y m, norm_mul, norm_pow, mul_pow, pow_right_comm, mul_comm w, pow_mul, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (c y m) w) (by positivity)⟩
theorem analytic_parametrization_of_nonvanishing (norm_leading_coeff_mul_le : intermediate_valuation_bound_3) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (h : ProjectiveThetaUniformization D M w η) {p : Fin r → Prop} (b : ∀ i, p i → analytic_on_complex_ball.has_normalized_inverse_data D w (η · i))
    (n : ∀ y ∈ D.X, ∃ i, p i ∧ η y i ≠ 0) : analytic_matrix_data.AnalyticParametrization M w η := by
  obtain ⟨T, e⟩ : ∃ T : Finset (Fin r), ∀ i, i ∈ T ↔ p i := by classical exact ⟨Finset.univ.filter p, Finset.mem_filter_univ⟩
  refine ⟨⟨_, norm_leading_coeff_mul_le D M w r η T M0 lie_word_functional_list h (fun i x => b i ((e i).1 x)) fun y x => (n y x).imp fun i v => ⟨(e i).2 v.1, v.2⟩, fun S x => ?_⟩,
    h.2.1, differential_height_coordinate h.2, h.1, fun j f => (h.2.2 j f).1⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 x
  exact Finset.card_singleton i
theorem exists_normalized_inverse_family [Fintype κ] (norm_leading_coeff_mul_le : intermediate_valuation_bound_3) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (W : RationalBoxApproximation.DifferentialHeightData D M η w) (eventually_eq_of_equal_invariants : 0 < j) {Q : κ → MvPolynomial (Fin r) ℂ}
    (q : ∀ i, (Q i).IsHomogeneous j ∧ ∀ t, analytic_on_complex_ball.has_normalized_inverse_data D (w * j) fun y => t * eval (η y) (Q i)) (n : ∀ y ∈ D.X, ∃ i, eval (η y) (Q i) ≠ 0) :
    ∃ m ≤ Fintype.card κ + r ^ j, ∃ (e : Fin m → κ ⊕ (Fin j → Fin r)) (t : ℂ) (θ : complex_coordinate_condition D.n ℝ → Fin m → ℂ), t ≠ 0 ∧
      (analytic_matrix_data.AnalyticParametrization M (w * j) θ ∧ ‖θ D.y₀‖ = 1) ∧ ∀ y i, θ y i = t * eval (η y) ((e i).elim Q fun I => ∏ l, X (I l)) := by
  obtain ⟨m, l, e, t, t0, h⟩ := exists_bounded_rational_witness j (fun y : D.X => η y) Q ⟨_, mem_connectedComponentIn D.mem⟩ fun y => n y y.2
  obtain ⟨θ, hθ⟩ : ∃ θ : complex_coordinate_condition D.n ℝ → Fin m → ℂ, ∀ y i, θ y i = t * eval (η y) ((e i).elim Q fun I => ∏ l, X (I l)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := h (fun y => θ y) fun y => hθ y
  have hm : ∀ a : κ ⊕ (Fin j → Fin r), (a.elim Q fun I => ∏ l, X (I l)).IsHomogeneous j := Sum.rec (fun i => (q i).1) homogeneous_prod_vars
  have exists_valuation_comparison_family : ∀ i, D.OrthogonalTripotentDecomposition M (w * j) (θ · i) := fun i => tripotent_decomposition_congr (tripotent_decomposition_const_mul_1 t (homogeneous_eval_weight (differential_height_coordinate W) (hm (e i)))) fun y _ => hθ y i
  refine ⟨m, l, e, t, θ, t0, ⟨analytic_parametrization_of_nonvanishing norm_leading_coeff_mul_le M0 lie_word_functional_list ⟨h1, mul_pos W.1 eventually_eq_of_equal_invariants, fun i f => ⟨fun a => ?_, fun ⟨P, a, b⟩ => tripotent_decomposition_congr (homogeneous_eval_weight exists_valuation_comparison_family a) b⟩⟩
    (p := fun i => ∃ b, e i = .inl b) (fun i ⟨b, x⟩ => ?_) fun y x => h3 ⟨y, x⟩, h2⟩, hθ⟩
  · obtain ⟨P, p1, p2⟩ := (W.2 (j * i) f).1 (by rwa [← mul_assoc])
    obtain ⟨P', projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := h4 i P p1
    exact ⟨P', projection_eq_of_bracket_eq_zero, fun y x => (p2 y x).trans (transpose_mul_form_eq_form_mul ⟨y, x⟩)⟩
  · rw [show (θ · i) = fun y => t * eval (η y) (Q b) from funext fun y => by rw [hθ, x]; rfl]
    exact (q b).2 t
end PolynomialMethods.AdjointGeneratingTriple.PolynomialCharts
