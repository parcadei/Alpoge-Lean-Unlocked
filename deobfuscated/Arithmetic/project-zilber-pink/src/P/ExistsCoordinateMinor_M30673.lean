import P.IsTermEvalSection_M82696
import P.ExistsRingMapsWithNilpotentImages_M18778
import P.AnalyticAtMatrixOf_M36426

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.weight_submonoid.P
open Matrix Complex MvPolynomial Sym_100.B finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P finite_scale_index.fib_100.Ab finite_scale_index.H finite_scale_index.N.IntermediateFieldIntegrality_2 SiegelGeometry.scalar_extension_condition_1
open finite_scale_index.fib_100 (exists_auxiliary_polynomial_degree_bound SL analytic_condition_on_polynomials analytic_mv_polynomial_condition)
open finite_scale_index.fib_100.ContinuousAnalyticMaps_1 (eval_mem_weight_filtration)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.holds_after_finite_extension.AnalyticContinuation_1 (eval_sum_elim_eq_algebra_map_mul coordinate_delta_identity)
open SiegelGeometry.F (Alg_100 exists_intermediate_field_with_indep_generators)
open PolynomialMethods.NumberFieldPolynomials_5 (polynomial_sum_range_bound up exi_138 algebraic_relation_of_cofinite_specializations iterate_bound_add level_bound_mono exists_uniform_power_bound_1)
open PolynomialMethods.weight_submonoid (exists_polynomial_circuit_coefficients weighted_projectors_mul_inverse det_rename_update_eq_update_row valuation_matrix_aeval add_lt_of_lt_1 exists_ball_eventually_regular auxiliary_quartic_bounds aeval_option_map_of_fixed is_term_eval_section ControlledLocalParameters CyclotomicBaseField BoundedAdicLifting period_lattice)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {c : HomogeneousConePresentation D} {k : ℕ} {α : transform_compatible D.n ℚ} {y : complex_coordinate_condition D.n ℝ} {ζ z : ℂ} {A : Type} [CommRing A] [Algebra ℂ A]
  {R : PointedDifferentialAlgebra A c.N} {τ : intertwining_condition D →ₐ[ℂ] A} {e e' : A} {B : Matrix (Fin D.n) (Fin c.N) ℂ} {G : Matrix (Fin c.N) (Fin D.n) ℂ} {ν : ℂ}
  (X : determinant_product_equations c y R τ e B G ν)
  (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (cn : smooth_continuity_condition_2) (lv : finite_scale_index.F.CanonicalHeights_1) (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (polynomial_continuity_condition_holds_1 : finite_scale_index.F.polynomial_continuity_condition_4) (polynomial_elimination_of_local_criteria : finite_scale_index.F.polynomial_elimination_condition_11)
  (wo : holds_after_finite_extension.analytic_regularity_3) (wz : analytic_mv_polynomial_condition) (analytic_comparison_of_trace : analytic_condition_on_polynomials) (sl : SL) (pc : fib_100.joint_weight_filtration) (hk : fib_100.siegel_uniformization_of_galois_compatibility) (w : RationalBoxApproximation.DifferentialHeightData D 3 (C.θ 3) k) (g : chart_arithmetic_condition C c k ζ z) (h : D.complex_matrix_function_condition y)
  {i₀ : Fin (C.r 3)} {I : Fin (c.N + 1) → Fin (C.r 3)} (h0 : exists_rational_intertwiner_of_weight_vanishing C i₀ y ≠ 0) (hI : exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C 3 ∘ I) y ≠ 0)
  (he : e' = (R.ev e ^ k * exists_rational_intertwiner_of_weight_vanishing C i₀ y)⁻¹ • e ^ k)
include X a2 hc ce cn lv count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wo wz analytic_comparison_of_trace sl pc hk w g h h0 hI he
theorem exists_coordinate_minor (a : D.OrderedFamilyIso D α) {M k' : ℕ} (p : 0 < M) (d : 3 ∣ M) (f₁ : ∀ i, D.OrthogonalTripotentDecomposition M k (sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C i))) (w' : RationalBoxApproximation.DifferentialHeightData D M (C.θ M) k')
    {t₀ : Fin (C.r M)} (n0 : coordinate_field_condition_matrix C M t₀ y ≠ 0) : ∃ (Γ : Fin (C.r M) × (Fin (C.r 3) ⊕ Fin (C.r 3)) → A) (P : MvPolynomial _ ℂ)
    (Q : _ → Fin (c.N + 1) → MvPolynomial _ ℂ), (P.IsHomogeneous ((c.N + 1) * (k' + k) + 1) ∧
      ∀ t r, (Q t r).IsHomogeneous ((c.N + 1) * (k' + k) + 1)) ∧
    (∀ q, R.ev (Γ q) = exists_intermediate_field_with_indep_generators (C.θ M) t₀ y q.1 * (transfer_derivation_bounds C k α q.2 y / exists_rational_intertwiner_of_weight_vanishing C i₀ y)) ∧
    (∃ ω, ∀ q (f : intertwining_condition D), f.1 = normalized_coordinate_ratio C k M α q → Γ q = τ f * ω) ∧ R.ev (aeval Γ P) = 1 ∧
    (∀ j (f : intertwining_condition D), f.1 = transfer_derivation_bounds C k α j → Γ (t₀, j) = e' * τ f) ∧
    ∀ t, aeval Γ P * Γ t = ∑ r, aeval Γ (Q t r) * Γ (t₀, .inl (I r)) ∧
      ∀ a, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (t₀, .inl (I r))) := by
  haveI := X.dom
  have exi_122 := (C.base M p d).1
  have exists_support_pairing : ∀ j, D.OrthogonalTripotentDecomposition M k (transfer_derivation_bounds C k α j) := Sum.rec (fun i => tripotent_decomposition_transfer lv d (coordinate_decomposition w i)) f₁
  have witt_linear_map := fun J => tripotent_decomposition_auxiliary c wo (F := normalized_coordinate_ratio C k M α ∘ J) fun _ => tripotent_decomposition_mul (coordinate_decomposition w' _) (exists_support_pairing _)
  have eventually_zero_of_wronskian_eq_zero := (coordinate_matrix_power_identity c (α := α) hc ce cn w w' t₀ I h.1).trans_ne (mul_ne_zero (pow_ne_zero _ n0) hI)
  have al := fun x m => differential_height_minor_bound c (x := x) a2 hc ce cn lv polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wo wz analytic_comparison_of_trace sl pc hk w p d w' g m a t₀ I
  have ar := fun x m => dependent_frame_coordinate (C := C) (x := x) a2 polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria pc hk p d m a t₀
  let m : _ → intertwining_condition D := fun t => ⟨coordinate_field_condition_matrix C M t, exi_122.integral_of_derivation_valuation_bounds t⟩
  let η : _ → intertwining_condition D := fun j => ⟨transfer_derivation_bounds C k α j, (exists_support_pairing j).1⟩
  let H : _ × _ → A := fun q => e ^ (k' + k) * τ (m q.1 * η q.2)
  have hD : ∀ J, (R.wei_130 (H ∘ J)).det = ν • (e ^ ((c.N + 1) * (k' + k) + 1) * τ ⟨_, (witt_linear_map J).1⟩) := fun J =>
    (X.wr (k' + k) (fun i => m (J i).1 * η (J i).2) _ rfl).symm
  generalize hb : (fun r => (t₀, Sum.inl (I r))) = b at eventually_zero_of_wronskian_eq_zero al
  generalize (c.N + 1) * (k' + k) + 1 = j at witt_linear_map hD ⊢
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays using fun J => (w'.2 j fun x => exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M α ∘ J) x * exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M α ∘ b) x ^ (k' - 1)).1
    (by rw [integral_matrix_hypotheses_transfer w'.1]; exact tripotent_decomposition_mul (witt_linear_map J) (tripotent_decomposition_pow (witt_linear_map b) _))
  have hs : ∀ x, coordinate_field_condition_matrix C M t₀ x ≠ 0 → ∀ Q : MvPolynomial _ ℂ, Q.IsHomogeneous j →
      eval (C.θ M x) Q = coordinate_field_condition_matrix C M t₀ x ^ j * eval (exists_intermediate_field_with_indep_generators (C.θ M) t₀ x) Q := fun x n Q q =>
    (congrArg (eval · Q) (funext fun j => (mul_div_cancel₀ _ n).symm)).trans (BoundedIntegralSolution.homogeneous_ideal_vanishes_smul q _ _)
  obtain ⟨l, Λ, l1, exists_square_decomposition_of_quartic, exi_119⟩ := proj (Fin (C.r M)) (right_ne_zero_of_mul ((hs y n0 _ (bracket_quadratic_form_le b)).symm.trans_ne
    ((definable_formula_exists_arrays b y h.1).symm.trans_ne (mul_ne_zero eventually_zero_of_wronskian_eq_zero (pow_ne_zero _ eventually_zero_of_wronskian_eq_zero)))))
  have eva_104 := fun J => (exi_119 _).1 _ (bracket_quadratic_form_le J)
  have homogeneous_eval_ne_zero_and_place : ∀ Q x, (aeval m Q).1 x = eval (C.θ M x) Q := fun Q x => map_aeval_int_1 ((Pi.evalAlgHom ℂ _ x).comp (intertwining_condition D).val) m Q
  have rel : ∀ J, τ (aeval m (map Alg_100.subtype (Λ (Q b))) * ⟨_, (witt_linear_map J).1⟩ - aeval m (map Alg_100.subtype (Λ (Q J))) * ⟨_, (witt_linear_map b).1⟩) = 0 :=
    fun J => (X.ev _).2.2 (den c count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 (Subtype.prop _) (mul_mem (m t₀).2 (witt_linear_map b).1) h.1 (mul_ne_zero n0 eventually_zero_of_wronskian_eq_zero) fun x o n => by
      obtain ⟨n1, power_growth_estimate_of_le_pow⟩ : coordinate_field_condition_matrix C M t₀ x ≠ 0 ∧ exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M α ∘ b) x ≠ 0 := mul_ne_zero_iff.1 n
      have e : eval (exists_intermediate_field_with_indep_generators (C.θ M) t₀ x) (Q J) = eval (exists_intermediate_field_with_indep_generators (C.θ M) t₀ x) (Q b) *
          (exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M α ∘ J) x / exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M α ∘ b) x) := mul_left_cancel₀ (pow_ne_zero j n1) (by
        rw [← mul_assoc, ← hs x n1 _ (bracket_quadratic_form_le J), ← hs x n1 _ (bracket_quadratic_form_le b), ← definable_formula_exists_arrays J x o.1, ← definable_formula_exists_arrays b x o.1]
        field_simp)
      change (aeval m _).1 x * exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M α ∘ J) x - (aeval m _).1 x * exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M α ∘ b) x = 0
      rw [homogeneous_eval_ne_zero_and_place, homogeneous_eval_ne_zero_and_place, hs x n1 _ (eva_104 b), hs x n1 _ (eva_104 J), (exi_119 _).2 _ (ar x o), (exi_119 _).2 _ (ar x o), e, exists_square_decomposition_of_quartic _ _ (al x o J)]
      field_simp
      ring)
  have e0 := X.ne.1
  obtain ⟨h_loc_16306, hω⟩ := (X.loc (e ^ k' * τ (m t₀)) (by
    rw [map_mul, map_pow, (X.ev _).1]; exact mul_ne_zero (pow_ne_zero _ e0) n0)).exists_left_inv
  obtain ⟨ω, h_loc_10146⟩ : ∃ ω, ω = (R.ev e ^ k * exists_rational_intertwiner_of_weight_vanishing C i₀ y)⁻¹ • h_loc_16306 := ⟨_, rfl⟩
  have h_loc_15660 : ∀ q, R.ev (ω * H q) = exists_intermediate_field_with_indep_generators (C.θ M) t₀ y q.1 * (transfer_derivation_bounds C k α q.2 y / exists_rational_intertwiner_of_weight_vanishing C i₀ y) := fun q => by
    have := congrArg R.ev hω
    rw [map_mul, map_one] at this
    simp only [h_loc_10146, H, map_mul, map_pow, map_smul, eq_inv_of_mul_eq_one_left this, (X.ev _).1, smul_eq_mul]
    change _ * (_ * coordinate_field_condition_matrix C M t₀ y)⁻¹ * (_ * (coordinate_field_condition_matrix C M q.1 y * transfer_derivation_bounds C k α q.2 y)) = coordinate_field_condition_matrix C M q.1 y / coordinate_field_condition_matrix C M t₀ y * _
    field_simp
    ring
  let Q' := fun J => rename (fun t => (t, Sum.inl (β := Fin (C.r 3)) i₀)) (map Alg_100.subtype (Λ (Q J)))
  have measure_estimate_of_continuous_graph : ∀ J, aeval (fun q => ω * H q) (Q' J) =
      τ (aeval m (map Alg_100.subtype (Λ (Q J)))) * (ω * e ^ (k' + k) * τ (η (.inl i₀))) ^ j := fun J => by
    rw [aeval_rename, map_aeval_int_1, ← analytic_on_complex_ball.complex_intermediate_field_bound.aeval_smul_of_homogeneous _ _ (eva_104 J)]
    exact congrArg (aeval · _) (funext fun t => by simp only [Function.comp, H, map_mul]; ring)
  have padic_field_derivation : (R.wei_130 (H ∘ b)).det ≠ 0 := fun q => by
    have := congrArg R.ev q
    rw [hD, map_smul, map_mul, map_pow, (X.ev _).1, map_zero] at this
    exact mul_ne_zero X.ne.2 (mul_ne_zero (pow_ne_zero _ e0) eventually_zero_of_wronskian_eq_zero) this
  have key : ∀ t (x : A) (y : _ → A), (R.wei_130 (H ∘ b)).det * x = ∑ r, (R.wei_130 (Function.update (H ∘ b) r (H t))).det * y r →
      aeval (fun q => ω * H q) (Q' b) * x = ∑ r, aeval (fun q => ω * H q) (Q' (Function.update b r t)) * y r :=
    fun t x y q => mul_left_cancel₀ padic_field_derivation (by
      rw [mul_left_comm, q, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have := rel (Function.update b r t)
      rw [map_sub, map_mul, map_mul] at this
      rw [← Function.comp_update, hD, hD, measure_estimate_of_continuous_graph, measure_estimate_of_continuous_graph, Algebra.smul_def, Algebra.smul_def]
      linear_combination (ω * e ^ (k' + k) * τ (η (.inl i₀))) ^ j * algebraMap ℂ A ν * e ^ j * y r * this)
  have ac : ∀ J ν, is_dependent_over_set ((Q' J).coeff ν) := fun J ν => by
    simp only [Q', ← map_rename, coeff_map]; exact mem_algebraic_numbers_iff_1.1 (Subtype.prop _)
  refine ⟨fun q => ω * H q, Q' b, fun t r => Q' (Function.update b r t),
    ⟨(eva_104 _).rename_isHomogeneous, fun _ _ => (eva_104 _).rename_isHomogeneous⟩, h_loc_15660, ⟨ω * e ^ (k' + k), fun q f o => ?_⟩, ?_, fun j f q => ?_, fun t => ?_⟩
  · obtain rfl : f = m q.1 * η q.2 := Subtype.ext o
    exact (mul_assoc _ _ _).symm.trans (mul_comm _ _)
  · rw [map_aeval_int_1, aeval_rename, ← l1, ← (exi_119 _).2 _ (ar y h)]
    exact congrArg (eval · _) (funext fun t => (h_loc_15660 _).trans ((congrArg _ (div_self h0)).trans (mul_one _)))
  · obtain rfl : f = η j := Subtype.ext q
    simp only [H, he, h_loc_10146, map_mul, smul_mul_assoc]
    exact congrArg _ (by linear_combination e ^ k * τ (η j) * hω)
  obtain ⟨c1, c2⟩ := idempotent_lift_bound R (H ∘ b) (H t)
  subst hb
  refine ⟨key t _ _ ?_, fun a => key t _ _ ?_⟩
  · rw [mul_left_comm, c1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _
  · simp only [Derivation.leibniz, smul_eq_mul]
    rw [mul_add, mul_left_comm, ← mul_assoc _ (H t), c1, c2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by simp only [Function.comp]; ring

variable {t : Fin (C.r 3) → intertwining_condition D} (ht : ∀ i, (t i).1 = exists_rational_intertwiner_of_weight_vanishing C i) (a : D.OrderedFamilyIso D α) (b : aeval_preserves_congruence D α y = y) (ch : finite_scale_index.N.analytic_matrix_condition_17) (h_loc_2298 : analytic_on_complex_ball.analytic_matrix_hypothesis)
  (mollify_support_and_fderiv : F.differentiability_continuity_condition_3) (pd : PolynomialMethods.weight_submonoid.exists_zero_free_coordinate_polynomials) {valuation_filtration_piece : ℕ} (J₀ : ControlledLocalParameters C c k valuation_filtration_piece ζ z y α)
include ht a b ch h_loc_2298 mollify_support_and_fderiv pd J₀
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_zero_free_polydisc : ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u : Fin (C.r 3) ⊕ Fin (C.r 3) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (Fintype.card ι ≤ PolynomialMethods.A 2 valuation_filtration_piece ∧ PolynomialMethods.ZeroFreePolydisc (PolynomialMethods.A 70 valuation_filtration_piece) P ∧ ∀ t r, PolynomialMethods.ZeroFreePolydisc (PolynomialMethods.A 70 valuation_filtration_piece) (Q t r)) ∧
    (∀ t, PolynomialMethods.is_dependent_over_set (PolynomialMethods.A 9 valuation_filtration_piece) (R.ev (Γ t))) ∧ R.ev (aeval Γ P) = 1 ∧ (∀ j (f : intertwining_condition D), f.1 = transfer_derivation_bounds C k α j → Γ (u j) = e' * τ f) ∧
    ∀ t, aeval Γ P * Γ t = ∑ r, aeval Γ (Q t r) * Γ (u (.inl (I r))) ∧
      ∀ a, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (.inl (I r)))) := by
  classical
  haveI := X.dom
  obtain ⟨M, k', p, d, w', sz, f₁, bounded_polynomial_projection, ⟨n0, s, s0, sum_mul_map_sub_sum⟩, h_arg_3604, filtered_coefficient_height_estimate⟩ := J₀.filtered_coefficient_height_estimate
  obtain ⟨sd, cm, sα, n1⟩ := J₀.sd
  have definable_vector_combination := sd.1
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates, h_loc_6351⟩ : k ≤ valuation_filtration_piece ∧ k' ≤ valuation_filtration_piece ∧ C.r 3 ≤ valuation_filtration_piece ∧ C.r M ≤ valuation_filtration_piece ∧ c.N ≤ valuation_filtration_piece := by omega
  obtain ⟨t₀, n0⟩ : ∃ t, coordinate_field_condition_matrix C M t y ≠ 0 := Function.ne_iff.1 n0
  obtain ⟨Γ, P, Q, p0, p1, ⟨ω, p2⟩, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := exists_coordinate_minor X a2 hc ce cn lv count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wo wz analytic_comparison_of_trace sl pc hk w g h h0 hI he a p d f₁ w' n0
  obtain ⟨l, l1, exists_square_decomposition_of_quartic⟩ : ∃ l, PolynomialMethods.is_dependent_over_set (PolynomialMethods.A 4 valuation_filtration_piece) l ∧ ∀ i, sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C i) y = l * exists_rational_intertwiner_of_weight_vanishing C i y := by
    obtain ⟨ψ, s1, s2⟩ := X.sub α a b
    refine ⟨(G * intermediate_field_of_polynomial_hypotheses α * B).det ^ k, exists_ball_eventually_regular definable_vector_combination ?_ (polynomial_sum_range_bound map_zeta_ratio_inv_action), fun i => mul_left_cancel₀ (pow_ne_zero k X.ne.1) ?_⟩
    · rw [show G * intermediate_field_of_polynomial_hypotheses α * B = 1 + G * ((intermediate_field_of_polynomial_hypotheses α - 1) * B) by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, X.gb.1, Matrix.mul_assoc, add_sub_cancel], det_one_add_mul_comm,
        Matrix.mul_assoc, X.gb.2]
      exact PolynomialMethods.weight_submonoid.det_mem_bounded_set sd cm.2 sα
    have := congrArg R.ev (s2 k (t i) ⟨_, (f₁ i).1⟩ (by rw [ht]))
    rw [map_smul, (s1 _).1, map_mul, map_mul, map_pow, (X.ev _).1, (X.ev _).1, ht, smul_eq_mul] at this
    exact this.trans (mul_left_comm _ _ _)
  obtain ⟨t₁, P₀, t1, h1⟩ : ∃ (t₁ : ℂ) (P₀ : _ → MvPolynomial (Fin (C.r M)) ℂ), t₁ ≠ 0 ∧ ∀ j, (P₀ j).IsHomogeneous k ∧
      PolynomialMethods.ZeroFreePolydisc (PolynomialMethods.A 9 valuation_filtration_piece) (P₀ j) ∧ ∀ x ∈ D.X, exists_rational_intertwiner_of_weight_vanishing C i₀ x ^ (k' - 1) * transfer_derivation_bounds C k α j x = t₁ * eval (C.θ M x) (P₀ j) := by
    obtain ⟨⟨t₁, P₁, t1, h1⟩, t₂, P₂, t2, h2⟩ := filtered_coefficient_height_estimate i₀
    have bracket_quadratic_form_le : ∀ j, PolynomialMethods.ZeroFreePolydisc (PolynomialMethods.A 0 valuation_filtration_piece) (P₁ j) := fun j => ⟨(h1 j).1.totalDegree_le.trans map_zeta_ratio_inv_action, (h1 j).2.1⟩
    have definable_formula_exists_arrays : ∀ j, PolynomialMethods.ZeroFreePolydisc (PolynomialMethods.A 0 valuation_filtration_piece) (P₂ j) := fun j => ⟨(h2 j).1.totalDegree_le.trans map_zeta_ratio_inv_action, (h2 j).2.1⟩
    have scaled_observable_family : Fintype.card (Fin (C.r M)) ≤ PolynomialMethods.A 0 valuation_filtration_piece := (Fintype.card_fin _).trans_le four_tuple_coordinates
    have e1 := (h1 i₀).2.2 y h.1
    have e2 := (h2 i₀).2.2 y h.1
    have spe_100 : eval (C.θ M y) (P₂ i₀) ≠ 0 := right_ne_zero_of_mul (e2.symm.trans_ne (mul_ne_zero (pow_ne_zero _ h0)
      (div_ne_zero (b.symm ▸ h0) (pow_ne_zero _ (automorphy_factor_ne_zero_of_iso cn a h.1)))))
    have : PolynomialMethods.is_dependent_over_set (PolynomialMethods.A 6 valuation_filtration_piece) (t₂ / t₁) := by
      convert add_lt_of_lt_1 definable_vector_combination (valuation_matrix_aeval definable_vector_combination l1 (weighted_projectors_mul_inverse (aeval_option_map_of_fixed definable_vector_combination scaled_observable_family (v := s • C.θ M y) (bracket_quadratic_form_le i₀) sum_mul_map_sub_sum))) (weighted_projectors_mul_inverse (aeval_option_map_of_fixed definable_vector_combination scaled_observable_family (v := s • C.θ M y) (definable_formula_exists_arrays i₀) sum_mul_map_sub_sum)) using 1
      simp only [exists_square_decomposition_of_quartic] at e1 e2
      rw [BoundedIntegralSolution.homogeneous_ideal_vanishes_smul (h1 i₀).1, BoundedIntegralSolution.homogeneous_ideal_vanishes_smul (h2 i₀).1, div_eq_div_iff t1 (mul_ne_zero (pow_ne_zero _ s0) spe_100)]
      linear_combination s ^ k * l * e1 - s ^ k * e2
    refine ⟨t₁, Sum.elim P₁ fun j => MvPolynomial.C (t₂ / t₁) * P₂ j, t1, Sum.rec (fun j => ⟨(h1 j).1, det_rename_update_eq_update_row (bracket_quadratic_form_le j), (h1 j).2.2⟩)
      fun j => ⟨(h2 j).1.C_mul _, det_rename_update_eq_update_row (PolynomialMethods.weight_submonoid.exists_denominator_dual_derivation_basis definable_vector_combination this (det_rename_update_eq_update_row (definable_formula_exists_arrays j))), fun x m => ((h2 j).2.2 x m).trans ?_⟩⟩
    rw [Sum.elim_inr, map_mul, eval_C, ← mul_assoc, mul_div_cancel₀ _ t1]
  have v0 : ∀ q, PolynomialMethods.is_dependent_over_set (PolynomialMethods.A 9 valuation_filtration_piece) (R.ev (Γ q)) := fun q => by
    rw [p1]
    refine valuation_matrix_aeval definable_vector_combination (weighted_projectors_mul_inverse (auxiliary_quartic_bounds definable_vector_combination (x := C.θ M y) ⟨Function.ne_iff.2 ⟨t₀, n0⟩, s, s0, sum_mul_map_sub_sum⟩ q.1 t₀)) ?_
    obtain ⟨_, i | i⟩ := q
    · exact weighted_projectors_mul_inverse (auxiliary_quartic_bounds definable_vector_combination h_arg_3604 i i₀)
    · change PolynomialMethods.is_dependent_over_set _ (sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C i) y / _)
      rw [exists_square_decomposition_of_quartic, mul_div_assoc]
      exact weighted_projectors_mul_inverse (valuation_matrix_aeval definable_vector_combination l1 (weighted_projectors_mul_inverse (auxiliary_quartic_bounds definable_vector_combination h_arg_3604 i i₀)))
  have exists_support_pairing : ∀ q, D.OrthogonalTripotentDecomposition M (k' + k) (normalized_coordinate_ratio C k M α q) := fun q => tripotent_decomposition_mul (coordinate_decomposition w' _)
    (Sum.rec (motive := fun j => D.OrthogonalTripotentDecomposition M k (transfer_derivation_bounds C k α j)) (fun i => tripotent_decomposition_transfer lv d (coordinate_decomposition w i)) f₁ q.2)
  let φ : _ → intertwining_condition D := fun q => ⟨_, (exists_support_pairing q).1⟩
  have homogeneous_eval_ne_zero_and_place : ∀ {κ : Type} (u : κ → _) (f : MvPolynomial κ ℂ) x, (aeval (fun o => φ (u o)) f).1 x = eval (fun o => normalized_coordinate_ratio C k M α (u o) x) f :=
    fun u f x => map_aeval_int_1 ((Pi.evalAlgHom ℂ _ x).comp (intertwining_condition D).val) _ f
  have nonzero_separator_spec : ω ≠ 0 := fun o => by
    have := p1 (t₀, .inl i₀)
    rw [p2 _ (φ _) rfl, o, mul_zero, map_zero] at this
    exact mul_ne_zero (div_ne_zero n0 n0) (div_ne_zero h0 h0) this.symm
  have adjoint_conjugate_bracket_coordinates : ∀ {κ : Type} (u : κ → _) e (f : MvPolynomial κ ℂ), f.IsHomogeneous e →
      (aeval (fun o => Γ (u o)) f = 0 ↔ ∀ x ∈ D.X, eval (fun o => normalized_coordinate_ratio C k M α (u o) x) f = 0) := fun u e f o => by
    rw [funext fun q => p2 (u q) (φ _) rfl, analytic_on_complex_ball.complex_intermediate_field_bound.aeval_smul_of_homogeneous _ _ o, ← map_aeval_int_1, mul_eq_zero, or_iff_left (pow_ne_zero _ nonzero_separator_spec), (X.ev _).2]
    simp only [homogeneous_eval_ne_zero_and_place]
  have h_loc_7631 : Fintype.card (Fin (C.r M) × (Fin (C.r 3) ⊕ Fin (C.r 3))) ≤ PolynomialMethods.A 2 valuation_filtration_piece := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact by repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
  have key := pd A _ R X.dom _ Γ (fun r => (t₀, .inl (I r))) (fun p => ∃ x, PolynomialMethods.weight_submonoid.coordinate_map_condition D (C.θ M) x ∧ ∃ s : ℂ, ∀ q,
    p q = s * (x q.1 * eval x (P₀ q.2))) (PolynomialMethods.A 30 valuation_filtration_piece) _ P Q (exi_138 definable_vector_combination) (Nat.lt_of_add_one_le (by repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)) (by
      have B := exi_138 definable_vector_combination (j := 9)
      have : PolynomialMethods.K.ScaleDominates (PolynomialMethods.K.det_102 B) (C.r M) 0 := ⟨polynomial_sum_range_bound four_tuple_coordinates⟩
      have : PolynomialMethods.K.ScaleDominates (PolynomialMethods.K.det_102 B) (C.r 3) 0 := ⟨polynomial_sum_range_bound unit_equation_ratio_height_le⟩
      have : PolynomialMethods.K.ScaleDominates (PolynomialMethods.K.det_102 B) valuation_filtration_piece 0 := ⟨polynomial_sum_range_bound le_rfl⟩
      have := (PolynomialMethods.K.HasBoundedRelationComplexity.reindex_bounded_family (s := PolynomialMethods.K.det_102 B) bounded_polynomial_projection).comp
      have := fun j => PolynomialMethods.K.PadicComplexValuation.flat_step_of_bounded_projectors (s := PolynomialMethods.K.det_102 B) (h1 j).2.1
      exact PolynomialMethods.K.P.expression_bound_condition_mono (PolynomialMethods.K.bounded_relation_estimate B) (iterate_bound_add.trans_le (level_bound_mono (by decide))))
    (fun _ ⟨x, m, s, e⟩ s' _ => ⟨x, m, s' * s, fun q => by rw [Pi.smul_apply, e, smul_eq_mul, mul_assoc s']⟩)
    (fun e f o => (adjoint_conjugate_bracket_coordinates id e f o).trans ⟨?g1, fun H => ?g2⟩) ?lift_compatibility_of_intertwining (fun q => ?level_subgroup_of_matrix_and_polynomial) (fun q => weighted_projectors_mul_inverse (v0 q)) p0 ⟨projection_eq_of_bracket_eq_zero, closed_pair_orbit_bound⟩
  case g1 =>
    rintro H p ⟨_, ⟨x, m, s', -, rfl⟩, s, e⟩
    rw [show p = (s * s' * s' ^ k * exists_rational_intertwiner_of_weight_vanishing C i₀ x ^ (k' - 1) / t₁) • fun o => normalized_coordinate_ratio C k M α (id o) x from funext fun q => by
      rw [e, BoundedIntegralSolution.homogeneous_ideal_vanishes_smul (h1 _).1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff t1]
      change _ = _ * (C.θ M x q.1 * transfer_derivation_bounds C k α q.2 x)
      linear_combination -(s * s' * s' ^ k * C.θ M x q.1) * (h1 q.2).2.2 x m, BoundedIntegralSolution.homogeneous_ideal_vanishes_smul o, H x m, mul_zero]
  case g2 =>
    refine fun x m => (homogeneous_eval_ne_zero_and_place id f x).symm.trans ((minimal_relation_of_independent_eval count_le_succ_height_mul_pi _ (tripotent_decomposition_pow (tripotent_decomposition_pow (coordinate_decomposition w i₀) (k' - 1)) e).1 _ (aeval (fun o => φ (id o)) f).2
      fun x m => ?_).resolve_left (fun q => pow_ne_zero _ (pow_ne_zero _ h0) (q y h.1)) x m)
    rw [homogeneous_eval_ne_zero_and_place, ← BoundedIntegralSolution.homogeneous_ideal_vanishes_smul o]
    refine H _ ⟨_, ⟨x, m, 1, one_ne_zero, (one_smul _ _).symm⟩, t₁, fun q => ?_⟩
    change exists_rational_intertwiner_of_weight_vanishing C i₀ x ^ (k' - 1) * (C.θ M x q.1 * transfer_derivation_bounds C k α q.2 x) = _
    linear_combination C.θ M x q.1 * (h1 q.2).2.2 x m
  case lift_compatibility_of_intertwining =>
    rw [show (Γ ∘ fun r => (t₀, .inl (I r))) = (fun i => e' * τ (t i)) ∘ I from funext fun r => transpose_mul_form_eq_form_mul _ _ (ht _)]
    exact fun q => det_reindexed_matrix_ne_zero X wo w h0 hI he ht (by rw [← eval_det_eq_det_eval_1, q, map_zero])
  case level_subgroup_of_matrix_and_polynomial =>
    obtain ⟨f, pair_eq_code_of_equality, v⟩ := fib_100.ContinuousAnalyticMaps_1.rel h_loc_2298 mollify_support_and_fderiv p d (analytic_on_complex_ball.complex_intermediate_field_bound.base_dimension_eq_cone_dimension ch count_le_succ_height_mul_pi c)
      (G := fun o => normalized_coordinate_ratio C k M α (o.elim q fun r => (t₀, .inl (I r)))) fun o => exists_support_pairing _
    obtain ⟨n, f', q0, o, u⟩ := E.top pair_eq_code_of_equality
    exact ⟨n, f', q0, o, (adjoint_conjugate_bracket_coordinates _ n f' o).2 fun x m => u _ (v x m)⟩
  obtain ⟨P', Q', r1, r2, add_le_mul_add_div⟩ := key
  rw [iterate_bound_add] at r1
  exact ⟨_, _, Γ, fun j => (t₀, j), P', Q', ⟨h_loc_7631, r1⟩, v0, r2, transpose_mul_form_eq_form_mul, add_le_mul_add_div⟩
end finite_scale_index.weight_submonoid.P
