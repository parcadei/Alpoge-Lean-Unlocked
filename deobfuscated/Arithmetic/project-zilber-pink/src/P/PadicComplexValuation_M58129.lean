import P.IsIntegralOfPrimeLocalTests_M83796
import P.ExistsUniformValuationBoundOfIsAlgebra_M54073
import P.ConjugateProjectorIntertwining_M42012

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.integer_exponent_data.G
open Matrix Complex MvPolynomial finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P
open SiegelGeometry (HomogeneousEliminationData)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses pairing_condition_of_abs_det_le)
variable {D D' : IsHypersurfacePresentation} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {β : Matrix (Fin D.n) (Fin D'.n) ℚ} {M N w : ℕ} {j : complex_coordinate_condition D.n ℝ → ℂ}
  {f : complex_coordinate_condition D'.n ℝ → ℂ} {F : period_comparison_family D}

structure AnalyticAutomorphyFactor (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (j : complex_coordinate_condition D.n ℝ → ℂ) : Prop where
  (m : j ∈ D.affine_pullback_mem) (m768693 : j⁻¹ ∈ D.affine_pullback_mem) (nz : ∀ y ∈ D.X, j y ≠ 0)
  automorphy_factor_action : ∀ g g', D.OrderedFamilyIso D g → D'.OrderedFamilyIso D' g' → α * g = g' * α → ∀ y ∈ D.X, D'.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses g') (trdeg_of_independent_coordinate_polynomials α y) * j y = j (trdeg_of_independent_coordinate_polynomials g y) * D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses g) y
  wr : ∀ (c : HomogeneousConePresentation D) (c' : HomogeneousConePresentation D'), ∃ (e : c'.N + 1 = c.N + 1) (s : ℂ), s ≠ 0 ∧ ∀ f, (∀ i, f i ∈ D'.affine_pullback_mem) → ∀ y ∈ D.X,
    fib_100.exists_auxiliary_polynomial_degree_bound c (fun i x => f i (trdeg_of_independent_coordinate_polynomials α x)) y * j y = s * fib_100.exists_auxiliary_polynomial_degree_bound c' (f ∘ Fin.cast e) (trdeg_of_independent_coordinate_polynomials α y)
variable (α j) in
def PadicComplexValuation (w : ℕ) (f : complex_coordinate_condition D'.n ℝ → ℂ) (F : period_comparison_family D) : Prop := ∀ y : D.X, F.1 y = f (trdeg_of_independent_coordinate_polynomials α y.1) * (j y)⁻¹ ^ w
theorem ext {F G : period_comparison_family D} (h : ∀ y, ev y F = ev y G) : F = G := Subtype.ext (funext h)
theorem exists_projective_factor {κ : Type} {a b : κ → ℂ} (h : HomogeneousEliminationData a b) {s t : ℂ} (s0 : s ≠ 0) (t0 : t ≠ 0) : HomogeneousEliminationData (fun i => a i * s) fun i => b i * t := by
  obtain ⟨r, tendsto_inv_pow_at_top_zero, rfl⟩ := h
  exact ⟨r * t / s, div_ne_zero (mul_ne_zero tendsto_inv_pow_at_top_zero t0) s0, funext fun i => by simp only [Pi.smul_apply, smul_eq_mul]; field_simp⟩
theorem hypersurface_bound_of_jacobian {W E s t a l : ℂ} {n : ℕ} (k : W ^ w = a * E) (e : s = t ^ w * a) :
    E * (s * l ^ w) ^ (n * w + 1) = ((s * l ^ w) ^ n * (t * W * l)) ^ w := by
  rw [mul_pow _ (t * W * l), mul_pow _ l, mul_pow t, k, ← mul_assoc _ a, ← e, pow_succ, pow_mul]
  ring
theorem exists_permutation_eval_mul_ne_zero (a : AnalyticDomainData) {y : a.Y} {f : Fin (a.n + 1) → a.H} (h : a.ev y (a.exists_auxiliary_polynomial_degree_bound f) ≠ 0) :
    ∃ σ : Fin (a.n + 1) → Fin (a.n + 1), a.ev y (f (σ 0) * a.exists_auxiliary_polynomial_degree_bound (f ∘ σ)) ≠ 0 := by
  obtain ⟨i, k⟩ := not_forall.1 fun z : ∀ i, a.ev y (f i) = 0 => h (((a.ev y).map_det _).trans (det_eq_zero_of_column_eq_zero 0 z))
  refine ⟨Equiv.swap 0 i, ?_⟩
  rw [Equiv.swap_apply_left, show a.exists_auxiliary_polynomial_degree_bound (f ∘ Equiv.swap 0 i) = _ * a.exists_auxiliary_polynomial_degree_bound f from det_permute (Equiv.swap 0 i)
    (of fun i => Fin.cons (f i) fun p => a.d p (f i) : Matrix (Fin (a.n + 1)) (Fin (a.n + 1)) a.H), map_mul, map_mul, map_intCast]
  exact mul_ne_zero k (mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) h)
variable (c : HomogeneousConePresentation D) (Y : IrreducibleChartCriterion) (real_imag_entry_realizations : analytic_integral_condition) (h : compatible_presentation_maps D D' α β) (J : AnalyticAutomorphyFactor α j)
theorem exists_homogeneous_theta_representation (g : configuration_permutation_subgroup D) : (exists_limit_polynomial_system c Y real_imag_entry_realizations).j g ^ w * (exists_limit_polynomial_system c Y real_imag_entry_realizations).π g F = F ↔ ∀ y : D.X, F.1 (g • y) = D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses g.1.1) y ^ w * F.1 y := by
  have : ∀ y : D.X, ev (g • y) ((wei_130 c Y g).det ^ w * exists_simple_lie_algebra_realization c Y g⁻¹ F) = D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses g.1.1) y ^ w * F.1 y := fun y => by
    rw [map_mul, map_pow, automorphy_factor_transform]; exact congrArg (_ * F.1 ·) (inv_smul_smul g y)
  exact ⟨fun e y => (congrArg (ev (g • y)) e).symm.trans (this y), fun e => ext ((MulAction.surjective g).forall.2 fun y =>
    (this y).trans (e y).symm)⟩
theorem eval_auxiliary_polynomial (f : Fin (c.N + 1) → period_comparison_family D) (y : D.X) : ev y ((exists_limit_polynomial_system c Y real_imag_entry_realizations).exists_auxiliary_polynomial_degree_bound f) = fib_100.exists_auxiliary_polynomial_degree_bound c (fun i => matrix_lattice_of_coprime_level (f i).1) y :=
  ((ev y).map_det _).trans (congrArg det (Matrix.ext fun i => Fin.cases (extension_apply_of_mem_2 (f i).1 y.2).symm fun _ => rfl))
include h
theorem lie_bracket_intertwining {x} (m : x ∈ D'.X) : ∃ y : D.X, trdeg_of_independent_coordinate_polynomials α y.1 = x := ⟨⟨trdeg_of_independent_coordinate_polynomials β x, h.2.1.2 x m⟩, h.symm.bilinear_operation_bound x⟩
theorem inj {y y' : D.X} (e : trdeg_of_independent_coordinate_polynomials α y.1 = trdeg_of_independent_coordinate_polynomials α y'.1) : y = y' := Subtype.ext ((h.bilinear_operation_bound _).symm.trans ((congrArg _ e).trans (h.bilinear_operation_bound _)))
theorem arithmetic_family_mem (p : 0 < M) : h.Ari_100 M ∈ (exists_limit_polynomial_system c Y real_imag_entry_realizations).Op := compatible_presentation_identity.exists_bounded_coeffs_of_mem_span h p
theorem exists_multiple_with_family_le {A} (o : A ∈ (exists_limit_polynomial_system c Y real_imag_entry_realizations).Op) (M : ℕ) : ∃ N, 0 < N ∧ h.Ari_100 (M * N) ≤ A :=
  let ⟨_, p, l⟩ := o; (h.exists_bounded_coeffs_of_mem_span compatible_presentation_identity p).imp fun N k => ⟨k.1, (h.le (dvd_mul_left N M)).trans (k.2.trans l)⟩
include Y J
theorem exists_valuation_ring_lifting_coordinates (m : f ∈ D'.affine_pullback_mem) (w : ℕ) : ∃ F, PadicComplexValuation α j w f F := ⟨mk ((intertwining_condition D).mul_mem (affine_pullback_comp (Y.matrix_reduction_of_auxiliary_bounds D).choose (Y.matrix_reduction_of_auxiliary_bounds D').choose Y.hc Y.ce h.1 m)
  ((intertwining_condition D).pow_mem J.m768693 w)), fun _ => rfl⟩
theorem exists_affine_pullback_with_valuation (F : period_comparison_family D) (w : ℕ) : ∃ f ∈ D'.affine_pullback_mem, PadicComplexValuation α j w f F := ⟨_, affine_pullback_comp (Y.matrix_reduction_of_auxiliary_bounds D').choose (Y.matrix_reduction_of_auxiliary_bounds D).choose Y.hc Y.ce h.2.1
  ((intertwining_condition D).mul_mem (mul_mem_evaluation_subspace_1 F) ((intertwining_condition D).pow_mem J.m w)), fun y => by
    simp only [h.bilinear_operation_bound, Pi.mul_apply, Pi.pow_apply, extension_apply_of_mem_2 _ y.2, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero w (J.nz _ y.2))]⟩
theorem exists_computable_theta_level (p : PadicComplexValuation α j w f F) (γ : D'.norm_kronecker_eq_mul 1) : (exists_limit_polynomial_system c Y real_imag_entry_realizations).j (h.lam γ) ^ w * (exists_limit_polynomial_system c Y real_imag_entry_realizations).π (h.lam γ) F = F ↔
    ∀ x ∈ D'.X, f (arithmeticAction_1 γ.1 x) = D'.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D' γ.1) x ^ w * f x := by
  have : ∀ y : D.X, F.1 (h.lam γ • y) = D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses (h.lam γ).1.1) y ^ w * F.1 y ↔
      f (arithmeticAction_1 γ.1 (trdeg_of_independent_coordinate_polynomials α y.1)) = D'.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D' γ.1) (trdeg_of_independent_coordinate_polynomials α y.1) ^ w * f (trdeg_of_independent_coordinate_polynomials α y.1) := fun y => by
    have e : D'.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le γ.1.1)) _ * _ = j (h.lam γ • y).1 * _ := J.automorphy_factor_action _ _ (inverse_pair_compatible _).symplectic_similitude_product_transport (congruence_subgroup_decomposition γ.2) (h.lift_eq_iff_intertwines.1 rfl) _ y.2
    rw [p, p, h.valuation_map_equivariant, show local_parameter D' γ.1 = intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le γ.1.1) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm,
      (eq_mul_inv_iff_mul_eq₀ (J.nz _ y.2)).2 e, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero w (J.nz _ (h.lam γ • y).2))]
    exact Eq.congr_right (by ring)
  exact (exists_homogeneous_theta_representation c Y real_imag_entry_realizations _).trans ⟨fun e x m => (lie_bracket_intertwining h m).elim fun y k => k ▸ (this y).1 (e y), fun e y => (this y).2 (e _ (h.1.2 _ y.2))⟩
theorem decomposition_pullback_iff (m : f ∈ D'.affine_pullback_mem) (p : PadicComplexValuation α j w f F) : (exists_limit_polynomial_system c Y real_imag_entry_realizations).OrthogonalTripotentDecomposition (h.Ari_100 N) w F ↔ D'.OrthogonalTripotentDecomposition N w f :=
  ⟨fun e => ⟨m, fun γ a => (exists_computable_theta_level c Y real_imag_entry_realizations h J p ⟨γ, fib_100.generated_le_of_subset (one_dvd N) a⟩).1 (e _ ⟨_, a, rfl⟩)⟩,
    fun e _ ⟨γ, a, k⟩ => k ▸ (exists_computable_theta_level c Y real_imag_entry_realizations h J p γ).2 (e.2 γ a)⟩
theorem exists_generators_and_derivations (C : D'.LevelIndexedCoordinateFamily) (p : 0 < M) (d : 3 ∣ M) (wt : RationalBoxApproximation.DifferentialHeightData D' M (C.θ M) w) : ∃ (s : ℂ) (θ : Fin (C.r M) → period_comparison_family D), s ≠ 0 ∧
    (∀ y i, ev y (θ i) = C.θ M (trdeg_of_independent_coordinate_polynomials α y.1) i * (s * (j y)⁻¹ ^ w)) ∧ (exists_limit_polynomial_system c Y real_imag_entry_realizations).LevelEliminationConditions (h.Ari_100 M) w θ (C.𝒯 M) := by
  obtain ⟨c', -⟩ := Y.matrix_reduction_of_auxiliary_bounds D'
  obtain ⟨e, t, t0, W⟩ := J.wr c c'
  obtain ⟨a, a0, exists_homogeneous_auxiliary_family⟩ := weight_submonoid.P.exists_homogeneous_auxiliary_family c' Y.a2 L.canonical_heights Y.count_le_succ_height_mul_pi Y.polynomial_continuity_condition_holds_1 Y.polynomial_elimination_of_local_criteria Y.wo Y.wz Y.analytic_comparison_of_trace Y.pc Y.hk p d wt
  have B := (C.base M p d).1
  obtain ⟨s, hs⟩ : ∃ s, s = t ^ w * a := ⟨_, rfl⟩
  have s0 : s ≠ 0 := hs ▸ mul_ne_zero (pow_ne_zero w t0) a0
  choose θ hθ using fun i => exists_valuation_ring_lifting_coordinates Y h J ((intertwining_condition D').mul_mem (B.integral_of_derivation_valuation_bounds i) ((intertwining_condition D').algebraMap_mem s)) w
  replace hθ : ∀ y i, ev y (θ i) = C.θ M (trdeg_of_independent_coordinate_polynomials α y.1) i * (s * (j y)⁻¹ ^ w) := fun y i => (hθ i y).trans (mul_assoc _ _ _)
  have analytic_at_of_local_condition : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  have measure_estimate_of_continuous_graph : ∀ {i} {P : MvPolynomial _ ℂ}, P.IsHomogeneous i → ∀ y, aeval (fun l => ev y (θ l)) P =
      eval (C.θ M (trdeg_of_independent_coordinate_polynomials α y.1)) P * (s * (j y)⁻¹ ^ w) ^ i := fun k y => by simp only [hθ]; exact indexed_polynomial_row.weierstrass_series_ideal.cont_diff_at_smul_fderiv_apply k _ _
  have wr : ∀ (I : Fin (c.N + 1) → _) y, ev y ((exists_limit_polynomial_system c Y real_imag_entry_realizations).exists_auxiliary_polynomial_degree_bound (θ ∘ I)) = (s * (j y)⁻¹ ^ w) ^ (c.N + 1) *
      (t * fib_100.exists_auxiliary_polynomial_degree_bound c' (fun i x => C.θ M x (I (Fin.cast e i))) (trdeg_of_independent_coordinate_polynomials α y.1) * (j y)⁻¹) := fun I y => by
    refine (eval_auxiliary_polynomial c Y real_imag_entry_realizations (θ ∘ I) y).trans ((weight_submonoid.P.auxiliary_degree_bound_congr c (F' := fun i x => s * (j x)⁻¹ ^ w * C.θ M (trdeg_of_independent_coordinate_polynomials α x) (I i)) (fun i x m =>
      (extension_apply_of_mem_2 _ m).trans ((hθ ⟨x, m⟩ (I i)).trans (mul_comm _ _))) y.2).trans ?_)
    exact (weight_submonoid.P.det_scaled_derivations c Y.hc Y.ce Y.cn y.2 ((intertwining_condition D).mul_mem ((intertwining_condition D).algebraMap_mem s) ((intertwining_condition D).pow_mem J.m768693 w)).1 fun i =>
      (affine_pullback_comp c c' Y.hc Y.ce h.1 (B.integral_of_derivation_valuation_bounds (I i))).1).trans (congrArg _ ((eq_mul_inv_iff_mul_eq₀ (J.nz _ y.2)).2
        (W (fun i x => C.θ M x (I i)) (fun i => B.integral_of_derivation_valuation_bounds (I i)) _ y.2)))
  have X := fun y : D.X => h.1.2 _ y.2
  refine ⟨s, θ, s0, hθ, ⟨⟨arithmetic_family_mem c Y real_imag_entry_realizations h p, wt.1⟩, fun i F => ⟨fun k => ?_, ?_⟩, fun y m i l => ?_, fun I => ?_, fun y => ?_⟩,
    fun A o => ?_, ?_, fun A l y y' n => ?_, fun y _ z => B.model.ne _ (X y) (funext fun i => (mul_eq_zero_iff_right (analytic_at_of_local_condition y)).1
      ((hθ y i).symm.trans (congrFun z i))), fun y _ => (B.model.exists_bounded_eliminant_of_invariant_family _ (X y)).imp fun T k => ⟨k.1, Finset.prod_ne_zero_iff.2 fun i m =>
        (hθ y i).trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.1 k.2 i m) (analytic_at_of_local_condition y))⟩, fun x u v z => ?_⟩
  · obtain ⟨f, m, q⟩ := exists_affine_pullback_with_valuation Y h J F (w * i)
    obtain ⟨P, b, k⟩ := (wt.2 i f).1 ((decomposition_pullback_iff c Y real_imag_entry_realizations h J m q).1 k)
    refine ⟨_, b.C_mul (s⁻¹ ^ i), ext fun y => (q y).trans (.symm ((comp_aeval_apply θ (ev y) _).trans ((measure_estimate_of_continuous_graph (b.C_mul _) y).trans ?_)))⟩
    rw [map_mul, eval_C, k (trdeg_of_independent_coordinate_polynomials α y.1) (X y), mul_pow, pow_mul, mul_comm (_ ^ i), mul_assoc, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero i s0)]
  · rintro ⟨P, b, rfl⟩
    have k := (wt.2 i _).2 ⟨_, b.C_mul (s ^ i), fun _ _ => rfl⟩
    exact (decomposition_pullback_iff c Y real_imag_entry_realizations h J k.1 fun y => (comp_aeval_apply θ (ev y) P).trans ((measure_estimate_of_continuous_graph b y).trans (by rw [map_mul, eval_C]; ring))).2 k
  · exact ((congrArg₂ (· / ·) (hθ y i) (hθ y l)).trans (mul_div_mul_right _ _ (analytic_at_of_local_condition y))).symm.subst (motive := (· ∈ valuation_polynomial_data_1.Alg_100))
      (fib_100.int_102.theta_ratio_algebraic Y.a2 Y.polynomial_continuity_condition_holds_1 Y.polynomial_elimination_of_local_criteria C p d (analytic_condition_of_chart Y h.symplectic_similitude_product_transport m) i l)
  · obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := exists_homogeneous_auxiliary_family fun i => I (Fin.cast e i)
    obtain ⟨Q, rfl⟩ := mem_range_map_iff_coeffs_subset (f := algebraMap valuation_polynomial_data_1.Alg_100 ℂ).2 fun x (m : x ∈ Q.coeffs) =>
      let ⟨ν, _, k⟩ := mem_coeffs_iff.1 m; ⟨⟨_, mem_algebraicClosure_iff.2 (definable_formula_exists_arrays ν)⟩, k.symm⟩
    rw [e] at bracket_quadratic_form_le
    refine ⟨Q, bracket_quadratic_form_le.of_map (algebraMap valuation_polynomial_data_1.Alg_100 ℂ).injective, ext fun y => (map_pow (ev y) _ w).trans ((congrArg (· ^ w) (wr I y)).trans
      (.symm ((comp_aeval_apply θ (ev y) _).trans ((measure_estimate_of_continuous_graph bracket_quadratic_form_le y).trans ?_))))⟩
    exact hypersurface_bound_of_jacobian (eva_104 (trdeg_of_independent_coordinate_polynomials α y.1) (X y)) hs
  · obtain ⟨I, k⟩ := (Y.wz D' M _ _ _ p d B c' _ (X y)).2
    exact (exists_permutation_eval_mul_ne_zero (exists_limit_polynomial_system c Y real_imag_entry_realizations) (f := θ ∘ I ∘ Fin.cast e.symm) ((wr _ y).trans_ne (mul_ne_zero (pow_ne_zero _ (analytic_at_of_local_condition y)) (mul_ne_zero
      (mul_ne_zero t0 k) (inv_ne_zero (J.nz _ y.2)))))).elim fun σ k => ⟨(I ∘ Fin.cast e.symm) ∘ σ, k⟩
  · obtain ⟨N, q, l⟩ := exists_multiple_with_family_le c Y real_imag_entry_realizations h o 1
    have := ((Y.reindex_sigma_of_admissible D').1 _ (mul_pos one_pos q)).2
    have := Subgroup.finiteIndex_of_le (Subgroup.map_le_iff_le_comap.1 l)
    exact (Subgroup.relIndex_comap _ h.lam _).symm.trans_ne Subgroup.FiniteIndex.index_ne_zero
  · rintro _ ⟨γ, m, rfl⟩ y k
    rw [show γ = 1 from Subtype.ext (Y.homogeneous_relation_of_graded_vanishing D' γ (fib_100.generated_le_of_subset d m) _ (X y) ((h.valuation_map_equivariant γ y).symm.trans (congrArg (trdeg_of_independent_coordinate_polynomials α ·.1) k)))]
    exact h.lam.map_one
  · obtain ⟨b, -, zero_free_polydisc_iff_ring_bifiltration⟩ := Y.zero_free_polydisc_iff_ring_bifiltration D' ((Subgroup.comap h.lam A).map (D'.norm_kronecker_eq_mul 1).subtype) (Subgroup.map_subtype_le _)
    obtain ⟨f, ⟨k, u⟩, f1, pair_eq_code_of_equality⟩ := zero_free_polydisc_iff_ring_bifiltration _ (X y') {trdeg_of_independent_coordinate_polynomials α y.1} (Set.singleton_subset_iff.2 (X y)) (Set.finite_singleton _) (by
      rintro ⟨_, ⟨γ, m, rfl⟩, _, rfl, z⟩
      exact n _ m (inj h (z.trans (h.valuation_map_equivariant γ y).symm)))
    obtain ⟨F, q⟩ := exists_valuation_ring_lifting_coordinates Y h J (b ⟨k, u⟩) k
    refine ⟨k, F, fun g m => ?_, (q y').trans_ne (mul_ne_zero f1 (pow_ne_zero k (inv_ne_zero (J.nz _ y'.2)))),
      (q y).trans (mul_eq_zero_of_left (pair_eq_code_of_equality _ rfl) _)⟩
    obtain ⟨γ, -, rfl⟩ := l m
    exact (exists_computable_theta_level c Y real_imag_entry_realizations h J q γ).2 (u.2.1 γ ⟨γ, m, rfl⟩)
  obtain ⟨τ, m, k⟩ := B.model.image x u v fun k P b n => z k P b fun y _ => (measure_estimate_of_continuous_graph b y).trans (mul_eq_zero_of_left (n _ (X y)) _)
  obtain ⟨y, rfl⟩ := lie_bracket_intertwining h m
  have := exists_projective_factor k (analytic_at_of_local_condition y) one_ne_zero
  simp only [mul_one, ← hθ] at this
  exact ⟨y, trivial, this⟩
theorem exists_bounded_coeffs_of_mem_span (C : D'.LevelIndexedCoordinateFamily) (A) (o : A ∈ (exists_limit_polynomial_system c Y real_imag_entry_realizations).Op) : (∃ Γ ≤ A, ∃ (w r : ℕ) (θ : Fin r → period_comparison_family D), (exists_limit_polynomial_system c Y real_imag_entry_realizations).AnalyticParametrization Γ w θ) ∧
    ∀ w (f : Option (Fin (c.N + 1)) → period_comparison_family D), (∀ o, (exists_limit_polynomial_system c Y real_imag_entry_realizations).OrthogonalTripotentDecomposition A w (f o)) →
      ∃ (i : ℕ) (P : MvPolynomial _ ℂ), P ≠ 0 ∧ P.IsHomogeneous i ∧ aeval f P = 0 := by
  obtain ⟨N, q, l⟩ := exists_multiple_with_family_le c Y real_imag_entry_realizations h o 3
  have p := mul_pos three_pos q
  have B := (C.base _ p (dvd_mul_right 3 N)).1
  obtain ⟨w, wt⟩ := B.full
  obtain ⟨_, θ, -, -, m⟩ := exists_generators_and_derivations c Y real_imag_entry_realizations h J C p (dvd_mul_right 3 N) wt
  refine ⟨⟨_, l, w, _, θ, m.toAnalyticParametrization⟩, fun w F k => ?_⟩
  choose f f1 f2 using fun o => exists_affine_pullback_with_valuation Y h J (F o) w
  obtain ⟨c', -⟩ := Y.matrix_reduction_of_auxiliary_bounds D'
  obtain ⟨P, P0, z⟩ := fib_100.ContinuousAnalyticMaps_1.rel Y.sl Y.du p (dvd_mul_right 3 N) ((Y.wz D' _ _ _ _ p (dvd_mul_right 3 N) B c' _ exists_bounded_polynomial_coefficients).1.symm.trans
    (Nat.succ.inj (J.wr c c').1)) fun o => (decomposition_pullback_iff c Y real_imag_entry_realizations h J (f1 o) (f2 o)).1 fun g m => k o g (l m)
  obtain ⟨i, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_homogeneousComponent P).trans_ne P0)
  refine ⟨i, _, n, homogeneousComponent_isHomogeneous i P, ext fun y => (comp_aeval_apply F (ev y) _).trans ((indexed_polynomial_row.weierstrass_series_ideal.co _ P i).symm.trans
    (congrArg (·.coeff i) (Polynomial.funext (q := 0) fun s => (comp_aeval_apply _ (Polynomial.aeval s) P).trans (.trans
      (congrArg (aeval · P) (funext fun o => ?_)) ((z _ (h.1.2 _ y.2) (s * (j y)⁻¹ ^ w)).trans Polynomial.eval_zero.symm)))))⟩
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_comm, mul_assoc, mul_comm _ (f o _)]
  exact congrArg _ (f2 o y)
theorem compatible_correspondences_of_level (C : D'.LevelIndexedCoordinateFamily) (p : 0 < M) (d : 3 ∣ M) {σ x x' u} (m : C.GaloisLevelCompatibility σ x x' u) :
    (exists_limit_polynomial_system c Y real_imag_entry_realizations).CompatibleLevelCorrespondences σ (fun N => h.Ari_100 (M * N)) fun N (y y' : D.X) => C.conjugate_orbit_condition σ u (M * N) (trdeg_of_independent_coordinate_polynomials α y.1) (trdeg_of_independent_coordinate_polynomials α y'.1) := by
  obtain ⟨⟨u', -, m', exists_uniform_adjoint_residual_bound⟩, -, -, number_field_polynomial_data_2⟩ := fib_100.local_matrix_mul_vec_mem D' (fib_100.graded_matrix_ring C) σ x x' u m
  have t : ∀ {σ x x' u}, C.GaloisLevelCompatibility σ x x' u → ∀ N, 0 < N → ∀ y : D.X, ∃ y' : D.X, C.conjugate_orbit_condition σ u (M * N) (trdeg_of_independent_coordinate_polynomials α y.1) (trdeg_of_independent_coordinate_polynomials α y'.1) :=
    fun m N q y => by
      obtain ⟨z, v, k⟩ := ((C.lin _ _ _ _ _ (mul_pos p q) (d.mul_right N) m).choose_spec.2 _ (h.1.2 _ y.2)).1
      obtain ⟨y', rfl⟩ := lie_bracket_intertwining h (C.wf _ _ _ _ k.1).2.1
      exact ⟨y', v, k⟩
  have cm : ∀ {σ v} {y y' : D.X}, C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α y.1) (trdeg_of_independent_coordinate_polynomials α y'.1) v → D.complex_matrix_function_condition y → D.complex_matrix_function_condition y' := fun {_ _ _ y'} k a =>
    (h.bilinear_operation_bound y'.1).subst (motive := D.complex_matrix_function_condition) (analytic_condition_of_chart Y h.symm.symplectic_similitude_product_transport (Y.polynomial_elimination_of_local_criteria D' C _ _ _ _ k (analytic_condition_of_chart Y h.symplectic_similitude_product_transport a)).1)
  refine ⟨fun A o => exists_multiple_with_family_le c Y real_imag_entry_realizations h o M, fun N q => ⟨t m N q, fun y' => (t m' N q y').imp fun y => (exists_uniform_adjoint_residual_bound _ (mul_pos p q) _ _).2,
    fun y y' k => ⟨⟨cm k.choose_spec.1, cm (C.inv _ _ _ _ k.choose_spec.1).choose_spec.1⟩, fun L l =>
      (number_field_polynomial_data_2 _ _ _ (mul_pos p q) (d.mul_right N) k).1 _ (mul_dvd_mul_left M l)⟩⟩, fun N q => ?_⟩
  obtain ⟨w, wt⟩ := (C.base _ (mul_pos p q) (d.mul_right N)).1.full
  obtain ⟨s, θ, s0, e, b⟩ := exists_generators_and_derivations c Y real_imag_entry_realizations h J C (mul_pos p q) (d.mul_right N) wt
  obtain ⟨B, constantZero_1, k⟩ := C.lin _ _ _ _ _ (mul_pos p q) (d.mul_right N) m
  refine ⟨w, _, θ, B, b.toAnalyticParametrization, constantZero_1, fun (y y' : D.X) ⟨v, a⟩ => ?_⟩
  have analytic_at_of_local_condition : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  have := exists_projective_factor ((k (trdeg_of_independent_coordinate_polynomials α y.1) (h.1.2 _ y.2)).2 _ v a.1 a.2) ((map_ne_zero σ).2 (analytic_at_of_local_condition y)) (analytic_at_of_local_condition y')
  simp only [← map_mul, mulVec, dotProduct, Finset.sum_mul, mul_assoc _ (C.θ _ _ _), ← e] at this
  exact this

end finite_scale_index.integer_exponent_data.G
