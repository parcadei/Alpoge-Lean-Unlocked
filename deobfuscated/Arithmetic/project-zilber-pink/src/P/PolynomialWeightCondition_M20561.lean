import P.PeriodGrowthBounds_M06183
import P.IsIntegralOfPrimeLocalTests_M85110

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.weight_submonoid.Pol_101
open Matrix Complex MvPolynomial finite_scale_index finite_scale_index.IsHypersurfacePresentation Sym_100.B finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P finite_scale_index.fib_100.Ab finite_scale_index.H
open finite_scale_index.weight_submonoid hiding is_dependent_over_set
open finite_scale_index.weight_submonoid.P
open finite_scale_index.fib_100 (exists_auxiliary_polynomial_degree_bound SL analytic_condition_on_polynomials analytic_mv_polynomial_condition conjugate_period_lattice_trans is_symm_congr conjugate_period_lattice_refl conjugate_period_lattice_mul conjugate_period_lattice_of_dvd_1)
open finite_scale_index.fib_100.ContinuousAnalyticMaps_1 (tendsto_diagonal_of_uniform eval_mem_weight_filtration eval_frobenius_scaling)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open scoped IntermediateField

theorem weighted_evaluation_estimate {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (c : HomogeneousConePresentation D) {k R : ℕ} (wz : analytic_mv_polynomial_condition) (analytic_comparison_of_trace : analytic_condition_on_polynomials) (w : RationalBoxApproximation.DifferentialHeightData D 3 (C.θ 3) k) {z ζ : ℂ}
    (hq : PolynomialMethods.weight_submonoid.integer_index C c k R z) (dou_100 : complex_valuation_condition C ζ) (hK : PolynomialMethods.weight_submonoid.CyclotomicBaseField R ≤ ℚ⟮ζ⟯) (σ : ℂ ≃+* ℂ) (x x' : complex_coordinate_condition D.n ℝ) (e : σ ζ = ζ)
    (h : C.conjugate_orbit_condition σ 1 3 x x') : ∃ s r, Sc C c 3 σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1) := by
  obtain ⟨s, r, a⟩ := scaled_from_cols_weight_le C c wz analytic_comparison_of_trace three_pos dvd_rfl w (lift_intertwining_and_commutation dou_100.2 e) h
  obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ h.choose_spec.1
  obtain ⟨I, hI⟩ : ∃ I, finite_scale_index.fib_100.exists_auxiliary_polynomial_degree_bound c (exists_rational_intertwiner_of_weight_vanishing C ∘ I) x ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl (C.base 3 three_pos dvd_rfl).1 c x hx).2
  obtain ⟨Q, hQ, differential_coefficient_eval, complex_auxiliary_function_1⟩ := hq.2 I
  have mQ : map (σ : ℂ →+* ℂ) Q = Q := MvPolynomial.ext _ _ fun ν => by
    rw [coeff_map]; exact lift_intertwining_and_commutation (hK (IntermediateField.subset_adjoin _ _ (differential_coefficient_eval ν))) e
  have h1 := complex_auxiliary_function_1 x' hx'
  rw [show C.θ 3 x' = s • fun i => σ (C.θ 3 x i) from funext a.2.2.1, BoundedIntegralSolution.homogeneous_ideal_vanishes_smul hQ, ← mQ, ← eval_frobenius_scaling, ← complex_auxiliary_function_1 x hx,
    show finite_scale_index.fib_100.exists_auxiliary_polynomial_degree_bound c (exists_rational_intertwiner_of_weight_vanishing C ∘ I) x' = r * σ (finite_scale_index.fib_100.exists_auxiliary_polynomial_degree_bound c (exists_rational_intertwiner_of_weight_vanishing C ∘ I) x) from a.2.2.2 I, map_mul, map_pow] at h1
  refine ⟨s, r, a, mul_right_cancel₀ (pow_ne_zero k ((map_ne_zero σ).2 hI)) ?_⟩
  linear_combination h1

theorem polynomial_weight_condition_12 (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (cn : smooth_continuity_condition_2) (lv : finite_scale_index.F.CanonicalHeights_1) (wo : holds_after_finite_extension.analytic_regularity_3) (wz : analytic_mv_polynomial_condition) (analytic_comparison_of_trace : analytic_condition_on_polynomials) (sl : SL) :
    PolynomialMethods.weight_submonoid.hypersurface_data := fun D C c k w R z ζ hq dou_100 hK => by
  have H := weighted_evaluation_estimate C c wz analytic_comparison_of_trace w hq dou_100 hK
  have z0 : z ≠ 0 := hq.1
  refine ⟨dou_100, hq.1, fun σ u α β M e a b p U => ?_⟩
  have B := (C.base 3 three_pos dvd_rfl).1
  replace H := fun x x' v (m : C.GaloisLevelCompatibility σ x x' v) => H σ x x' e ⟨v, m, (C.wf _ _ _ _ m).2.2.1⟩
  replace wz : ∀ x ∈ D.X, ∃ I, finite_scale_index.fib_100.exists_auxiliary_polynomial_degree_bound c (exists_rational_intertwiner_of_weight_vanishing C ∘ I) x ≠ 0 := fun x h => (wz D 3 _ _ _ three_pos dvd_rfl B c x h).2
  obtain ⟨M₁, p₁, d₁, f₁, -⟩ := exists_orthogonal_decomposition c lv wo sl w a
  obtain ⟨M₂, p₂, -, f₂, -⟩ := exists_orthogonal_decomposition c lv wo sl w b
  have p₃ : 0 < M₁ * M₂ * M := by positivity
  have d₃ : 3 ∣ M₁ * M₂ * M := (d₁.mul_right _).mul_right _
  have f₀ : ∀ i, D.OrthogonalTripotentDecomposition (M₁ * M₂ * M) k (exists_rational_intertwiner_of_weight_vanishing C i) := fun i => tripotent_decomposition_transfer lv d₃ (coordinate_decomposition w i)
  replace f₁ := fun i => tripotent_decomposition_transfer lv ((dvd_mul_right M₁ M₂).mul_right M) (f₁ i)
  replace f₂ := fun i => tripotent_decomposition_transfer lv ((dvd_mul_left M₂ M₁).mul_right M) (f₂ i)
  have J : ∀ x x', C.conjugate_orbit_condition σ u M x x' → ∀ w (ι : Type) (F F' : ι → complex_coordinate_condition D.n ℝ → ℂ), 
      (∀ i, D.OrthogonalTripotentDecomposition (M₁ * M₂ * M) w (F i) ∧ D.OrthogonalTripotentDecomposition (M₁ * M₂ * M) w (F' i)) →
      (∀ x x', C.conjugate_orbit_condition σ u M x x' → ∃ s : ℂ, s ≠ 0 ∧ ∀ i, F' i x' = s * σ (F i x)) → ∀ I J : Fin (c.N + 1) → ι,
        σ (finite_scale_index.fib_100.exists_auxiliary_polynomial_degree_bound c (F ∘ I) x) * finite_scale_index.fib_100.exists_auxiliary_polynomial_degree_bound c (F' ∘ J) x' = σ (finite_scale_index.fib_100.exists_auxiliary_polynomial_degree_bound c (F ∘ J) x) * finite_scale_index.fib_100.exists_auxiliary_polynomial_degree_bound c (F' ∘ I) x' := fun x x' ⟨v, m, g⟩ w ι F F' f q =>
    analytic_comparison_of_trace D C c σ x x' v _ w ι F F' p₃ d₃ m f fun y y' r =>
      let ⟨v', m', g'⟩ := ((fib_100.local_matrix_mul_vec_mem D (fib_100.graded_matrix_ring C) σ x x' v m).2.2.2 _ y y' p₃ d₃ r).1 M (dvd_mul_left _ _)
      let ⟨s, s0, h⟩ := q y y' ⟨v', m', conjugate_period_lattice_trans g' g⟩
      ⟨s, s0, funext h⟩
  have n := fun x (h : x ∈ D.X) => (map_ne_zero σ).2 (automorphy_factor_ne_zero_of_iso cn a h)
  have T : ∀ x ∈ D.X, ∀ x' s r, Sc C c 3 σ (aeval_preserves_congruence D α x) (aeval_preserves_congruence D β x') s r → ∀ i, sq_le_sum_norm_pow_sq β k (exists_rational_intertwiner_of_weight_vanishing C i) x' =
      s * σ (D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) x) ^ k / D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses β) x' ^ k * σ (sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C i) x) := fun x h x' s r q i => by
    have := n x h
    rw [finite_scale_index.weight_submonoid.sq_le_sum_norm_pow_sq, finite_scale_index.weight_submonoid.sq_le_sum_norm_pow_sq, show exists_rational_intertwiner_of_weight_vanishing C i (aeval_preserves_congruence D β x') = s * σ (exists_rational_intertwiner_of_weight_vanishing C i (aeval_preserves_congruence D α x)) from q.2.2.1 i, map_div₀, map_pow]
    field_simp
  have exists_symplectic_action_with_shift : ∀ x x', C.conjugate_orbit_condition σ u M x x' → ∃ s r, (Sc C c 3 σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1)) ∧
      ∀ i, sq_le_sum_norm_pow_sq β k (exists_rational_intertwiner_of_weight_vanishing C i) x' = s * σ (sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C i) x) := fun x x' m => by
    obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ m.choose_spec.1
    obtain ⟨s, r, q, q'⟩ := H _ _ _ m.choose_spec.1
    obtain ⟨s₁, r₁, q₁, q₁'⟩ := H _ _ _ (U x x' m).choose_spec
    obtain ⟨i, hi⟩ : ∃ i, exists_rational_intertwiner_of_weight_vanishing C i x ≠ 0 := Function.ne_iff.1 (B.model.ne x hx)
    obtain ⟨j, hj⟩ : ∃ i, exists_rational_intertwiner_of_weight_vanishing C i (aeval_preserves_congruence D α x) ≠ 0 := Function.ne_iff.1 (B.model.ne _ (ordered_iso_apply_mem a hx))
    obtain ⟨I, hI⟩ := wz _ (ordered_iso_apply_mem a hx)
    obtain ⟨I', hI'⟩ := wz x hx
    have E := J x x' m (k + k) _ (fun (p : _ × _) x => exists_rational_intertwiner_of_weight_vanishing C p.1 x * sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C p.2) x)
      (fun p x => exists_rational_intertwiner_of_weight_vanishing C p.1 x * sq_le_sum_norm_pow_sq β k (exists_rational_intertwiner_of_weight_vanishing C p.2) x) (fun p => ⟨tripotent_decomposition_mul (f₀ _) (f₁ _), tripotent_decomposition_mul (f₀ _) (f₂ _)⟩) (fun y y' m => by
        obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ m.choose_spec.1
        obtain ⟨s, r, q, -⟩ := H _ _ _ m.choose_spec.1
        obtain ⟨s₁, r₁, q₁, -⟩ := H _ _ _ (U y y' m).choose_spec
        exact ⟨_, mul_ne_zero q.1 (div_ne_zero (mul_ne_zero q₁.1 (pow_ne_zero k (n y hy))) (pow_ne_zero k (automorphy_factor_ne_zero_of_iso cn b hy'))),
          fun p => by rw [T y hy y' _ _ q₁, show exists_rational_intertwiner_of_weight_vanishing C p.1 y' = s * σ (exists_rational_intertwiner_of_weight_vanishing C p.1 y) from q.2.2.1 _, map_mul, mul_mul_mul_comm]⟩)
      (fun l => (I' l, j)) fun l => (i, I l)
    have tez_100 : ∀ γ, (∀ i, D.DifferentiablePointGerm (sq_le_sum_norm_pow_sq γ k (exists_rational_intertwiner_of_weight_vanishing C i))) → D.OrderedFamilyIso D γ → ∀ y ∈ D.X,
        finite_scale_index.fib_100.exists_auxiliary_polynomial_degree_bound c ((fun (p : _ × _) x => exists_rational_intertwiner_of_weight_vanishing C p.1 x * sq_le_sum_norm_pow_sq γ k (exists_rational_intertwiner_of_weight_vanishing C p.2) x) ∘ fun l => (I' l, j)) y =
          sq_le_sum_norm_pow_sq γ k (exists_rational_intertwiner_of_weight_vanishing C j) y ^ (c.N + 1) * finite_scale_index.fib_100.exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C 3 ∘ I') y ∧
        finite_scale_index.fib_100.exists_auxiliary_polynomial_degree_bound c ((fun (p : _ × _) x => exists_rational_intertwiner_of_weight_vanishing C p.1 x * sq_le_sum_norm_pow_sq γ k (exists_rational_intertwiner_of_weight_vanishing C p.2) x) ∘ fun l => (i, I l)) y = coordinate_field_condition_matrix C 3 i y ^ (c.N + 1) *
          (finite_scale_index.fib_100.exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C 3 ∘ I) (aeval_preserves_congruence D γ y) / D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses γ) y ^ ((c.N + 1) * k + 1)) := fun γ o g y h =>
      ⟨(auxiliary_degree_bound_congr c (fun _ _ _ => mul_comm _ _) h).trans (det_scaled_derivations c hc ce cn (F := exists_rational_intertwiner_of_weight_vanishing C ∘ I') h (o j) fun _ => (f₀ _).1.1),
        (det_scaled_derivations c hc ce cn (F := fun l => sq_le_sum_norm_pow_sq γ k (exists_rational_intertwiner_of_weight_vanishing C (I l))) h (f₀ i).1.1 fun _ => o _).trans
          (congrArg _ (auxiliary_polynomial_norm_bound c hc ce cn (F := exists_rational_intertwiner_of_weight_vanishing C ∘ I) g h fun _ => (f₀ _).1.1))⟩
    obtain ⟨e1, e2⟩ := tez_100 α (fun i => (f₁ i).1.1) a x hx
    obtain ⟨spe_100, finite_prime_condition_of_max_valuation_diff⟩ := tez_100 β (fun i => (f₂ i).1.1) b x' hx'
    rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, T x hx x' _ _ q₁, q.2.2.1, q.2.2.2, q₁.2.2.2] at E
    refine ⟨s, r, ⟨q, q'⟩, fun l => (T x hx x' _ _ q₁ l).trans (congrArg (· * _) (complex_cancellation q.1 q₁.1 (n x hx) (automorphy_factor_ne_zero_of_iso cn b hx')
      ((map_ne_zero σ).2 z0) q' q₁' rfl (mul_left_cancel₀ ((map_ne_zero σ).2 (mul_ne_zero (mul_ne_zero hI hI') (pow_ne_zero
        (c.N + 1) (mul_ne_zero hi (div_ne_zero hj (pow_ne_zero k (automorphy_factor_ne_zero_of_iso cn a hx))))))) ?_)))⟩
    generalize s₁ * σ (D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) x) ^ k / D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses β) x' ^ k = t at E ⊢
    change σ (finite_scale_index.fib_100.exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C 3 ∘ I) (aeval_preserves_congruence D α x) * finite_scale_index.fib_100.exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C 3 ∘ I') x * (coordinate_field_condition_matrix C 3 i x * sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C j) x) ^ (c.N + 1)) * _ =
      σ (finite_scale_index.fib_100.exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C 3 ∘ I) (aeval_preserves_congruence D α x) * finite_scale_index.fib_100.exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C 3 ∘ I') x * (coordinate_field_condition_matrix C 3 i x * sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C j) x) ^ (c.N + 1)) * _
    simp only [map_mul, map_pow, map_div₀, mul_pow] at E ⊢
    linear_combination E
  intro x x' m
  obtain ⟨s, r, ⟨q, q'⟩, t⟩ := exists_symplectic_action_with_shift x x' m
  obtain ⟨I, hI⟩ := wz x (C.wf _ _ _ _ m.choose_spec.1).1
  have E := coordinate_factor_identity (J x x' m k _ (Sum.elim (exists_rational_intertwiner_of_weight_vanishing C) fun i => sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C i)) (Sum.elim (exists_rational_intertwiner_of_weight_vanishing C) fun i => sq_le_sum_norm_pow_sq β k (exists_rational_intertwiner_of_weight_vanishing C i))
    (Sum.rec (fun i => ⟨f₀ i, f₀ i⟩) fun i => ⟨f₁ i, f₂ i⟩) fun y y' m =>
      let ⟨s, _, q, t⟩ := exists_symplectic_action_with_shift y y' m; ⟨s, q.1.1, Sum.rec q.1.2.2.1 t⟩) (I := .inl ∘ I) hI (q.2.2.2 I)
  refine ⟨s, q.1, fun i => ⟨q.2.2.1 i, t i⟩, fun a => ?_⟩
  have e1 := E (Function.update (.inl ∘ a.1) a.2.1 (.inr a.2.2))
  simp only [Function.comp_update] at e1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w.1.ne'
  rw [finite_scale_index.weight_submonoid.map_polynomial_family_comp, finite_scale_index.weight_submonoid.map_polynomial_family_comp, show finite_scale_index.fib_100.exists_auxiliary_polynomial_degree_bound c (exists_rational_intertwiner_of_weight_vanishing C ∘ a.1) x' = r * σ (finite_scale_index.fib_100.exists_auxiliary_polynomial_degree_bound c (exists_rational_intertwiner_of_weight_vanishing C ∘ a.1) x) from q.2.2.2 _, show finite_scale_index.fib_100.exists_auxiliary_polynomial_degree_bound c (Function.update (exists_rational_intertwiner_of_weight_vanishing C ∘ a.1) a.2.1
    (sq_le_sum_norm_pow_sq β (k + 1) (exists_rational_intertwiner_of_weight_vanishing C a.2.2))) x' = r * σ (finite_scale_index.fib_100.exists_auxiliary_polynomial_degree_bound c (Function.update (exists_rational_intertwiner_of_weight_vanishing C ∘ a.1) a.2.1 (sq_le_sum_norm_pow_sq α (k + 1) (exists_rational_intertwiner_of_weight_vanishing C a.2.2))) x) from e1,
    map_mul, map_mul, map_pow, ← mul_assoc (s ^ _), mul_comm (s ^ _), ← q', Nat.add_sub_cancel]
  ring

end PolynomialMethods.weight_submonoid.Pol_101
