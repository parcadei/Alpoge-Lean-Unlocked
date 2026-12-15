import P.ExistsUniformLocalOscillationBound_M71725
import P.TrdegOfIndependentCoordinatePolynomial_M76106
import P.AevalPreservesCongruence_M22433

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.ContinuousPolynomial_3
open finite_scale_index finite_scale_index.IsHypersurfacePresentation PolynomialMethods.K MvPolynomial Matrix finite_scale_index.W.IntegralPolynomials_2 finite_scale_index.polynomial_differential_condition_15.A finite_scale_index.polynomial_differential_condition_15.K finite_scale_index.polynomial_differentiation_condition_1.field_predicate finite_scale_index.analytic_on_complex_ball.P
open W (Int compatible_level_coordinates differential_anticommutes_with_action)
open polynomial_differentiation_condition_1.LevelEliminationConditions (filtered_section_one_iff)
variable {D : IsHypersurfacePresentation} {M w r j h Δ N δ : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {f : complex_coordinate_condition D.n ℝ → ℂ} {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ}
  {cd : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D) → ℂ}
theorem weight_zero_form_constant (bounded_aeval_int : absolute_value_hypothesis) (m0 : 0 < M) (ad_cube_apply_eq_ad_apply : 3 ∣ M) (hf : D.OrthogonalTripotentDecomposition M 0 f) : ∃ c, ∀ y ∈ D.X, f y = c := by
  obtain ⟨_, θ, _, b⟩ := bounded_aeval_int D M m0 ad_cube_apply_eq_ad_apply
  obtain ⟨k, -, hk⟩ := b.full
  obtain ⟨P, p, e⟩ := (hk 0 f).1 hf
  exact ⟨_, fun y m => by rw [e y m, totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 p.totalDegree_le), eval_C]⟩
theorem homogeneous_relation_matrix {k : ℕ} (differential_system_pairing : ∀ n (f : _ → Fin n → ℂ), (∀ i, D.OrthogonalTripotentDecomposition M k (f · i)) → LieStructureConstants D f → n ≤ N) : ∃ n ≤ N, (∃ η : _ → Fin n → ℂ,
    (∀ i, D.OrthogonalTripotentDecomposition M k (η · i)) ∧ LieStructureConstants D η) ∧ ∀ η : _ → Fin n → ℂ, (∀ i, D.OrthogonalTripotentDecomposition M k (η · i)) → LieStructureConstants D η → ∀ f, D.OrthogonalTripotentDecomposition M k f →
      ∃ c : Fin n → ℂ, ∀ y ∈ D.X, f y = ∑ i, c i * η y i := by
  classical
  let P := fun n => ∃ η : _ → Fin n → ℂ, (∀ i, D.OrthogonalTripotentDecomposition M k (η · i)) ∧ LieStructureConstants D η
  refine ⟨_, Nat.findGreatest_le (P := P) N, Nat.findGreatest_spec (P := P) N.zero_le ⟨fun _ => 0, (·.elim0), linearIndependent_empty_type⟩,
    fun η a b f hf => ?_⟩
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := fun i (y : D.X) => η y i) (x := fun y => f y)).1 (by_contra fun n => by
    have p : P (_ + 1) := ⟨fun y => Fin.cons (f y) (η y), fun i => by cases i using Fin.cases; exacts [hf, a _], by
      unfold LieStructureConstants
      convert LinearIndependent.finCons b n using 1
      funext i
      cases i using Fin.cases <;> rfl⟩
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (p.elim fun g u => differential_system_pairing _ g u.1 u.2) p)
  exact ⟨c, fun y m => by simpa using (congrFun e ⟨y, m⟩).symm⟩
theorem BasePointFreeForms.wt (S : BasePointFreeForms D M w z) (bounded_aeval_int : absolute_value_hypothesis) {n : ℕ} {η : _ → Fin n → ℂ} (h0 : 0 < h) (a : ∀ i, D.OrthogonalTripotentDecomposition M (w * h) (η · i))
    (b : ∀ f, D.OrthogonalTripotentDecomposition M (w * h) f → ∃ c : Fin n → ℂ, ∀ y ∈ D.X, f y = ∑ i, c i * η y i)
    (dec : ∀ j f, D.OrthogonalTripotentDecomposition M (w * j) f → ∃ (m : ℕ) (d : Fin m → ℕ) (c : Fin m → MvPolynomial (Fin r) ℂ) (φ : Fin m → _ → ℂ),
      (∀ t, d t ≤ h ∧ (c t).IsHomogeneous (j - d t) ∧ D.OrthogonalTripotentDecomposition M (w * d t) (φ t)) ∧ ∀ y ∈ D.X, f y = ∑ t, eval (z y) (c t) * φ t y) :
    RationalBoxApproximation.DifferentialHeightData D M η (w * h) := by
  have p1 : ∀ f, D.OrthogonalTripotentDecomposition M (w * h) f → ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous 1 ∧ ∀ y ∈ D.X, f y = eval (η y) P := fun f hf =>
    (b f hf).elim fun c e => ⟨_, linear_form_is_homogeneous_3 (fun p : Unit × _ => c p.2) (), fun y m => (e y m).trans (eval_linear_form_1 (fun p : Unit × _ => c p.2) (η y) ()).symm⟩
  have k : ∀ d ≤ h, ∀ φ, D.OrthogonalTripotentDecomposition M (w * d) φ → ∀ i (c : MvPolynomial (Fin r) ℂ), c.IsHomogeneous (h - d + h * i) →
      ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous (i + 1) ∧ ∀ y ∈ D.X, eval (z y) c * φ y = eval (η y) P := fun d l φ q i => by
    induction i with
    | zero => exact fun c u => p1 _ (by simpa only [← mul_add, mul_zero, add_zero, Nat.sub_add_cancel l] using tripotent_decomposition_mul (S.ev u) q)
    | succ i ih =>
      intro c u
      rw [← mem_homogeneousSubmodule, mul_add_one, ← add_assoc, ← homogeneousSubmodule_one_pow, pow_add, homogeneousSubmodule_one_pow,
        homogeneousSubmodule_one_pow] at u
      refine Submodule.mul_induction_on (C := fun c => ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous (i + 1 + 1) ∧
        ∀ y ∈ D.X, eval (z y) c * φ y = eval (η y) P) u (fun c u c' u' => ?_) fun c c' ⟨P, u, v⟩ ⟨P', u', v'⟩ =>
          ⟨_, u.add u', fun y m => by rw [map_add, add_mul, v y m, v' y m, map_add]⟩
      obtain ⟨⟨P, u, v⟩, P', u', v'⟩ := And.intro (ih c u) (p1 _ (S.ev u'))
      exact ⟨_, u.mul u', fun y m => by rw [map_mul, mul_right_comm, v y m, map_mul, ← v' y m]⟩
  refine ⟨Nat.mul_pos S.wei_121 h0, fun j f => ⟨fun hf => ?_, fun ⟨P, p, e⟩ => tripotent_decomposition_congr (homogeneous_eval_tripotent_decomposition (wt := 1) (by simpa using a) p) e⟩⟩
  obtain _ | j := j
  · exact (weight_zero_form_constant bounded_aeval_int S.m0 S.ad_cube_apply_eq_ad_apply hf).elim fun c e => ⟨C c, isHomogeneous_C _ c, fun y m => (e y m).trans (eval_C c).symm⟩
  obtain ⟨m, d, c, φ, e1, e2⟩ := dec _ f (mul_assoc w h _ ▸ hf)
  choose P u v using fun t => k _ (e1 t).1 _ (e1 t).2.2 j _ (by
    convert (e1 t).2.1 using 1
    have := (e1 t).1
    rw [mul_add_one]; omega)
  exact ⟨_, IsHomogeneous.sum Finset.univ P _ fun t _ => u t, fun y m => by simp only [e2 y m, v _ y m, map_sum]⟩
variable (c : ConvexCoordinateChart D β cd)
include c
theorem BasePointFreeForms.alg_hom_eq_of_separable_pow (S : BasePointFreeForms D M w z) {A₀ : Matrix (Fin (differential_anticommutes_with_action D + 1)) (Fin r) ℂ} (ind : compatible_level_coordinates D.X fun y => A₀ *ᵥ z y)
    (it : ∀ k f, D.OrthogonalTripotentDecomposition M (w * k) f → Int D.X Set.univ k f fun y => A₀ *ᵥ z y) (hf : D.OrthogonalTripotentDecomposition M (w * j) f)
    (dg : PolynomialGrowthFiltration D.X (exists_nonarchimedean_approximation j) (fun y o => o.elim (f y) (z y)) (differential_anticommutes_with_action D) Δ) : ∃ n ≤ Δ * (differential_anticommutes_with_action D + 1) ^ differential_anticommutes_with_action D, ∃ p : ℕ → MvPolynomial (Fin r) ℂ,
      (∀ i, (p i).IsHomogeneous ((n - i) * j)) ∧ ∀ y ∈ D.X, f y ^ n + ∑ i : Fin n, eval (z y) (p i) * f y ^ (i : ℕ) = 0 := by
  have auxiliary_polynomial_substitution_1 := S.auxiliary_polynomial_substitution_1 hf
  have := c.prime_quotient_substitution_relations auxiliary_polynomial_substitution_1.exists_valuation_comparison_family
  let g : Fin (differential_anticommutes_with_action D + 1) → MvPolynomial (Option (Fin r)) ℂ := fun o => ∑ i, C (A₀ o i) * X (some i)
  have g1 : ∀ o, IsWeightedHomogeneous (exists_nonarchimedean_approximation j) (g o) 1 := fun o => IsWeightedHomogeneous.sum _ _ _ fun i _ =>
    (isWeightedHomogeneous_C _ _).mul (isWeightedHomogeneous_X ℂ _ (some i))
  have g2 : (fun y o => eval (fun o : Option _ => o.elim (f y) (z y)) (g o)) = fun y => A₀ *ᵥ z y := by
    funext y o; simp [g, mulVec, dotProduct]
  obtain ⟨-, n, n1, H, local_congruence_of_intertwining, exists_monic_division_degree_bound⟩ := exists_map_of_cone_preserving dg _ ((algebraic_independent_iff_eval_matrix g1).2 (g2 ▸ ind)) j (fun o => o.elim (X none) g)
    (fun o => by cases o; exacts [isWeightedHomogeneous_X ℂ _ none, g1 _]) fun T t s => gen T fun o =>
      weighted_homogeneous_integral_criterion (a := 1) (k := exists_nonarchimedean_approximation j o) g1 ((one_mul (exists_nonarchimedean_approximation j o)).symm ▸ isWeightedHomogeneous_X ℂ _ o) (by
        rw [g2]; simpa only [eval_X] using it _ _ (auxiliary_polynomial_substitution_1.exists_valuation_comparison_family o)) t s
  refine ⟨n, n1, fun i => aeval (L fun p => A₀ p.1 p.2) ((optionEquivLeft ℂ _ H).coeff i), fun i => homogeneous_linear_substitution _ (local_congruence_of_intertwining.co i), fun y m => ?_⟩
  have := (eval_specialization_eq_eval_1 H _).trans ((ev_aeval _ _ H).symm.trans (cayley_transform_eq_iff.1 ((exists_monic_division_degree_bound H).2 dvd_rfl) (fun o : Option _ => o.elim (f y) (z y)) ⟨y, m, 1, by simp⟩))
  rw [map_aeval_eq_zero_of_ker_le, Polynomial.eval_map, local_congruence_of_intertwining.mon.as_sum, local_congruence_of_intertwining.deg, show _ ∘ some = _ from congrFun g2 y, Finset.sum_range] at this
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
    Option.elim, eval_X] at this
  simp only [eval_aeval_eq_eval_weighted_derivative_sequence]
  exact this
theorem mat_100 {g : complex_coordinate_condition D.n ℝ → ℂ} (a : D.DifferentiablePointGerm f) (b : D.DifferentiablePointGerm g) (n : ∃ y ∈ D.X, g y ≠ 0) (e : ∀ y ∈ D.X, g y ≠ 0 → f y = 0) : ∀ y ∈ D.X, f y = 0 := by
  exact (c.det_pow_mul_prod_det_eq a b fun y m => mul_eq_zero.2 (or_iff_not_imp_right.2 (e y m))).resolve_right fun k => n.elim fun y m => m.2 (k y m.1)
theorem BasePointFreeForms.base_point_free_section_bound (S : BasePointFreeForms D M w z) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (h_loc_2298 : analytic_on_complex_ball.analytic_matrix_hypothesis) (real_imag_entry_realizations : is_adjoint_weight_basis.absolute_value_condition_56) (bounded_aeval_int : absolute_value_hypothesis) (f1 : is_adjoint_weight_basis.filtered_section_integrality) {F : ℕ → ℕ} (g : GradedFractionGenerators F) {B m : ℕ}
    (Q : FilteredSectionBounds F D B) (mul_pair_indexed_matrix_apply : M ≤ B) (m0 : 0 < m) (m1 : m ≤ B) (tez_100 : w ≤ F^[4] B) (r1 : r ≤ F^[4] B) (va : Val F^[9] D B z) :
    ∃ (w r : ℕ) (η : _ → Fin r → ℂ), m ∣ w ∧ w + r ≤ mem_succ_of_bounded_iteration F B ∧ ProjectiveThetaUniformization D M w η ∧ Val (mem_succ_of_bounded_iteration F) D B η := by
  classical
  have definable_vector_combination := Q.sd.1
  have up : ∀ j B', B ≤ B' → B ≤ F^[j] B' := fun j B' b => b.trans (map_mul_eq_trace_mul g j.zero_le B')
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g definable_vector_combination) w 4 := ⟨tez_100⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g definable_vector_combination) M 0 := ⟨mul_pair_indexed_matrix_apply⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g definable_vector_combination) m 0 := ⟨m1⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g definable_vector_combination) D.n 0 := ⟨Q.sd.2.1.1⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g definable_vector_combination) (differential_anticommutes_with_action D) 0 := ⟨is_adjoint_weight_basis.PolynomialRelations_8.differential_index_le_dimension.trans Q.sd.2.1.1⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g definable_vector_combination) (F (F^[2] B)) 3 := ⟨le_rfl⟩
  have theta_matrix_compatibility := is_adjoint_weight_basis.PolynomialRelations_8.field_tower_polynomial_criterion (D := D) S.m0 S.ad_cube_apply_eq_ad_apply
  have differential_system_pairing := fun k n (f : _ → Fin n → ℂ) (a : ∀ i, D.OrthogonalTripotentDecomposition M k (f · i)) =>
    Q.dim _ (up 2 B le_rfl) _ k n f (signed_level_realization_mono theta_matrix_compatibility (o097893 (product_coordinate_model_of_automorphic_norm g definable_vector_combination) _ 2)) fun i => filtered_section_one_iff.2 (a i)
  have dg : ∀ (σ : Type) wt (u : _ → σ → ℂ), (∀ o, D.OrthogonalTripotentDecomposition M (w * wt o) (u · o)) → PolynomialGrowthFiltration D.X wt u (differential_anticommutes_with_action D) (F (F^[2] B) * w ^ differential_anticommutes_with_action D) :=
    fun σ wt u a j n P p q => (differential_system_pairing _ n (fun y i => eval (u y) (P i)) (fun i => homogeneous_eval_tripotent_decomposition a (p i)) q).trans (by
      rw [mul_assoc, ← mul_pow, mul_add_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left S.wei_121 _) _))
  obtain ⟨A₀, ind, it⟩ := f1 D M w r z S.m0 S.ad_cube_apply_eq_ad_apply S.wei_121 S.exists_valuation_comparison_family S.norm_sq_mul_pow_le_sum_of_squares
  replace it := fun k f (a : D.OrthogonalTripotentDecomposition M (w * k) f) => it _ _ k f theta_matrix_compatibility (filtered_section_one_iff.2 a)
  obtain ⟨δ, 𝒟, h_le_8259, d1, d0, nm⟩ := NormalizedWeightCoordinates.ackermann_polynomial_bound _ _ _ _ D.X z (fun j j' P P' a b e => c.det_pow_mul_prod_det_eq (S.ev a).1.1 (S.ev b).1.1 fun y m =>
    (map_mul _ _ _).symm.trans (e y m)) (dg _ 1 z (by simpa using S.exists_valuation_comparison_family)) ⟨A₀, ind⟩
  have eq := fun j f (a : D.OrthogonalTripotentDecomposition M (w * j) f) => S.alg_hom_eq_of_separable_pow c ind it a (dg _ _ _ (S.auxiliary_polynomial_substitution_1 a).exists_valuation_comparison_family)
  have continuity_condition_9 : ScaleDominates (product_coordinate_model_of_automorphic_norm g definable_vector_combination) (F (F^[2] B) * w ^ differential_anticommutes_with_action D * (differential_anticommutes_with_action D + 1) ^ differential_anticommutes_with_action D) 7 := ⟨o097893 _ _ 7⟩
  beta_reduce at nm
  generalize F (F^[2] B) * w ^ differential_anticommutes_with_action D * (differential_anticommutes_with_action D + 1) ^ differential_anticommutes_with_action D = n₀ at continuity_condition_9 eq nm h_le_8259
  have h_le_14 : ScaleDominates (product_coordinate_model_of_automorphic_norm g definable_vector_combination) ((ack 5)^[8] (n₀ + differential_anticommutes_with_action D + 16)) 10 := ⟨((ack_mono_right 6).le_iterate_of_le (fun y => ack_mono_left y
    (by omega : 5 ≤ 6)) 8 _).trans ((stage_bound_mono_1 (by omega : 8 ≤ 9) _).trans ((g.le _).trans ((g.mono (o097893 (product_coordinate_model_of_automorphic_norm g definable_vector_combination) _ 9)).trans ((product_coordinate_model_of_automorphic_norm g definable_vector_combination).resolution_step_of_smooth 9).ge)))⟩
  generalize (ack 5)^[8] (n₀ + differential_anticommutes_with_action D + 16) = N₀ at h_le_14 nm
  obtain ⟨h, hh⟩ : ∃ h, h = m * (N₀ + 1) := ⟨_, rfl⟩
  have h1 : N₀ < h := hh ▸ Nat.le_mul_of_pos_left _ m0
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g definable_vector_combination) h 12 := ⟨hh ▸ o097893 _ _ 12⟩
  have dec : ∀ j f, D.OrthogonalTripotentDecomposition M (w * j) f → (∃ (m : ℕ) (d : Fin m → ℕ) (c : Fin m → MvPolynomial (Fin r) ℂ) (φ : Fin m → _ → ℂ),
      (∀ t, d t ≤ h ∧ (c t).IsHomogeneous (j - d t) ∧ D.OrthogonalTripotentDecomposition M (w * d t) (φ t)) ∧ ∀ y ∈ D.X, f y = ∑ t, eval (z y) (c t) * φ t y) ∧
      ∃ R : MvPolynomial (Fin r) ℂ, R.IsHomogeneous (δ + j) ∧ ∀ y ∈ D.X, eval (z y) R = f y * eval (z y) 𝒟 := fun j f a => by
    obtain ⟨i, P, P', p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := S.homogeneous_descent_of_ratio_generation c bounded_aeval_int (fun k f a => integrable_of_matrix_transform (it k f a)) a
    obtain ⟨m, d, e, R, e1, e2⟩ := nm j f i P P' (integrable_of_matrix_transform (it j f a)) p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul
    choose φ spe_100 finite_prime_condition_of_max_valuation_diff using fun t => S.exists_homogeneous_of_bounded_polynomial c cn h_loc_2298 real_imag_entry_realizations (e1 t).2.2.2.1 d1 d0 (e1 t).2.2.2.2
    have integral_polynomial_hypothesis_of_aux_conditions : D.DifferentiablePointGerm fun y => f y - ∑ t, eval (z y) (e t) * φ t y := (period_comparison_family D).sub_mem a.1.1
      (pointwise_sum_mem _ fun t => (tripotent_decomposition_mul (S.ev (e1 t).2.2.1) (spe_100 t)).1).1
    have eval_zero_combination_eq_sq := fun y m => sub_eq_zero.1 (mat_100 c integral_polynomial_hypothesis_of_aux_conditions (S.ev d1).1.1 d0 (fun y m n => (mul_eq_zero.1 (mat_100 c ((period_comparison_family D).mul_mem integral_polynomial_hypothesis_of_aux_conditions (S.ev d1).1.1)
      (S.ev p2).1.1 projection_eq_of_bracket_eq_zero (fun y m n => by
        simp only [Pi.mul_apply, sub_mul, e2 y m n, Finset.sum_mul, finite_prime_condition_of_max_valuation_diff _ y m, mul_assoc, sub_self]) y m)).resolve_right n) y m)
    refine ⟨⟨m, d, e, φ, fun t => ⟨(e1 t).1.trans h1.le, (e1 t).2.2.1, spe_100 t⟩, eval_zero_combination_eq_sq⟩, ∑ t, e t * R t, IsHomogeneous.sum _ _ _ fun t _ => ?_,
      fun y m => by simp only [map_sum, map_mul, eval_zero_combination_eq_sq y m, Finset.sum_mul, finite_prime_condition_of_max_valuation_diff _ y m, mul_assoc]⟩
    convert (e1 t).2.2.1.mul (e1 t).2.2.2.1 using 1
    have := (e1 t).2.1
    omega
  obtain ⟨r₀, r2, ⟨h_loc_230, a1, a2⟩, sp⟩ := homogeneous_relation_matrix (differential_system_pairing (w * h))
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g definable_vector_combination) r₀ 16 := ⟨r2.trans (o097893 _ _ 16)⟩
  choose n n1 p p1 p2 using fun t => eq h _ (a1 t)
  choose R maximal_valuation_difference has_prescribed_valuation_weights_1 using fun t => (dec h _ (a1 t)).2
  obtain ⟨N, hN⟩ : ∃ N, N = (n₀ + h + 1) * (n₀ + 1) := ⟨_, rfl⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g definable_vector_combination) N 15 := ⟨hN ▸ o097893 _ _ 15⟩
  have exists_symplectic_action_with_shift : ∀ t, (δ + h) * n t + (δ + h) + n t < N := fun t => by
    nlinarith [Nat.mul_le_mul (Nat.add_le_add_right h_le_8259 h) (n1 t), n1 t]
  have N2 : δ + h < N := by nlinarith [Nat.zero_le ((n₀ + h + 1) * n₀)]
  have l : ∀ t, n t ≤ N := fun t => by have := exists_symplectic_action_with_shift t; omega
  obtain ⟨u₁, u1⟩ := exists_homogeneous_coefficient_array (N := N) d1 (by omega)
  choose finite_index_system_data mem_subfield_of_algebraic_sequence using fun t => exists_homogeneous_coefficient_array (maximal_valuation_difference t) N2
  choose u₃ triple_sub_one_mul_eq_zero using fun t (i : Fin N) => exists_homogeneous_coefficient_array (N := N) (p1 t i) (by
    nlinarith [exists_symplectic_action_with_shift t, Nat.mul_le_mul_right h (Nat.sub_le (n t) i), Nat.zero_le (δ * n t)])
  choose s s0 s1 using fun y : {y // FilteredCoefficientConditions D (F (F^[16] B)) y} => (va _ ((up 16 B le_rfl).trans (indicator_transform_le_smul g _)) y y.2).2
  have bounded_complexity_polynomial_locus : ∀ j ≤ N, ∀ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j → ((∀ y : D.X, eval (z y) P = 0) ↔ ∀ y, eval (s y • z y) P = 0) :=
    fun j l P a => ⟨fun e y => by rw [ev_algebra_map_mul a, e ⟨y, y.2.1.1⟩, mul_zero], fun e y => Q.torsion_vanishing_of_degree_bound _ (up 16 B le_rfl) _ _
      ((Nat.mul_le_mul_left w l).trans (o097893 (product_coordinate_model_of_automorphic_norm g definable_vector_combination) _ 16)) _ (signed_level_realization_mono theta_matrix_compatibility (o097893 (product_coordinate_model_of_automorphic_norm g definable_vector_combination) _ 16)) (filtered_section_one_iff.2 (S.ev a)) (fun y m =>
        (mul_eq_zero.1 ((ev_algebra_map_mul a _ _).symm.trans (e ⟨y, m⟩))).resolve_left (pow_ne_zero _ (s0 _))) y y.2⟩
  have t1 := fun t => (le_of_add_le_left (le_of_add_le_left (exists_symplectic_action_with_shift t).le))
  obtain ⟨⟨v₁, v₂, v₃⟩, v1, v2⟩ := (grid_data_condition.trdeg_of_independent_coordinate_polynomials (l := l) (x := fun y : D.X => z y) (p := (u₁, finite_index_system_data, u₃)) ⟨fun e => d0.elim fun y m => m.2 (u1 ▸ e ⟨y, m.1⟩),
    fun a e => funext (Fintype.linearIndependent_iff.1 a2 a (funext fun y => by
      simpa using mat_100 c (tripotent_decomposition_sum Finset.univ fun t _ => tripotent_decomposition_const_mul_1 (a t) (a1 t)).1.1 (S.ev d1).1.1 d0 (fun y m n => mul_right_cancel₀ n (by
        simpa only [mem_subfield_of_algebraic_sequence, has_prescribed_valuation_weights_1 _ y m, Finset.sum_mul, mul_assoc, zero_mul] using e ⟨y, m⟩)) y y.2)), fun t y => by
      rw [← zero_mul (eval (z y) 𝒟 ^ n t), ← p2 t y y.2, add_mul, Finset.sum_mul]
      simp only [u1, mem_subfield_of_algebraic_sequence, has_prescribed_valuation_weights_1 _ _ y.2, mul_pow]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [show rational_matrix_bound_base ((n t - i) * h) _ = p t i from triple_sub_one_mul_eq_zero t (i.castLE (l t)), ← pow_mul_pow_sub (eval (z y) 𝒟) i.2.le]
      ring⟩ t1 N2.le bounded_complexity_polynomial_locus).exists_bounded_degree_coefficients (R := F^[26] B) ((product_coordinate_model_of_automorphic_norm g definable_vector_combination).definable_vector_combination 26) ((Fintype.card_fin r).le.trans (r1.trans (map_mul_eq_trace_mul g (by omega) B)))
    (o097893 (product_coordinate_model_of_automorphic_norm g definable_vector_combination) _ 26) (o097893 (product_coordinate_model_of_automorphic_norm g definable_vector_combination) _ 26) fun y i => s1 y i.1
  obtain ⟨v3, le_mul_pow_succ_of_div_le, integer_height_one_prime⟩ := v1.trdeg_of_independent_coordinate_polynomials (x' := fun y : D.X => z y) t1 N2.le fun j l P a => (bounded_complexity_polynomial_locus j l P a).symm
  replace v3 : ∃ y ∈ D.X, eval (z y) (rational_matrix_bound_base δ v₁) ≠ 0 := by simpa using v3
  have v6 : ∀ t, ∀ y ∈ D.X, ∀ τ, eval (z y) (rational_matrix_bound_base δ v₁) ≠ 0 → eval (z y) (rational_matrix_bound_base (δ + h) (v₂ t)) = τ * eval (z y) (rational_matrix_bound_base δ v₁) →
      τ ^ n t + ∑ i : Fin (n t), eval (z y) (rational_matrix_bound_base ((n t - i) * h) (v₃ t (i.castLE (l t)))) * τ ^ (i : ℕ) = 0 := fun t y m τ a e => by
    refine mul_right_cancel₀ (pow_ne_zero (n t) a) ?_
    rw [zero_mul, ← integer_height_one_prime t ⟨y, m⟩, add_mul, Finset.sum_mul]
    simp only [e, mul_pow]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← pow_mul_pow_sub (eval (z y) (rational_matrix_bound_base δ v₁)) i.2.le]
    ring
  choose η evr_100 blm_100 using fun t => S.exists_homogeneous_of_bounded_polynomial c cn h_loc_2298 real_imag_entry_realizations (homogenization_degree_successor _ (v₂ t)) (homogenization_degree_successor _ v₁) v3 (integral_of_prime_tests (fun i => homogenization_degree_successor _ _) fun y m =>
    v6 t y m.1 _ m.2 (div_mul_cancel₀ _ m.2).symm)
  have def_100 : LieStructureConstants D fun y t => η t y := Fintype.linearIndependent_iff.2 fun a e => congrFun (le_mul_pow_succ_of_div_le a fun y => by
    simpa [blm_100 _ _ y.2, ← mul_assoc, ← Finset.sum_mul] using Or.inl (by simpa using congrFun e y))
  have par_102 := sp _ evr_100 def_100
  refine ⟨w * h, r₀, fun y t => η t y, (hh ▸ dvd_mul_right m _ : m ∣ h).mul_left w, o097893 (product_coordinate_model_of_automorphic_norm g definable_vector_combination) _ 99,
    ⟨def_100, S.wt bounded_aeval_int (by omega) evr_100 par_102 fun j f a => (dec j f a).1⟩, fun B' b y k => ?_⟩
  obtain ⟨z0, σ, h_loc_2974, σ1⟩ := va B' b y k
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
  obtain ⟨a, e⟩ := par_102 _ (mul_comm h w ▸ orthogonal_decomposition_pow (S.exists_valuation_comparison_family i) h)
  have local_congruence_of_intertwining : ∀ x j, x ≤ F^[j] B → j ≤ 33 → x ≤ F^[33] B' := fun x j a l => a.trans ((monotone_iterate_of_graded_generators g j b).trans (map_mul_eq_trace_mul g l B'))
  refine ⟨fun o => pow_ne_zero h hi (by simp [e y k.1.1, show ∀ t, η t y = 0 from congrFun o]), σ ^ h, pow_ne_zero h h_loc_2974, fun t =>
    is_dependent_over_set_mono (coordinate_derivative_of_simple_root (c := fun i : Fin (n t) => v₃ t (i.castLE (l t))) (x := σ • z y) (e := fun i => (n t - i) * h) (le_trans definable_vector_combination (up 33 B' b))
      ((Fintype.card_fin r).le.trans (local_congruence_of_intertwining _ 4 r1 (by omega))) (local_congruence_of_intertwining _ 15 (o097893 (product_coordinate_model_of_automorphic_norm g definable_vector_combination) _ 15) (by omega))
      ((l t).trans (local_congruence_of_intertwining _ 15 (o097893 (product_coordinate_model_of_automorphic_norm g definable_vector_combination) _ 15) (by omega))) (fun q => is_dependent_over_set_mono (v2 (.inr (.inr (t, q.1.castLE (l t), q.2))))
        (local_congruence_of_intertwining _ 33 ((graded_bound_le_iterate g 7 _).trans (Function.iterate_add_apply F 7 26 B).ge) le_rfl)) (fun q => is_dependent_over_set_mono (σ1 q.1) (map_mul_eq_trace_mul g (by omega) B')) ?_)
      ((graded_bound_le_iterate g 3 _).trans ((Function.iterate_add_apply F 3 33 B').ge.trans (map_mul_eq_trace_mul g (by omega) B')))⟩
  rw [← mul_zero ((σ ^ h) ^ n t), ← mat_100 c ((period_comparison_family D).add_mem (orthogonal_decomposition_pow (evr_100 t) (n t)).1.1 (pointwise_sum_mem _ fun i => (tripotent_decomposition_mul (S.ev (homogenization_degree_successor _ _))
    (orthogonal_decomposition_pow (evr_100 t) _)).1).1) (S.ev (homogenization_degree_successor δ v₁)).1.1 v3 (fun y m a => v6 t y m _ a (blm_100 t y m)) y k.1.1, Pi.add_apply, mul_add,
    Finset.mul_sum, mul_pow]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [ev_algebra_map_mul (homogenization_degree_successor _ _), mul_comm _ h, pow_mul, ← pow_sub_mul_pow (σ ^ h) i.2.le]
  ring
omit c in
theorem pull (bounded_aeval_int : absolute_value_hypothesis) (exists_integral_commutator_expansion : polynomial_differential_condition_15.unit_valuation_locus_realization) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (h_loc_2298 : analytic_on_complex_ball.analytic_matrix_hypothesis) (real_imag_entry_realizations : is_adjoint_weight_basis.absolute_value_condition_56) (f1 : is_adjoint_weight_basis.filtered_section_integrality) (mollify_support_and_fderiv : section_norm_le_const_mul_minor_pow) (level_compatibility_of_galois_comparison : analytic_polynomial_hypothesis_9)
    {F : ℕ → ℕ} (g : GradedFractionGenerators F) : annihilator_analytic_continuation F := by
  intro D R Q s B b M m v m0 m1
  obtain ⟨β, hβ⟩ := (exists_integral_commutator_expansion D).1
  obtain ⟨cd, c⟩ := polynomial_differential_condition_15.K.ex exists_integral_commutator_expansion hβ
  obtain ⟨Γ, l, k, r, u, S⟩ := s B b M v
  obtain ⟨w, r, z, S, tez_100, r1, va⟩ := rational_bound_of_scaled_adjoint_pair cn h_loc_2298 mollify_support_and_fderiv level_compatibility_of_galois_comparison g (height_growth_bounds_mono Q.sd b) v (Q.gen B b M v) l S
  exact S.base_point_free_section_bound c cn h_loc_2298 real_imag_entry_realizations bounded_aeval_int f1 g (Q.mono (fun _ => le_rfl) b) v.2.2 m0 m1 tez_100 r1 va
omit c in
theorem level_compatibility_of_galois_comparison (lv : finite_scale_index.F.CanonicalHeights_1) (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : finite_scale_index.F.continuous_polynomial_condition_36) (polynomial_continuity_condition_holds_1 : finite_scale_index.F.polynomial_continuity_condition_4) : analytic_polynomial_hypothesis_9 := by
  exact fun _ _ _ _ _ => ArithmeticCoordinates_1.filtered_coefficients_arithmetic_action lv count_le_succ_height_mul_pi lie_compatible_arithmetic_action polynomial_continuity_condition_holds_1

end PolynomialMethods.AdjointGeneratingTriple.ContinuousPolynomial_3
