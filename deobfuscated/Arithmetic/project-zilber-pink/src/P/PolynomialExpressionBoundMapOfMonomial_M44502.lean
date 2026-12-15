import P.HeightGrowthBoundsMono_M77963
import P.MatrixBoundsOfEntrywiseApprox_M59901
import P.ExistsGeometricBoundOfGenerators_M57893
import P.ExistsResidueSpecialization_M84293

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.PolynomialDerivatives_1
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix Metric K
open H (aeval_preserves_congruence)
open holds_after_finite_extension (HomogeneousConePresentation)
variable {D : IsHypersurfacePresentation} {R a j r : ℕ} {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance}

theorem directional_valuation_bounds (i j R : ℕ) : A i (A j R) = A (i + j) R := (Function.iterate_add_apply _ _ _ _).symm
theorem exists_bounded_annihilator_rat (K : Type) [Field K] [CharZero K] {q : ℚ} (h : is_dependent_over_set a q) : is_dependent_over_set a (q : K) := h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, by
  have := Polynomial.aeval_algHom_apply (Rat.castHom K).toIntAlgHom q P
  rw [k.2.2.2, map_zero] at this
  exact this⟩
theorem prime_power_window_specialization {α : transform_compatible D.n ℚ} {z : complex_coordinate_condition D.n ℝ} (h : D.OrderedFamilyIso D α) (m : z ∈ D.X) (c : D.aev_100 (D.subobject_of_weighted_submodule z) = ⊥) :
    D.aev_100 (D.subobject_of_weighted_submodule (aeval_preserves_congruence D α z)) = ⊥ := by
  have norm_bound_operator_action : ∀ a ∈ (D.subobject_of_weighted_submodule z).map α.mulVecLin, ∀ b ∈ (D.subobject_of_weighted_submodule z).map α.mulVecLin, ad D.L ℚ a *ᵥ b = 0 := by
    rintro _ ⟨a, a1, rfl⟩ _ ⟨b, evr_100, rfl⟩
    have : ad D.L ℚ a *ᵥ b = 0 := c.le (Submodule.subset_span ⟨a, a1, b, evr_100, rfl⟩)
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← h.2.2.1, ← mulVec_mulVec, this, mulVec_zero]
  have l : D.subobject_of_weighted_submodule (aeval_preserves_congruence D α z) ≤ (D.subobject_of_weighted_submodule z).map α.mulVecLin := by
    refine sInf_le ⟨fun a ha b hb => ?_, ?_⟩
    · rw [norm_bound_operator_action a ha b hb]
      exact zero_mem _
    · rw [L.map_mem_of_generators_mem]
      exact ⟨z, (L.small_range_sequence_of_det m).2.2, rfl⟩
  exact Submodule.span_eq_bot.2 fun _ ⟨a, ha, b, hb, e⟩ => e.trans (norm_bound_operator_action a (l ha) b (l hb))
theorem integral_of_derivation_valuation_bounds (c : HomogeneousConePresentation D) {θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (h : ∀ i, D.DifferentiablePointGerm (θ · i)) : DifferentiableOn ℂ (fun v => θ (c.pt v)) c.Ω := by
  have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v m => by rw [← (c.bij.2 _ (c.bij.1 v m).1).2.2, (c.bij.1 v m).2]
  refine differentiableOn_pi.2 fun i => ?_
  obtain ⟨φ, d, k⟩ := h i
  exact (d.comp (LinearMap.toContinuousLinearMap c.B.mulVecLin).differentiable.differentiableOn
    fun v m => ⟨_, (c.bij.1 v m).1, e v m⟩).congr fun v m => (k _ (c.bij.1 v m).1).trans (congrArg φ (e v m))

section
variable (B : ContainsSpecialLinear_1 R)
include B
theorem finite_iterated_ideal_bounds : {α : transform_compatible D.n ℚ | IteratedIdealBounds R α}.Finite :=
  Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => (((box_parametrization_principle.exists_bounded_conjugate_fields R {z | is_dependent_over_set R z} B fun _ => id).1.preimage
    (Rat.cast_injective (α := ℂ)).injOn).subset (s := _) (t := {q : ℚ | is_dependent_over_set R q}) fun _ => exists_bounded_annihilator_rat ℂ)
theorem valuation_parameter_action_bound (n : D.n ≤ R) {α : transform_compatible D.n ℚ} {z : complex_coordinate_condition D.n ℝ} (h : IteratedIdealBounds R α) (k : dependent_automorphy_entries ℝ R z) : dependent_automorphy_entries ℝ (A 9 R) (aeval_preserves_congruence D α z) := by
  have : ScaleDominates (coordinate_row_pairing B) D.n 0 := ⟨n⟩
  have : K.BoundedProjectionData ℝ (coordinate_row_pairing B) z 0 := ⟨k⟩
  have u : K.BoundedProjectionData ℝ (coordinate_row_pairing B) (α.map (Rat.cast : ℚ → ℝ)) 0 := ⟨fun y => exists_bounded_annihilator_rat ℝ (h y.1 y.2.1)⟩
  unfold aeval_preserves_congruence
  generalize α.map (Rat.cast : ℚ → ℝ) = M at u
  exact exists_uniform_bound_of_small_sq_integral (coordinate_row_pairing B) 9
theorem small (l : r ≤ R) (l' : j ≤ R) {G : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (h : bounded_automorphy_condition R G) {u : Fin r → ℂ}
    (e : ∀ p, G p → ∃ s : ℂ, p.2 = s • u) {i : Fin r} (n : u i ≠ 0) (x : ∃ v, G (v, (u i)⁻¹ • u)) :
    dependent_automorphy_entries ℂ (A 20 R) (compare_compatible_matrix_images j ((u i)⁻¹ • u)) := by
  have := box_parametrization_principle.number_field_valuation_condition_holds_6.coordinate_row_pairing B
  have : ScaleDominates (coordinate_row_pairing B) r 0 := ⟨l⟩
  have : ScaleDominates (coordinate_row_pairing B) j 0 := ⟨l'⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing B) h).comp
  have d : bounded_automorphy_condition (A 12 R) fun w : Fin r → ℂ => (∃ v, G (v, w)) ∧ w i = 1 := quotient_mem_of_not_exceptional (coordinate_row_pairing B) 12
  have k := ((exists_parameter_and_card_bound (NumberFieldPolynomials_5.exi_138 B) (o097893 (coordinate_row_pairing B) _ 12) d ⟨x, inv_mul_cancel₀ n⟩).2 ((Set.countable_singleton ((u i)⁻¹ • u)).mono
    fun w ⟨⟨v, p⟩, q⟩ => by
      obtain ⟨s, (rfl : w = _)⟩ := e _ p
      exact congrArg (· • u) (eq_inv_of_mul_eq_one_left q))).1
  rw [directional_valuation_bounds] at k
  generalize (u i)⁻¹ • u = w at k
  have : K.BoundedProjectionData ℂ (coordinate_row_pairing B) w 17 := ⟨k⟩
  exact fun t => exists_uniform_bound_of_small_sq_integral (coordinate_row_pairing B) 20 (b := ∏ l, w (t.1 l)) (by decide) t.2
theorem polynomial_expression_bound_map_of_monomials {μ : Type} [Fintype μ] (l : Fintype.card μ ≤ R) {W : Set (μ → ℂ)} (h : ∀ w ∈ W, dependent_automorphy_entries ℂ R w) {v c : μ → ℂ} {s m : ℝ}
    (wed_100 : ∀ c, (∀ w ∈ W, c ⬝ᵥ w = 0) → c ⬝ᵥ v = 0) (hc : ∀ w ∈ W, ‖c ⬝ᵥ w‖ ≤ s) (hm : ∀ i, ‖v i‖ ≤ m) :
    ∃ n ≤ R, ‖c ⬝ᵥ v‖ ≤ n * (s * (Fintype.card μ * ((A 17 R + 1 : ℕ) * m))) := by
  obtain ⟨n, hn, M, w, ⟨N, e⟩, sp⟩ := is_transcendence_basis_sum_elim W
  obtain ⟨t, rfl⟩ := sp v wed_100
  have : ScaleDominates (coordinate_row_pairing B) (Fintype.card μ) 0 := ⟨l⟩
  have : ScaleDominates (coordinate_row_pairing B) n 0 := ⟨hn.trans l⟩
  have : K.BoundedProjectionData ℂ (coordinate_row_pairing B) M 0 := ⟨fun y => h _ (w y.2.1) (y.1, y.2.2)⟩
  have d : bounded_automorphy_condition (A 12 R) fun N : Matrix (Fin n) μ ℂ => N * M = 1 := quotient_mem_of_not_exceptional (coordinate_row_pairing B) 12
  obtain ⟨N', e', k⟩ := (exists_parameter_and_card_bound (NumberFieldPolynomials_5.exi_138 B) (o097893 (coordinate_row_pairing B) _ 12) d e).1
  rw [directional_valuation_bounds] at k
  exact ⟨n, hn.trans l, exists_uniform_lattice_bound_1 e' (fun a i => (box_parametrization_principle.arithmetic_valuation_condition_holds _ _ (k (a, i, ()))).1.trans_eq (Nat.cast_succ _).symm) (fun a => hc _ (w a)) hm⟩
end

theorem power_series_map_of_derivations (g : GradedFractionGenerators F) (N : ExplicitInequalities_1 F S) (cm : complex_matrix_function_condition F) (torsion_vanishing_of_degree_bound : analytic_differential_criterion F) (analytic_condition_of_graded_generators : differential_continuity_condition_36 F) : general_type_finite_sup_condition (mem_succ_of_bounded_iteration F) S := by
  intro D R b sd l j differential_matrix_identity_1 P s hP hs x hx y hy
  have up : ∀ {i k : ℕ}, i ≤ k → F^[i] R ≤ F^[k] R := fun h => J.iterate_le_succ_level g h R
  have lv : ∀ i, Ari_100 3 (F^[i] R) := fun i => ⟨by decide, dvd_rfl, le_trans (by decide) (height_growth_bounds_iterate g sd i).1⟩
  have nm : NormalizedWeightCoordinates (S.C D) 3 (F^[1] R) := N.nm D 3 R sd (lv 0)
  have transfer_invariant_valuation_predicate := fun z => N.transfer_invariant_valuation_predicate D D 0 z 3 3 _ (height_growth_bounds_iterate g sd 9) (height_growth_bounds_iterate g sd 9) (lv 9) (lv 9)
    fun _ _ => (K.BoundedProjectionData.exists_bounded_local_ideal_expansion (K := ℚ) (s := product_coordinate_model_of_automorphic_norm g sd.1) (β := ℚ)).up (j := 9) (by decide) ()
  rw [← Function.iterate_succ_apply' F] at transfer_invariant_valuation_predicate
  obtain ⟨k, hk, -, -, exists_valuation_comparison_family, -⟩ := nm.bs
  have hr := nm.r
  have sc := nm.sc
  generalize (S.C D).θ 3 = θ at *
  have frame_residual : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have one : ∀ {n : ℕ} {u v : complex_coordinate_condition D.n ℝ}, ‖u - v‖ ≤ 1 / n → ‖u‖ ≤ ‖v‖ + 1 := fun {n u v} h => by
    linarith [norm_sub_norm_le u v, (one_div (n : ℝ)).trans_le (Nat.cast_inv_le_one n)]
  have : ∀ i, ScaleDominates (product_coordinate_model_of_automorphic_norm g sd.1) (F^[i] R) i := fun i => ⟨le_rfl⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g sd.1) j 0 := ⟨differential_matrix_identity_1⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g sd.1) k 1 := ⟨hk⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g sd.1) ((S.C D).r 3) 1 := ⟨hr⟩
  have exists_integral_regular_representation : ∀ u : complex_coordinate_condition D.n ℝ, ‖u‖ ≤ (F^[1] R : ℕ) + 2 → exi_101 (F^[2] R) u ≤ (F^[5] R : ℕ) := fun u h =>
    valuation_entry_le_factor_mul_norm_sq (a := F^[1] R + 2) (by exact_mod_cast h) (o097893 (product_coordinate_model_of_automorphic_norm g sd.1) _ 5)
  have r2 : ∀ {n : ℕ}, F^[2] R ≤ n → ((F^[1] R : ℕ) : ℝ) + 2 ≤ n := fun h => by
    exact_mod_cast (o097893 (product_coordinate_model_of_automorphic_norm g sd.1) (F^[1] R + 2) 2).trans h
  obtain ⟨z, analytic_action_of_algebraic_data, norm_sub_real_le_one_add_im, zc⟩ := cm.at g sd 0 1
  obtain ⟨c, -, -, ch⟩ := (analytic_condition_of_graded_generators.at g sd 0 1).1
  obtain ⟨α₁, ⟨a1, a2⟩, homogeneous_relation_matrix⟩ := Set.exists_max_image {α | tangent_size D (F^[2] R) α ∧ ‖aeval_preserves_congruence D α z - z‖ ≤ 1 / (F^[1] R : ℕ)}
    (fun α => ‖θ (aeval_preserves_congruence D α z)‖) ((finite_iterated_ideal_bounds (height_growth_bounds_iterate g sd 2).1).subset fun _ h => h.1.2) (by_contra fun n => by
      have := torsion_vanishing_of_degree_bound.at g sd 1 2 (by decide) _ (Nat.zero_le _) _ (-1) (analytic_matrix_data.K.homogeneous_eval_weight exists_valuation_comparison_family (MvPolynomial.isHomogeneous_zero _ _ 0)) z analytic_action_of_algebraic_data
        (fun α p q => (n ⟨α, p, q⟩).elim) z analytic_action_of_algebraic_data.1
      linarith [(norm_nonneg _).trans this, annihilator_bound_pos (b := F^[2] R) (y := z)])
  have h_loc_23815 : aeval_preserves_congruence D α₁ z ∈ D.X := a1.1.2.2.2 z analytic_action_of_algebraic_data.1
  have exists_bounded_analytic_order := prime_power_window_specialization a1.1 analytic_action_of_algebraic_data.1 zc
  have weight_add : dependent_automorphy_entries ℝ (F^[8] R) (aeval_preserves_congruence D α₁ z) :=
    weight_condition_mono (valuation_parameter_action_bound (height_growth_bounds_iterate g sd 2).1 (height_growth_bounds_iterate g sd 2).2.1.1 a1.2 (weight_condition_mono norm_sub_real_le_one_add_im (up (by decide)))) (iterate_mono_3 g R)
  have wn : ‖aeval_preserves_congruence D α₁ z‖ ≤ (F^[1] R : ℕ) + 1 := by linarith [one a2, analytic_action_of_algebraic_data.2]
  have hb : ∀ u ∈ D.X, ‖θ u‖ ≤ ‖θ (aeval_preserves_congruence D α₁ z)‖ * exi_101 (F^[2] R) u := fun u m =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) annihilator_bound_pos.le)).2 fun i => torsion_vanishing_of_degree_bound.at g sd 1 2 (by decide) k hk _ _ (exists_valuation_comparison_family i) z analytic_action_of_algebraic_data
      (fun α p q => (norm_le_pi_norm _ i).trans (homogeneous_relation_matrix α ⟨p, q⟩)) u m
  clear homogeneous_relation_matrix a2
  generalize aeval_preserves_congruence D α₁ z = w at *
  have hb' : ∀ u ∈ D.X, ‖u‖ ≤ (F^[1] R : ℕ) + 2 → ‖θ u‖ ≤ ‖θ w‖ * (F^[5] R : ℕ) := fun u m h =>
    (hb u m).trans (mul_le_mul_of_nonneg_left (exists_integral_regular_representation u h) (norm_nonneg _))
  have s0 : 0 < ‖θ w‖ := (mul_pos_iff_of_pos_right annihilator_bound_pos).1 (one_pos.trans_le (sc.ge.trans (hb _ frame_residual)))
  obtain ⟨-, c1, c2⟩ := ch w h_loc_23815
  have galois_valuation_estimate : ∀ u ∈ D.X, ‖u - w‖ ≤ 1 / (F^[7] R : ℕ) → ∃ i, θ u i ≠ 0 ∧ ‖(θ u i)⁻¹‖ ≤ 4 / ‖θ w‖ := fun u m h => by
    have closed_pair_orbit_bound : exi_101 (F^[1] R) w ≤ (F^[5] R : ℕ) := (annihilator_bound_mono (up (by decide))).trans (exists_integral_regular_representation w (by linarith))
    have p0 := annihilator_bound_pos.trans_le closed_pair_orbit_bound
    have := mab_100 (f := fun v => θ (c.pt v)) (c := c.cd w) (v := c.cd u) one_le_aeval_annihilator_bound closed_pair_orbit_bound
      ((integral_of_derivation_valuation_bounds c fun i => (exists_valuation_comparison_family i).1.1).mono fun v a => (c1 v (ball_subset_closedBall a)).1) (fun v a => by
        obtain ⟨p, q⟩ := c1 v (ball_subset_closedBall a)
        have := (q.trans (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 a).le annihilator_bound_pos.le)).trans_eq (mul_inv_cancel₀ annihilator_bound_pos.ne')
        rw [(c.bij.2 w h_loc_23815).2.1]
        exact hb' _ (c.bij.1 v p).1 (by linarith [norm_sub_norm_le (c.pt v) w]))
      ((c2 u m).trans (mul_le_mul_of_nonneg_left (h.trans (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast o097893 (product_coordinate_model_of_automorphic_norm g sd.1) (4 * F^[5] R ^ 3) 7))) annihilator_bound_pos.le))
    rw [(c.bij.2 w h_loc_23815).2.1, (c.bij.2 u m).2.1] at this
    exact exi_138 s0 this
  obtain ⟨coordinate_field_const, component_mul_projection_apply⟩ := rep hP
  obtain ⟨n, hn, fin⟩ := polynomial_expression_bound_map_of_monomials (height_growth_bounds_iterate g sd 13).1 (o097893 (product_coordinate_model_of_automorphic_norm g sd.1) _ 13) (v := compare_compatible_matrix_images j (θ y)) (c := coordinate_field_const) (s := (4 / ‖θ w‖) ^ j * s)
    (W := {v | ∃ α, tangent_size D (F^[8] R) α ∧ ‖aeval_preserves_congruence D α w - w‖ ≤ 1 / (F^[7] R : ℕ) ∧ ∃ i, θ (aeval_preserves_congruence D α w) i ≠ 0 ∧
      ‖(θ (aeval_preserves_congruence D α w) i)⁻¹‖ ≤ 4 / ‖θ w‖ ∧ v = compare_compatible_matrix_images j ((θ (aeval_preserves_congruence D α w) i)⁻¹ • θ (aeval_preserves_congruence D α w))})
    (by
      rintro _ ⟨α, p, -, i, n, -, rfl⟩
      have q : exists_positive_trace_ratio (0 : transform_compatible D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
      have d := transfer_invariant_valuation_predicate _ (weight_condition_mono (valuation_parameter_action_bound (height_growth_bounds_iterate g sd 8).1 (height_growth_bounds_iterate g sd 8).2.1.1 p.2 weight_add) (iterate_mono_3 g R))
        ⟨fun _ => by rw [zero_mul, mul_zero], ⟨by rw [q, mul_zero], prime_power_window_specialization p.1 h_loc_23815 exists_bounded_analytic_order⟩, fun _ _ => by
          rw [q, zero_mulVec, zero_add]; exact p.1.2.2.2 w h_loc_23815⟩
      simp only [q, zero_mulVec, zero_add] at d
      exact weight_condition_mono (small (height_growth_bounds_iterate g sd 10).1 (hr.trans (up (by decide))) (differential_matrix_identity_1.trans (up (i := 0) (by decide))) d
        (fun _ ⟨_, _, _, t, _, _, e⟩ => ⟨t, congrArg Prod.snd e⟩) n ⟨_, w, h_loc_23815, 1, _, one_ne_zero, inv_ne_zero n, rfl⟩) (iterate_mono_3 g R))
    (fun c' h => by
      obtain ⟨Q, hQ, complex_auxiliary_function_1⟩ := eve_101 c'
      have := torsion_vanishing_of_degree_bound.at g sd 7 8 (by decide) _ (o097893 (product_coordinate_model_of_automorphic_norm g sd.1) _ 7) _ 0 (analytic_matrix_data.K.homogeneous_eval_weight exists_valuation_comparison_family hQ) w
        ⟨h_loc_23815, by linarith [r2 (up (k := 7) (by decide))]⟩ (fun α p q => by
          obtain ⟨i, n, e⟩ := galois_valuation_estimate _ (p.1.2.2.2 w h_loc_23815) q
          have := h _ ⟨α, p, q, i, n, e, rfl⟩
          rw [homogeneous_coordinate_smul, dotProduct_smul, ← complex_auxiliary_function_1] at this
          exact norm_le_zero_iff.2 ((smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero n)))) y hy
      rwa [zero_mul, norm_le_zero_iff, complex_auxiliary_function_1] at this)
    (by
      rintro _ ⟨α, p, q, i, -, e, rfl⟩
      rw [homogeneous_coordinate_smul, dotProduct_smul, ← component_mul_projection_apply, norm_smul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) e j) (hs _ ⟨p.1.2.2.2 w h_loc_23815, by linarith [one q, r2 (iterate_le_of_le_ninety_nine g l)]⟩)
        (norm_nonneg _) (by positivity))
    (norm_eval_monomial_le _)
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g sd.1) n 13 := ⟨hn⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g sd.1) (A 17 (F^[13] R)) 15 := ⟨iterate_mono_3 g R⟩
  rw [component_mul_projection_apply]
  refine valuation_specialization s0 ((norm_nonneg _).trans (hs z (weierstrass_bound_mono (iterate_le_of_le_ninety_nine g l) analytic_action_of_algebraic_data))) (norm_nonneg _) (by positivity) (Nat.cast_nonneg _) fin
    (hb' x hx.1 (by linarith [(weierstrass_bound_mono (up (i := 0) (k := 1) (by decide)) hx).2])) ?_
  exact_mod_cast (o097893 (product_coordinate_model_of_automorphic_norm g sd.1) (n * (Fintype.card (Fin j → Fin ((S.C D).r 3)) * ((A 17 (F^[13] R) + 1) * (4 * F^[5] R) ^ j))) 30).trans
    (iterate_le_of_le_ninety_nine g l)

end PolynomialMethods.multivariate_polynomial_condition_29.PolynomialDerivatives_1
