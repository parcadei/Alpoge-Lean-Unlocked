import P.EtaleSolutionProductRatio_M38721

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.N.AnalyticPolynomialMaps
open Matrix Complex Filter Topology finite_scale_index.IsHypersurfacePresentation Sym_100.B finite_scale_index.N.AnalyticDerivatives finite_scale_index.N.AnalyticContinuity_13 Metric MvPolynomial
open SiegelGeometry.Count_1 (matrix_intertwines_complexification Bou_100 BlockNormalFormConditions polynomial_expression_bound_map_of_monomials Germ analytic_polynomial_comparison_1)
open finite_scale_index.N.AnalyticDerivative_5 (transfer_derivation_bounds specialize_at_vanishing_parameter)
variable {D : IsHypersurfacePresentation}

def BasedComparisonFamily (V : Set (complex_coordinate_condition D.n ℝ)) (p : complex_coordinate_condition D.n ℝ) (v : transform_compatible D.n ℤ) : Prop := ∃ (y : ℂ → complex_coordinate_condition D.n ℝ) (w : ℂ → transform_compatible D.n ℂ),
  D.PowerSeriesIntegralModel y ∧ SiegelGeometry.DifferentiablePointGerm (SiegelGeometry.exists_uniform_residue_bound w) ∧ y 0 = p ∧ w 0 = v.map (Int.cast : ℤ → ℂ) ∧ SiegelGeometry.complex_family_growth 1 (SiegelGeometry.exists_uniform_residue_bound w) ∧
    ∀ t ∈ ball (0 : ℂ) 1, y t ∈ V ∧ D.weighted_witt_matrix_condition (w t) (y t)
def IrreducibleChartCriterion (V : Set (complex_coordinate_condition D.n ℝ)) (T : ℝ) (p : complex_coordinate_condition D.n ℝ) (v : transform_compatible D.n ℤ) : Prop :=
  p ∈ V ∧ D.weighted_witt_matrix_condition (v.map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v i j : ℝ)| ≤ T
def rel_101 (a : D.CompactDomainData) (B : ℝ) (s : Set (complex_coordinate_condition D.n ℝ)) : Set (complex_coordinate_condition D.n ℝ) := {y | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ s,
  D.PeriodUniformization (a.complex_linear_combination_1 fun j => I * t j) x y ∧ ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
def field_range_le_of_ratios_generate (g : transform_compatible D.n ℂ) (x : complex_coordinate_condition D.n ℝ) : complex_coordinate_condition D.n ℝ := Classical.epsilon fun y => real_pair_transform_condition D g x y
theorem frame_residual : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem

theorem norm_affine_sum_bound (a : D.CompactDomainData) {k M : ℕ} {v : transform_compatible D.n ℤ} {B c : ℝ}
    (h : ∀ (ζ : Fin (a.m + k) → ℂ) (t : Fin a.m → ℝ) y, (∀ j, ‖ζ (Fin.castAdd k j) - I * (t j / (2 * M) : ℝ)‖ ≤ 2) →
      (∀ i, ‖ζ (Fin.natAdd a.m i)‖ ≤ 2) → ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ |B| →
      v.map (Int.cast : ℤ → ℂ) * D.complex_structure_intertwine y = D.complex_structure_intertwine y * v.map (Int.cast : ℤ → ℂ) → ‖polynomial_expression_bound_map_of_monomials (weighted_polynomial_submodule_of_lattice_pairs a v) ζ‖ ≤ c)
    (e : (Fin D.n × Fin D.n) ⊕ Fin k) (l : Fin (a.m + k)) : |(weighted_polynomial_submodule_of_lattice_pairs a v e l : ℝ)| ≤ c := by
  have s : ∀ i, ‖(Pi.single l 1 : _ → ℂ) i‖ ≤ 2 := fun i => by rw [Pi.single_apply]; split_ifs <;> norm_num
  have := (norm_le_pi_norm _ e).trans (h (Pi.single l 1) 0 0 (fun j => by simpa using s _) (fun i => s _) (by simp)
    (by rw [ad_of_real, ad_eq_structure_matrix, map_zero, Matrix.map_zero _ ofReal_zero, mul_zero, zero_mul]))
  simpa [polynomial_expression_bound_map_of_monomials, Pi.single_apply] using this

variable (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) {x₀ y₁ : complex_coordinate_condition D.n ℝ} (h₀ : x₀ ∈ D.X)
include weighted_projectors_mul_inverse h₀
theorem integral_generator_mod_prime {g : transform_compatible D.n ℂ} (u : ProductFieldAutomorphism D g) (t : real_pair_transform_condition D g x₀ y₁) : field_range_le_of_ratios_generate g x₀ = y₁ :=
  (((weighted_projectors_mul_inverse D).2.2 x₀ h₀).2.2.2 _ _ u t).1 _ (Classical.epsilon_spec (p := fun y => real_pair_transform_condition D g x₀ y) ⟨_, t⟩)
theorem smooth_mollifier_commutator_deriv_bound {v : transform_compatible D.n ℤ} (h : D.weighted_witt_matrix_condition (v.map (Int.cast : ℤ → ℂ)) x₀) :
    v.map (Int.cast : ℤ → ℂ) * D.complex_structure_intertwine x₀ = D.complex_structure_intertwine x₀ * v.map (Int.cast : ℤ → ℂ) := by
  have e : v.map (Int.cast : ℤ → ℂ) = (v.map (Int.cast : ℤ → ℝ)).map ofReal := Matrix.ext fun _ _ => (ofReal_intCast _).symm
  rw [e] at h ⊢
  have := congrArg ofRealHom.mapMatrix (((weighted_projectors_mul_inverse D).2.2 x₀ h₀).2.2.1 _ h)
  rw [map_mul, map_mul] at this
  rw [ad_of_real]
  exact this

theorem analytic_at_orbit_coordinates (mem_of_iterate_smul_relation : theta_locus_cardinality_criterion) {g : ℂ → transform_compatible D.n ℂ} (ana_103 : theta_conjugation_relation (analytic_at_subalgebra 0) g) (integral_projection_criterion : ∀ s, ProductFieldAutomorphism D (g s)) (t : real_pair_transform_condition D (g 0) x₀ y₁) :
    AnalyticAt ℂ (fun s => D.co D.y₀ (field_range_le_of_ratios_generate (g s) x₀)) 0 ∧ ∀ᶠ s in 𝓝 0, real_pair_transform_condition D (g s) x₀ (field_range_le_of_ratios_generate (g s) x₀) := by
  obtain ⟨Φ, analytic_at_of_det_ne_zero, -, frame_equiv⟩ := mem_of_iterate_smul_relation D _ frame_residual y₁ t.1
  have i := specialize_at_vanishing_parameter (integral_projection_criterion 0)
  have h_loc_20004 : AnalyticAt ℂ (F := Mie_100 D.n) (fun s => g s * transfer_derivation_bounds (g 0)) 0 := (ana_103.mul (theta_conjugation_relation.const _)).ana_103
  have T : Tendsto (fun s => g s * transfer_derivation_bounds (g 0)) (𝓝 0) (𝓝 1) := by rw [← i]; exact h_loc_20004.continuousAt
  have ev : ∀ᶠ s in 𝓝 0, real_pair_transform_condition D (g s) x₀ (field_range_le_of_ratios_generate (g s) x₀) ∧ Φ (g s * transfer_derivation_bounds (g 0)) = D.co D.y₀ (field_range_le_of_ratios_generate (g s) x₀) :=
    (T.eventually (frame_equiv _ univ_mem)).mono fun s e => by
      have u := matrix_condition_mul_1 (integral_projection_criterion s) (product_automorphism_inv (integral_projection_criterion 0) i)
      obtain ⟨y, -, b, c⟩ := e u
      rw [(((weighted_projectors_mul_inverse D).2.2 x₀ h₀).2.2.2 _ _ (integral_projection_criterion 0) t).2.1 _ _ u, mul_assoc, mul_eq_one_comm.1 i, mul_one] at b
      rw [integral_generator_mod_prime weighted_projectors_mul_inverse h₀ (integral_projection_criterion s) b]
      exact ⟨b, c.symm⟩
  exact ⟨(analytic_at_of_det_ne_zero.comp_of_eq h_loc_20004 i).congr (ev.mono fun _ e => e.2), ev.mono fun _ e => e.1⟩

variable {a : D.CompactDomainData} {k M : ℕ} {ξ : Fin k → complex_coordinate_condition D.n ℂ} (hξ : ∀ i, D.pm x₀ *ᵥ ξ i = ξ i) {r : ℝ} {V : Set (complex_coordinate_condition D.n ℝ)}
include hξ
theorem valuation_of_directional_difference {p : (Fin a.m → ℂ) × (Fin k → ℂ)} (t : real_pair_transform_condition D (G a ξ p) x₀ y₁) (z : Fin a.m → ℂ) (y : complex_coordinate_condition D.n ℝ) :
    D.PeriodUniformization (a.complex_linear_combination_1 z) y₁ y ↔ real_pair_transform_condition D (G a ξ ((z, 0) + p)) x₀ y := by
  rw [translate_eq_phase_mul a ξ weighted_projectors_mul_inverse]
  exact (((weighted_projectors_mul_inverse D).2.2 x₀ h₀).2.2.2 _ _ (product_automorphism_of_fixed_vectors a weighted_projectors_mul_inverse h₀ hξ p) t).2.1 _ _ (automorphism_of_linear_combination a weighted_projectors_mul_inverse z)

theorem exists_residue_specialization (mem_of_iterate_smul_relation : theta_locus_cardinality_criterion) {Q : (Fin D.n × Fin D.n → ℂ) → (Fin (a.m + k) → ℂ) → Prop} {v : transform_compatible D.n ℤ} {p : Fin (a.m + k) → ℂ}
    (t : real_pair_transform_condition D (G a ξ (P M r p)) x₀ y₁) (hQ : ∀ᶠ ζ in 𝓝 p, (real_pair_transform_condition D (G a ξ (P M r ζ)) x₀ y₁ → ζ = p) ∧
      ∀ d y, real_pair_transform_condition D (G a ξ (P M r ζ)) x₀ y → Q d ζ → y ∈ V ∧ D.weighted_witt_matrix_condition (exists_invertible_matrix_of_embeddings d) y)
    (h : Germ Q (fun e => v e.1 e.2) p) : BasedComparisonFamily V y₁ v := by
  obtain ⟨d, ζ, h1, h2, rfl, h4, h5, abv_100, h7⟩ := h
  choose H H0 hH using h7
  obtain ⟨evr_100, blm_100⟩ := analytic_at_orbit_coordinates weighted_projectors_mul_inverse h₀ mem_of_iterate_smul_relation (g := fun s => G a ξ (P M r (ζ s)))
    (theta_conjugation_of_local_sections a ξ (local_sections_pair M r (analytic_germ_iff_analytic_at.2 h2)).1 (local_sections_pair M r (analytic_germ_iff_analytic_at.2 h2)).2) (fun s => product_automorphism_of_fixed_vectors a weighted_projectors_mul_inverse h₀ hξ _) t
  obtain ⟨ρ, c1, c2⟩ := exists_arithmetic_projector_family (evr_100.eventually_analyticAt.and (h1.eventually_analyticAt.and (blm_100.and
    ((h2.continuousAt.eventually hQ).and (abv_100.and (eventually_all.2 fun e => eventually_all.2 (hH e)))))))
  have e : field_range_le_of_ratios_generate (G a ξ (P M r (ζ (ρ * 0)))) x₀ = y₁ := by rw [mul_zero]; exact integral_generator_mod_prime weighted_projectors_mul_inverse h₀ (product_automorphism_of_fixed_vectors a weighted_projectors_mul_inverse h₀ hξ _) t
  refine ⟨fun t => field_range_le_of_ratios_generate (G a ξ (P M r (ζ (ρ * t)))) x₀, fun t => exists_invertible_matrix_of_embeddings (d (ρ * t)), ⟨integral_of_derivation_valuation_bounds fun t ht => (c1 t ht).1,
    fun t ht => (c1 t ht).2.2.1.1, by_contra fun n => h5 (c2 (fun s => ζ s = ζ 0) fun t ht => (c1 t ht).2.2.2.1.1 ?_)⟩,
    integral_of_derivation_valuation_bounds (f := d) fun t ht => (c1 t ht).2.1, e, ?_, fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩,
    fun t ht => (c1 t ht).2.2.2.1.2 _ _ (c1 t ht).2.2.1 (c1 t ht).2.2.2.2.1⟩
  · have m : field_range_le_of_ratios_generate (G a ξ (P M r (ζ (ρ * t)))) x₀ = y₁ := (by_contra fun m => n ⟨t, ht, m⟩ : _ = _).trans e
    rw [← m]
    exact (c1 t ht).2.2.1
  · change exists_invertible_matrix_of_embeddings (d (ρ * 0)) = _
    rw [mul_zero, h4]
    rfl
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((c1 t ht).2.2.2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl

theorem local_bound_matrix_image {v : transform_compatible D.n ℤ} {s : Fin (a.m + k) → ℂ} (h : polynomial_expression_bound_map_of_monomials (weighted_polynomial_submodule_of_lattice_pairs a v) s = 0) (ζ : Fin (a.m + k) → ℂ) :
    (G a ξ (P M r (ζ + s)))⁻¹ * v.map (Int.cast : ℤ → ℂ) * G a ξ (P M r (ζ + s)) =
      (G a ξ (P M r ζ))⁻¹ * v.map (Int.cast : ℤ → ℂ) * G a ξ (P M r ζ) := by
  have c : Commute (v.map (Int.cast : ℤ → ℂ)) (ad D.L ℂ (a.complex_linear_combination_1 ((2 * M : ℂ) • fun j => s (Fin.castAdd k j)))) := by
    rw [linear_combination_smul, map_smul, ad_eq_structure_matrix, map_smul, ← ad_eq_structure_matrix]
    exact Commute.smul_right (sub_eq_zero.1 (Matrix.ext fun i j => (weighted_matrix_commutator_formula a v s i j).symm.trans (congrFun h _))).symm _
  have c' : Commute (v.map (Int.cast : ℤ → ℂ)) (D.e2 (a.complex_linear_combination_1 ((2 * M : ℂ) • fun j => s (Fin.castAdd k j)))) :=
    ((Commute.one_right _).add_right c).add_right ((c.pow_right 2).smul_right _)
  rw [add_head_shift M r ζ fun i => (fraction_generator_inr a v s i).symm.trans (congrFun h _), translate_eq_phase_mul a ξ weighted_projectors_mul_inverse, Matrix.mul_inv_rev, mul_assoc, mul_assoc,
    ← mul_assoc (v.map _), c'.eq, mul_assoc, nonsing_inv_mul_cancel_left _ _ (automorphism_of_linear_combination a weighted_projectors_mul_inverse _).1, mul_assoc]

variable (mem_of_iterate_smul_relation : theta_locus_cardinality_criterion) (hM : 0 < M) {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} (hV : SiegelGeometry.F.Closed_1 D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) V) {η : ℝ}
  (eta_pos : 0 < η) {Θ : (Fin a.m → ℂ) × complex_coordinate_condition D.n ℂ → κ → ℂ}
  (ana_103 : AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ ball (D.co D.y₀ x₀) η))
  (scaled_observable_preserves_invariant_tensors : ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, -η < (z j).im) → D.PeriodUniformization (a.complex_linear_combination_1 z) x y →
    SiegelGeometry.HomogeneousEliminationData (Θ (fun j => SiegelGeometry.ex (z j / (2 * M)), D.co D.y₀ x)) (θ y))
include mem_of_iterate_smul_relation eta_pos in
theorem exists_bounded_degree_map {W : Set (complex_coordinate_condition D.n ℝ)} (hW : W ∈ 𝓝[D.X] x₀) : ∃ (ψ : (Fin k → ℂ) → complex_coordinate_condition D.n ℂ) (r : ℝ), 0 < r ∧ ∀ u ∈ ball 0 r,
    AnalyticAt ℂ ψ u ∧ ψ u ∈ ball (D.co D.y₀ x₀) η ∧ ∃ x ∈ W, real_pair_transform_condition D (G a ξ (0, u)) x₀ x ∧ D.co D.y₀ x = ψ u := by
  obtain ⟨Φ, analytic_at_of_det_ne_zero, -, frame_equiv⟩ := mem_of_iterate_smul_relation D _ frame_residual x₀ h₀
  have i : AnalyticAt ℂ (fun u : Fin k → ℂ => ((0 : Fin a.m → ℂ), u)) 0 := analyticAt_const.prod analyticAt_id
  have h_mem_699 : AnalyticAt ℂ (fun u => Φ (G a ξ (0, u))) 0 :=
    (analytic_at_of_det_ne_zero.comp_of_eq (analytic_at_parametric_map a ξ 0) (residue_sum_zero_index a ξ)).comp_of_eq i rfl
  have ev : ∀ᶠ u in 𝓝 0, ∃ x ∈ W, real_pair_transform_condition D (G a ξ (0, u)) x₀ x ∧ D.co D.y₀ x = Φ (G a ξ (0, u)) :=
    (((tendsto_g_zero_one a ξ).comp i.continuousAt).eventually (frame_equiv W hW)).mono fun u e => e (product_automorphism_of_fixed_vectors a weighted_projectors_mul_inverse h₀ hξ _)
  obtain ⟨x, -, t, e⟩ := ev.self_of_nhds
  rw [show G a ξ (0, 0) = 1 from residue_sum_zero_index a ξ] at t
  rw [(((weighted_projectors_mul_inverse D).2.2 x₀ h₀).2.2.2 _ _ identity_product_field_automorphism (real_pair_one h₀)).1 x t] at e
  rw [e]
  exact ⟨_, Metric.eventually_nhds_iff_ball.1 (h_mem_699.eventually_analyticAt.and
    ((h_mem_699.continuousAt.eventually_mem (ball_mem_nhds _ eta_pos)).and ev))⟩

include mem_of_iterate_smul_relation hM hV eta_pos ana_103 scaled_observable_preserves_invariant_tensors
theorem exists_chart_for_parameter_fiber : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r < r₁ → r ≤ 1 / 4 → ∃ (n : ℕ) (F : Fin n → (Fin (a.m + k) → ℂ) → ℂ),
    (∀ q ∈ closure (matrix_intertwines_complexification '' {ζ | (∀ j, 0 ≤ (ζ j).im) ∧ ‖(P M r ζ).2‖ < r}), ∀ i, AnalyticAt ℂ (F i) q) ∧
    ∀ ζ y, (∀ j, -r < ((P M r ζ).1 j).im) → ‖(P M r ζ).2‖ < r → real_pair_transform_condition D (G a ξ (P M r ζ)) x₀ y →
      (y ∈ V ↔ ∀ i, F i (matrix_intertwines_complexification ζ) = 0) := by
  obtain ⟨ψ, r₁, tendsto_inv_pow_at_top_zero, hψ⟩ := exists_bounded_degree_map weighted_projectors_mul_inverse h₀ hξ mem_of_iterate_smul_relation eta_pos (a := a) scaled_observable_preserves_invariant_tensors
  obtain ⟨n, Q, hQ⟩ := exists_polynomial_relations_of_integral hV
  clear scaled_observable_preserves_invariant_tensors hV mem_of_iterate_smul_relation
  refine ⟨min r₁ η, lt_min tendsto_inv_pow_at_top_zero eta_pos, fun r tendsto_inv_pow_at_top_zero r1 r2 => ⟨n, fun i q => eval (Θ (fun j => Real.exp (Real.pi * r / M) *
    q (Fin.castAdd k j), ψ fun i => eta_100 (q (Fin.natAdd a.m i)))) (Q i), fun q hq i => ?_, fun ζ y h1 h2 t => ?_⟩⟩
  · obtain ⟨bracket_quadratic_form_le, u, hu, e⟩ : q ∈ closedBall 0 1 ∩ (fun q i => q (Fin.natAdd a.m i)) ⁻¹'
        ((fun u i => exp (2 * Real.pi * I * (u i + I))) '' closedBall (0 : Fin k → ℂ) r) := by
      refine closure_minimal ?_ (isClosed_closedBall.inter
        (((isCompact_closedBall _ _).image (by fun_prop)).isClosed.preimage (by fun_prop))) hq
      rintro _ ⟨ζ, ⟨b, c⟩, rfl⟩
      refine ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), _,
        mem_closedBall_zero_iff.2 c.le, funext fun i => by simp only [P, matrix_intertwines_complexification, sub_add_cancel]⟩
      rw [matrix_intertwines_complexification, norm_exp, Real.exp_le_one_iff]
      simpa using mul_nonneg Real.two_pi_pos.le (b j)
    rw [mem_closedBall_zero_iff] at bracket_quadratic_form_le hu
    have l := fun i => analytic_local_inverse_exponential (((norm_le_pi_norm u i).trans hu).trans r2)
    simp only [fun i => show exp (2 * Real.pi * I * (u i + I)) = q (Fin.natAdd a.m i) from congrFun e i] at l
    obtain ⟨evr_100, blm_100, -⟩ := hψ u (mem_ball_zero_iff.2 (hu.trans_lt (r1.trans_le (min_le_left _ _))))
    have c : ∀ j, AnalyticAt ℂ (fun q : Fin (a.m + k) → ℂ => q j) q := analytic_germ_iff_analytic_at.2 analyticAt_id
    have e' : (fun i => eta_100 (q (Fin.natAdd a.m i))) = u := funext fun i => (l i).1
    have c1 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) i => eta_100 (q (Fin.natAdd a.m i))) q :=
      analytic_germ_iff_analytic_at.1 fun i => (l i).2.comp_of_eq (c _) rfl
    have c2 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) j => (Real.exp (Real.pi * r / M) : ℂ) * q (Fin.castAdd k j)) q :=
      analytic_germ_iff_analytic_at.1 fun j => analyticAt_const.mul (c _)
    refine SiegelGeometry.Count_1.analytic_at_mv_polynomial_eval_1 _ q (analytic_germ_iff_analytic_at.2 ((ana_103 _ ⟨mem_ball_zero_iff.2 ((pi_norm_lt_iff (Real.exp_pos _)).2 fun j => ?_),
      ?_⟩).comp_of_eq (c2.prod (evr_100.comp_of_eq c1 e')) rfl)) (Q i)
    · refine (norm_mul _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm q _).trans bracket_quadratic_form_le)).trans_lt ?_)
      rw [Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_exp]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (r1.trans_le (min_le_right _ _)) Real.pi_pos) (Nat.cast_pos.2 hM)
    · rwa [← e'] at blm_100
  · obtain ⟨-, -, x, m, t', e⟩ := hψ _ (mem_ball_zero_iff.2 (h2.trans (r1.trans_le (min_le_left _ _))))
    have := m _ y (fun j => (neg_lt_neg (r1.trans_le (min_le_right _ _))).trans (h1 j)) ((valuation_of_directional_difference weighted_projectors_mul_inverse h₀ hξ t' _ y).2 (by
      rwa [Prod.mk_add_mk, add_zero, zero_add]))
    rw [e] at this
    have e1 : (fun j => (Real.exp (Real.pi * r / M) : ℂ) * matrix_intertwines_complexification ζ (Fin.castAdd k j)) =
        fun j => SiegelGeometry.ex ((P M r ζ).1 j / (2 * M)) := funext fun j => by
      simp only [SiegelGeometry.ex, matrix_intertwines_complexification, P]
      rw [ofReal_exp, ← exp_add, sub_div, mul_div_cancel_left₀ _ (integer_exponent_data hM)]
      congr 1
      push_cast
      linear_combination (Real.pi * r / M : ℂ) * I_mul_I
    have e2 : (fun i => eta_100 (matrix_intertwines_complexification ζ (Fin.natAdd a.m i))) = (P M r ζ).2 := funext fun i => by
      simpa only [P, matrix_intertwines_complexification, sub_add_cancel] using (analytic_local_inverse_exponential (((norm_le_pi_norm _ i).trans h2.le).trans r2)).1
    exact hQ y t.1 _ (by rw [e1, e2]; exact this)

omit hξ
theorem exists_column_choice_for_det_product (h0 : analytic_polynomial_comparison_1) (sl : filtration_analytic_differential_condition) (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ s ∈ 𝓝[D.X] x₀, prime_transform_condition ε (IrreducibleChartCriterion V) (BasedComparisonFamily V) (rel_101 a B s) := by
  classical
  obtain ⟨k, ξ, hξ, s1, O, hO, s2⟩ := sl D a x₀ h₀
  replace s1 : ∀ O ∈ 𝓝 0, {x | ∃ p ∈ O, real_pair_transform_condition D (G a ξ p) x₀ x} ∈ 𝓝[D.X] x₀ := s1
  replace s2 : ∀ p ∈ O, ∀ p' ∈ O, ∀ x, real_pair_transform_condition D (G a ξ p) x₀ x → real_pair_transform_condition D (G a ξ p') x₀ x → p = p' := s2
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨r₁, tendsto_inv_pow_at_top_zero, hr⟩ := exists_chart_for_parameter_fiber weighted_projectors_mul_inverse h₀ hξ mem_of_iterate_smul_relation hM hV eta_pos ana_103 scaled_observable_preserves_invariant_tensors
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1⟩ := exists_between (lt_min tendsto_inv_pow_at_top_zero (lt_min δ0 (by norm_num : (0 : ℝ) < 1 / 4)))
  rw [lt_min_iff, lt_min_iff] at r1
  obtain ⟨n, F, constraint_indicator_product, joint_observable_filtration⟩ := hr r tendsto_inv_pow_at_top_zero r1.1 r1.2.2.le
  obtain ⟨R, hR⟩ := rel a ξ M r x₀
  obtain ⟨c, c1, hc⟩ := uniform_complex_box_bound a (k := k) M hM B
  clear hr scaled_observable_preserves_invariant_tensors ana_103 hV sl
  have integral_projection_criterion := product_automorphism_of_fixed_vectors a weighted_projectors_mul_inverse h₀ hξ
  simp only [fun p => (inv_eq_right_inv (specialize_at_vanishing_parameter (integral_projection_criterion p))).symm] at hR
  have valuation_specialization_of_integral_generator : ∀ {ζ y} d, real_pair_transform_condition D (G a ξ (P M r ζ)) x₀ y → (Bou_100 R d ζ ↔ D.weighted_witt_matrix_condition (exists_invertible_matrix_of_embeddings d) y) := fun d t =>
    (hR d _).trans ((((weighted_projectors_mul_inverse D).2.2 x₀ h₀).2.2.2 _ _ (integral_projection_criterion _) t).2.2 _).symm
  have hE : ∀ ζ, BlockNormalFormConditions F (fun i j => if i = j then 1 else 0) ζ ↔ ∀ i, F i (matrix_intertwines_complexification ζ) = 0 := fun ζ => by simp [BlockNormalFormConditions]
  let 𝔉 : Set (Fin (a.m + k) → ℂ) := {ζ | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r ∧
    (∃ x, real_pair_transform_condition D (G a ξ ((-fun j => I * (t j : ℂ), 0) + P M r ζ)) x₀ x) ∧ real_pair_transform_condition D (G a ξ (P M r ζ)) x₀ (field_range_le_of_ratios_generate (G a ξ (P M r ζ)) x₀) ∧
      ‖field_range_le_of_ratios_generate (G a ξ (P M r ζ)) x₀ + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
  have sub : 𝔉 ⊆ {ζ | (∀ j, 0 ≤ (ζ j).im) ∧ ‖(P M r ζ).2‖ < r} :=
    fun ζ ⟨t, ht, e, _⟩ => ⟨fun j => ((box hM e tendsto_inv_pow_at_top_zero r1.2.2.le ht).1 j).1, (mab_100 hM e).2⟩
  obtain ⟨C, hC⟩ := h0 _ (Finset.univ.sup fun l => (R l).totalDegree) (Fin D.n × Fin D.n)
    ((Fin D.n × Fin D.n) ⊕ (Fin D.n × Fin D.n)) ((Fin D.n × Fin D.n) ⊕ Fin k) (Fin n) (Fin n) F 𝔉 1
    (fun ζ ⟨t, ht, e, _⟩ => (box hM e tendsto_inv_pow_at_top_zero r1.2.2.le ht).1) (fun q hq => constraint_indicator_product q (closure_mono (Set.image_mono sub) hq)) ε hε
  refine ⟨_, s1 _ (ball_mem_nhds 0 tendsto_inv_pow_at_top_zero), C * c ^ ε, fun T S v hT hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := (Finset.subset_set_image_iff (s := 𝔉) (f := fun ζ => field_range_le_of_ratios_generate (G a ξ (P M r ζ)) x₀)).1 fun y hy => by
    obtain ⟨t, ht, x, ⟨p, m, u⟩, w, b⟩ := (hS y hy).1
    obtain ⟨ζ, e⟩ := projection_surjective_1 r hM ((fun j => I * (t j : ℂ), 0) + p)
    have e' : (-fun j => I * (t j : ℂ), 0) + P M r ζ = p := by
      rw [e]; exact Prod.ext (neg_add_cancel_left _ _) (by simp)
    have w' := (valuation_of_directional_difference weighted_projectors_mul_inverse h₀ hξ u _ y).1 w
    rw [← e] at w'
    have f := integral_generator_mod_prime weighted_projectors_mul_inverse h₀ (integral_projection_criterion _) w'
    exact ⟨ζ, ⟨t, ht, by rw [e']; exact mem_ball_zero_iff.1 m, ⟨x, by rw [e']; exact u⟩, by rwa [f], by rwa [f]⟩, f⟩
  have hS2 := fun ζ (h : ζ ∈ S') => (hS _ (Finset.mem_image_of_mem _ h)).2
  have hT' : T ≤ c * T := le_mul_of_one_le_left (by linarith) c1
  have exists_unimodular_congr_lower_bound_of_diag : ∀ (v : transform_compatible D.n ℤ) ζ, Bou_100 R (fun e => (v e.1 e.2 : ℂ)) ζ ↔
      D.weighted_witt_matrix_condition ((G a ξ (P M r ζ))⁻¹ * v.map (Int.cast : ℤ → ℂ) * G a ξ (P M r ζ)) x₀ := fun v => hR _
  have triple_iterate_le_of_ack_bound : ∀ {ζ y} (v : transform_compatible D.n ℤ), real_pair_transform_condition D (G a ξ (P M r ζ)) x₀ y →
      (Bou_100 R (fun e => (v e.1 e.2 : ℂ)) ζ ↔ D.weighted_witt_matrix_condition (v.map (Int.cast : ℤ → ℂ)) y) := fun v => valuation_specialization_of_integral_generator _
  have key : ∀ v : transform_compatible D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ T) → (∀ e j, |(weighted_polynomial_submodule_of_lattice_pairs a (k := k) v e j : ℝ)| ≤ c * T) ∧
      (∀ s ζ, polynomial_expression_bound_map_of_monomials (weighted_polynomial_submodule_of_lattice_pairs a v) s = 0 → Bou_100 R (fun e => (v e.1 e.2 : ℂ)) ζ → Bou_100 R (fun e => (v e.1 e.2 : ℂ)) (ζ + s)) ∧
      ∀ p ∈ S', Bou_100 R (fun e => (v e.1 e.2 : ℂ)) p → ‖polynomial_expression_bound_map_of_monomials (weighted_polynomial_submodule_of_lattice_pairs a v) p‖ ≤ c * T := fun v b => by
    refine ⟨norm_affine_sum_bound a (hc v T hT b), fun s ζ hs h => ?_, fun p hp h => ?_⟩
    · rwa [exists_unimodular_congr_lower_bound_of_diag, local_bound_matrix_image weighted_projectors_mul_inverse h₀ hξ hs ζ, ← exists_unimodular_congr_lower_bound_of_diag]
    · obtain ⟨t, ht, e, -, w, b'⟩ := hS' hp
      exact hc v T hT b p t _ (box hM e tendsto_inv_pow_at_top_zero r1.2.2.le ht).2.1 (box hM e tendsto_inv_pow_at_top_zero r1.2.2.le ht).2.2.1
        (b'.trans (le_abs_self _)) (smooth_mollifier_commutator_deriv_bound weighted_projectors_mul_inverse w.1 ((triple_iterate_le_of_ack_bound v w).1 h))
  obtain ⟨p, hp, p', hp', hG⟩ := hC (c * T) S' (fun ζ e => v (field_range_le_of_ratios_generate (G a ξ (P M r ζ)) x₀) e.1 e.2)
    (fun i j => if i = j then 1 else 0) R (hT.trans hT')
    (fun l => Finset.le_sup (f := fun l => (R l).totalDegree) (Finset.mem_univ l))
    (fun p hp => by
      obtain ⟨t, ht, e, -, w, -⟩ := hS' hp
      exact ⟨hS' hp, (hE p).2 ((joint_observable_filtration _ _ (box hM e tendsto_inv_pow_at_top_zero r1.2.2.le ht).2.2.2 (mab_100 hM e).2 w).1 (hS2 p hp).1),
        (triple_iterate_le_of_ack_bound (v _) w).2 (hS2 p hp).2.1, fun e => ((hS2 p hp).2.2 _ _).trans hT'⟩)
    (fun p' hp' => ⟨_, key (v _) (hS2 p' hp').2.2⟩)
    (by
      rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc]
      exact hcard.trans_le (Nat.cast_le.2 Finset.card_image_le))
  obtain ⟨t, ht, e, ⟨x, u⟩, w, -⟩ := hS' hp
  have ev : ∀ᶠ ζ in 𝓝 p, ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r :=
    (continuous_const.add (projection_continuous M r)).norm.continuousAt.eventually_lt continuousAt_const e
  exact ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp', exists_residue_specialization weighted_projectors_mul_inverse h₀ hξ mem_of_iterate_smul_relation
    (Q := fun d ζ => BlockNormalFormConditions F (fun i j => if i = j then 1 else 0) ζ ∧ Bou_100 R d ζ) w (ev.mono fun ζ e' =>
      ⟨fun w' => projection_injective r hM (add_left_cancel (s2 _ (hδ (mem_ball_zero_iff.2 (e'.trans r1.2.1))) _
        (hδ (mem_ball_zero_iff.2 (e.trans r1.2.1))) x ((valuation_of_directional_difference weighted_projectors_mul_inverse h₀ hξ w' _ x).1 ((valuation_of_directional_difference weighted_projectors_mul_inverse h₀ hξ w _ x).2 u)) u)),
      fun d y w' q => ⟨(joint_observable_filtration _ _ (box hM e' tendsto_inv_pow_at_top_zero r1.2.2.le ht).2.2.2 (mab_100 hM e').2 w').2 ((hE ζ).1 q.1), (valuation_specialization_of_integral_generator _ w').1 q.2⟩⟩) hG⟩

omit weighted_projectors_mul_inverse h₀ mem_of_iterate_smul_relation hM hV eta_pos ana_103 scaled_observable_preserves_invariant_tensors
theorem count_1 : siegel_polynomial_comparison := fun h0 _ weighted_projectors_mul_inverse mem_of_iterate_smul_relation sl norm_sq_mul_pow_le_sum_of_squares scaled_observable_preserves_invariant_tensors D M κ _ θ 𝒯 hM h3 b a V ε hV hε => by
  obtain ⟨B, hB⟩ := norm_sq_mul_pow_le_sum_of_squares D a
  obtain ⟨C, hC⟩ := a.exists_finite_valuation_cover_2.1.induction_on (p := fun s => prime_transform_condition ε (IrreducibleChartCriterion V) (BasedComparisonFamily V) (rel_101 a B s))
    (prime_transform_condition.exists_bounded_local_ideal_expansion fun _ ⟨_, _, _, h, _⟩ => h)
    (fun _ _ e h => h.homogeneous_ideal_linear_specialization h fun _ ⟨t, ht, x, m, w⟩ => Or.inl ⟨t, ht, x, e m, w⟩)
    (fun _ _ h k => h.homogeneous_ideal_linear_specialization k fun _ ⟨t, ht, x, m, w⟩ => m.imp (fun m => ⟨t, ht, x, m, w⟩) fun m => ⟨t, ht, x, m, w⟩)
    fun x hx => by
      obtain ⟨η, eta_pos, Θ, ana_103, m⟩ := scaled_observable_preserves_invariant_tensors D M κ θ 𝒯 hM h3 b a x hx
      obtain ⟨s, hs, h⟩ := exists_column_choice_for_det_product weighted_projectors_mul_inverse (a.exists_finite_valuation_cover_2.2 hx) mem_of_iterate_smul_relation hM hV eta_pos ana_103 m h0 sl B hε
      exact ⟨s, nhdsWithin_mono _ a.exists_finite_valuation_cover_2.2 hs, h⟩
  exact ⟨C, fun T S v hT hS => hC T S v hT fun p hp => ⟨hB (hS p hp).2.1, (hS p hp).1, (hS p hp).2.2⟩⟩

end finite_scale_index.N.AnalyticPolynomialMaps
