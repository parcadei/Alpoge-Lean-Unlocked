import P.ExistsIntegralAdjointSeparator_M23222

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.S
open Matrix Complex Filter Topology MvPolynomial
open SiegelGeometry (HomogeneousEliminationData)
open analytic_on_complex_ball.P (E intertwining_condition annihilator_estimate_of_mem exists_chart_for_parameter_fiber local_parameter_action_1 matrix_action_mem_of_maps_le exists_bounded_polynomial_coefficients)
variable {D : IsHypersurfacePresentation} (K : ScaledLaurentMonomialData D) {x y : complex_coordinate_condition D.n ℝ} {f : differential_generation_condition D} {k m r : ℕ} {S : Set (complex_coordinate_condition D.n ℝ)} {s : ℂ}

theorem analytic_at_det_mul_projection_inverse (M : Matrix (Fin K.N) (Fin D.n) ℂ) (q : ℂ × (Fin K.N → ℂ)) : AnalyticAt ℂ (fun q => (M * K.projection_inverse_identities q).det) q :=
  (det_and_adjugate_mem (𝓡 := analytic_germ_subalgebra q) (F := fun q => M * K.projection_inverse_identities q) fun _ _ => sum_root_multiplicity_eq_degree (fun _ => analyticAt_const) fun l => sum_root_multiplicity_eq_degree
    (N.AnalyticDerivatives.local_section_family_1.e2 (v := fun q : ℂ × (Fin K.N → ℂ) => K.B *ᵥ q.2) (fun i => sum_root_multiplicity_eq_degree (W := fun j _ => K.B i j) (W' := fun j (q : ℂ × (Fin K.N → ℂ)) => q.2 j) (fun _ => analyticAt_const)
      (analyticAt_pi_iff.1 analyticAt_snd)) l) fun _ => analyticAt_const).1
theorem surjective_aeval_of_presentation_equiv (complex_differentiable_iff_antilinear_zero : arithmetic_dedekind_domain_condition) (s0 : s ≠ 0) (v : Fin K.N → ℂ) : Function.Surjective (K.V · (s, v)) := fun ⟨a, w⟩ => by
  have := ((complex_differentiable_iff_antilinear_zero D K).2.1 (s, v)).1.map_add (a / s, 0) (0, K.B *ᵥ w)
  refine ⟨_, this.trans ?_⟩
  rw [((complex_differentiable_iff_antilinear_zero D K).2.1 (s, v)).2]
  simp [ScaledLaurentMonomialData.V, L.ad_zero_2, mul_div_cancel₀ _ s0]

variable {θ θ' : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {G G' : complex_coordinate_condition D.n ℝ → transform_compatible D.n ℂ}
theorem eventually_transfer_to_alg_closed_fields (h_le_2310 : conjugate_germs_of_intertwining_derivative) (complex_differentiable_iff_antilinear_zero : arithmetic_dedekind_domain_condition) (deriv_eq_sub_base_value : analytic_continuity_condition_9) (h_arg_11409 : ComplexMatrixHypotheses) (c : RationalAndLocalMatrixData D) (derivation_coordinate_eq_sum : K.theta_pair_condition c k θ θ')
    (tensor_valuation_bound : ∀ a b, K.J c (k * m) (G · a b) (G' · a b)) (op : NumberFieldGenerationBounds D S) (pc : IsPreconnected S) (m0 : c.y' ∈ S)
    (ho : ∀ x ∈ S, (∀ i, analytic_at_point D (θ' · i) x) ∧ ∀ a b, analytic_at_point D (G' · a b) x) : ∀ q ∈ PeriodGrowthBounds K S,
    (∀ P, (∀ q ∈ PeriodGrowthBounds K D.X, eval (fun i => K.hat k (θ · i) q) P = 0) → eval₂ (c.σ : ℂ →+* ℂ) (fun i => K.hat k (θ' · i) q) P = 0) ∧
    ∀ Q, (∀ q ∈ PeriodGrowthBounds K D.X, complex_transform_relation K Q k m (.id ℂ) 1 θ G (exists_integral_adjoint_separator K · q) q) →
      complex_transform_relation K Q k m c.σ c.h θ' G' (fun L => K.lam c * q.1⁻¹ * (L.map c.σ * c.h⁻¹ * K.projection_inverse_identities q).det) q := fun q hq => by
  obtain ⟨⟨h_arg_6267, s0⟩, a1, a2, -⟩ := h_le_2310 _ _ K.V (complex_differentiable_iff_antilinear_zero D K).1 c.σ c.τ (1, K.cd c.y) (c.s, K.cd c.y')
  obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Subring ((ℂ × (Fin K.N → ℂ) → ℂ) × (ℂ × (Fin K.N → ℂ) → ℂ)), ∀ F F', (F, F') ∈ 𝒮 ↔
      K.G c F F' ∧ AnalyticOnNhd ℂ F' (PeriodGrowthBounds K S) := ⟨h_arg_6267 ⊓ ⨅ q : PeriodGrowthBounds K S, (analytic_germ_subalgebra q.1).toSubring.comap (RingHom.snd _ _),
    fun F F' => and_congr (s0 _) (Subring.mem_iInf.trans Subtype.forall)⟩
  have T : ∀ a ∈ 𝒮, (∀ q ∈ PeriodGrowthBounds K D.X, a.1 q = 0) → a.2 q = 0 := fun a u z =>
    ((hS a.1 a.2).1 u).2.eqOn_zero_of_preconnected_of_eventuallyEq_zero (z₀ := (c.s, K.cd c.y')) ((isConnected_compl_singleton_of_one_lt_rank
      (by simp) 0).isPreconnected.prod (pc.image _ (K.ana_103.2.mono fun x h => (op x h).1))) ⟨c.ok.2.2.2.1, _, m0, rfl⟩
      ((a2 _ _ ((hS a.1 a.2).1 u).1).2.2.2 ((surjective_aeval_of_presentation_equiv K complex_differentiable_iff_antilinear_zero c.ok.2.2.2.1 _).comp (deriv_eq_sub_base_value D K c).2.1.2)
        (Eventually.mono (period_growth_mem_nhds K number_field_generation_bounds_self c.ok.1 one_ne_zero) z)) hq
  have cs := fun a => (hS _ _).2 ⟨a1 a, analyticOnNhd_const⟩
  have ana_103 : ∀ k f, (∀ x ∈ S, analytic_at_point D f x) → AnalyticOnNhd ℂ (K.hat k f) (PeriodGrowthBounds K S) := fun k f h => by
    rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
    exact analytic_at_hat K (op x hx).1 (h x hx)
  have h1 := fun i => (hS _ _).2 ⟨derivation_coordinate_eq_sum i, ana_103 _ _ fun x h => (ho x h).1 i⟩
  have h2 := fun i j => (hS _ _).2 ⟨tensor_valuation_bound i j, ana_103 _ _ fun x h => (ho x h).2 i j⟩
  have h3 : ∀ l F F', (F, F') ∈ 𝒮 → (exists_monic_division_degree_bound K.V (0, 1 *ᵥ Pi.single l 1) F, exists_monic_division_degree_bound K.V (0, c.h *ᵥ Pi.single l 1) F') ∈ 𝒮 :=
    fun l F F' u => by
      have e : c.τ (0, 1 *ᵥ Pi.single l 1) = (0, c.h *ᵥ Pi.single l 1) := Prod.ext (map_zero c.σ)
        (congrArg (c.h *ᵥ ·) (funext fun i => by simp [Pi.single_apply, one_apply, apply_ite c.σ]))
      exact (hS _ _).2 ⟨e ▸ (a2 _ _ ((hS _ _).1 u).1).1 _, fun q h => analytic_at_fderiv_apply_1 (((hS _ _).1 u).2 q h) ((complex_differentiable_iff_antilinear_zero D K).1 _ _)⟩
  refine ⟨fun P => T _ (eval_pair_mem_of_variables_mem (σ := c.σ) cs h1 P), fun Q => trdeg_of_independent_coordinate_polynomials (Q := Q) (α := D.L.c) (B := K.B.map star) (k := k) (σ := c.σ) (ω := exists_integral_adjoint_separator K) (ω' := fun L q => K.lam c * q.1⁻¹ *
    (L.map c.σ * c.h⁻¹ * K.projection_inverse_identities q).det) cs T h1 h2 (fun l i => h3 l _ _ (h1 i)) (fun l i j => h3 l _ _ (h2 i j)) fun L =>
      (hS _ _).2 ⟨?_, fun q h => (analyticAt_const.mul (analyticAt_fst.inv h.1)).mul (analytic_at_det_mul_projection_inverse K _ q)⟩⟩
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := h_arg_11409 D K c
  exact (a2 _ _ ((s0 _).1 (mul_mem ((s0 (_, _)).2 ((a2 _ _ map_ring_bifiltration_exp_mul_exp).2.1 one_ne_zero)) (determinant_pair_mem (σ := c.σ) (fun a => (s0 _).2 (a1 a))
    (fun i a => (s0 (_, _)).2 (f2 i a)) L)))).2.2.1 _ _ .rfl
      (((analytic_at_det_mul_projection_inverse K _ _).continuousAt.eventually_ne f1).mono fun q h => complex_cancellation h _ _ _ _ _)

theorem eventually_mem_span_over_subring (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (h_le_2310 : conjugate_germs_of_intertwining_derivative) (complex_differentiable_iff_antilinear_zero : arithmetic_dedekind_domain_condition) (deriv_eq_sub_base_value : analytic_continuity_condition_9) (auxiliary_polynomial_substitution_1 : valuative_matrix_condition_2) (it : analytic_differentiability_condition_5) (h_arg_11409 : ComplexMatrixHypotheses) : local_coordinate_bound_of_large_subset := by
  intro D K k r θ bs c θ' m G G' S hG derivation_coordinate_eq_sum tensor_valuation_bound op pc m0 ho x hx
  have sp := eventually_transfer_to_alg_closed_fields K h_le_2310 complex_differentiable_iff_antilinear_zero deriv_eq_sub_base_value h_arg_11409 c derivation_coordinate_eq_sum tensor_valuation_bound op pc m0 ho
  have hX := (op x hx).1
  refine ⟨fun 𝒯 b ⟨T, t1, t2⟩ n => ?_, fun y hy d ⟨a, a0, e⟩ => ?_⟩
  · obtain ⟨y, hy, s, s0, e⟩ := b.model.image (c.σ.symm ∘ θ' x) (fun z => n (funext fun i => by simpa using congrFun z i))
      ⟨T, t1, (map_prod c.σ.symm _ _).symm.trans_ne ((map_ne_zero _).2 t2)⟩ fun j P p z => by
        have := (sp (1, K.cd x) ⟨one_ne_zero, x, hx, rfl⟩).1 P (by
          rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
          simp only [hat_apply_coordinate K hx]
          exact (eval2_smul_of_is_homogeneous p _ (θ x)).trans (by rw [z x hx, mul_zero]))
        simp only [hat_apply_coordinate K hX, one_pow, one_mul] at this
        refine (map_eq_zero (c.σ : ℂ →+* ℂ)).1 ((eval₂_comp_left _ (.id ℂ) _ P).trans (Eq.trans ?_ this))
        exact congrArg (eval₂ _ · P) (funext fun i => c.σ.apply_symm_apply _)
    refine ⟨y, hy, (c.σ s)⁻¹, by simpa using s0, funext fun i => (eq_inv_mul_iff_mul_eq₀ (by simpa using s0)).2 ?_⟩
    exact (map_mul c.σ _ _).symm.trans (c.σ.symm_apply_eq.1 (congrFun e i)).symm
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a bs.2.1
  have s0 := ne_zero_pow bs.2.1.ne' a0
  obtain ⟨ho', Q, hQ⟩ := exists_local_modular_solution K ch weighted_projectors_mul_inverse it complex_differentiable_iff_antilinear_zero auxiliary_polynomial_substitution_1 bs hG
  obtain ⟨R, hR⟩ := exists_multiple_of_eigenvalue_mem K complex_differentiable_iff_antilinear_zero Q k m
  have exists_unique_adic_variable_lift : (fun i => K.hat k (θ' · i) (s, K.cd x)) = c.σ ∘ fun i => K.hat k (θ · i) (1, K.cd y) := by
    simp only [hat_apply_coordinate K hX, hat_apply_coordinate K hy, one_pow, one_mul]
    exact e.symm
  have paired_coordinate_locus_1 := (sp (s, K.cd x) ⟨s0, x, hx, rfl⟩).2 Q hQ
  rw [complex_transform_relation, exists_unique_adic_variable_lift] at paired_coordinate_locus_1
  have eg := (matrix_hat_eq_pow_smul K (k := k * m) (s := 1) hy G).trans (by rw [one_pow, one_smul] : _ = G y)
  obtain ⟨w, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient, h_le_6298⟩ := exi_109 c.σ bs.2.1 (hQ (1, K.cd y) ⟨one_ne_zero, y, hy, rfl⟩) paired_coordinate_locus_1
    ((congrArg det (matrix_hat_eq_pow_smul K hX G')).trans_ne ((det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s0)) d)))
    (mul_ne_zero (deriv_eq_sub_base_value D K c).1 (inv_ne_zero s0)) c.ok.2.2.1.1 (star_matrix_inverse_identities K).2
    (by simp only [exists_integral_adjoint_separator, matrix_reindex_sum_comm K hy, (projection_inverse_identities K hy ch weighted_projectors_mul_inverse).2.2, det_one, inv_one, one_mul])
    ((congrArg _ (matrix_reindex_sum_comm K hX)).trans (projection_inverse_identities K hX ch weighted_projectors_mul_inverse).2.2) (eg.symm ▸ exists_homogeneous_of_bounded_polynomial K hy ch weighted_projectors_mul_inverse (hG.2 y hy).1) fun _ => rfl
  have exponent_table := twm_100
  rw [eg, matrix_hat_eq_pow_smul K hX] at exponent_table
  have d1 : (G y).det ≠ 0 := fun z => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s0)) d (by
    rw [← det_smul, ← exponent_table, det_mul]
    exact mul_eq_zero_of_right _ ((c.σ.map_det _).symm.trans (by rw [z, map_zero])))
  have c1 := hR (.id ℂ) 1 θ G _ 1 det_one number_field_generation_bounds_self ho' (fun q h => ⟨_, hQ q h⟩) 1 one_ne_zero y hy d1
  have c2 := hR c.σ c.h θ' G' S w tez_100 op ho (fun q h => ⟨_, (sp q h).2 Q hQ⟩) s s0 x hx d
  simp only [exists_bounded_conjugate_fields] at c1
  refine ⟨⟨c.σ, y, x, c.h * w, s, hy, hX, N.AnalyticDerivatives.matrix_condition_mul_1 c.ok.2.2.1 ⟨tez_100 ▸ isUnit_one, analytic_tensor_entry⟩, s0, ?_⟩, rfl, rfl, rfl,
    fun i => (h_le_2310 _ _ K.V (complex_differentiable_iff_antilinear_zero D K).1 _ _ _ _).2.2.2.1 (Set.range (fun j => (commutator_invariant_under_normalizer K k m θ G 1 j, commutator_invariant_under_normalizer K k m θ' G' w j)) ∪
      Set.range fun a : ℂ => (fun _ => a, fun _ => c.σ a)) ?_ (_, _) (.inl ⟨.inl i, rfl⟩), ?_, ?_⟩
  · have : D.exi_101 x * (c.h * w * (E D y * K.B.map star).map c.σ) = c.h * w * (E D y * K.B.map star).map c.σ := by
      rw [invariant_period_coefficient, matrix_reindex_sum_comm K hX, ← Matrix.mul_assoc (D.exi_101 x), (projection_inverse_identities K hX ch weighted_projectors_mul_inverse).1]
    rw [← (projection_inverse_identities K hy ch weighted_projectors_mul_inverse).2.1, Matrix.map_mul (L := E D y * K.B.map star), Matrix.mul_assoc (D.exi_101 x),
      ← Matrix.mul_assoc (c.h * w), ← Matrix.mul_assoc (D.exi_101 x), this]
  · rintro _ (⟨j, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨(c1 j).1, (c2 j).1, val exists_unique_adic_variable_lift tez_100 twm_100 j, fun z => ⟨_, eval_pair_mem_of_variables_mem (σ := c.σ) (fun a => Subring.subset_closure (.inr ⟨a, rfl⟩))
        (fun j => Subring.subset_closure (.inl ⟨j, rfl⟩)) (R z j), (c1 j).2 z, (c2 j).2 z⟩⟩
    · exact ⟨analyticAt_const, analyticAt_const, rfl, fun z => ⟨0, zero_mem _, .of_forall fun _ => by simp [exists_monic_division_degree_bound],
        .of_forall fun _ => by simp [exists_monic_division_degree_bound]⟩⟩
  · show c.h * w * (G y).map c.σ = s ^ (k * m) • (c.h * G' x)
    rw [mul_assoc, exponent_table, Matrix.mul_smul]
  · refine (mul_pow _ _ _).trans ((congrArg (s ^ k * ·) h_le_6298).trans ?_)
    simp only [← mul_pow, mul_comm s, inv_mul_cancel_right₀ s0]

end finite_scale_index.analytic_matrix_data.S
