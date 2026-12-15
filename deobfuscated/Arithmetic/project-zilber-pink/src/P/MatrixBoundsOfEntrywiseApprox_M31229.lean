import P.ExistsUniformValuationBoundOfIsAlgebra_M06671
import P.TrdegOfIndependentCoordinatePolynomial_M99357
import P.PolynomialRelationOfAnalyticBounds_M60696

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.lie_matrix_subgroup.Int_100
open Matrix Complex finite_scale_index.IsHypersurfacePresentation finite_scale_index.H Filter Topology Metric
open MvPolynomial (eval)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data ArithmeticHypotheses complex_set_radius_condition homogeneous_pullback_vanishing exists_invariant_of_bounded_degree hol_101 Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings GeneratedSublattice IsFractionFieldImage group_map_condition Isr_100 identity_mem_compatible exists_common_power_bound_of_two_le)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
variable {D : IsHypersurfacePresentation} {g : TranslatedThresholdFamily} {d e : Type} [Fintype d] [Fintype e]

structure FermionicVacuumRelations (c₀ : ℕ) (R : IntegralFieldRealization D g) (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)) (A : Set Γ) (a : HasComplexityBound g)
    (Y : ℝ) : Prop where
  two : 2 ≤ Y
  local_orbit_comparison : InvariantPrincipalOpenData h S Γ ∧ IsConnected S
  four : ∀ γ ∈ Γ, ∀ j, ConjugatePeriodLattice 4 (R.ρ j γ).1.1 1
  gen : Submonoid.closure A = ⊤
  base : a.projective_chart_valuation_estimate ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ ∀ t ∈ ball (0 : ℂ) a.R, ∃ p ∈ S, p.2.1 = a.β t
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, ArithmeticHypotheses SplitLieQuotient k a (a.aeval_preserves_congruence γ.1)
  eq : ∀ γ ∈ A, ∀ j, Eqv D (Real.exp Y) (R.pt j (a.β 0)) (arithmeticAction_1 (R.ρ j γ).1 (R.pt j (a.β 0)))
  pairing_bound_of_geometric_decay : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ N, D.BoundedCoefficientFamily (R.pt false (a.β (m / Q))) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀

theorem conjugate_action_intertwines (α γ : D.norm_kronecker_eq_mul 3) (y : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 (α * γ * α⁻¹).1 (arithmeticAction_1 α.1 y) = arithmeticAction_1 α.1 (arithmeticAction_1 γ.1 y) := by
  rw [Subgroup.coe_mul, Subgroup.coe_mul, matrix_mul_action_eq_comp_apply, matrix_mul_action_eq_comp_apply, Subgroup.coe_inv, inverse_action_action]
theorem algebraic_adjoin_of_dimension_gap (γ : D.norm_kronecker_eq_mul 3) : real_matrix_condition D.L D.y₀ γ.1 := (((L.canonical_heights D 3).1 γ.1).1 γ.2).1

def permutation_action_transfer (α : Bool → D.norm_kronecker_eq_mul 3) (R : IntegralFieldRealization D g) : IntegralFieldRealization D g where
  pt j v := arithmeticAction_1 (α j).1 (R.pt j v)
  ρ j := (MulAut.conj (α j)).toMonoidHom.comp (R.ρ j)
  mem j v h := ⟨matrix_action_mem_of_maps_le _ (R.mem j v h).1, fun γ => by rw [(R.mem j v h).2]; exact (conjugate_action_intertwines _ _ _).symm⟩
  ana_103 j := by
    obtain ⟨c⟩ := analytic_condition_of_graded_generators D
    obtain ⟨F, -, hF⟩ := holds_after_finite_extension.AnalyticMap_3.left c
    refine AnalyticOnNhd.congr g.op (fun v h => (holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials c.B.mulVecLin _).comp ((c.integral_of_derivation_valuation_bounds _ (algebraic_adjoin_of_dimension_gap (α j)) _
      (c.bij.2 _ (R.mem j v h).1).1).comp_of_eq ((holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials F _).comp (R.ana_103 j v h)) (hF _ (R.mem j v h).1))) fun v h => ?_
    simp only [Function.comp_apply, hF _ (R.mem j v h).1, (c.bij.2 _ (R.mem j v h).1).2.1]
    exact (c.bij.2 _ (matrix_action_mem_of_maps_le _ (R.mem j v h).1)).2.2

theorem exists_matrix_difference_multiple {n : ℕ} {x : transform_compatible n ℤ} : ConjugatePeriodLattice 4 x 1 ↔ ∃ z : transform_compatible n ℤ, x = 1 + 4 • z := by
  refine ⟨fun h => ?_, fun ⟨z, e⟩ i j => ⟨z i j, by rw [e, add_sub_cancel_left]; simp⟩⟩
  choose z hz using h
  exact ⟨of z, eq_add_of_sub_eq' (Matrix.ext fun a b => by rw [hz]; simp)⟩

variable {U : RootCorootAxioms D.n} {y : complex_coordinate_condition D.n ℝ} {Y : ℝ}
theorem lie_compatible_arithmetic_action (γ : D.norm_kronecker_eq_mul 3) (h : D.lie_subspace_compatible U y) : D.lie_subspace_compatible (U.map (inv_height_bound_iff_mul_mem γ.1).mulVecLin) (arithmeticAction_1 γ.1 y) ∧
    D.subobject_of_weighted_submodule (arithmeticAction_1 γ.1 y) = (D.subobject_of_weighted_submodule y).map (inv_height_bound_iff_mul_mem γ.1).mulVecLin ∧ (D.ultrafilter_bounded U y → D.ultrafilter_bounded (U.map (inv_height_bound_iff_mul_mem γ.1).mulVecLin) (arithmeticAction_1 γ.1 y)) := by
  have := L.group_module_condition_2 D D _ U y ((L.canonical_heights D 3).2 _ (algebraic_adjoin_of_dimension_gap γ)) h
  rw [local_approximation_bound.action_matrix_mul_vec] at this
  exact ⟨this.1, this.2.2.2⟩
theorem arithmetic_image_analytic_locus (γ : D.norm_kronecker_eq_mul 3) (h : root_coordinate_condition D U y) : root_coordinate_condition D (U.map (inv_height_bound_iff_mul_mem γ.1).mulVecLin) (arithmeticAction_1 γ.1 y) := by
  obtain ⟨a, b, -⟩ := lie_compatible_arithmetic_action γ (L.lie_compatible_of_small_range h.1)
  refine ⟨⟨a.1, a.2.1, local_approximation_bound.mem_residue_set_map h.1.2.2⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
  exact b ▸ ⟨_, h.2 x hx x' hx', L.SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (L.mul_ad_eq_ad_mul (algebraic_adjoin_of_dimension_gap γ)) x x'⟩
theorem projective_field_condition_action (γ : D.norm_kronecker_eq_mul 3) : projective_point_field_condition D y Y → projective_point_field_condition D (arithmeticAction_1 γ.1 y) Y := fun ⟨U, X, h1, h2, h3, h4, h5⟩ =>
  let ⟨_, b, c⟩ := lie_compatible_arithmetic_action γ h2.1
  ⟨_, X, fun e => h1 ((Submodule.eq_bot_iff _).2 fun x hx => by
    have := congrArg (L.exists_congruent_lift_of_small_coordinates ℚ γ.1⁻¹ *ᵥ ·) (show L.exists_congruent_lift_of_small_coordinates ℚ γ.1 *ᵥ x = 0 from (Submodule.eq_bot_iff _).1 e _ ⟨x, hx, rfl⟩)
    simpa only [mulVec_mulVec, (L.lift_mul_inv_and_inv_mul γ.1).2, one_mulVec, mulVec_zero] using this), c h2, b ▸ Submodule.map_mono h3,
    local_approximation_bound.matrix_condition_map (algebraic_adjoin_of_dimension_gap γ) h4, h5⟩

variable {c₀ : ℕ} {R : IntegralFieldRealization D g} {h : MvPolynomial d ℂ} {S : Set (conjugate_point_condition g d e)} {Γ : Subgroup (GermExpressionBound g)} {A : Set Γ} {a : HasComplexityBound g}
theorem FermionicVacuumRelations.aeval_preserves_congruence (P : FermionicVacuumRelations c₀ R h S Γ A a Y) (α : Bool → D.norm_kronecker_eq_mul 3) : FermionicVacuumRelations c₀ (permutation_action_transfer α R) h S Γ A a Y :=
  ⟨P.two, P.local_orbit_comparison, fun γ m j => (exists_matrix_difference_multiple.1 (P.four γ m j)).elim fun z e => exists_matrix_difference_multiple.2 ⟨(α j).1.1 * z * (α j).1⁻¹.1,
      (congrArg ((α j).1.1 * · * (α j).1⁻¹.1) e).trans (by
        simp only [mul_add, add_mul, mul_one, Units.mul_inv, mul_smul_comm, smul_mul_assoc])⟩,
    P.gen, P.base, P.ch, fun γ m j => (congrArg (Eqv D _ _) (conjugate_action_intertwines _ _ _)).mpr (arithmetic_action_preserves_equiv_1 (α j) (P.eq γ m j)),
    fun m Q a1 a2 a3 => (P.pairing_bound_of_geometric_decay m Q a1 a2 a3).imp fun _ ⟨⟨_, evr_100, blm_100, def_100⟩, par_102⟩ =>
      ⟨⟨_, (arithmetic_image_analytic_locus (α false) ⟨evr_100, blm_100⟩).1, (arithmetic_image_analytic_locus (α false) ⟨evr_100, blm_100⟩).2, local_approximation_bound.matrix_condition_map (algebraic_adjoin_of_dimension_gap _) def_100⟩, par_102⟩⟩
theorem point_section_mem_span (c : InvariantPrincipalOpenData h S Γ) {p : conjugate_point_condition g d e} (m : p ∈ S) : (R.pt · p.2.1) ∈ exists_prime_support_log_norm_le R S :=
  ⟨subset_closure ⟨p, m, rfl⟩, fun j => (R.mem j _ (analytic_condition_of_invariant_open c p m)).1⟩
theorem FermionicVacuumRelations.g_of_lefschetz_and_symmetric_operators (P : FermionicVacuumRelations c₀ R h S Γ A a Y) (pro_100 : even_theta_parameter_criterion) : PairedRepresentationBounds c₀ R Γ (exists_prime_support_log_norm_le R S) A a Y :=
  ⟨P.two, pro_100 D g R d e h S Γ P.local_orbit_comparison.1 P.local_orbit_comparison.2 P.four, P.gen, ⟨P.base.1, P.base.2.1, P.base.2.2.1, fun t m =>
    let ⟨_, a, b⟩ := P.base.2.2.2 t m; b ▸ point_section_mem_span P.local_orbit_comparison.1 a⟩, P.ch, P.pairing_bound_of_geometric_decay⟩

theorem mab_100 (c : InvariantPrincipalOpenData h S Γ) {b : d → ℂ} (hb : eval b h ≠ 0) : ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
    ∃ (q' : EquivariantFiltrationFamily g e) (a : HasComplexityBound g), (b, q') ∈ S ∧ a.projective_chart_valuation_estimate ∧ a.β a.c = q'.1 ∧ ∃ t ∈ closedBall a.c (a.R / 2), a.β t = q.1 := by
  obtain ⟨r, hr, h1⟩ := principal_open_analytic_bound c (analytic_condition_of_invariant_open c) hb
  refine ⟨r / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨σ, han, combine_arithmetic_bounds, e0⟩ := h1 _ hq (ball_subset_ball (by linarith) hw)
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < r / 2 := by simpa [dist_eq_norm] using hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  exact ⟨σ b, ⟨0, 2, fun t => (σ (b + t • (w - b))).1⟩, combine_arithmetic_bounds b (mem_ball_self hr), ⟨two_pos, analytic_on_nhd_fst (han.comp
    (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl), fun t ht => analytic_condition_of_invariant_open c _ (combine_arithmetic_bounds _ (hl t ht))⟩,
    by simp, 1, by simp, by simpa using congrArg Prod.fst e0⟩

theorem exists_binomial_remainder {x V : ℝ} {n : ℕ} (x0 : 0 ≤ x) (h : n * x ≤ V) : (x + 1) ^ n ≤ Real.exp V :=
  (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) n).trans (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 h)

def analytic_regular_condition : Prop := ∀ (D : IsHypersurfacePresentation) (c₀ : ℕ), ∃ c : ℕ, ∀ (g : TranslatedThresholdFamily) (R : IntegralFieldRealization D g) (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (conjugate_point_condition g (Option d) e)) (Γ : Subgroup (GermExpressionBound g)), 2 ≤ X → Pol_100 X h →
  MvPolynomial.X none ∣ h → InvariantPrincipalOpenData (complexify_polynomial_1 h) S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, ConjugatePeriodLattice 4 (R.ρ j γ).1.1 1) → bounded_orbit_condition X S Γ →
  conjugate_point_bound R c₀ X S → ∃ r y n β eve_101 T A a, PairedOrbitFiltration R (complexify_polynomial_1 h) S Γ X r y n β eve_101 T ∧ FermionicVacuumRelations c₀ R (complexify_polynomial_1 h) S Γ A a (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : D.norm_kronecker_eq_mul 3, ‖arithmeticAction_1 α.1 (R.pt false (a.β 0))‖ ≤ Real.exp (X ^ c)) ∧
    ∀ i j, Eqv D (Real.exp (X ^ c)) (R.pt j (a.β 0)) (arithmeticAction_1 (R.ρ j (T i)).1 (R.pt j (a.β 0))) ∧
      ∀ b, TwoPointTestFunction D (fun u => R.pt j (β i u).1) b → Eqv D (Real.exp (X ^ c)) (R.pt j (a.β 0)) b

theorem polynomial_relation_of_analytic_bounds (differential_extension_condition_holds : holds_after_finite_extension.differential_extension_condition_2) (bp : SiegelGeometry.weighted_degree_sequence_condition.analytic_derivative_condition_6) (ind : SiegelGeometry.weighted_degree_sequence_condition.analytic_differentiability_condition_3) (us : local_valuation_condition_5) (polynomial_identity_holds_1 : bounded_orbit_chart_condition) (exists_integral_commutator_expansion : minor_function_space) (constant_prod_pow_pred_eq_one : analytic_derivative_hypothesis_2) (ch : analytic_matrix_condition_17) : analytic_regular_condition := by
  classical
  intro D c₀
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := polynomial_identity_holds_1
  obtain ⟨c₂, ch⟩ := ch D
  obtain ⟨c₃, hf⟩ := mat_110 us D
  obtain ⟨c₄, constant_prod_pow_pred_eq_one⟩ := constant_prod_pow_pred_eq_one D
  obtain ⟨c, hc⟩ := exists_common_power_bound_of_two_le c₁ (c₂ * (C + 1) + c₃ + 2 * c₄ + C) c₀
  refine ⟨c, fun g R d e _ _ X h S Γ hX log_height_le_of_size_bound hz hS hcon h4 hO hA => ?_⟩
  have hH := analytic_condition_of_invariant_open hS
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := hc X hX
  obtain ⟨r, ε, a, o, Δ, hr, hε, eva_108, hD, ho, hfin, hnon, hcard, hsep, log_height_rat_cast_le_1⟩ :=
    bp d h X hX log_height_le_of_size_bound (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := eva_108 a (mem_ball_self hε) I identity_mem_compatible
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_le_6454 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, h_loc_2816, hc0, hR, hk, h_loc_17868, hgen, hrep⟩ := short _ _ e _ Δ S Γ _ o _ (X ^ (c₁ + 1)) hS hcon.isPreconnected hD ho
    hfin hnon hsep (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_le_6454))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (differential_extension_condition_holds _ _ e _ S Γ hS hcon.nonempty _ hb)
  have h_le_5584 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  obtain ⟨V, n1, h_loc_19596, hV2, hV4, h_le_924⟩ : ∃ V, 3 * V ≤ X ^ c ∧ (k : ℝ) ≤ V ∧ c₂ * ((k : ℝ) + 1) + c₃ ≤ V ∧ c₄ * (X + 1) ≤ V ∧
      X + X ^ c₁ ≤ V := by
    refine ⟨_, n1, ?_⟩
    generalize (X ^ (c₁ + 1)) ^ 3 = Z at h_le_5584 hk
    have z : 1 ≤ Z := by linarith
    have a1 : c₂ * ((k : ℝ) + 1) ≤ c₂ * ((C + 1) * Z) := mul_le_mul_of_nonneg_left (by linarith) c₂.cast_nonneg
    have a2 : (c₃ : ℝ) ≤ c₃ * Z := le_mul_of_one_le_right c₃.cast_nonneg z
    have a3 : c₄ * (X + 1) ≤ c₄ * (2 * Z) := mul_le_mul_of_nonneg_left (by linarith) c₄.cast_nonneg
    have p1 : 0 ≤ c₂ * ((C + 1) * Z) := by positivity
    have p2 : 0 ≤ c₃ * Z := by positivity
    have projection_eq_of_bracket_eq_zero : 0 ≤ c₄ * (2 * Z) := by positivity
    have transpose_mul_form_eq_form_mul : 0 ≤ C * Z := by positivity
    push_cast
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  generalize X ^ c = W at n1 power_growth_estimate_of_le_pow ⊢
  have hV0 := (Real.exp_pos V).le
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h_le_5871 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have prime_measure_eq_4 : (2 : ℝ) ^ (c₂ * (k + 1)) * 2 ^ c₃ ≤ Real.exp V := by
    rw [← pow_add, ← one_add_one_eq_two]; exact exists_binomial_remainder zero_le_one (by push_cast; linarith)
  have hm : ∀ p ∈ S, ∀ j, R.pt j p.2.1 ∈ D.X := fun p hp j => (R.mem j _ (hH p hp)).1
  have hact : ∀ p ∈ S, ∀ γ j, R.pt j (act_on_analytic_coordinates γ p.2.1) = arithmeticAction_1 (R.ρ j γ).1 (R.pt j p.2.1) := fun p hp γ j => (R.mem j _ (hH p hp)).2 γ
  have hch : ∀ a', ArithmeticHypotheses SplitLieQuotient k a₀ a' → ∀ j, Eqv D (2 ^ (c₂ * (k + 1))) (R.pt j (a₀.β 0)) (R.pt j (a'.β a'.c)) := fun a' s j =>
    hc0 ▸ ((ch g R k a₀ h_loc_2816).1 a' s).2 _ (mem_closedBall_self (half_pos ((ch g R k a₀ h_loc_2816).1 a' s).1.1).le) j
  obtain ⟨h_loc_13854, h₀⟩ := h_loc_17868 0 (mem_ball_self h_loc_2816.1)
  obtain ⟨ε', hε', h_loc_19040⟩ := mab_100 hS hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have h_loc_11986 := eva_108 y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : difference_eq_sum_self_pairings r y I ∈ ball (difference_eq_sum_self_pairings r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨h_le_2507, h_loc_19016⟩ := exists_integral_commutator_expansion _ d e _ S Γ X r y hS hO h_loc_11986
  obtain ⟨T₀, hT₀, hTS, h_loc_20086⟩ := hO (difference_eq_sum_self_pairings r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, PolynomialIdentityWitness S r y β ∧ β I = exists_rational_matrix_polynomials γ (T₀.equivFin.symm i).1 ∧
      ∀ j, Eqv D (Real.exp V) (R.pt j (a₀.β 0)) (R.pt j (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', a'', hq', evr_100, blm_100, t, def_100, par_102⟩ := h_loc_19040 _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_le_2507 I identity_mem_compatible _ (hS.der_100 γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, fun j => ?_⟩
    have e2 := hch a' hst j
    have finite_prime_condition_of_max_valuation_diff := arithmetic_action_preserves_equiv_1 (R.ρ j γ) (hf g R a'' evr_100 t def_100 j)
    rw [blm_100, par_102, ← hact _ hq', ← hact _ hq, ← e0] at finite_prime_condition_of_max_valuation_diff
    rw [e1]
    exact eqv_mono (hm _ h₀ j) (hm _ (hS.der_100 γ hγ _ hq) j) prime_measure_eq_4 (equiv_trans_1 (by positivity) (by positivity) e2 finite_prime_condition_of_max_valuation_diff)
  choose β γ hγ hβ h_mem_2042 h_loc_3863 using h1
  have h2 := fun i => (h_loc_19016 _ (hβ i)).2
  choose eve_101 T hT hp0 hpX hper using h2
  have hM := fun i j => constant_prod_pow_pred_eq_one (eve_101 i) (fun u => R.pt j (β i u).1) (R.ρ j (T i)) (fun u hu => hm _ ((hβ i).2 u hu) j)
    ((R.ana_103 j).comp (analytic_on_nhd_fst (hβ i).1) fun u hu => hH _ ((hβ i).2 u hu)) (hp0 i) (h4 _ (hT i) j) fun u hu => by
      beta_reduce
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) (T i) j
  have hs₀ : ∀ j, R.pt j (a₀.β 0) ∈ D.X := hm _ h₀
  refine ⟨r, y, T₀.card, β, eve_101, fun i => ⟨T i, hT i⟩, _, a₀,
    ⟨hind, hr, h_loc_11986, hT₀, hβ, fun β' hβ' => ?_, h_le_2507, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => (hM i j).1, fun i j => (hM i j).2.1, fun i j => (hM i j).2.2.1⟩,
    ⟨by linarith, ⟨hS, hcon⟩, h4, hgen, ⟨h_loc_2816, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, fun t ht =>
      (h_loc_17868 t ht).elim fun _ h => ⟨_, h, rfl⟩⟩, ⟨k, by linarith, fun δ hδ => hδ⟩, fun δ hδ j => ?_, fun m Q hQ h_loc_17958 hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I identity_mem_compatible
    obtain ⟨δ, hδ, hmem⟩ := h_loc_20086 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (h_loc_19016 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [h_mem_2042, Equiv.symm_apply_apply, ← action_mul_apply_of_mem_weight_submonoid _ _ _ (hH _ hq), inverse_matrix_transform_cancel _ _ (hH _ hq)]
  · have e2 : Eqv D _ _ (R.pt j (act_on_analytic_coordinates δ.1 (a₀.β a₀.c))) := hch _ hδ j
    rw [hc0, hact _ h₀] at e2
    exact eqv_mono (hs₀ j) (matrix_action_mem_of_maps_le _ (hs₀ j)) ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)).trans
      (prime_measure_eq_4.trans (Real.exp_le_exp.2 (by linarith)))) e2
  · obtain ⟨ξ, hξ⟩ := h_loc_17868 ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨N, a1, a3⟩ := (hA _ (by linarith) _ hξ (log_height_rat_cast_le_1 m Q hQ h_loc_17958)).1
    exact ⟨N, a1, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := log_height_rat_cast_le_1 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, m, hα⟩ := (hA _ hx0 _ h₀ this).2
    exact ⟨⟨α, m⟩, hα.trans (Real.exp_le_exp.2 power_growth_estimate_of_le_pow)⟩
  · have h_mem_2399 := hm _ ((hβ i).2 I identity_mem_compatible) j
    have hp : ((eve_101 i : ℝ) + 2) ^ c₄ ≤ Real.exp V := by
      rw [← one_add_one_eq_two, ← add_assoc]
      exact exists_binomial_remainder (by positivity) ((mul_le_mul_of_nonneg_left (by linarith [hpX i]) c₄.cast_nonneg).trans hV4)
    exact ⟨eqv_mono (hs₀ j) (matrix_action_mem_of_maps_le _ (hs₀ j)) hVW (equiv_trans_1 (by positivity) hV0 (equiv_trans_1 hV0 hV0 (h_loc_3863 i j) (eqv_mono h_mem_2399
      (matrix_action_mem_of_maps_le _ h_mem_2399) hp (hM i j).2.2.2.1)) (arithmetic_action_preserves_equiv_1 _ (is_symm_smul_single_zero (h_loc_3863 i j)))), fun b hb => eqv_mono (hs₀ j) hb.1 h_le_5871
      (equiv_trans_1 hV0 hV0 (h_loc_3863 i j) (eqv_mono h_mem_2399 hb.1 hp ((hM i j).2.2.2.2 b hb)))⟩

end finite_scale_index.lie_matrix_subgroup.Int_100
