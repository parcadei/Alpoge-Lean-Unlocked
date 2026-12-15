import P.ExistsIntegralCommutatorExpansion_M20025
import P.ExistsMapOfProjectiveRelations_M24186

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.IntegralFieldExtensions_4.A
open MvPolynomial Classical
open W (differential_anticommutes_with_action)
open indexed_polynomial_row (is_weight_form Sig_100 uniform_number_field_property_2)

theorem cont_diff_and_polynomial_of_linear_generators (f : Polynomial ℕ) : ∃ e : ℕ, ∀ X : ℝ, 2 ≤ X → Polynomial.aeval X f ≤ X ^ e := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro hp hq
    refine ⟨a + b + 1, fun X h => ?_⟩
    have := pow_le_pow_right₀ (one_le_two.trans h) (Nat.le_add_right a b)
    have := pow_le_pow_right₀ (one_le_two.trans h) (Nat.le_add_left b a)
    rw [map_add, pow_succ]
    nlinarith [ha X h, hb X h, pow_nonneg (zero_le_two.trans h) (a + b)]
  | monomial n a =>
    refine ⟨a + n, fun X h => ?_⟩
    rw [Polynomial.aeval_monomial, pow_add]
    exact mul_le_mul_of_nonneg_right ((show (a : ℝ) ≤ 2 ^ a by exact_mod_cast a.lt_two_pow_self.le).trans
      (pow_le_pow_left₀ zero_le_two h a)) (pow_nonneg (zero_le_two.trans h) n)
variable {S : DerivationEmbeddingInvariance} {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {M w k : ℕ} {y : complex_coordinate_condition D.n ℝ} {f g h : complex_coordinate_condition D.n ℝ → ℂ} {s : complex_coordinate_condition D.n ℝ → fin_succ_index D → ℂ}
  {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ} {x : fin_succ_index D → BoundedProductRing D M w} {δ : fin_succ_index D → Derivation ℂ (BoundedProductRing D M w) (BoundedProductRing D M w)}
theorem differential_index_le_dimension (D : IsHypersurfacePresentation) : differential_anticommutes_with_action D ≤ D.n := (Nat.div_le_self _ _).trans (Matrix.rank_le_width _)
theorem adjoin_generator_comparison {γ : matrix_transformation_group D.n} (g : γ ∈ D.norm_kronecker_eq_mul M) (u : arithmeticAction_1 γ y ∈ D.X) : y ∈ D.X := by
  have mul : ∀ (a b : matrix_transformation_group D.n) y, arithmeticAction_1 (a * b) y = arithmeticAction_1 a (arithmeticAction_1 b y) := fun a b y => by
    rw [arithmeticAction_1, arithmeticAction_1, arithmeticAction_1, Matrix.mulVec_mulVec]; exact congrArg (Matrix.mulVec · y) (Matrix.map_mul (f := Int.castRingHom ℝ))
  have one : ∀ y : complex_coordinate_condition D.n ℝ, arithmeticAction_1 1 y = y := fun y => by simp [arithmeticAction_1]
  have k : ∀ y, arithmeticAction_1 γ y ∈ D.X ↔ y ∈ D.X := by
    clear u
    induction g using Subgroup.closure_induction with
    | mem γ a => exact fun y => ⟨fun u => (a.1.2.ge u).elim fun z e => by
        rw [← one y, ← inv_mul_cancel γ, mul, ← e.2, ← mul, inv_mul_cancel, one]; exact e.1, fun u => a.1.2.le ⟨y, u, rfl⟩⟩
    | one => exact fun y => by rw [one]
    | mul a b _ _ p q => exact fun y => by rw [mul, p, q]
    | inv a _ p => exact fun y => by rw [← p, ← mul, mul_inv_cancel, one]
  exact (k y).1 u
theorem eval_eq_at_one (m : y ∈ D.X) (r : BoundedProductRing D M w) : fif_100 r y = eval_inv_action ⟨y, m⟩ 1 r := dif_pos m
theorem mixed_monomial_mul_vec (d : BoundedTranscendenceData s β h x δ) (y : D.X) : eval_inv_action y 1 ∘ x = s y := funext fun i => (congrFun (d i).1 _).trans (by simp [hat])
theorem exists_monic_polynomial_lift (d : BoundedTranscendenceData s β h x δ) (y : D.X) (P : MvPolynomial (fin_succ_index D) ℂ) : eval_inv_action y 1 (aeval x P) = eval (s y) P :=
  (comp_aeval_apply _ _ _).trans (congrArg (aeval · P) (mixed_monomial_mul_vec d y))
theorem valuation_exponent_congr (e : Set.EqOn f g D.X) (o : multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D f y k) : multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D g y k :=
  o.congr' (eventually_mem_nhdsWithin.mono e) Filter.EventuallyEq.rfl
theorem mk (l : Sig_100 D Γ M) (m : is_weight_form D Γ (w * k) f) : ∃ r ∈ invariant_forms_submodule M w Γ k, ∀ y : D.X, eval_inv_action y 1 r = f y :=
  ⟨⟨_, Algebra.subset_adjoin ⟨k, f, ⟨m.1, fun γ a => m.2 γ (l.2.2.1 a)⟩, rfl⟩⟩, Submodule.subset_span ⟨f, m, rfl⟩,
    fun y => (congrArg (· * f y) (one_pow k)).trans (one_mul _)⟩
theorem hom_100 {Ξ Y 𝔇} (c : ScaledLaurentMonomialData S D Γ M w Ξ Y s 𝔇 β h) : 0 < w ∧ w ≤ Y ∧ ((𝔇.totalDegree - 1 : ℕ) : ℝ) ≤ Y ∧
    (∀ μ, W.BoundedAlgebraicInteger Y (𝔇.coeff μ)) ∧ ∀ b ∈ Ξ, eval (s b) 𝔇 ≠ 0 := by
  obtain ⟨r, Δ, z, a, e, -, c⟩ := c.emb
  exact ⟨e.pos.2.2.2.1, (Nat.cast_le.2 ((Nat.le_add_right _ _).trans e.pos.2.2.2.2)).trans a,
    (Nat.cast_le.2 (Nat.sub_le _ _)).trans c.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1⟩

theorem valuation_lifting_of_independent_triple (integral_coordinate_specialization : dedekind_field_condition_19) (h_arg_3898 : multivariate_polynomial_degree_condition_1) (exists_uniform_witnesses : differential_valuation_polynomial_condition S) (h_arg_13458 : valuation_neighborhood_iff_arithmetic_action) (h_loc_7327 : polynomial_coordinate_descent S) (tan : dedekind_arithmetic_condition_68 S) : saturation_equivalence_for_tripotent_data S := fun n => by
  obtain ⟨⟨_, h_loc_7327⟩, _, tan⟩ := And.intro (h_loc_7327 n) (tan n)
  refine ⟨2 * n, fun D Γ M w Ξ Y s 𝔇 β h exi_145 c h_loc_24292 sub d ⟨m, U, x₀, d', sd, affine_lie_morphism_of_torsion_fixed, local_orbit_comparison⟩ k j => ?_⟩
  obtain ⟨x, δ, dl, weighted_product_pos_and_bound⟩ := exists_uniform_witnesses D Γ M w Ξ Y s 𝔇 β h c
  obtain ⟨tendsto_diagonal_of_uniform, sum_109⟩ := h_loc_7327 D Γ M w Ξ Y s 𝔇 β h x δ exi_145 c dl weighted_product_pos_and_bound
  obtain ⟨_, integral_coordinate_specialization⟩ := integral_coordinate_specialization (differential_anticommutes_with_action D)
  obtain ⟨-, tez_100, d1, -, nz⟩ := hom_100 c
  obtain ⟨lv, -, y2, variable_degree_and_coeff_le, -⟩ := c.norm_kronecker_eq_mul
  have exists_valuation_comparison_family := fun k r => ((h_arg_3898 D M w).2.2.2.2 Γ lv.2.2.2 k r).1
  have t1 : (1 : ℝ) ≤ k + j + 1 := le_add_of_nonneg_left (by positivity)
  have mixed_anticommutator_eq_scaled_delta : 1 ≤ Y ^ 2 := by nlinarith
  have one : ∀ i, ∃ (ρ : ℕ) (Λ : BoundedProductRing D M w →ₗ[ℂ] Fin ρ → ℂ), (ρ : ℝ) ≤ d' i * ((k + j + 1) * Y ^ 2) ^ differential_anticommutes_with_action D ∧ ∀ r ∈ invariant_forms_submodule M w Γ k,
      Λ r = 0 → ∀ y ∈ D.analytic_sequence_of_auxiliary_hypotheses (U i) (x₀ i), fif_100 (aeval x 𝔇) y ≠ 0 → multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D (fif_100 r) y j := fun i => by
    by_cases e : ∃ y ∈ D.analytic_sequence_of_auxiliary_hypotheses (U i) (x₀ i), fif_100 (aeval x 𝔇) y ≠ 0
    swap
    · exact ⟨0, 0, by rw [Nat.cast_zero]; positivity, fun _ _ _ y a b => absurd ⟨y, a, b⟩ e⟩
    obtain ⟨J, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := tan D Γ M w Ξ Y s 𝔇 β h x δ exi_145 c dl weighted_product_pos_and_bound _ _ (affine_lie_morphism_of_torsion_fixed i).1 e
    obtain ⟨𝔭, hp⟩ : ∃ 𝔭 : Ideal (BoundedProductRing D M w), ∀ r, r ∈ 𝔭 ↔ ∀ y ∈ D.analytic_sequence_of_auxiliary_hypotheses (U i) (x₀ i), fif_100 r y = 0 :=
      ⟨⨅ y : D.analytic_sequence_of_auxiliary_hypotheses (U i) (x₀ i), RingHom.ker (eval_inv_action ⟨y.1, y.2.1⟩ 1), fun r => Ideal.mem_iInf.trans
        ⟨fun a y b => (eval_eq_at_one b.1 r).trans (a ⟨y, b⟩), fun a y => (eval_eq_at_one y.2.1 r).symm.trans (a y y.2)⟩⟩
    obtain ⟨Λ, hΛ⟩ := integral_coordinate_specialization _ _ x δ 𝔇 _ weighted_product_pos_and_bound 𝔭 J (fun k => d' i * (w * k + 1) ^ D.dyadic_quadratic_valuation_bound (U i) (x₀ i)) (fun a b l => by dsimp only; gcongr)
      (fun k g a b c l => (hp _).2 (deriv_eq_sub_base_value k g a (fun y u => ⟨(hp _).1 b y u, fun l v => (hp _).1 (c l v) y u⟩) l))
      (fun k f a => ((affine_lie_morphism_of_torsion_fixed i).2.2 (w * k) (fun l => fif_100 (f l)) fun l => (exists_valuation_comparison_family _ _ (a l)).1).imp fun a b => ⟨b.1, (hp _).2 fun y u => by
        simpa only [eval_eq_at_one u.1, map_sum, map_smul, smul_eq_mul] using b.2 y u⟩) k j
    refine ⟨_, Λ, ?_, fun r a b y u v => (sum_109 r ⟨y, u.1⟩ j).1 ((((exists_map_of_projective_relations _).choose_spec _ _ x δ 𝔇 _ weighted_product_pos_and_bound).2.2.2 _ _ _ tendsto_diagonal_of_uniform _ k j r a).2
      (eval_eq_at_one u.1 _ ▸ v) fun l e => (eval_eq_at_one u.1 _).symm.trans ((hp _).1 (hΛ r a b l e) y u))⟩
    generalize 𝔇.totalDegree - 1 = e at d1
    have com_109 : (0 : ℝ) ≤ k := k.cast_nonneg
    have eventually_eq_of_equal_invariants : (0 : ℝ) ≤ j := j.cast_nonneg
    have a1 : (j : ℝ) ≤ (k + j + 1) * Y ^ 2 := by nlinarith
    have a2 : (w : ℝ) * (k + j * e) + 1 ≤ (k + j + 1) * Y ^ 2 := by
      nlinarith [mul_le_mul tez_100 (show (k : ℝ) + j * e ≤ (k + j) * Y by nlinarith) (by positivity) (by linarith)]
    push_cast
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le t1 mixed_anticommutator_eq_scaled_delta) derivation_coordinate_eq_sum)) (by positivity)
    rw [pow_add]; gcongr
  choose ρ Λ l1 exists_square_decomposition_of_quartic using one
  refine ⟨∑ i, ρ i, .pi fun t => .proj (finSigmaFinEquiv.symm t).2 ∘ₗ Λ (finSigmaFinEquiv.symm t).1, ?_, fun r a z b hb => ?_⟩
  · rw [Nat.cast_sum]
    refine (Finset.sum_le_sum fun i _ => l1 i).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, mul_pow, ← mul_assoc, pow_mul]
    have := (differential_index_le_dimension D).trans exi_145
    gcongr
  obtain ⟨i, γ, g, y, u, rfl⟩ := local_orbit_comparison b hb
  refine ((h_arg_13458 D).2.2 Γ lv.2.2.2 _ _ (exists_valuation_comparison_family _ _ a).1 γ g y u.1 j).2 (exists_square_decomposition_of_quartic i r a (funext fun t => ?_) y u fun e => nz _ (sub hb) ?_)
  · exact (finSigmaFinEquiv.symm.surjective.forall (p := fun u => Λ u.1 r u.2 = 0)).2 (congrFun z) ⟨i, t⟩
  · rw [← exists_monic_polynomial_lift dl ⟨_, variable_degree_and_coeff_le (sub hb)⟩, ← eval_eq_at_one, (exists_valuation_comparison_family _ _ (lift_aeval_aeval_mem_integer weighted_product_pos_and_bound weighted_product_pos_and_bound.exists_continuous_polynomial_divided_difference.1)).1.2 γ g y u.1, e, mul_zero]

set_option maxHeartbeats 1000000 in
theorem signed_permutation_count_le : polynomial_growth_condition_38 S := fun _ quotient_domain_of_ordered_iso intermediate_field_valuation_condition_holds_4 real_bound_of_theta_relations scaled_ratio_mem_valuation_subring h_arg_10532 h_arg_3898 exists_uniform_witnesses h_arg_13458 h_loc_7327 vanishing_of_monomial_relations span abs finite_condition_of_fiber_closure n => by
  choose c₂ intermediate_field_valuation_condition_holds_4 using intermediate_field_valuation_condition_holds_4
  obtain ⟨C₂, hC⟩ := ((Set.finite_le_nat n).image c₂).bddAbove
  obtain ⟨⟨_, h_loc_7327⟩, ⟨c₁, vanishing_of_monomial_relations⟩, ⟨_, span⟩, ⟨c₃, abs⟩, c₄, finite_condition_of_fiber_closure⟩ := And.intro (h_loc_7327 n) (And.intro (vanishing_of_monomial_relations n) (And.intro (span n)
    (And.intro (abs n) (finite_condition_of_fiber_closure n))))
  obtain ⟨c, hc⟩ := cont_diff_and_polynomial_of_linear_generators ((2 * (2 * .X + 2 * .X ^ c₁ + n ^ 2 * .X) ^ C₂ + 2 + (.X + 1) * .X) + .X * (.X * (2 * .X ^ c₄)) ^ n * .X ^ c₃ +
    .X * ((n + 1) * (.X ^ c₁ * .X ^ n ^ 2)))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at hc
  refine ⟨c, fun D Γ M w Ξ Y s 𝔇 β h exi_145 ch h_loc_24292 sub h_arg_11958 d Z R m k₀ hp norm_bound_operator_action lt => ?_⟩
  obtain ⟨x, δ, dl, weighted_product_pos_and_bound⟩ := exists_uniform_witnesses D Γ M w Ξ Y s 𝔇 β h ch
  obtain ⟨tendsto_diagonal_of_uniform, sum_109⟩ := h_loc_7327 D Γ M w Ξ Y s 𝔇 β h x δ exi_145 ch dl weighted_product_pos_and_bound
  obtain ⟨Δ, h_loc_13431, cl⟩ := vanishing_of_monomial_relations D Γ M w Ξ Y s 𝔇 β h x δ exi_145 ch dl weighted_product_pos_and_bound
  obtain ⟨q, q0, span⟩ := span D Γ M w Ξ Y s 𝔇 β h x δ exi_145 ch dl weighted_product_pos_and_bound
  replace abs := abs D Γ M w Ξ Y s 𝔇 β h exi_145 ch h_loc_24292 sub d norm_bound_operator_action
  obtain ⟨wei_121, tez_100, d1, hz, nz⟩ := hom_100 ch
  obtain ⟨lv, exists_uniform_length_of_degree_growth, y2, variable_degree_and_coeff_le, al⟩ := ch.norm_kronecker_eq_mul
  obtain ⟨x', δ', h_arg_7836, h_arg_5337⟩ := exists_uniform_witnesses D _ M w Ξ Y s 𝔇 β h ⟨ch.emb, ch.matrix_condition_of_graded_generators, ⟨lv.1, lv.2.1, lv.2.2.1.trans lv.2.2.2, le_rfl⟩, exists_uniform_length_of_degree_growth, y2, variable_degree_and_coeff_le, al⟩
  obtain rfl : x = x' := funext fun i => Subtype.ext ((dl i).1.trans (h_arg_7836 i).1.symm)
  generalize 𝔇.totalDegree - 1 = e at d1 weighted_product_pos_and_bound
  have exists_valuation_comparison_family := fun k r => ((h_arg_3898 D M w).2.2.2.2 Γ lv.2.2.2 k r).1
  have en := (differential_index_le_dimension D).trans exi_145
  have frame_residual : 0 ≤ Y := by linarith
  have mixed_anticommutator_eq_scaled_delta : 1 ≤ Y := by linarith
  have FreeGradedGenerators : (1 : ℝ) ≤ M := Nat.one_le_cast.2 lv.1
  have h_loc_21373 : ∀ b : D.X, b.1 ∈ Ξ → eval_inv_action b 1 (aeval x 𝔇) ≠ 0 := fun b a => exists_monic_polynomial_lift dl b 𝔇 ▸ nz _ a
  obtain ⟨Y₁, hY⟩ : ∃ Y₁, Y₁ = 2 * Y + 2 * Y ^ c₁ + n ^ 2 * Y := ⟨_, rfl⟩
  have AnalyticPolynomials_1 : Y ≤ Y₁ := by rw [hY, two_mul, add_assoc, add_assoc]; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨m', φ, κ, N, C, K, op⟩ := intermediate_field_valuation_condition_holds_4 (differential_anticommutes_with_action D) _ _ x δ 𝔇 e weighted_product_pos_and_bound Δ _ Y₁ cl (fun μ => ⟨(hz μ).1, fun τ => ((hz μ).2 τ).trans
    (Real.exp_le_exp.2 AnalyticPolynomials_1)⟩) (by
      have : Real.log (Δ * M ^ D.n ^ 2 : ℕ) ≤ Δ + n ^ 2 * Y := by
        obtain rfl | z := eq_or_ne Δ 0
        · simp; positivity
        rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (Nat.cast_ne_zero.2 z) (by positivity), Real.log_pow, Nat.cast_pow]
        exact add_le_add (Real.log_le_self Δ.cast_nonneg) (mul_le_mul (by gcongr) exists_uniform_length_of_degree_growth (Real.log_nonneg FreeGradedGenerators) (by positivity))
      linarith)
  have scaled_corrections_mem_valuation_subring : Y₁ ^ c₂ (differential_anticommutes_with_action D) ≤ Y₁ ^ C₂ := pow_le_pow_right₀ (mixed_anticommutator_eq_scaled_delta.trans AnalyticPolynomials_1) (hC ⟨_, en, rfl⟩)
  have P0 : 0 ≤ Y₁ ^ c₂ (differential_anticommutes_with_action D) := pow_nonneg (frame_residual.trans AnalyticPolynomials_1) _
  generalize Y₁ ^ c₂ (differential_anticommutes_with_action D) = P at op P0 scaled_corrections_mem_valuation_subring
  have evr_100 : 2 * P + 2 + (Y + 1) * Y ≤ Y ^ c := by
    refine le_trans ?_ (hc Y y2)
    rw [← hY, add_assoc (_ + _ + _)]
    exact le_add_of_le_of_nonneg (by linarith) (by positivity)
  obtain ⟨𝒯, h_arg_3353⟩ : ∃ 𝒯 : Finset (Finset (complex_coordinate_condition D.n ℝ)), ∀ T, T ∈ 𝒯 ↔ T ⊆ h_arg_11958 ∧ ∃ h_arg_3910 : Finset _, R ≤ h_arg_3910.card ∧ uniform_number_field_property_2 D Γ Z h_arg_3910 ∧
      ∀ b ∈ h_arg_3910, ∃ γ ∈ Γ, ∃ a ∈ T, a ∈ D.X ∧ b = arithmeticAction_1 γ a :=
    ⟨h_arg_11958.powerset.filter _, fun T => Finset.mem_filter.trans (and_congr_left' Finset.mem_powerset)⟩
  obtain ⟨C', real_bound_of_theta_relations⟩ := (real_bound_of_theta_relations (differential_anticommutes_with_action D)).choose_spec _ _ x δ 𝔇 e weighted_product_pos_and_bound m' φ κ N P C K _ _ _ (h_loc_24292.subtype (· ∈ D.X)) Y 𝒯.card op tendsto_diagonal_of_uniform P0 frame_residual
    fun b a => ⟨h_loc_21373 b (sub (Finset.mem_subtype.1 a)), mixed_monomial_mul_vec dl b ▸ hp _ (Finset.mem_subtype.1 a)⟩
  obtain ⟨C'', scaled_ratio_mem_valuation_subring⟩ := (scaled_ratio_mem_valuation_subring (differential_anticommutes_with_action D)).choose_spec _ _ x δ 𝔇 e weighted_product_pos_and_bound Ξ.card
  obtain ⟨t, ht⟩ := exists_nat_ge (C'' + C')
  obtain ⟨j₀, hj⟩ : ∃ j₀, j₀ = q * (t + k₀ + 1) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * (Z + 2) ^ c₄ * j₀ := ⟨_, rfl⟩
  have derivation_coordinate_eq_sum : t + k₀ + 1 ≤ j₀ := hj ▸ Nat.le_mul_of_pos_left _ q0
  have deriv_eq_sub_base_value : j₀ ≤ k := hk ▸ Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨ρ, Λ, h_loc_7310, hΛ⟩ := abs k (m * k)
  have lie_102 : (m + 1 + 1) * ρ < R * j₀ ^ differential_anticommutes_with_action D := by
    have mem_subfield_of_algebraic_sequence : 2 ≤ Y + Z + m := by linarith [(Z.cast_nonneg : (0 : ℝ) ≤ Z), (m.cast_nonneg : (0 : ℝ) ≤ m)]
    have triple_sub_one_mul_eq_zero : Y ≤ Y + Z + m ∧ (m + 1 + 1 : ℝ) ≤ Y + Z + m ∧ (Z + 2 : ℝ) ≤ Y + Z + m := by
      refine ⟨?_, ?_, ?_⟩ <;> linarith [(Z.cast_nonneg : (0 : ℝ) ≤ Z), (m.cast_nonneg : (0 : ℝ) ≤ m)]
    have u4 := hc _ mem_subfield_of_algebraic_sequence
    generalize Y + Z + m = U at mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero u4 lt
    have u0 : 0 < U := by linarith
    have shifted_commutator_sandwich_eq_zero : (k + (m * k : ℕ) + 1 : ℝ) ≤ U * (2 * U ^ c₄) * j₀ :=
      calc _ ≤ (m + 1 + 1) * (k : ℝ) := by push_cast; linarith [(Nat.one_le_cast.2 (by omega) : (1 : ℝ) ≤ k)]
        _ = (m + 1 + 1) * (2 * (Z + 2) ^ c₄) * (j₀ : ℝ) := by rw [hk]; push_cast; ring
        _ ≤ _ := by gcongr; exacts [triple_sub_one_mul_eq_zero.2.1, triple_sub_one_mul_eq_zero.2.2]
    have mul_106 : (U * (2 * U ^ c₄)) ^ differential_anticommutes_with_action D ≤ (U * (2 * U ^ c₄)) ^ n := pow_le_pow_right₀ (by
      nlinarith [one_le_pow₀ (show 1 ≤ U by linarith) (n := c₄)]) en
    have eventually_eq_of_equal_invariants : (0 : ℝ) < j₀ := Nat.cast_pos.2 (by omega)
    refine Nat.cast_lt (α := ℝ).1 ?_
    push_cast
    calc _ ≤ U * (d * (U * (2 * U ^ c₄) * j₀) ^ differential_anticommutes_with_action D * U ^ c₃) := mul_le_mul triple_sub_one_mul_eq_zero.2.1 (h_loc_7310.trans (by gcongr; exact triple_sub_one_mul_eq_zero.1))
          ρ.cast_nonneg u0.le
      _ = d * (U * (U * (2 * U ^ c₄)) ^ differential_anticommutes_with_action D * U ^ c₃) * j₀ ^ differential_anticommutes_with_action D := by ring
      _ ≤ d * U ^ c * j₀ ^ differential_anticommutes_with_action D := by
        gcongr
        exact le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) (by gcongr)) (by positivity)) u4
      _ < _ := by gcongr
  obtain ⟨E, hE⟩ : ∃ E : Finset (complex_coordinate_condition D.n ℝ) → Submodule ℂ (BoundedProductRing D M w), ∀ T r, r ∈ E T ↔ ∀ b : D.X, b.1 ∈ T → r ∈ compatible_derivation b (w * k) :=
    ⟨fun T => ⨅ (b : D.X) (_ : b.1 ∈ T), (compatible_derivation b (w * k)).restrictScalars ℂ, fun T r => by simp [Submodule.mem_iInf]⟩
  obtain ⟨F, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := real_bound_of_theta_relations k (m * k) (m + 1) ρ Λ (fun i => E (𝒯.equivFin.symm i)) m.succ_pos
    (span k (hk ▸ (hj ▸ dvd_mul_right q _).mul_left _)) (fun r a z b u => (sum_109 r b _).2 (hΛ r a z _ (Finset.mem_subtype.1 u))) fun i => by
      obtain ⟨-, h_arg_3910, a1, a2, a3⟩ := (h_arg_3353 _).1 (𝒯.equivFin.symm i).2
      obtain ⟨f, p1, p2⟩ := finite_condition_of_fiber_closure D Γ M Z h_arg_3910 exi_145 lv a2 j₀ (w * k) (le_trans (by
        rw [hk, mul_comm 2, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)) (Nat.le_mul_of_pos_left k wei_121))
      choose r r1 r2 using fun i => mk lv (p1 i)
      have li : LinearIndependent ℂ ((E (𝒯.equivFin.symm i)).mkQ ∘ r) := Fintype.linearIndependent_iff.2 fun a z =>
        congrFun (p2 a fun b hb => by
          obtain ⟨γ, g, b, u, v, rfl⟩ := a3 b hb
          have m := sum_mem fun i (_ : i ∈ Finset.univ) => (invariant_forms_submodule M w Γ k).smul_mem (a i) (r1 i)
          refine valuation_exponent_congr (fun y u => ?_) (((h_arg_13458 D).2.2 Γ lv.2.2.2 _ _ (exists_valuation_comparison_family _ _ m).1 γ g b v _).2 ((sum_109 _ ⟨b, v⟩ _).1
            ((hE _ _).1 ((Submodule.Quotient.mk_eq_zero _).1 (.trans ?_ z)) _ u)))
          · simp only [eval_eq_at_one u, map_sum, map_smul, smul_eq_mul, r2]
          · exact (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _))
      have le := Nat.succ_le_of_lt (lie_102.trans_le (Nat.mul_le_mul_right _ a1))
      refine ⟨r ∘ Fin.castLE le, fun i => r1 _, fun a z => funext (Fintype.linearIndependent_iff.1
        (li.comp _ (Fin.castLE_injective le)) a (.trans ?_ ((Submodule.Quotient.mk_eq_zero _).2 z)))⟩
      exact ((map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)).symm
  refine ⟨k, by omega, fif_100 F, (exists_valuation_comparison_family _ _ f1.1).1, fun b a => (sum_109 F ⟨b, variable_degree_and_coeff_le (sub a)⟩ _).1 (f2 _ (Finset.mem_subtype.2 a)),
    fun h_arg_3910 a1 a2 a3 => ?_, fun j T a1 a2 => ?_, fun ⟨y, u, v⟩ => ?_⟩
  · by_contra! o
    have bilinear_operation_bound : ∀ γ ∈ Γ, ∀ a, arithmeticAction_1 γ a ∈ D.X → a ∈ D.X := fun γ g a u => adjoin_generator_comparison (lv.2.2.2 g) u
    refine (𝒯.equivFin.symm.surjective.forall (p := fun T => F ∉ E T)).2 map_ring_bifiltration_exp_mul_exp ⟨h_arg_11958.filter fun a => ∃ γ ∈ Γ, arithmeticAction_1 γ a ∈ h_arg_3910, (h_arg_3353 _).2 ⟨Finset.filter_subset _ _,
      h_arg_3910, a2, a3, fun b hb => ?_⟩⟩ ((hE _ _).2 fun b hb => ?_)
    · obtain ⟨γ, g, a, u, rfl⟩ := a1 hb
      exact ⟨γ, g, a, Finset.mem_filter.2 ⟨u, γ, g, hb⟩, bilinear_operation_bound γ g a (a3 _ hb).1, rfl⟩
    · obtain ⟨γ, g, u⟩ := (Finset.mem_filter.1 hb).2
      exact (sum_109 F b _).2 (((h_arg_13458 D).2.2 Γ lv.2.2.2 _ _ (exists_valuation_comparison_family _ _ f1.1).1 γ g b b.2 _).1 (o _ u))
  · obtain ⟨G, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ := scaled_ratio_mem_valuation_subring _ _ _ (T.subtype (· ∈ D.X)) N P _ k F j tendsto_diagonal_of_uniform ((Finset.card_subtype _ _).trans_le
      ((Finset.card_filter_le _ _).trans (Finset.card_le_card a1))) op.pos.1 P0 f1 fun b a =>
        ⟨h_loc_21373 b (a1 (Finset.mem_subtype.1 a)), mt (sum_109 F b j).1 (a2 _ (Finset.mem_subtype.1 a))⟩
    have com_109 : (0 : ℝ) ≤ k := k.cast_nonneg
    have eventually_eq_of_equal_invariants : (0 : ℝ) ≤ j := j.cast_nonneg
    refine ⟨_, fif_100 G, by push_cast; nlinarith, (exists_valuation_comparison_family _ _ g1).1, ((quotient_domain_of_ordered_iso (differential_anticommutes_with_action D)).choose_spec _ _ x δ 𝔇 e weighted_product_pos_and_bound).1 _ _ G g2 (fun τ χ a =>
      (lift_compatibility_of_intertwining τ χ a).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity))) _ _ _ _ fun y u =>
      ⟨eval_inv_action ⟨y, u⟩ 1, (eval_eq_at_one u G).symm, mixed_monomial_mul_vec dl _⟩, fun b a => eval_eq_at_one (variable_degree_and_coeff_le (a1 a)) G ▸ level_subgroup_of_matrix_and_polynomial _ (Finset.mem_subtype.2 a),
      fun y u i o => (sum_109 G ⟨y, u⟩ i).1 (polynomial_bound_of_joint_filtration _ i ((sum_109 F ⟨y, u⟩ _).2 o))⟩
    rw [show ((k : ℝ) + (m * k : ℕ)) * (P + (e + 1) * Y) / (m + 1 : ℕ) = k * (P + (e + 1) * Y) by push_cast; field_simp; ring]
    have integer_matrix_certificate_spec : (t : ℝ) ≤ k := Nat.cast_le.2 (by omega)
    nlinarith [mul_le_mul_of_nonneg_left evr_100 (add_nonneg com_109 eventually_eq_of_equal_invariants), mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d1 frame_residual) com_109,
      mul_nonneg eventually_eq_of_equal_invariants P0, mul_nonneg eventually_eq_of_equal_invariants (mul_nonneg frame_residual frame_residual), mul_nonneg eventually_eq_of_equal_invariants frame_residual]
  obtain ⟨j, a1, Ψ, a2, a3, le_one_sub_inv_mul⟩ := (h_arg_10532 (differential_anticommutes_with_action D)).choose_spec _ _ x δ 𝔇 e weighted_product_pos_and_bound _ _ _
    ((Ξ.filter (multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D (fif_100 F) · k)).subtype (· ∈ D.X)) _ k F f1.1 tendsto_diagonal_of_uniform cl.1 (by omega) (fun z => v (by rw [eval_eq_at_one u, z, map_zero]))
    fun b a => (Finset.mem_filter.1 (Finset.mem_subtype.1 a)).imp (h_loc_21373 b) (sum_109 F b k).2
  obtain ⟨g1, g2⟩ := ((h_arg_3898 D M w).2.2.2.2 _ le_rfl j _).1 (lift_aeval_aeval_mem_integer h_arg_5337 a3)
  refine ⟨w * j, _, ?_, g1, by_contra fun z => a2 (alg_100 weighted_product_pos_and_bound (Subtype.ext (g2.trans (funext fun p => ?_)) |>.trans (map_zero _).symm)),
    fun b a o => (eval_eq_at_one (variable_degree_and_coeff_le a) _).trans (le_one_sub_inv_mul _ (Finset.mem_subtype.2 (Finset.mem_filter.2 ⟨a, o⟩)))⟩
  · have v1 : Y ≤ Y * M := le_mul_of_one_le_right frame_residual FreeGradedGenerators
    have v2 : M ≤ Y * M := le_mul_of_one_le_left (by linarith) mixed_anticommutator_eq_scaled_delta
    refine le_trans (le_add_of_nonneg_of_le (by positivity) ?_) (hc _ (y2.trans v1))
    push_cast
    refine mul_le_mul (tez_100.trans v1) ((Nat.cast_le.2 a1).trans ?_) j.cast_nonneg (by positivity)
    push_cast
    exact mul_le_mul (by gcongr) (mul_le_mul (h_loc_13431.trans (by gcongr)) ((pow_le_pow_left₀ (by positivity) v2 _).trans
      (pow_le_pow_right₀ (mixed_anticommutator_eq_scaled_delta.trans v1) (by gcongr))) (by positivity) (by positivity)) (by positivity) (by positivity)
  · exact mul_eq_zero_of_right _ (not_not.1 fun a => z ⟨_, p.1.2, a⟩)

end finite_scale_index.IntegralFieldExtensions_4.A
