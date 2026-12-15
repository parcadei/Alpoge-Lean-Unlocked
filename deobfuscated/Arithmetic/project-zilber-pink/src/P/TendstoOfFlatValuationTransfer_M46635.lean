import P.PadicComplexValuation_M73946
import P.PrimeConditionOfHeightBounds_M16110

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.lie_matrix_subgroup.LocalArithmetic
open Matrix Complex finite_scale_index.IsHypersurfacePresentation finite_scale_index.H Filter Topology Metric finite_scale_index.lie_matrix_subgroup.Int_100
open MvPolynomial (eval)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data ArithmeticHypotheses complex_set_radius_condition homogeneous_pullback_vanishing exists_invariant_of_bounded_degree hol_101 Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings GeneratedSublattice IsFractionFieldImage group_map_condition Isr_100 exists_uniform_exponential_scale)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
open SiegelGeometry.weighted_degree_sequence_condition.G (fraction_field_image_mono_2 two_le_exp_of_two_le)
open ArithmeticMatrix (hypersurface_transform_relation)

theorem uniform_polynomial_criterion_mono_1 {W W' : ℝ} {p p' : ℕ → Prop} (l : W ≤ W') (h : ∀ l, l.Prime → p l → p' l) : uniform_polynomial_criterion W p → uniform_polynomial_criterion W' p' :=
  fun ⟨N, a, b, c⟩ => ⟨N, a, b.trans (Real.exp_le_exp.2 l), fun l x y => h l x (c l x y)⟩
theorem uniform_polynomial_criterion_restrict {W : ℝ} {p : ℕ → Prop} (k : ℕ) : uniform_polynomial_criterion W p → uniform_polynomial_criterion (W + k * k) fun l => k < l ∧ p l := fun ⟨N, a, b, c⟩ =>
  ⟨N * k.factorial, Nat.mul_pos a k.factorial_pos, by
    rw [Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
    exact mul_le_mul b (le_trans (by exact_mod_cast k.factorial_le_pow) (pow_le_pow_left₀ k.cast_nonneg
      (by linarith [Real.add_one_le_exp (k : ℝ)]) k)) (by positivity) (by positivity),
    fun l x y => ⟨not_le.1 fun z => y ((x.dvd_factorial.2 z).mul_left _), c l x fun z => y (z.mul_right _)⟩⟩
theorem action_trivial_of_fixes_torsion {n l m : ℕ} {G : Type} [Group G] {C : Set (transform_compatible n ℤ)} {w} (c : w ∈ C) (o : G → transform_compatible n ℤ) {P : transform_compatible n ℤ → Prop}
    (h : (∀ γ, Commute (pow_100 l (o γ)) (pow_100 l w)) → l ∣ m) (k : ∀ u, ((∀ γ, Commute (pow_100 l (o γ)) (pow_100 l u)) → l ∣ m) → P u) : TorsionActionCompatibility C l P := by
  by_cases d : l ∣ m
  · exact .inl fun u => k u fun _ => d
  · exact .inr ⟨⨅ γ, LinearMap.eqLocus (LinearMap.mulLeft _ (pow_100 l (o γ))) (LinearMap.mulRight _ (pow_100 l (o γ))),
      ⟨w, c, fun z => d (h ((Submodule.mem_iInf _).1 z))⟩, fun u z => k u fun a => absurd ((Submodule.mem_iInf _).2 a) z⟩

theorem tendsto_of_flat_valuation_transfer (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds) (valuation_aeval_eq_one_map : analytic_differential_hypothesis_2) (pro_100 : even_theta_parameter_criterion) (gp : prime_power_residue_ring) (frobenius_semilinear_generation : polynomial_relation_condition_16) (prime_condition_of_height_bounds : commuting_primes_common_multiple_bound) (adjoin_image_eq_top_of_base_change : uniform_transform_bound_3) (D : IsHypersurfacePresentation) (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (g : TranslatedThresholdFamily) (R : IntegralFieldRealization D g) (d e : Type) [Fintype d] [Fintype e] h (S : Set (conjugate_point_condition g d e)) Γ A a Y, FermionicVacuumRelations c₀ R h S Γ A a Y →
    ‖R.pt false (a.β 0)‖ ≤ Real.exp Y → ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ), root_coordinate_condition D U (R.pt false s.2.1) → D.HomogeneousMetricData U N v →
    ¬ projective_point_field_condition D (R.pt false s.2.1) (Y ^ c) →
    (∀ b, (fun _ => b) ∈ exists_prime_support_log_norm_le R S → (∀ j, Eqv D (Real.exp Y) (R.pt j (a.β 0)) b) → R.pt true s.2.1 ≠ R.pt false s.2.1 →
      uniform_polynomial_criterion ((Y + K) ^ c) fun l => TorsionActionCompatibility {w | hypersurface_transform_relation D (R.pt false s.2.1) v w} l fun w => ∀ v', IsFractionFieldImage K c fun γ : Γ =>
        pow_100 l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1 * pow_100 l w = v' * pow_100 l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) ∧
    ∀ T : Γ, Eqv D (Real.exp Y) (R.pt false (a.β 0)) (arithmeticAction_1 (R.ρ false T).1 (R.pt false (a.β 0))) → R.ρ false T ≠ 1 →
      uniform_polynomial_criterion ((Y + K) ^ c) fun l => TorsionActionCompatibility {w | hypersurface_transform_relation D (R.pt false s.2.1) v w} l fun w =>
        IsFractionFieldImage K c fun γ : Γ => Commute (pow_100 l (R.ρ false (γ * T * γ⁻¹)).1.1) (pow_100 l w) := by
  obtain ⟨c₁, valuation_aeval_eq_one_map⟩ := valuation_aeval_eq_one_map D
  obtain ⟨c₂, prime_condition_of_height_bounds⟩ := prime_condition_of_height_bounds D
  obtain ⟨c₃, fin⟩ := fin frobenius_semilinear_generation gp D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂
  obtain ⟨c₄, en⟩ := homogeneous_metric_of_coordinates polynomial_continuity_2 lie_normalizer_reduction_1 eval_eq_zero_of_mapped_theta_vanishing D
  obtain ⟨h_loc_8047, adjoin_image_eq_top_of_base_change⟩ := adjoin_image_eq_top_of_base_change D c₀
  refine ⟨c₃ + (h_loc_8047 + 1) * c₄, fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp cont_diff_at_smul_fderiv_apply => ?_⟩
  have G := P.g_of_lefschetz_and_symmetric_operators pro_100
  have hY := P.two
  have ms := point_section_mem_span (R := R) P.local_orbit_comparison.1 hs
  have not_countable_image_ball : ¬ ValuationPullbackBounds (exists_prime_support_log_norm_le R S) v (R.pt false s.2.1) := fun k => by
    obtain ⟨τ, hτ, U', N', h1, h2, h3, h4⟩ := adjoin_image_eq_top_of_base_change g R Γ _ A a Y G hb
    refine cont_diff_at_smul_fderiv_apply (projective_point_field_condition_mono_1 ?_ (en _ _ (hY.trans (translated_subobject_le hY h_loc_8047)) _ ms τ hτ U N v U' N' ha hp k h1 h2
      (h3.trans (pow_le_pow_right₀ (by linarith) h_loc_8047.le_succ)) (h4 _ ms)))
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)
  have e0 := two_le_exp_of_two_le hY
  have l1 := translated_subobject_le e0 c₁
  have exists_square_decomposition_of_quartic := l1.trans (translated_subobject_le (e0.trans l1) c₁)
  have exi_119 := exists_square_decomposition_of_quartic.trans (translated_subobject_le (e0.trans exists_square_decomposition_of_quartic) c₁)
  have m0 : ∀ j, R.pt j (a.β 0) ∈ D.X := (G.base.2.2.2 0 (mem_ball_self G.base.1.1)).2
  have sz := fun y m y' m' (q : Eqv D (Real.exp Y) y y') B (l : Real.exp Y ≤ B) =>
    ((((valuation_aeval_eq_one_map y m).2 y' m').2 _ q).2 B (e0.trans l) l)
  have up : ∀ {B : ℝ}, Real.exp Y ≤ B → B ^ c₁ ≤ B ^ (c₁ + 1) := fun l => pow_le_pow_right₀ (by linarith) c₁.le_succ
  have norm_sq_mul_pow_le_sum_of_squares := fun j (γ : D.norm_kronecker_eq_mul 3) q n => ((sz _ (m0 j) _ (matrix_action_mem_of_maps_le γ (m0 j)) q _ exists_square_decomposition_of_quartic n).2 _ γ.2 rfl).imp (representation_row_bound · (up exists_square_decomposition_of_quartic))
    (representation_row_bound · (up exists_square_decomposition_of_quartic))
  have s0 : HomogeneousMonomialCircuit (commute_or_bounded_common_multiple R Γ false) A _ := fun γ m => norm_sq_mul_pow_le_sum_of_squares false _ (P.eq γ m false) (hb.trans exists_square_decomposition_of_quartic)
  obtain ⟨r1, r2⟩ := prime_condition_of_height_bounds Γ _ _ A _ G.pro_100 G.gen (e0.trans exi_119) _ ms U N v (L.lie_compatible_of_small_range ha.1) hp s0 not_countable_image_ball
  have w : (Y + K) ^ c₃ ≤ (Y + K) ^ (c₃ + (h_loc_8047 + 1) * c₄) :=
    pow_le_pow_right₀ (by linarith [K.cast_nonneg (α := ℝ)]) (Nat.le_add_right _ _)
  refine ⟨fun b combine_algebra_blocks q ne => ?_, fun T q ne => ?_⟩
  · have s1 : HomogeneousMonomialCircuit (commute_or_bounded_common_multiple R Γ true) A _ := fun γ m => norm_sq_mul_pow_le_sum_of_squares true _ (P.eq γ m true) ((sz _ (combine_algebra_blocks.2 true) _ (m0 true) (is_symm_smul_single_zero (q true)) _ l1
      ((sz _ (m0 false) _ (combine_algebra_blocks.2 true) (q false) _ le_rfl hb).1.trans (up le_rfl))).1.trans (up l1))
    obtain ⟨u, m, com_109, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := r1 s1 ⟨b, combine_algebra_blocks⟩ ne
    refine uniform_polynomial_criterion_mono_1 w (fun l p k => action_trivial_of_fixes_torsion (G := Γ) com_109 _ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection l p) fun u z v' => fraction_field_image_mono_2 (fun _ x => x) (Nat.le_add_right _ _)
      (k _ v' fun a => z ?_)) (fin Γ _ _ A 1 (fun γ => (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) Y _ K m (fun γ => by rw [mul_one]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.pro_100.four true) (G.pro_100.four false) hY (e0.trans exi_119) (fun i j => le_trans (by
          rw [one_apply]; split_ifs <;> simp) (e0.trans exi_119)) s1 s0 shifted_commutator_sandwich_eq_zero mul_106)
    obtain rfl : pow_100 l u = v' := by simpa using a 1
    exact a
  · have derivation_pairing := (norm_sq_mul_pow_le_sum_of_squares false _ q (hb.trans exists_square_decomposition_of_quartic)).1
    obtain ⟨u, m, com_109, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := r2 T derivation_pairing ne
    exact uniform_polynomial_criterion_mono_1 w (fun l p k => action_trivial_of_fixes_torsion (G := Γ) com_109 _ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection l p) fun u z => fraction_field_image_mono_2 (fun _ x => x) (Nat.le_add_right _ _) (k _ _ z))
      (fin Γ _ _ A _ (fun γ => (R.ρ false (γ * T * γ⁻¹)).1.1) Y _ K m (fun γ => by rw [map_mul, map_mul, Subgroup.coe_inv Γ γ, map_inv]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.pro_100.four false) (G.pro_100.four false) hY (e0.trans exi_119) derivation_pairing s0 s0 shifted_commutator_sandwich_eq_zero mul_106)

theorem _root_.ArithmeticMatrix.R.analytic_polynomial_compatibility (lv : F.CanonicalHeights_1) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds) (differential_extension_condition_holds : holds_after_finite_extension.differential_extension_condition_2) (bp : SiegelGeometry.weighted_degree_sequence_condition.analytic_derivative_condition_6) (ind : SiegelGeometry.weighted_degree_sequence_condition.analytic_differentiability_condition_3) (us : local_valuation_condition_5)
    (polynomial_identity_holds_1 : bounded_orbit_chart_condition) (exists_integral_commutator_expansion : minor_function_space) (valuation_aeval_eq_one_map : analytic_differential_hypothesis_2) (un : siegel_family_polynomial_condition) (constant_prod_pow_pred_eq_one : analytic_derivative_hypothesis_2) (pro_100 : even_theta_parameter_criterion) (gp : prime_power_residue_ring) (frobenius_semilinear_generation : polynomial_relation_condition_16) (ch : analytic_matrix_condition_17) (adjoin_image_eq_top_of_base_change : uniform_transform_bound_3) : ArithmeticMatrix.R.polynomial_differentiability_condition_2 := by
  intro cg D c₀ d _
  obtain ⟨c1, h1⟩ := polynomial_relation_of_analytic_bounds differential_extension_condition_holds bp ind us polynomial_identity_holds_1 exists_integral_commutator_expansion constant_prod_pow_pred_eq_one ch D c₀
  obtain ⟨c2, h2⟩ := tendsto_of_flat_valuation_transfer polynomial_continuity_2 lie_normalizer_reduction_1 eval_eq_zero_of_mapped_theta_vanishing valuation_aeval_eq_one_map pro_100 gp frobenius_semilinear_generation (prime_condition_of_height_bounds lv valuation_aeval_eq_one_map un frobenius_semilinear_generation cg) adjoin_image_eq_top_of_base_change D c₀
  refine ⟨(c1 + 2) * c2 + 5, fun g R e _ X h S Γ hX a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 => ?_⟩
  obtain ⟨r, y, n, β, eve_101, T, A, a, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 g R d e X h S Γ hX a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7
  refine ⟨r, y, n, β, eve_101, T, hP, fun s hs U N v K κ evr_100 blm_100 => or_iff_not_imp_left.2 fun eval2_smul_of_is_homogeneous => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have polynomial_condition_6 : 1 ≤ X + K := by linarith
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ polynomial_condition_6 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ polynomial_condition_6 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have cc : c2 ≤ (c1 + 2) * c2 + 5 := by nlinarith
  have H := fun i => h2 g _ _ e _ S Γ A a _ (hG.aeval_preserves_congruence fun j => cond j (α * (κ i)⁻¹) α) hα s hs _ N _ K (arithmetic_image_analytic_locus α evr_100)
    (Ab.homogeneous_metric_conjugate (algebraic_adjoin_of_dimension_gap α) blm_100) fun k => eval2_smul_of_is_homogeneous (projective_point_field_condition_mono_1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ hX1 (by nlinarith)) (inverse_action_action α.1 (R.pt false s.2.1) ▸ projective_field_condition_action α⁻¹ k))
  have antilinear_part_eq : ∀ i z, arithmeticAction_1 (α * (κ i)⁻¹).1 (arithmeticAction_1 (κ i).1 z) = arithmeticAction_1 α.1 z := fun i z => (matrix_mul_action_eq_comp_apply _ _ _).trans (congrArg _ (inverse_action_action _ z))
  have p0 : 0 ≤ (X ^ c1 + K) ^ c2 := by positivity
  have A1 : ∀ i, uniform_polynomial_criterion ((X ^ c1 + K) ^ c2) fun l => (∃ b, TwoPointTestFunction D (fun u => R.pt false (β i u).1) b ∧
      TwoPointTestFunction D (fun u => R.pt true (β i u).1) (arithmeticAction_1 (κ i).1 b)) → R.pt true s.2.1 ≠ arithmeticAction_1 (κ i).1 (R.pt false s.2.1) →
      TorsionActionCompatibility {w | hypersurface_transform_relation D (R.pt false s.2.1) v w} l fun w =>
        ∀ v', IsFractionFieldImage K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (pow_100 l w) v' (κ i) (T i) γ true := fun i => by
    refine uniform_polynomial_criterion.projective_point_condition_mono p0 fun ⟨b, l1, exists_square_decomposition_of_quartic⟩ => uniform_polynomial_criterion.projective_point_condition_mono p0 fun ne => uniform_polynomial_criterion.mono le_rfl (fun l => torsion_action_compatibility_conjugate α fun w k v' => ?_)
      ((H i).1 (arithmeticAction_1 α.1 b) ?_ ?_ fun z => ne ?_)
    · refine fraction_field_image_mono_2 (fun γ q => ?_) cc (k (pow_100 l (α * (κ i)⁻¹).1.1 * v' * pow_100 l (α * (κ i)⁻¹).1⁻¹.1))
      have := conjugate_power_bound l α (α * (κ i)⁻¹) (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) q
      rw [show α * (κ i)⁻¹ * (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) * α⁻¹ = α * (κ i)⁻¹ * R.ρ true γ * (α * (κ i)⁻¹)⁻¹ *
        (α * R.ρ false γ * α⁻¹)⁻¹ by group] at this
      exact this
    · have matrix_reduction_of_auxiliary_bounds : ∀ γ : D.norm_kronecker_eq_mul 3, Continuous (arithmeticAction_1 γ.1) := fun γ => (L.exists_congruent_lift_of_small_coordinates ℝ γ.1).mulVecLin.continuous_of_finiteDimensional
      refine ⟨mem_closure_of_tendsto (b := atTop) (f := fun (t : ℝ) j => arithmeticAction_1 (cond j (α * (κ i)⁻¹) α).1 (R.pt j (β i (t * I)).1))
        (tendsto_pi_nhds.2 fun j => ?_) ((eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
        ⟨_, (hP.exists_integral_commutator_expansion i).2 (t * I) (by simpa [matrix_point_compatibility] using ht), rfl⟩), fun _ => matrix_action_mem_of_maps_le α l1.1⟩
      cases j
      · exact ((matrix_reduction_of_auxiliary_bounds α).tendsto _).comp l1.2
      · have := ((matrix_reduction_of_auxiliary_bounds (α * (κ i)⁻¹)).tendsto _).comp exists_square_decomposition_of_quartic.2
        rw [antilinear_part_eq] at this
        exact this
    · rintro (_ | _)
      · exact arithmetic_action_preserves_equiv_1 α ((hE i false).2 b l1)
      · have := arithmetic_action_preserves_equiv_1 (α * (κ i)⁻¹) ((hE i true).2 _ exists_square_decomposition_of_quartic)
        rw [antilinear_part_eq] at this
        exact this
    · exact (inverse_action_action (α * (κ i)⁻¹).1 _).symm.trans ((congrArg _ (Eq.trans z (antilinear_part_eq i _).symm)).trans (inverse_action_action _ _))
  have A2 : ∀ i, uniform_polynomial_criterion ((X ^ c1 + K) ^ c2) fun l => R.ρ false (T i) ≠ 1 → TorsionActionCompatibility {w | hypersurface_transform_relation D (R.pt false s.2.1) v w} l fun w =>
      ∀ v', IsFractionFieldImage K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (pow_100 l w) v' (κ i) (T i) γ false := fun i => by
    refine uniform_polynomial_criterion.projective_point_condition_mono p0 fun ne => uniform_polynomial_criterion.mono le_rfl (fun l => torsion_action_compatibility_conjugate α fun w k _ => fraction_field_image_mono_2 (fun γ q => ?_) cc k) ((H i).2 (T i)
      ((congrArg (Eqv D _ _) (conjugate_action_intertwines α _ _)).mpr (arithmetic_action_preserves_equiv_1 α (hE i false).1)) fun z => ne ((MulAut.conj α).map_eq_one_iff.1 z))
    have := conjugate_power_bound l α α (R.ρ false (γ * T i * γ⁻¹)) q
    rw [← reduce_matrix_mul_1 l α.1.1, ← reduce_matrix_mul_1 l (α.1.1 * w)] at this
    exact this
  refine uniform_polynomial_criterion_mono_1 ?_ (fun l p k => ?_) (uniform_polynomial_criterion_restrict (n + n) (exists_uniform_exponential_scale _ _ A1 A2))
  · have := hP.card
    have e1 : (n : ℝ) * (2 * (X ^ c1 + K) ^ c2) ≤ (X + K) * ((X + K) ^ 3 * ((X + K) ^ (c1 + 2)) ^ c2) := by
      have : 2 ≤ (X + K) ^ 3 := le_trans (by linarith) (le_self_pow₀ polynomial_condition_6 three_ne_zero)
      gcongr; linarith
    have e2 : ((n + n : ℕ) : ℝ) ≤ (X + K) ^ 2 := by push_cast; nlinarith
    have spe_100 := le_mul_of_one_le_right (a := (X + K) ^ 2 * (X + K) ^ 2) (by positivity) (one_le_pow₀ (n := c2) (one_le_pow₀ (n := c1 + 2) polynomial_condition_6))
    calc _ ≤ 2 * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by
          linarith [mul_le_mul e2 e2 (by positivity) (by positivity)]
      _ ≤ (X + K) * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by gcongr; linarith
      _ = _ := by rw [← pow_mul]; ring
  · obtain ⟨w, m, z⟩ := projection_of_general_position (ι := Fin n ⊕ Fin n) (P := Sum.elim _ _) p (by simpa using k.1)
      (Sum.forall.2 ⟨fun i => torsion_action_imp fun a => torsion_action_imp ((k.2 i).1 a), fun i => torsion_action_imp (k.2 i).2⟩)
    exact ⟨w, m, fun i v' => ⟨fun a b => z (.inl i) a b v', fun a => z (.inr i) a v'⟩⟩

end finite_scale_index.lie_matrix_subgroup.LocalArithmetic
