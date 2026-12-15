import P.BoundedRangeOfThetaIntegral_M00774
import P.CartierImageConditionMono_M46958
import P.AnalyticConditionOfTraceNondegeneracy_M62361
import P.UniformLevelBound_M53159
import P.TrdegOfIndependentCoordinatePolynomial_M76014
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.weighted_degree_sequence_condition
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility)
open MvPolynomial (eval)

theorem exists_bounded_analytic_parameter (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (polynomial_condition_after_extension : holds_for_admissible_forms.analytic_continuity_condition_33) (uniq : analytic_continuity_condition_5) (uniform_points_of_dehomogenization_2 : weighted_degree_sequence_condition.normalized_weight_valuation_condition) (move : valuation_subring_extension_condition) (two : polynomial_elimination_condition_3) (cont_diff_at_smul_fderiv_apply : stabilizer_lift_compatibility) (ch : analytic_matrix_condition_17)
    (R₀ : ℕ) (hR₀ : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) : ∃ C : ℕ, C ≤ PolynomialMatrix_4.E 2 R₀ ∧ ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
    (S : Set (conjugate_point_condition G d e)) (Γ : Subgroup (GermExpressionBound G)) (b o : d → ℂ) (ρ Y R : ℝ) (f : invariant_forms_submodule G → invariant_forms_submodule G') (π : Γ →* GermExpressionBound G'),
    InvariantPrincipalOpenData h S Γ → EquivariantAnalyticMap S Γ f π R → ‖b‖ + Real.exp (C * Y ^ 3) * ‖o‖ ≤ R → (homogeneous_pullback_vanishing h b o).Finite → (homogeneous_pullback_vanishing h b o).Nonempty →
    complex_set_radius_condition (homogeneous_pullback_vanishing h b o) ρ → 1 ≤ Y → ((homogeneous_pullback_vanishing h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → bounded_orbit_condition Y S Γ → (∃ q, (b, q) ∈ S) →
    (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (exists_invariant_of_bounded_degree S b o Set.univ) (0, q) (0, q')) →
    ∃ (σ : ℂ → EquivariantFiltrationFamily G e) (a : HasComplexityBound G') (k : ℕ), a.projective_chart_valuation_estimate ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
      (∀ t, a.β t = f (σ t).1) ∧ (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ R) ∧
      Submonoid.closure {γ : Γ | ArithmeticHypotheses SplitLieQuotient k a (a.map (act_on_analytic_coordinates (π γ)))} = ⊤ ∧
      ∀ q, (b, q) ∈ S → ∃ γ : Γ, ∃ a', ArithmeticHypotheses SplitLieQuotient k a a' ∧ a'.β a'.c = act_on_analytic_coordinates (π γ) (f q.1) := by
  classical
  obtain ⟨C, k₁, two⟩ := two R₀ hR₀
  refine ⟨6 * C + 11, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 1) k₁)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 1) hR₀ ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun G G' d e _ _ h S Γ b o ρ Y R f π hc hf hR hP hn hsep hY h_loc_24771 hρ h_mem_439 ⟨q₀, hq₀⟩ hj => ?_⟩
  clear k₁ hR₀
  have commuting_span_involution_bound : weighted_degree_sequence_condition.IterateGrowthBounds h S := ⟨fun p hp => (hc.mem p hp).1, polynomial_condition_after_extension G d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := equivariant_filtration_transform h_le_2310 hc uniq uniform_points_of_dehomogenization_2 b o hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ exists_invariant_of_bounded_degree S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [exists_invariant_of_bounded_degree]
  let act := invariant_mul_action h_le_2310 hc b o
  let el : exists_invariant_of_bounded_degree S b o Set.univ → HasComplexityBound G' := fun p => ⟨p.1.1, infDist p.1.1 (homogeneous_pullback_vanishing h b o), fun t => f (σ p.1 t).1⟩
  let r : exists_invariant_of_bounded_degree S b o Set.univ → exists_invariant_of_bounded_degree S b o Set.univ → Prop := fun p q =>
    complex_pair_condition (homogeneous_pullback_vanishing h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : exists_invariant_of_bounded_degree S b o Set.univ) s, ArithmeticHypotheses (complex_pair_condition (homogeneous_pullback_vanishing h b o)) k x.1.1 s →
      ∃ y : exists_invariant_of_bounded_degree S b o Set.univ, y.1.1 = s ∧ ArithmeticHypotheses r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, arithmetic_zero_iff_eq.1 hs, arithmetic_zero_iff_eq.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := chain_succ_iff.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.mem_place_ideal_iff hP hn)⟩, rfl, chain_succ_iff.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, pol_110, -, combined_bound_eq⟩ := h_mem_439 b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (exists_invariant_of_bounded_degree S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : exists_invariant_of_bounded_degree S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) pol_110, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : exists_invariant_of_bounded_degree S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := cont_diff_at_smul_fderiv_apply Γ (exists_invariant_of_bounded_degree S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ wronskian_bounds_of_group_data (homogeneous_pullback_vanishing h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY h_loc_24771 hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' commuting_span_involution_bound hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := combined_bound_eq q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 + Y ≤ (6 * C + 11) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    have le_one_sub_inv_mul : Y ≤ Y ^ 3 := le_self_pow₀ hY three_ne_zero
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨extend_with_witnesses, G2⟩ := key
  push_cast at hR ⊢
  let N : ℂ → ℝ := fun t => ‖t‖ + infDist t (homogeneous_pullback_vanishing h b o)
  have hM : 2 ^ K * Real.exp Y ≤ Real.exp ((6 * C + 11) * Y ^ 3) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show (K : ℝ) + Y ≤ _ by linarith))
    rw [Real.exp_add, ← Real.exp_one_pow]
    gcongr
    linarith [Real.add_one_le_exp 1]
  have is_compatible_lie_extension : N 0 ≤ Real.exp Y := by
    obtain ⟨p, hp⟩ := hn
    have a1 := infDist_le_dist_of_mem (x := 0) hp
    rw [dist_comm, dist_zero_right] at a1
    have a2 : 1 / ρ ≤ Real.exp Y := by
      rw [div_le_iff₀ hsep.1]
      have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    simp only [N, norm_zero]
    linarith [(hsep.2.2.1 p hp).2]
  have nb : ∀ s, N s ≤ 2 ^ K * Real.exp Y → ∀ t ∈ ball s (infDist s (homogeneous_pullback_vanishing h b o)), ‖b + t • o‖ ≤ R := by
    intro s hs t ht
    rw [mem_ball, dist_eq_norm] at ht
    refine (norm_add_le _ _).trans (le_trans ?_ hR)
    rw [norm_smul]
    gcongr
    have := norm_sub_norm_le t s
    simp only [N] at hs
    linarith
  have ok : ∀ x : exists_invariant_of_bounded_degree S b o Set.univ, N x.1.1 ≤ 2 ^ K * Real.exp Y → (el x).projective_chart_valuation_estimate := fun x hx =>
    ⟨inf_dist_pos_of_not_mem_finite hP hn (H1 _ x.2).1.1.1, hf.ana_103.comp (analytic_on_nhd_fst (H1 _ x.2).2.2.2.1) (Set.mapsTo_univ _ _),
      fun t ht => hf.mem _ ((H1 _ x.2).2.1 t ht) (nb _ hx t ht)⟩
  have up : ∀ k ≤ K, (2 : ℝ) ^ k * Real.exp Y ≤ 2 ^ K * Real.exp Y := fun k hk => by gcongr; exact one_le_two
  have chain : ∀ k ≤ K, ∀ y, ArithmeticHypotheses r k f₀ y → N y.1.1 ≤ 2 ^ k * Real.exp Y ∧ ArithmeticHypotheses SplitLieQuotient k (el f₀) (el y) := by
    intro k
    induction k with
    | zero => intro _ y hy; rw [← arithmetic_zero_iff_eq.1 hy]; exact ⟨by simpa using is_compatible_lie_extension, arithmetic_zero_iff_eq.2 rfl⟩
    | succ k ih =>
      intro hk y hy
      obtain ⟨x, a1, a2⟩ := chain_succ_iff.1 hy
      obtain ⟨a3, le_one_sub_inv_mul⟩ := ih (by omega) x a1
      have iterate_two_pow_le_ack := (lipschitz_infDist_pt (homogeneous_pullback_vanishing h b o)).dist_le_mul x.1.1 y.1.1
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at iterate_two_pow_le_ack
      have iterate_ack_le_higher_ack : N y.1.1 ≤ 2 ^ (k + 1) * Real.exp Y := by
        have evr_100 := a2.1.2.2
        have blm_100 := min_le_left (infDist x.1.1 (homogeneous_pullback_vanishing h b o)) (infDist y.1.1 (homogeneous_pullback_vanishing h b o))
        have def_100 := norm_sub_norm_le y.1.1 x.1.1
        rw [norm_sub_rev] at def_100
        have par_102 : 0 ≤ infDist x.1.1 (homogeneous_pullback_vanishing h b o) := infDist_nonneg
        simp only [N] at a3 ⊢
        rw [pow_succ]
        linarith [(abs_le.1 iterate_two_pow_le_ack).1, norm_nonneg x.1.1]
      exact ⟨iterate_ack_le_higher_ack, chain_succ_iff.2 ⟨_, le_one_sub_inv_mul, ok x (a3.trans (up k (by omega))), ok y (iterate_ack_le_higher_ack.trans (up _ hk)), a2.1.2.2, iterate_two_pow_le_ack,
        fun t ht => congrArg (fun q : EquivariantFiltrationFamily G e => f q.1) (((H1 _ x.2).2.2.1 _ a2).2.1 ht)⟩⟩
  have last : ∀ (γ : Γ) x, ArithmeticHypotheses r K f₀ (γ • x) → ArithmeticHypotheses SplitLieQuotient (K + 1) (el f₀) ((el x).map (act_on_analytic_coordinates (π γ))) := by
    intro γ x a
    obtain ⟨a1, a2⟩ := chain K le_rfl _ a
    refine chain_succ_iff.2 ⟨_, a2, (ch G' 0 _ (ok _ a1)).2.1 _ rfl rfl fun t ht => ?_⟩
    have a3 := hf.modular_action_equivariance γ _ ((H1 _ x.2).2.1 t ht)
    have le_one_sub_inv_mul : σ (x.1.1, exists_rational_matrix_polynomials γ.1 x.1.2) t = exists_rational_matrix_polynomials γ.1 (σ x.1 t) := (H1 _ x.2).2.2.2.2 γ.1 γ.2 ht
    show f (σ (x.1.1, exists_rational_matrix_polynomials γ.1 x.1.2) t).1 = act_on_analytic_coordinates (π γ) (f (σ x.1 t).1)
    rw [le_one_sub_inv_mul]
    exact a3
  have exists_symplectic_action_with_shift : N f₀.1.1 ≤ 2 ^ K * Real.exp Y := is_compatible_lie_extension.trans (by simpa using up 0 (Nat.zero_le _))
  refine ⟨σ f₀.1, el f₀, K + 1, ok _ exists_symplectic_action_with_shift, rfl, ?_, ?_, fun _ => rfl,
    fun t ht => ⟨(H1 _ f₀.2).2.1 t ht, nb _ exists_symplectic_action_with_shift t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; linarith
  · exact eq_top_iff.2 (extend_with_witnesses.symm.le.trans (Submonoid.closure_mono fun γ hγ => last γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ, _, last γ _ a, congrArg (fun x : EquivariantFiltrationFamily G e => act_on_analytic_coordinates (π γ) (f x.1)) (H1 _ ((fib _).2 hq)).1.2⟩

theorem analytic_lift_of_stabilizer (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (differential_extension_condition_holds : holds_for_admissible_forms.differential_extension_condition_2) (polynomial_condition_after_extension : holds_for_admissible_forms.analytic_continuity_condition_33) (analytic_condition_after_extension : holds_for_admissible_forms.analytic_extension_condition_41) (uniq : analytic_continuity_condition_5) (uniform_points_of_dehomogenization_2 : weighted_degree_sequence_condition.normalized_weight_valuation_condition)
    (move : valuation_subring_extension_condition) (two : polynomial_elimination_condition_3) (cont_diff_at_smul_fderiv_apply : stabilizer_lift_compatibility) (h_loc_11518 : joined_in_transfer_between_directions) (h_loc_10801 : polynomial_nonvanishing_locus_properties) (h_loc_6638 : continuous_section_eventually_joined) (polynomial_differentiation : symmetric_comparison_on_ball) (valuation_aeval_eq_one_map : analytic_differential_hypothesis_2) (ch : analytic_matrix_condition_17)
    (ind : analytic_differentiability_condition_3) (bp : two_point_test_equivalence_bound) : analytic_polynomial_condition_101 := by
  classical
  intro R₀ hR₀
  obtain ⟨c₁, k₁, bp⟩ := bp R₀ hR₀
  obtain ⟨C, k₂, short⟩ := exists_bounded_analytic_parameter h_le_2310 polynomial_condition_after_extension uniq uniform_points_of_dehomogenization_2 move two cont_diff_at_smul_fderiv_apply ch R₀ hR₀
  obtain ⟨c, k₃, hc⟩ := exists_common_power_bound_1 c₁ C 0
  refine ⟨c, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 2) k₁)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 2) k₂)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 2) hR₀ ?_)
    rw [k₃]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun G G' d e _ _ X h S Γ f π hX log_height_le_of_size_bound hz hS hcon hO hf => ?_⟩
  clear k₁ k₂ k₃ hR₀
  obtain ⟨n1, -⟩ := hc X hX
  obtain ⟨r, ε, a, o, D, hr, hε, eva_108, hD, ho, hfin, hnon, hcard, hsep, log_height_rat_cast_le_1⟩ :=
    bp d h X hX log_height_le_of_size_bound (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := eva_108 a (mem_ball_self hε) I identity_mem_compatible
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_le_6454 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have h_le_5584 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have matrix_geometry_identity : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  generalize X ^ (c₁ + 1) = Y at hXY h_le_6454 h_le_5584 matrix_geometry_identity n1
  generalize X ^ c = W at n1 hf ⊢
  have nb : ‖difference_eq_sum_self_pairings r a I‖ ≤ Real.exp Y := by
    have := norm_le_exp (log_height_rat_cast_le_1 0 1 one_pos zero_le_one)
    simp only [Nat.cast_zero, zero_div, zero_smul, add_zero, Nat.cast_one, Real.log_one] at this
    exact this.trans (Real.exp_le_exp.2 h_le_6454)
  have no : ‖o‖ ≤ 2 * Real.exp Y := by
    have := norm_le_exp (log_height_rat_cast_le_1 1 1 one_pos le_rfl)
    simp only [Nat.cast_one, div_one, one_smul, add_zero, Real.log_one] at this
    have a1 := norm_sub_le (difference_eq_sum_self_pairings r a I + o) (difference_eq_sum_self_pairings r a I)
    rw [add_sub_cancel_left] at a1
    linarith [Real.exp_le_exp.2 h_le_6454]
  have mixed_anticommutator_eq_scaled_delta : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have y2 : 1 ≤ Real.exp (C * Y ^ 3) := Real.one_le_exp matrix_geometry_identity
  have h_le_4472 : 3 * (Real.exp (C * Y ^ 3) * Real.exp Y) ≤ Real.exp W := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show 2 + (C * Y ^ 3 + Y) ≤ W by linarith))
    rw [Real.exp_add, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp 2]
  have distinguished_value_2 : Real.exp Y ≤ Real.exp (C * Y ^ 3) * Real.exp Y := le_mul_of_one_le_left (by linarith) y2
  have h_loc_9460 : ‖difference_eq_sum_self_pairings r a I‖ + 1 ≤ Real.exp W := by linarith
  obtain ⟨σ, a₀, k, h_loc_2816, hc0, hR, hk, h_loc_7492, h_loc_17868, hgen, hrep⟩ := short _ _ _ e _ S Γ _ o _ Y _ f π hS hf
    (by nlinarith [mul_le_mul_of_nonneg_left no (zero_le_one.trans y2)]) hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_le_6454))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (differential_extension_condition_holds _ _ e _ S Γ hS hcon.nonempty _ hb)
    (invariant_eval_comparison h_le_2310 hS polynomial_condition_after_extension h_loc_11518 h_loc_10801 h_loc_6638 hcon.isPreconnected hD ho)
  have h_loc_4741 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have prime_measure_eq_4 := (pow_and_sq_le_exp k 0 W (by linarith) (by simp; linarith)).1
  have h₀ : a₀.β 0 ∈ weight_submonoid G' := h_loc_2816.2.2 (by rw [hc0]; exact mem_ball_self h_loc_2816.1)
  obtain ⟨ε', hε', h_loc_19040⟩ := exists_independent_spanning_family_1 h_le_2310 hS polynomial_differentiation hf hb h_loc_9460
  obtain ⟨y, hy, hind⟩ := ind d a (min ε (min ε' 1)) (lt_min hε (lt_min hε' one_pos))
  have h_loc_11986 := eva_108 y (ball_subset_ball (min_le_left _ _) hy)
  have hya : dist y a < min ε' 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hyb : difference_eq_sum_self_pairings r y I ∈ ball (difference_eq_sum_self_pairings r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_left _ _))
  have h_mem_2089 : ∀ u ∈ matrix_point_compatibility, ‖difference_eq_sum_self_pairings r y u‖ ≤ Real.exp W := by
    intro u hu
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos W).le).2 ?_
    rintro (_ | i)
    · have a1 : ‖(r : ℂ) * ex I‖ ≤ Real.exp Y := (norm_le_pi_norm (difference_eq_sum_self_pairings r a I) none).trans nb
      show ‖(r : ℂ) * ex u‖ ≤ _
      rw [norm_mul, automorphy_bound_of_finite_cosets, Complex.norm_real, Real.norm_of_nonneg hr.le] at a1 ⊢
      have hu' : 0 < u.im := hu
      have a2 : Real.exp (-(2 * Real.pi * u.im)) ≤ Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8 := by
        rw [← Real.exp_add, I_im]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_le_four, Real.pi_pos])
      calc _ ≤ r * (Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8) := by gcongr
        _ ≤ Real.exp Y * Real.exp 8 := by rw [← mul_assoc]; gcongr
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    · have a1 : ‖a i‖ ≤ ‖difference_eq_sum_self_pairings r a I‖ := norm_le_pi_norm (difference_eq_sum_self_pairings r a I) (some i)
      have a2 := (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_right _ _))
      rw [dist_eq_norm] at a2
      show ‖y i‖ ≤ _
      linarith [norm_sub_norm_le (y i) (a i)]
  obtain ⟨h_le_2507, h_loc_19016⟩ := valuation_criterion_of_auxiliary_hypotheses h_le_2310 analytic_condition_after_extension uniq hS hO h_loc_11986
  obtain ⟨T₀, hT₀, hTS, h_loc_20086⟩ := hO (difference_eq_sum_self_pairings r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, PolynomialIdentityWitness S r y β ∧ β I = exists_rational_matrix_polynomials γ (T₀.equivFin.symm i).1 ∧
      ∀ (G'' : ℕ) (F : invariant_forms_submodule G' → invariant_forms_submodule G''), AnalyticOnNhd ℂ F (weight_submonoid G') → Set.MapsTo F (weight_submonoid G') (weight_submonoid G'') →
        Eqv (Real.exp W) (sym (F (a₀.β 0))) (sym (F (f (β I).1))) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', spe_100⟩ := h_loc_19040 _ hyb _ hq
    obtain ⟨γ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_le_2507 I identity_mem_compatible _ (hS.der_100 γ.1 γ.2 _ hq)
    refine ⟨β, γ.1, γ.2, hβ, e1, fun G'' F hF hF' => ?_⟩
    obtain ⟨_, -, E2⟩ := valuation_aeval_eq_one_map G''
    have m1 : f (exists_rational_matrix_polynomials γ.1 q').1 ∈ weight_submonoid G' :=
      hf.mem (difference_eq_sum_self_pairings r a I, exists_rational_matrix_polynomials γ.1 q') (hS.der_100 γ.1 γ.2 _ hq') (show ‖difference_eq_sum_self_pairings r a I‖ ≤ _ by linarith)
    have dot_product_singleton_words : f (β I).1 ∈ weight_submonoid G' := hf.mem _ (hβ.2 I identity_mem_compatible) (h_mem_2089 I identity_mem_compatible)
    obtain ⟨def_101, ist_100⟩ := ((ch _ k a₀ h_loc_2816).1 a' hst).2.2 G'' F hF hF'
    have e2 : Eqv (2 ^ k) (sym (F (a₀.β a₀.c))) (sym (F (a'.β a'.c))) := ((ch _ k _ def_101).1 _ ist_100).2.1
    have eval_zero_combination_eq_sq : f (exists_rational_matrix_polynomials γ.1 q').1 = act_on_analytic_coordinates (π γ) (f q'.1) := hf.modular_action_equivariance γ (difference_eq_sum_self_pairings r a I, q') hq'
    rw [hc0, e0, ← eval_zero_combination_eq_sq] at e2
    have finite_prime_condition_of_max_valuation_diff := spe_100 γ.1 γ.2 G'' F hF hF'
    rw [← e1] at finite_prime_condition_of_max_valuation_diff
    have integral_polynomial_hypothesis_of_aux_conditions := (((E2 _ (hF' h₀)).2.2.2 _ (hF' m1)).2 _ h_loc_4741 e2).2.2.1 3 _ zero_le_three finite_prime_condition_of_max_valuation_diff
    exact (((E2 _ (hF' h₀)).2.2.2 _ (hF' dot_product_singleton_words)).2 _ (by linarith) integral_polynomial_hypothesis_of_aux_conditions).2.1 _ prime_measure_eq_4
  choose β γ hγ hβ h_mem_2042 h_loc_3863 using h1
  have h2 := fun i => (h_loc_19016 _ (hβ i)).2
  choose eve_101 T hT hp0 hpX hper using h2
  refine ⟨r, y, T₀.card, β, eve_101, fun i => ⟨T i, hT i⟩, _, _, o, σ, a₀, k,
    ⟨hind, hr, h_loc_11986, hT₀, hβ, fun β' hβ' => ?_, h_le_2507, fun i => ⟨hp0 i, hpX i, hper i⟩⟩, h_mem_2089, by linarith, h_loc_2816, hc0,
    le_trans (Real.exp_le_exp.2 (by linarith)) hR, h_loc_7492, h_loc_17868,
    fun m Q hQ hm => cartier_image_condition_mono (log_height_rat_cast_le_1 m Q hQ hm) (by linarith), hgen, by linarith, fun _ h => h, h_loc_3863⟩
  have hq := hβ'.2 I identity_mem_compatible
  obtain ⟨δ, hδ, hmem⟩ := h_loc_20086 _ hq
  refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
    (h_loc_19016 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
  rw [h_mem_2042, Equiv.symm_apply_apply, ← rational_matrix_action_mul h_le_2310 hS _ hδ hq, inverse_matrix_substitution h_le_2310 hS (Γ.mul_mem (hγ _) hδ) hq]

open SiegelGeometry.CompatibleRealComplexCoordinates
open is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3 (exists_bounded_eval_multiple BoundedGroupActionData bounded_action_lie_lift_small_range)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem bounded_tripotent_decomposition {g r R₀ : ℕ} (hR₀ : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hg : g ≤ R₀) (hr : r ≤ R₀) : OrthogonalTripotentDecomposition (g + g + (r + r)) (PolynomialMatrix_4.E 1 R₀) :=
  ⟨hR₀.E 1, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 hg)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 hr)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 0) hR₀ ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 hg)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 hr)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 0) hR₀ ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done))⟩

set_option maxHeartbeats 1000000 in
theorem differential_extension_of_residue_data (en : action_and_inverse_uniform_bounds) (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (tensor_valuation_bound : holds_for_admissible_forms.continuous_derivative_bound_3) (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (pulled_back_operator_condition : analytic_differential_principle) (eventually_det_norm_controls_sum : holds_for_admissible_forms.analytic_regularity_hypothesis) (ht : kronecker_sum_representation_condition)
    (scaled_product_le_scaled_sq : holds_for_admissible_forms.intermediate_field_analyticity_2) (mon : holds_for_admissible_forms.lattice_pair_integral_polynomial_condition) (analytic_family_continuity : holds_for_admissible_forms.germ_subgroup_scalar_extension) (valuation_aeval_eq_one_map : analytic_differential_hypothesis_2) (ch : analytic_matrix_condition_17) (constant_prod_pow_pred_eq_one : analytic_derivative_hypothesis_2) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws)
    (card_budget_le : analytic_continuation_condition_4) (polynomial_condition_of_local_hypotheses : analytic_polynomial_condition_101) (h_arg_12944 : polynomial_orbit_condition) (adjoin_image_eq_top_of_base_change : bounded_action_lie_lift_small_range) : bounded_pair_realization_and_transformed_span := by
  intro g r c₀ d _ R₀ hR₀ hg₀ hr₀ k₀ _
  have hF₀ := bounded_tripotent_decomposition hR₀ hg₀ hr₀
  obtain ⟨c₁, k₁, polynomial_condition_of_local_hypotheses⟩ := polynomial_condition_of_local_hypotheses R₀ hR₀
  obtain ⟨c₂, k₂, g2⟩ := N.exists_uniform_transform_bound_1 l1 exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 g r _ (hF₀.mono (by omega))
  obtain ⟨c₃, k₃, lift_compatibility_of_intertwining⟩ := N.exists_uniform_transform_bound_1 l1 exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 (g + g) (r + r) _ hF₀
  obtain ⟨c₄, k₄, adjoin_image_eq_top_of_base_change⟩ := adjoin_image_eq_top_of_base_change (g + g) (r + r) c₀ _ hF₀ (PolynomialMatrix_4.exists_alg_hom_of_relations 1 k₀)
  obtain ⟨C, hle_110, hC, bilinear_operation_bound⟩ := N.valuation_of_arithmetic_action exists_square_decomposition_of_quartic en (g + r) _ (hF₀.mono (by omega))
  rw [PolynomialMatrix_4.exp_iterate_add] at hle_110
  obtain ⟨c, h_loc_502, hc⟩ := N.exists_bounded_growth_exponent c₀ c₁ (c₂ + c₃ + 1) c₄ C (PolynomialMatrix_4.E 31 R₀) (hR₀.E 31) (PolynomialMatrix_4.exists_alg_hom_of_relations 31 k₀) (PolynomialMatrix_4.up k₁) (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 2) (block_sum_equiv k₂))
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 2) (block_sum_equiv k₃))
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 2) hR₀ ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done))
    (PolynomialMatrix_4.up (block_sum_equiv k₄)) (zero_le_one.trans hC) (PolynomialMatrix_4.le_exp_bound_of_le hle_110)
  refine ⟨c, PolynomialMatrix_4.up (block_sum_equiv h_loc_502), fun X e _ h S Γ ρ hX hz commuting_span_involution_bound => ?_⟩
  clear k₀ k₁ k₂ k₃ k₄ hle_110 h_loc_502 hF₀ hg₀ hr₀ hR₀
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨⟨π, hF⟩, ⟨π₂, hπ₂, hF₂⟩, h_monic_17⟩ := exists_paired_siegel_actions_and_conjugation_sum commuting_span_involution_bound exists_square_decomposition_of_quartic count_le_succ_height_mul_pi deriv_eq_sub_base_value tensor_valuation_bound h_le_2310 pulled_back_operator_condition eventually_det_norm_controls_sum ht scaled_product_le_scaled_sq mon analytic_family_continuity dot_product_singleton_words ad_cube_apply_eq_ad_apply card_budget_le h_arg_12944
  have hW : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
  obtain ⟨lam, homogeneous_pred⟩ : ∃ lam : ℝ, lam = X * X ^ c₁ := ⟨_, rfl⟩
  have height_linear_forms_le := fun p (hp : p ∈ S) => coordinate_growth_of_norm_le commuting_span_involution_bound ad_cube_apply_eq_ad_apply card_budget_le hp hW
  obtain ⟨s, y, n, β, eve_101, T, A, b, o, σ, a, k, P0, h_mem_2089, h_le_2645, h_loc_2816, hc0, hR, h_loc_7492, h_loc_17868, log_height_rat_cast_le_1, hgen, hk, hch, hE⟩ :=
    polynomial_condition_of_local_hypotheses _ _ d e X h S Γ (rescale_invariant_form (g := g + g) (r := r + r) (lam + 1)) Γ.subtype hX' commuting_span_involution_bound.size hz commuting_span_involution_bound.local_orbit_comparison commuting_span_involution_bound.conn commuting_span_involution_bound.finite_set_condition_6
      ⟨fun _ _ => analyticAt_id.add analyticAt_const, fun p hp h2 => show sym _ ∈ exi_130 _ by
        rw [sym_rescale_invariant_form, homogeneous_pred]; exact lift_mem_polynomial_cone (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).1 (coordinate_condition_of_lift_mem (height_linear_forms_le p hp h2).1), fun γ p hp => by
        show _ = scalar_tower_polynomial_comparison (arithmeticAction_1 γ.1.1 (sym (rescale_invariant_form (g := g + g) (r := r + r) (lam + 1) p.2.1)))
        rw [sym_rescale_invariant_form, up, (arithmetic_action_mem_and_projection exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply (local_condition_of_analytic_continuation commuting_span_involution_bound card_budget_le γ) (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).1).2.2 _ (scalar_identity_is_symm _)]
        rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = _ := ⟨_, rfl⟩
  replace hc := hc X Y hX' hY
  rw [← homogeneous_pred] at height_linear_forms_le hY
  have analytic_at_of_local_condition : 0 ≤ lam := by rw [homogeneous_pred]; positivity
  clear homogeneous_pred
  generalize (X : ℝ) ^ c₁ = W at *
  have v0 : 0 ≤ (X + W) ^ c₀ := by positivity
  obtain ⟨V₀, hV⟩ : ∃ V₀ : ℝ, V₀ = (X + W) ^ c₀ + lam + 1 := ⟨_, rfl⟩
  rw [← hV] at hY
  push_cast at hY
  have v2 : 0 ≤ c₂ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have v3 : 0 ≤ c₃ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have frame_residual : 0 ≤ Y ^ c₄ := pow_nonneg (by linarith) _
  have blm_100 : 2 ≤ Real.exp V₀ := by linarith [Real.add_one_le_exp V₀]
  have block_diagonal_adjoint : |lam + 1| ≤ Real.exp V₀ := by rw [abs_of_nonneg (by linarith)]; linarith [Real.add_one_le_exp V₀]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.exp (W + 2 * X + 2) := ⟨_, rfl⟩
  have shifted_commutator_sandwich_eq_zero : 1 ≤ K := hK ▸ Real.one_le_exp (by linarith)
  have com_109 : 0 ≤ K := by linarith
  have mul_106 : 1 ≤ K * K := one_le_mul_of_one_le_of_one_le shifted_commutator_sandwich_eq_zero shifted_commutator_sandwich_eq_zero
  have h_le_2659 : 1 ≤ K * K * (K * K) := one_le_mul_of_one_le_of_one_le mul_106 mul_106
  have exists_parity_witness : Real.exp W ≤ K := hK ▸ Real.exp_le_exp.2 (by linarith)
  have fin : C * Real.exp V₀ ^ c₂ * (K * K * (K * K)) ≤ 2 ^ X ^ c := by
    refine le_trans ?_ (family_count_of_projector_bound (t := C + c₂ * V₀ + 4 * (W + 2 * X + 2)) (by push_cast; linarith))
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, hK, ← Real.exp_add, ← Real.exp_add]
    gcongr
    · linarith [Real.add_one_le_exp C]
    · linarith
  let F : Bool → invariant_forms_submodule (configuration_permutation_subgroup g r) → invariant_forms_submodule (g + r) := fun j v => reindexed_term_comparison (reindex_sigma_of_admissible j) (rescale_invariant_form (g := g + g) (r := r + r) (lam + 1) v)
  have sF : ∀ j v, sym (F j v) = up (lam + 1) (affine_row_derivative j v) := fun j v => by
    simp only [F]; rw [sym_reindex, sym_rescale_invariant_form, upper_map_submatrix]; rfl
  have cF : ∀ j v, F j v = scalar_tower_polynomial_comparison (up (lam + 1) (affine_row_derivative j v)) := fun j v => by rw [← sF, ((deriv_eq_sub_base_value _).2.1 _).1]
  have estimate_of_bounded_index : ∀ j v, AnalyticAt ℂ (F j) v := fun j v => (analytic_at_reindex _ _).comp (analyticAt_id.add analyticAt_const)
  have mF : ∀ p ∈ S, ‖p.1‖ ≤ Real.exp W → ∀ j, up (lam + 1) (affine_row_derivative j p.2.1) ∈ exi_130 (g + r) := fun p hp h2 j =>
    lift_mem_polynomial_cone (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le hp j) (coordinate_condition_of_lift_mem ((height_linear_forms_le p hp h2).2 j))
  have upper_half_plane_twist : ∀ p ∈ S, ∀ (γ : Γ) j, up (lam + 1) (affine_row_derivative j (act_on_analytic_coordinates γ.1 p.2.1)) = arithmeticAction_1 (ρ j γ).1 (up (lam + 1) (affine_row_derivative j p.2.1)) :=
    fun p hp γ j => by
      rw [affine_row_action_equivariant commuting_span_involution_bound h_le_2310 card_budget_le γ hp, up, up, (arithmetic_action_mem_and_projection exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply ((commuting_span_involution_bound.grp γ).2.2 j) (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le hp j)).2.2 _ (scalar_identity_is_symm _)]
  have h_loc_5999 : ∀ i, ∀ u ∈ matrix_point_compatibility, (difference_eq_sum_self_pairings s y u, β i u) ∈ S := fun i => (P0.exists_integral_commutator_expansion i).2
  have hM := fun i j => constant_prod_pow_pred_eq_one (g + r) (eve_101 i) (fun u => F j (β i u).1) (ρ j (T i))
    (fun u hu => (estimate_of_bounded_index j _).comp (analytic_on_nhd_fst (P0.exists_integral_commutator_expansion i).1 u hu))
    (fun u hu => show sym _ ∈ exi_130 _ by rw [sF]; exact mF _ (h_loc_5999 i u hu) (h_mem_2089 u hu) j) (P0.eve_101 i).1 (representation_congruent_mod_four commuting_span_involution_bound j _)
    fun u hu => by
      rw [(P0.eve_101 i).2.2 u hu, act_on_analytic_coordinates, sF, cF]
      exact congrArg scalar_tower_polynomial_comparison (upper_half_plane_twist _ (h_loc_5999 i u hu) (T i) j)
  obtain ⟨h₀, n₀⟩ := h_loc_17868 0 (mem_ball_self h_loc_2816.1)
  have r₀ := log_height_rat_cast_le_1 0 1 one_pos zero_le_one
  rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at r₀
  choose α hα h_loc_24293 using (commuting_span_involution_bound.exists_uniform_integral_span_bound W (by linarith) _ h₀ r₀).2
  replace h_loc_24293 : ∀ j, has_normalized_inverse_data (Real.exp V₀) (transfer_invariant_valuation_predicate (arithmeticAction_1 (α j).1 (affine_row_derivative j (σ 0).1))) := fun j =>
    normalized_inverse_mono (h_loc_24293 j) (Real.exp_le_exp.2 (by linarith))
  have m₀ : ∀ j, affine_row_derivative j (σ 0).1 ∈ theta_coordinate_value_pow_four_transform g r := real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le h₀
  have s₀ : ∀ j, up (lam + 1) (affine_row_derivative j (σ 0).1) ∈ exi_130 (g + r) := mF _ h₀ n₀
  have f₀ := fun j => g2 _ (m₀ j) lam _ (α j) (hα j) blm_100 block_diagonal_adjoint ((height_linear_forms_le _ h₀ n₀).2 j) (h_loc_24293 j)
  have h_loc_7268 : ∀ i j (κ : GermExpressionBound (g + r)), Eqv (K * K * (K * K)) (up (lam + 1) (affine_row_derivative j (σ 0).1))
      (arithmeticAction_1 κ.1 (up (lam + 1) (affine_row_derivative i (σ 0).1))) → has_normalized_inverse_data (2 ^ X ^ c) (α j * κ * (α i)⁻¹).1 := fun i j κ a =>
    normalized_inverse_mono (bilinear_operation_bound _ (s₀ i) _ (s₀ j) _ _ κ _ _ h_le_2659 (f₀ i) (f₀ j) a) fin
  have h_loc_6023 : ∀ i j, up (lam + 1) (affine_row_derivative j (β i I).1) ∈ exi_130 (g + r) := fun i => mF _ (h_loc_5999 i I identity_mem_compatible) (h_mem_2089 I identity_mem_compatible)
  have e1 : ∀ i j, Eqv K (up (lam + 1) (affine_row_derivative j (σ 0).1)) (up (lam + 1) (affine_row_derivative j (β i I).1)) := fun i j => by
    have := hE i _ (reindexed_term_comparison (reindex_sigma_of_admissible j)) (fun v _ => analytic_at_reindex _ v) (maps_to_weight_submonoid (injective_sigma_reindex j))
    rw [h_loc_7492] at this
    refine period_equiv_of_conjugate ?_ (s₀ j) (h_loc_6023 i j) exists_parity_witness
    rw [← sF, ← sF]; exact this
  have valuation_specialization_of_integral_generator : ∀ i, (eve_101 i : ℝ) ^ 2 + 4 ≤ K := fun i =>
    hK ▸ (pow_and_sq_le_exp 0 (eve_101 i) _ (by push_cast; linarith) (by linarith [(P0.eve_101 i).2.1])).2
  have e2 : ∀ i j b, witt_curve_condition (fun u => affine_row_derivative j (β i u).1) b → up (lam + 1) b ∈ exi_130 (g + r) ∧
      Eqv (K * K) (up (lam + 1) (affine_row_derivative j (σ 0).1)) (up (lam + 1) b) := fun i j b hb => by
    obtain ⟨a1, a2⟩ := scalar_tower_growth lam hb fun u hu => (height_linear_forms_le _ (h_loc_5999 i u hu) (h_mem_2089 u hu)).2 j
    have := (hM i j).2.2.2.2.2 (scalar_tower_polynomial_comparison (up (lam + 1) b)) ⟨show sym _ ∈ exi_130 _ by rwa [sym_of_symmetric a1.1], by
      simpa only [cF] using a2⟩
    rw [sF, sym_of_symmetric a1.1] at this
    exact ⟨a1, eqv_trans (e1 i j) (period_equiv_of_conjugate this (h_loc_6023 i j) a1
      (le_trans (by nlinarith [sq_nonneg ((eve_101 i : ℝ) - 2)]) (valuation_specialization_of_integral_generator i))) com_109 com_109⟩
  obtain ⟨δ, hδ, -, h_ne_zero_1125⟩ := (card_budget_le g r g r).2.1 _ _ (hα false) (hα true)
  have weighted_characteristic_integral : ∀ p ∈ S, arithmeticAction_1 δ.1 (sym p.2.1) = polynomial_sum_bound (arithmeticAction_1 (α false).1 (affine_row_derivative false p.2.1)) (arithmeticAction_1 (α true).1 (affine_row_derivative true p.2.1)) :=
    fun p hp => by rw [← h_ne_zero_1125 _ (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le hp false) _ (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le hp true), ← (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).2]
  have sh : ∀ t, exists_bounded_eval_multiple (lam + 1) (a.β t) = sym (σ t).1 := fun t => by rw [h_loc_7492, exists_bounded_eval_multiple, sym_rescale_invariant_form, up_add_glue_neg_eq_self]
  obtain ⟨_, ⟨p, hp, rfl⟩, N, N', n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := adjoin_image_eq_top_of_base_change Γ Γ.subtype π₂ ((fun p => sym p.2.1) '' S) A a (lam + 1) Y δ
    ⟨by linarith, block_diagonal_adjoint.trans (Real.exp_le_exp.2 (by linarith)), by rintro _ ⟨p, hp, rfl⟩; exact (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).1,
      fun γ => ⟨local_condition_of_analytic_continuation commuting_span_involution_bound card_budget_le γ, hπ₂ γ⟩,
      by rintro γ _ ⟨p, hp, rfl⟩; exact ⟨_, commuting_span_involution_bound.local_orbit_comparison.der_100 γ.1 γ.2 p hp, sym_action_equivariant commuting_span_involution_bound h_le_2310 γ hp⟩, hF₂, by
        rintro U hU _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ x hx
        obtain ⟨n, c, γ, H⟩ := h_monic_17 p hp q hq
        rw [H x (hU x hx).1]
        exact sum_mem fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_, U.sub_mem ((hU x hx).2 (γ i)) hx, rfl⟩),
      hgen, ⟨h_loc_2816, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR⟩, ⟨k, by linarith, hch⟩, fun m Q hQ hm hlt => by
        obtain ⟨hξ, -⟩ := h_loc_17868 ((m : ℂ) / Q) (by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
        have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
        obtain ⟨N, a1, a2⟩ := (commuting_span_involution_bound.exists_uniform_integral_span_bound _ (by linarith) _ hξ (log_height_rat_cast_le_1 m Q hQ hm)).1
        rw [sh]
        exact ⟨⟨_, hξ, rfl⟩, N, a1, a2.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩⟩ hδ (by
      have a1 := (arithmetic_action_mem_and_projection exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply hδ (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul _ h₀).1).1
      have a2 := lift_compatibility_of_intertwining _ (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul _ h₀).1 lam _ δ hδ blm_100 block_diagonal_adjoint (height_linear_forms_le _ h₀ n₀).1 (by
        rw [weighted_characteristic_integral _ h₀] at a1 ⊢
        rw [((card_budget_le g r g r).1 _ _).2.2 a1]
        exact normalized_inverse_combine (Real.exp_pos _).le (h_loc_24293 false) (h_loc_24293 true))
      show has_normalized_inverse_data _ (complex_of_rooted_direction_system (sym (act_on_analytic_coordinates δ (a.β 0))))
      rw [sym_action_eq deriv_eq_sub_base_value δ _ (h_loc_2816.2.2 (by rw [hc0]; exact mem_ball_self h_loc_2816.1)), h_loc_7492, sym_rescale_invariant_form]
      refine normalized_inverse_mono a2 ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith))
  refine ⟨s, y, n, β, eve_101, T, π, A, α, ⟨P0.ind, P0.pos, P0.ne, P0.card, P0.exists_integral_commutator_expansion, P0.all, P0.intertwining_operator_comparison, P0.eve_101,
    fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => ⟨fun ⟨B, hB⟩ => ?_, fun h1 => ?_⟩⟩, hF, hgen,
    fun j => ⟨hα j, fun γ hγ => ?_⟩, fun i κ b hκ h1 h2 => h_loc_7268 _ _ κ ?_, _, ⟨p, hp, rfl⟩, ?_, ?_, ?_⟩
  · have key := (hM i j).2.2.1 ((hM i j).2.2.2.1 ⟨max B (Real.exp V₀) ^ c₂,
      (hB.and_eventually (eventually_gt_atTop 0)).mono fun t ⟨⟨γ, hγ, a1⟩, ht⟩ => ⟨γ, ?_⟩⟩)
    · obtain ⟨b, evr_100, def_100⟩ := key
      refine ⟨exists_bounded_eval_multiple (lam + 1) b, add_symmetric_glue_mem (cone_subset_transform_domain evr_100) (scalar_identity_is_symm _), ?_⟩
      refine (((continuous_sym.add continuous_const).tendsto b).comp def_100).congr fun t => ?_
      show sym (F j _) + _ = _
      rw [sF, up_add_glue_neg_eq_self]
    · have hu : (t : ℂ) * I ∈ matrix_point_compatibility := by simpa [matrix_point_compatibility] using ht
      show has_normalized_inverse_data _ (complex_of_rooted_direction_system (sym (act_on_analytic_coordinates γ (F j (β i (t * I)).1))))
      rw [sym_action_eq deriv_eq_sub_base_value γ _ (show sym _ ∈  exi_130 _ by rw [sF]; exact mF _ (h_loc_5999 i _ hu) (h_mem_2089 _ hu) j), sF]
      exact g2 _ (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le (h_loc_5999 i _ hu) j) lam _ γ hγ (le_max_of_le_right blm_100) (le_max_of_le_right block_diagonal_adjoint)
        ((height_linear_forms_le _ (h_loc_5999 i _ hu) (h_mem_2089 _ hu)).2 j) (normalized_inverse_mono a1 (le_max_left _ _))
  · have lower_block_projection_1 : ∀ v : invariant_forms_submodule (configuration_permutation_subgroup g r), sym (reindexed_term_comparison (reindex_sigma_of_admissible j ∘ Fin.castAdd r) v) = local_component_lifting (affine_row_derivative j v) := fun v => sym_reindex _ v
    obtain ⟨b, evr_100, def_100⟩ := (constant_prod_pow_pred_eq_one g (eve_101 i) (fun u => reindexed_term_comparison (reindex_sigma_of_admissible j ∘ Fin.castAdd r) (β i u).1) 1
      (fun u hu => (analytic_at_reindex _ _).comp (analytic_on_nhd_fst (P0.exists_integral_commutator_expansion i).1 u hu))
      (fun u hu => show sym _ ∈ exi_130 _ by rw [lower_block_projection_1]; exact (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le (h_loc_5999 i u hu) j).2) (P0.eve_101 i).1
      (fun _ _ => by simp) fun u hu => by
        have a1 := congrArg local_component_lifting (affine_row_action_equivariant commuting_span_involution_bound h_le_2310 card_budget_le (T i) (h_loc_5999 i u hu) j)
        rw [(arithmetic_action_mem_and_projection exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply ((commuting_span_involution_bound.grp _).2.2 j) (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le (h_loc_5999 i u hu) j)).2.1, h1] at a1
        rw [(P0.eve_101 i).2.2 u hu, act_on_analytic_coordinates, lower_block_projection_1]
        exact congrArg scalar_tower_polynomial_comparison a1).2.2.1 rfl
    exact ⟨sym b, evr_100, ((continuous_sym.tendsto b).comp def_100).congr fun t => lower_block_projection_1 _⟩
  · have a1 : Eqv (K * K * (K * K)) (up (lam + 1) (affine_row_derivative j (σ 0).1)) (arithmeticAction_1 (ρ j γ).1 (up (lam + 1) (affine_row_derivative j (σ 0).1))) := by
      rcases hγ with hγ | ⟨i, rfl⟩
      · obtain ⟨def_101, ist_100⟩ := ((ch _ k a h_loc_2816).1 _ (hch γ hγ)).2.2 _ (reindexed_term_comparison (reindex_sigma_of_admissible j)) (fun v _ => analytic_at_reindex _ v)
          (maps_to_weight_submonoid (injective_sigma_reindex j))
        have a2 : Eqv (2 ^ k) (sym (reindexed_term_comparison (reindex_sigma_of_admissible j) (a.β a.c))) (sym (reindexed_term_comparison (reindex_sigma_of_admissible j) (act_on_analytic_coordinates γ.1 (a.β a.c)))) :=
          ((ch _ k _ def_101).1 _ ist_100).2.1
        rw [sym_reindex, sym_reindex, sym_action_eq deriv_eq_sub_base_value _ _ (h_loc_2816.2.2 (mem_ball_self h_loc_2816.1)), hc0, h_loc_7492, sym_rescale_invariant_form, upper_map_submatrix] at a2
        have a3 : arithmeticAction_1 γ.1.1 (up (g := g + g) (r := r + r) (lam + 1) (sym (σ 0).1)) =
            up (g := g + g) (r := r + r) (lam + 1) (sym (act_on_analytic_coordinates γ.1 (σ 0).1)) := by
          rw [sym_action_equivariant commuting_span_involution_bound h_le_2310 γ h₀]
          exact (arithmetic_action_mem_and_projection exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply (local_condition_of_analytic_continuation commuting_span_involution_bound card_budget_le γ) (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul _ h₀).1).2.2 _ (scalar_identity_is_symm _)
        rw [a3, upper_map_submatrix] at a2
        have le_one_sub_inv_mul := (pow_and_sq_le_exp k 0 (W + 2 * X + 2) (by linarith) (by push_cast; linarith)).1
        have iterate_two_pow_le_ack : (0 : ℝ) ≤ 2 ^ k := by positivity
        refine period_equiv_of_conjugate (κ := 2 ^ k) ?_ (s₀ j) (arithmetic_action_inv_cancel_2 exists_square_decomposition_of_quartic _ (s₀ j)).1 (by nlinarith)
        rw [← upper_half_plane_twist _ h₀ γ j]; exact a2
      · have a2 := (hM i j).2.2.2.2.1
        rw [sF] at a2
        exact eqv_trans (eqv_trans (e1 i j) (period_equiv_of_conjugate a2 (h_loc_6023 i j) (arithmetic_action_inv_cancel_2 exists_square_decomposition_of_quartic _ (h_loc_6023 i j)).1 (valuation_specialization_of_integral_generator i)) com_109 com_109)
          (arithmetic_action_preserves_equiv valuation_aeval_eq_one_map (period_equiv_of_conjugate (eqv_symm (e1 i j)) (h_loc_6023 i j) (s₀ j) (by nlinarith)) (h_loc_6023 i j) (s₀ j) mul_106 _)
          (by linarith) (by linarith)
    refine ⟨h_loc_7268 j j _ a1, h_loc_7268 j j _ (eqv_symm ?_)⟩
    have a2 := arithmetic_action_preserves_equiv valuation_aeval_eq_one_map a1 (s₀ j) (arithmetic_action_inv_cancel_2 exists_square_decomposition_of_quartic _ (s₀ j)).1 h_le_2659 (ρ j γ)⁻¹
    rwa [(arithmetic_action_inv_cancel_2 exists_square_decomposition_of_quartic _ (s₀ j)).2] at a2
  · obtain ⟨a1, a2⟩ := e2 i false b h1
    obtain ⟨-, a3⟩ := e2 i true _ h2
    rw [show up (lam + 1) (arithmeticAction_1 κ.1 b) = arithmeticAction_1 κ.1 (up (lam + 1) b) from
      ((arithmetic_action_mem_and_projection exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply hκ h1.1).2.2 _ (scalar_identity_is_symm _)).symm] at a3
    exact eqv_trans a3 (arithmetic_action_preserves_equiv valuation_aeval_eq_one_map (eqv_symm a2) a1 (s₀ false) mul_106 κ) (by linarith) (by linarith)
  · have : N ≤ X ^ c := by exact_mod_cast (show (N : ℝ) ≤ X ^ c by linarith)
    obtain ⟨γ, a1, a2⟩ := polynomial_bound_by_sixth_power
    simp only [← (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).2]
    exact ⟨γ, a1, a2.trans (Submodule.span_mono fun _ ⟨a3, B, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ =>
      ⟨a3, B, fun i j => (le_one_sub_inv_mul i j).trans (Nat.cast_le.2 this), iterate_two_pow_le_ack⟩)⟩
  · have : N' ≤ 2 ^ X ^ c := by exact_mod_cast power_growth_estimate_of_le_pow.trans (family_count_of_projector_bound (n := X ^ c) (by push_cast; linarith))
    simp only [← weighted_characteristic_integral p hp]
    exact le_trans eight_mul_sq_le_add_three_cube (Submodule.span_mono fun _ ⟨a3, B, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ =>
      ⟨a3, B, fun i j => (le_one_sub_inv_mul i j).trans (Nat.cast_le.2 this), iterate_two_pow_le_ack⟩)
  · rintro _ ⟨q, hq, rfl⟩
    simp only [← (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).2, ← (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul q hq).2]
    exact mixed_sum_le_cube _ ⟨q, hq, rfl⟩

end is_admissible_matrix.galois_equivariant_correspondence_growth
