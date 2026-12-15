import P.TransferInvariantValuationPredicate_M68763

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.differential_independence_3
open MvPolynomial hiding funext
open Matrix Complex finite_scale_index.Z.Ari_100 finite_scale_index.analytic_matrix_data.K
open finite_scale_index.fib_100 (generated_le_of_subset inverse_action_action local_conjugacy_of_period_lattice)
open finite_scale_index.analytic_on_complex_ball (smooth_continuity_condition_2)
open finite_scale_index.analytic_on_complex_ball.P (matrix_mul_action_eq_comp_apply one_matrix_action)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.analytic_matrix_data (height_estimate_of_quartic_duplication)
open finite_scale_index.W (TaggedMatrixPreservation)
open finite_scale_index.H (aeval_preserves_congruence)
open SiegelGeometry.F (exists_valuation_comparison_family)
variable {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {M N w r Δ s : ℕ} {x y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ}

theorem sandwiched_adjoint_mem : D.dyadic_quadratic_valuation_bound U x ≤ D.n :=
  (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
theorem exists_uniform_height_constants (dg : height_bound_condition_3) (ind : analytic_differentiability_condition_3) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (E : TaggedMatrixPreservation D 3 w z Δ) (L : Sig_100 D Γ M) (h : D.lie_subspace_compatible U x) {δ₀ C₀ : ℕ}
    (b : ∀ k, log_height_le_finrank_mul (exists_local_analytic_test D Γ k) (D.analytic_sequence_of_auxiliary_hypotheses U x) (δ₀ * (k + C₀) ^ D.dyadic_quadratic_valuation_bound U x)) : ∃ δ C, δ ≤ (Δ + D.n) ^ (2 * D.n) * δ₀ ∧ BoundedTranscendenceData D Γ U x δ ∧
    (∀ k, has_independent_restrictions (exists_local_analytic_test D Γ (w * (k + C))) (D.analytic_sequence_of_auxiliary_hypotheses U x) (δ * (k + D.dyadic_quadratic_valuation_bound U x).choose (D.dyadic_quadratic_valuation_bound U x))) ∧
    ∀ k j (g : Fin (δ * (k + 1) ^ D.dyadic_quadratic_valuation_bound U x + 1) → complex_coordinate_condition D.n ℝ → ℂ), ∀ h ∈ exists_local_analytic_test D Γ j, (∃ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U x, h y ≠ 0) →
      (∀ i, g i ∈ exists_local_analytic_test D Γ (j + w * k) ∧ ∃ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic ∧ ∀ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U x, ∀ t : ℂ, h y ≠ 0 →
        P.eval₂ (eval (t • z y)) (t ^ k * g i y / h y) = 0) → ∃ a : _ → ℂ, a ≠ 0 ∧ ∀ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U x, ∑ i, a i * g i y = 0 := by
  obtain ⟨-, -, -, wei_121, wd⟩ := E.pos
  obtain ⟨δ, C, -, a, c⟩ := dg _ _ (exists_local_analytic_test D Γ) _ z w _ δ₀ C₀ (transfer_invariant_valuation_predicate D Γ) (field_condition_of_nonempty_compatible (count_le_succ_height_mul_pi D U x h).2.2.2.2.2.2.2.1 ⟨x, mem_own_neighborhood h.1⟩) wei_121
    (fun i => analytic_tests_antitone L.2.2.2 (E.exists_valuation_comparison_family i)) (fun k f a => (E.int M k f L.1 (analytic_tests_antitone L.2.2.1 a)).imp fun P p =>
      ⟨p.1, fun m => (p.2.1 m).1, fun y m => p.2.2 y m.1⟩) (ind D 3 w r z Δ U x E h) b
  have k : ∀ t ≤ Δ + D.n, t ^ D.dyadic_quadratic_valuation_bound U x ≤ (Δ + D.n) ^ D.n := fun t a =>
    (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) sandwiched_adjoint_mem)
  exact ⟨δ, C, a.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul ((Nat.factorial_le_pow _).trans (k _ (sandwiched_adjoint_mem.trans
    (Nat.le_add_left _ _)))) (k w (by omega))).trans_eq (by rw [two_mul, pow_add]))), c⟩

theorem field_product_uniform_bound (ub : graded_vanishing_filtration_bound_2) (dg : height_bound_condition_3) (ind : analytic_differentiability_condition_3) (bounded_aeval_int : absolute_value_hypothesis) (al : alg_of_size_of_invariant_siegel_quot) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (definable_of_prime_presentations : F.exists_general_position_point_in_open) : polynomial_differentiation_condition := by
  intro D w r z Δ Γ M U x d s E L h dl local_orbit_comparison
  classical
  obtain ⟨y₀, -, frame_residual, gen⟩ := definable_of_prime_presentations D U x _ h isOpen_univ ⟨x, trivial, mem_own_neighborhood h.1⟩
  obtain ⟨M0, lie_word_functional_list, l1, exists_square_decomposition_of_quartic⟩ := id L
  obtain ⟨Q, _, ρ, r1, r2, -⟩ := exists_edge_representatives M0 le_rfl (le_refl (D.norm_kronecker_eq_mul 3))
  obtain ⟨P, hP⟩ : ∃ P : matrix_transformation_group D.n → Prop, ∀ γ, P γ ↔ ∃ g ∈ Γ, arithmeticAction_1 (g * γ) '' D.analytic_sequence_of_auxiliary_hypotheses U x = D.analytic_sequence_of_auxiliary_hypotheses U x := ⟨_, fun _ => Iff.rfl⟩
  have p1 : ∀ g ∈ Γ, ∀ γ, P (g * γ) → P γ := fun g a γ p =>
    let ⟨g', b, e⟩ := (hP _).1 p; (hP _).2 ⟨g' * g, mul_mem b a, by rwa [mul_assoc]⟩
  obtain ⟨Z, int_109⟩ : ∃ Z : Set (complex_coordinate_condition D.n ℝ), ∀ y, y ∈ Z ↔ ∃ γ ∈ D.norm_kronecker_eq_mul 3, ¬ P γ ∧ y ∈ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U x :=
    ⟨{y | ∃ γ ∈ D.norm_kronecker_eq_mul 3, ¬ P γ ∧ y ∈ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U x}, fun _ => Iff.rfl⟩
  have map_zeta_ratio_inv_action : ∀ g ∈ Γ, ∀ y ∈ Z, arithmeticAction_1 g y ∈ Z := fun g a y m => by
    obtain ⟨γ, b, n, y', m', rfl⟩ := (int_109 _).1 m
    exact (int_109 _).2 ⟨g * γ, mul_mem (exists_square_decomposition_of_quartic a) b, mt (p1 g a γ) n, y', m', matrix_mul_action_eq_comp_apply _ _ _⟩
  have determinant_product_equations_of_fintype : ∀ Λ ≤ Γ, mem_of_iterate_smul_relation Λ Z = Z := fun Λ l => Set.Subset.antisymm (by rintro _ ⟨g, a, y, m, rfl⟩; exact map_zeta_ratio_inv_action g (l a) y m)
    fun _ => mem_orbit_closure_of_mem
  have unit_equation_ratio_height_le : ∀ a ∈ D.norm_kronecker_eq_mul 3, P a → arithmeticAction_1 a y₀ ∉ Z := fun a b p m => by
    obtain ⟨γ, c, n, y, m, e⟩ := (int_109 _).1 m
    obtain ⟨g, u, v⟩ := (hP _).1 p
    refine n ((hP _).2 ⟨g, u, Eq.trans ?_ v⟩)
    rw [show g * a = g * γ * (γ⁻¹ * a) by group, finite_scale_index.L.matrix_mul_action_eq_comp_apply (g * γ),
      gen (γ⁻¹ * a) (mul_mem (inv_mem c) b) (by rwa [matrix_mul_action_eq_comp_apply, ← e, inverse_action_action])]
  obtain ⟨C, hC⟩ := ub D Γ (D.norm_kronecker_eq_mul 3) M _ Z y₀ (s.filter fun a => a ∈ D.norm_kronecker_eq_mul 3 ∧ P a) L ⟨M0, lie_word_functional_list, l1.trans exists_square_decomposition_of_quartic, le_rfl⟩ exists_square_decomposition_of_quartic
    (fun _ a => a.1) (field_condition_of_nonempty_compatible (count_le_succ_height_mul_pi D U x h).2.2.2.2.2.2.2.1 ⟨_, frame_residual⟩) frame_residual ⟨closed_iff_separated_by_functions.2 ⟨fun y m => by
      obtain ⟨γ, b, -, y', m', rfl⟩ := (int_109 _).1 m
      exact rescaled_vector_mem b m'.1, fun y m n => by
      obtain ⟨j, f, a, b, c⟩ := projection_of_general_position (transfer_invariant_valuation_predicate D (D.norm_kronecker_eq_mul M)) (y := y) ((Set.toFinite {q | ¬ P (ρ q)}).image fun q =>
        mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (arithmeticAction_1 (ρ q) '' D.analytic_sequence_of_auxiliary_hypotheses U x)) (by
          rintro _ ⟨q, v, rfl⟩
          obtain ⟨U', a, b⟩ := exists_ring_maps_with_nilpotent_images (r1 q) h
          beta_reduce
          rw [b]
          refine exists_iterated_relation_witness bounded_aeval_int al M0 lie_word_functional_list a m ?_
          rintro ⟨g, u, y', m', rfl⟩
          exact n (map_zeta_ratio_inv_action g (l1 u) y' ((int_109 _).2 ⟨_, r1 q, v, b.ge m'⟩)))
      refine ⟨f, a.1, fun y m => b y ?_, c⟩
      obtain ⟨γ, u, n, y', m', rfl⟩ := (int_109 _).1 m
      obtain ⟨q, v⟩ := r2 γ u
      exact ⟨_, ⟨q, fun p => n (p1 _ (inv_mem (l1 v)) γ (by rwa [show (γ * (ρ q)⁻¹)⁻¹ * γ = ρ q by group])), rfl⟩, _, v, _,
        ⟨y', m', rfl⟩, by rw [← matrix_mul_action_eq_comp_apply, inv_mul_cancel_right]⟩⟩, determinant_product_equations_of_fintype _ l1⟩ (determinant_product_equations_of_fintype _ le_rfl)
    (fun a m => let ⟨u, v⟩ := (Finset.mem_filter.1 m).2; ⟨u, unit_equation_ratio_height_le a u v⟩)
    (fun m => unit_equation_ratio_height_le 1 (one_mem _) ((hP _).2 ⟨1, one_mem _, by rw [one_mul, finite_scale_index.L.one_matrix_action]⟩) (by rwa [one_matrix_action]))
    fun γ u => (em (P γ)).symm.imp (fun n y m => (int_109 _).2 ⟨γ, u, n, m⟩) fun p => by
      obtain ⟨g, a, e⟩ := (hP _).1 p
      obtain ⟨t, t1, t2⟩ := local_orbit_comparison _ (mul_mem (exists_square_decomposition_of_quartic a) u) e
      exact ⟨t, Finset.mem_filter.2 ⟨t1, inv_mem_iff.1 ((mul_mem_cancel_left (mul_mem (exists_square_decomposition_of_quartic a) u)).1 (exists_square_decomposition_of_quartic t2)),
        (hP _).2 ⟨_, t2, by rwa [inv_mul_cancel_right]⟩⟩, (mul_mem_cancel_left a).1 (by rwa [← mul_assoc])⟩
  obtain ⟨δ, -, a, b, -⟩ := exists_uniform_height_constants dg ind count_le_succ_height_mul_pi E L h (δ₀ := s.card * d) (C₀ := C + 1) fun k => local_bound_mono (hC k _ (dl _))
    subset_rfl subset_rfl ((Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)).trans_eq (mul_assoc _ _ _).symm)
  exact fun k => local_bound_mono (b k) subset_rfl subset_rfl (Nat.mul_le_mul_right _ (a.trans_eq (mul_assoc _ _ _).symm))

theorem lie_102 (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : SiegelGeometry.F.prime_level_subgroup_1) (p2 : SiegelGeometry.F.BinaryPolynomial_1) {A κ : Type} [Fintype κ] {X W : Set A} {θ : A → κ → ℂ} {𝒯} (h : SiegelGeometry.F.ProjectiveImageCriterion X θ 𝒯)
    (s : SiegelGeometry.F.matrix_domain_condition X (exists_valuation_comparison_family θ) W) {𝒞 : Set (Set A)} (c : 𝒞.Countable) (cl : ∀ Y ∈ 𝒞, SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family θ) Y) (le : W ⊆ ⋃₀ 𝒞) :
    ∃ Y ∈ 𝒞, W ⊆ Y := by
  choose! t ht using fun Y m => ((ad_mul_vec_eq_inclusion_mul_ad_mul_projection A κ X θ).1 Y (cl Y m)).1
  obtain ⟨p, m, e⟩ := (p2 A κ X θ 𝒯 h).1 W _ s (c.biUnion fun Y _ => show (Subfield.closure (t Y : Set ℂ) : Set ℂ).Countable from
    Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))
  obtain ⟨Y, a, b⟩ := le m
  refine ⟨Y, a, fun y n => by_contra fun u => ?_⟩
  obtain ⟨_, ⟨k, P, p1, p2, rfl⟩, v, v'⟩ := (closed_iff_separated_by_functions.1 (ht Y a)).2 y (e n).1 u
  exact v' ((e n).2 _ ⟨k, P, p1, fun m => Set.mem_biUnion a (p2 m), rfl⟩ (v p b))

section
variable {δ δ' : Fin s → transform_compatible D.n ℚ}
theorem mem_stabilizer_of_le {v : complex_coordinate_condition D.n ℚ} : v ∈ fixes_complex_span δ ↔ ∀ j, δ j *ᵥ v = v := by
  simp only [fixes_complex_span, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
theorem mem_fixed_space_iff : y ∈ derivation_residue_set (fixes_complex_span δ) ↔ ∀ j, aeval_preserves_congruence D (δ j) y = y :=
  ⟨fun h j => (L.mul_vec_mem_of_generators (W := LinearMap.eqLocus (exists_positive_trace_ratio (δ j)).mulVecLin .id)).2 (fun v a => (L.lifted_matrix_mul_vec _ v).trans
    (congrArg cartier_operator_of_perfect_field (mem_stabilizer_of_le.1 a j))) h, fun h => L.mem_real_span_of_rational_duals.2 fun φ => mem_stabilizer_of_le.2 fun j =>
      (L.linear_map_comp_rat_mul_vec φ _ y).symm.trans (congrArg (φ ∘ ·) (h j))⟩
theorem small_range_of_fixed_family (i : ∀ j, D.OrderedFamilyIso D (δ j)) (m : x ∈ D.X) (h : ∀ j, aeval_preserves_congruence D (δ j) x = x) : D.SmallRangeSequence (fixes_complex_span δ) x :=
  ⟨m, fun v a v' a' => mem_stabilizer_of_le.2 fun j => (L.SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (i j).2.2.1 v v').trans (by rw [mem_stabilizer_of_le.1 a j, mem_stabilizer_of_le.1 a' j]), mem_fixed_space_iff.2 h⟩
theorem mem_fixed_locus_iff (h : ∀ j, aeval_preserves_congruence D (δ j) x = x) : y ∈ D.analytic_sequence_of_auxiliary_hypotheses (fixes_complex_span δ) x ↔ y ∈ D.X ∧ ∀ j, aeval_preserves_congruence D (δ j) y = y :=
  and_congr_right fun _ => (Submodule.sub_mem_iff_left _ (mem_fixed_space_iff.2 h)).trans mem_fixed_space_iff
def integral_matrix_candidates (δ : Fin s → transform_compatible D.n ℚ) : Set (complex_coordinate_condition D.n ℝ) := {y ∈ D.X | ∀ j, ∃ γ ∈ D.norm_kronecker_eq_mul 3, aeval_preserves_congruence D (δ j) y = arithmeticAction_1 γ y}
theorem integral_matrix_candidates_mono (h : ∀ j, ∃ β ∈ D.norm_kronecker_eq_mul 3, δ' j = inv_height_bound_iff_mul_mem β * δ j) : integral_matrix_candidates δ ⊆ integral_matrix_candidates δ' := fun y m => ⟨m.1, fun j =>
  let ⟨β, b, e⟩ := h j; let ⟨γ, c, e'⟩ := m.2 j; ⟨β * γ, mul_mem b c, by rw [e, paired_matrix_action_mul, e', eval_mul_arithmetic_action, matrix_mul_action_eq_comp_apply]⟩⟩
variable (i : ∀ j, D.OrderedFamilyIso D (δ j)) (l : ∀ j, ∀ γ ∈ D.norm_kronecker_eq_mul M, ∃ β ∈ D.norm_kronecker_eq_mul 3, δ j * inv_height_bound_iff_mul_mem γ = inv_height_bound_iff_mul_mem β * δ j)
include i l
theorem exists_equations_for_integral_candidates (cn : smooth_continuity_condition_2) (c : HomogeneousConePresentation D) (E : TaggedMatrixPreservation D 3 w z Δ) (lie_word_functional_list : 3 ∣ M) : ∃ T ⊆ exists_local_analytic_test D (D.norm_kronecker_eq_mul M) (w + w),
    {y ∈ D.X | ∀ f ∈ T, f y = 0} = integral_matrix_candidates δ := by
  have f := fun j a b => mul (transfer_invariant_valuation_predicate D (D.norm_kronecker_eq_mul M)) (analytic_tests_antitone (generated_le_of_subset lie_word_functional_list) (E.exists_valuation_comparison_family a)) (exists_level_multiple_for_transform cn c (i j) (l j) (E.exists_valuation_comparison_family b)) rfl
  have n : ∀ y ∈ D.X, z y ≠ 0 := fun y m e => (E.exists_nilpotent_stabilizer y m).elim fun a h => h.1 (by rw [e, dotProduct_zero])
  refine ⟨Set.range fun p : Fin s × Fin r × Fin r => (fun y => z y p.2.1 * height_estimate_of_quartic_duplication D (exists_positive_trace_ratio (δ p.1)) w (z · p.2.2) y) -
    fun y => z y p.2.2 * height_estimate_of_quartic_duplication D (exists_positive_trace_ratio (δ p.1)) w (z · p.2.1) y, Set.range_subset_iff.2 fun p =>
      (fg_adjoin_and_is_transcendence_basis (transfer_invariant_valuation_predicate D (D.norm_kronecker_eq_mul M)) _).sub_mem (f _ _ _) (f _ _ _), Set.ext fun y => and_congr_right fun m => ?_⟩
  simp only [Set.forall_mem_range, Prod.forall, Pi.sub_apply, sub_eq_zero, height_estimate_of_quartic_duplication, mul_div_assoc']
  refine forall_congr' fun j => ?_
  simp only [div_left_inj' (pow_ne_zero w (automorphy_factor_action cn (finite_family_of_ordered_iso (i j)) m).1)]
  refine ⟨fun h => E.sep _ m _ (mul_vec_apply_mem_subring (i j) m) ?_, fun ⟨γ, g, e⟩ a b => ?_⟩
  · obtain ⟨a, a0⟩ := Function.ne_iff.1 (n y m)
    have a1 : z (aeval_preserves_congruence D (δ j) y) a ≠ 0 := fun e => n _ (mul_vec_apply_mem_subring (i j) m) (funext fun b =>
      (mul_eq_zero.1 ((h a b).trans (mul_eq_zero_of_right _ e))).resolve_left a0)
    exact homogeneous_elimination_of_weighted_matrix a0 a1 fun b => (div_eq_div_iff a1 a0).2 ((mul_comm _ _).trans (h a b))
  · rw [show exists_positive_trace_ratio (δ j) *ᵥ y = _ from e, show z (arithmeticAction_1 γ y) a = _ from (E.exists_valuation_comparison_family a).2 γ g y m,
      show z (arithmeticAction_1 γ y) b = _ from (E.exists_valuation_comparison_family b).2 γ g y m]
    ring
theorem fixed_point_theta_estimate (al : alg_of_size_of_invariant_siegel_quot) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : SiegelGeometry.F.prime_level_subgroup_1) (p2 : SiegelGeometry.F.BinaryPolynomial_1) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) {κ : Type} [Fintype κ]
    {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯} (b : D.Base M θ 𝒯) (m : x ∈ D.X) (h : ∀ j, aeval_preserves_congruence D (δ j) x = x) :
    Maximal (fun W => SiegelGeometry.F.matrix_domain_condition D.X (exists_valuation_comparison_family θ) W ∧ W ⊆ integral_matrix_candidates δ) (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses (fixes_complex_span δ) x)) := by
  have A := al D M _ θ 𝒯 M0 lie_word_functional_list b
  have exists_uniform_rank_threshold : ∀ j β γ y, δ j * inv_height_bound_iff_mul_mem β = inv_height_bound_iff_mul_mem γ * δ j → aeval_preserves_congruence D (δ j) (arithmeticAction_1 β y) = arithmeticAction_1 γ (aeval_preserves_congruence D (δ j) y) := fun j β γ y e => by
    rw [← eval_mul_arithmetic_action, ← eval_mul_arithmetic_action, ← paired_matrix_action_mul, e, paired_matrix_action_mul]
  refine ⟨⟨(A _ _ (L.lie_compatible_of_small_range (small_range_of_fixed_family i m h))).1, ?_⟩, fun W ⟨sigma_mem_subring, le⟩ ge => ?_⟩
  · rintro _ ⟨β, u, y, n, rfl⟩
    refine ⟨rescaled_vector_mem u n.1, fun j => ?_⟩
    obtain ⟨γ, g, e⟩ := l j β u
    exact ⟨γ * β⁻¹, mul_mem g (inv_mem (generated_le_of_subset lie_word_functional_list u)), by rw [exists_uniform_rank_threshold j β γ y e, ((mem_fixed_locus_iff h).1 n).2, matrix_mul_action_eq_comp_apply, inverse_action_action]⟩
  haveI : Countable (transform_compatible D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  haveI : Countable (matrix_transformation_group D.n) := Units.val_injective.countable
  obtain ⟨_, ⟨γ, ⟨g, -⟩, rfl⟩, sub⟩ := lie_102 ad_mul_vec_eq_inclusion_mul_ad_mul_projection p2 b.model sigma_mem_subring ((Set.to_countable {γ : Fin s → matrix_transformation_group D.n | (∀ j, γ j ∈ D.norm_kronecker_eq_mul 3) ∧
      ∃ y ∈ D.X, ∀ j, aeval_preserves_congruence D (inv_height_bound_iff_mul_mem (γ j) * δ j) y = y}).image fun γ => mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {y ∈ D.X | ∀ j, aeval_preserves_congruence D (inv_height_bound_iff_mul_mem (γ j) * δ j) y = y}) (by
    rintro _ ⟨γ, ⟨g, y, n, e⟩, rfl⟩
    beta_reduce
    rw [← show D.analytic_sequence_of_auxiliary_hypotheses (fixes_complex_span fun j => inv_height_bound_iff_mul_mem (γ j) * δ j) y = _ from Set.ext fun _ => mem_fixed_locus_iff e]
    exact (A _ _ (L.lie_compatible_of_small_range (small_range_of_fixed_family (fun j => ordered_family_iso_mul_1 (congruence_subgroup_decomposition (g j)) (i j)) n e))).1.1) fun y n => by
    choose γ g e using (le n).2
    have : ∀ j, aeval_preserves_congruence D (inv_height_bound_iff_mul_mem (γ j)⁻¹ * δ j) y = y := fun j => by rw [paired_matrix_action_mul, e, eval_mul_arithmetic_action, inverse_action_action]
    exact ⟨_, ⟨fun j => (γ j)⁻¹, ⟨fun j => inv_mem (g j), y, (le n).1, this⟩, rfl⟩, mem_orbit_closure_of_mem ⟨(le n).1, this⟩⟩
  obtain ⟨β, u, x, n, rfl⟩ := sub (ge (mem_orbit_closure_of_mem (mem_own_neighborhood m)))
  refine sub.trans ?_
  rintro _ ⟨β', u', y, n', rfl⟩
  refine ⟨β' * β⁻¹, mul_mem u' (inv_mem u), _, (mem_fixed_locus_iff h).2 ⟨rescaled_vector_mem u n'.1, fun j => ?_⟩, by rw [matrix_mul_action_eq_comp_apply, inverse_action_action]⟩
  obtain ⟨ε, v, e⟩ := l j β u
  have k : ∀ y, aeval_preserves_congruence D (inv_height_bound_iff_mul_mem (γ j) * δ j) y = y → arithmeticAction_1 (β * γ j) (aeval_preserves_congruence D (δ j) y) = arithmeticAction_1 β y := fun y a => by
    rw [matrix_mul_action_eq_comp_apply, ← eval_mul_arithmetic_action (γ j), ← paired_matrix_action_mul, a]
  rw [exists_uniform_rank_threshold j β ε y e, arithmetic_action_free v (mul_mem (generated_le_of_subset lie_word_functional_list u) (g j)) (mul_vec_apply_mem_subring (i j) n.1)
    ((exists_uniform_rank_threshold j β ε x e).symm.trans ((h j).trans (k x (n.2 j)).symm)), k y (n'.2 j)]
end

theorem rel_index_bound_and_finite_cover (ad : dedekind_domain_condition_22) {A κ ι : Type} [Fintype κ] {X Y : Set A} {θ : A → κ → ℂ} {𝒯 𝓕 k₀} (G : ProjectiveGradedGenerators X θ 𝒯 𝓕 k₀) (S : Finset ι)
    {W : ι → Set A} {d C : ι → ℕ} {e δ₀ : ℕ} (h : ∀ i ∈ S, SiegelGeometry.F.matrix_domain_condition X (exists_valuation_comparison_family θ) (W i) ∧ W i ⊆ Y ∧ (∀ j ∈ S, W i ⊆ W j → i = j) ∧
      ∀ k, has_independent_restrictions (𝓕 (w * (k + C i))) (W i) (d i * (k + e).choose e)) (u : ideal_tuple_condition 𝓕 Y e δ₀) :
    ∑ i ∈ S, d i ≤ e.factorial * (2 * w + 1) ^ e * δ₀ := by
  obtain ⟨C₁, a⟩ := ad A κ X θ 𝒯 𝓕 k₀ G _ (fun t => W (S.equivFin.symm t)) (fun t => (h _ (Subtype.mem _)).1) fun t t' b =>
    S.equivFin.symm.injective (Subtype.ext ((h _ (Subtype.mem _)).2.2.1 _ (Subtype.mem _) b))
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106⟩ : ∃ K, C₁ ≤ K ∧ ∀ i ∈ S, C i ≤ K := ⟨C₁ + S.sup C, Nat.le_add_right _ _, fun i m =>
    (Finset.le_sup m).trans (Nat.le_add_left _ _)⟩
  have b := independent_restrictions_le_height_bound (a (w * (2 * K)) (fun t => d (S.equivFin.symm t) * (2 * K - C (S.equivFin.symm t) + e).choose e) fun t => by
    have := (h _ (S.equivFin.symm t).2).2.2.2 (2 * K - C (S.equivFin.symm t))
    rwa [Nat.sub_add_cancel ((mul_106 _ (Subtype.mem _)).trans (by omega))] at this)
    (local_bound_mono (u _) subset_rfl (Set.iUnion_subset fun t => (h _ (Subtype.mem _)).2.1) le_rfl)
  rw [S.equivFin.symm.sum_comp fun i : S => d i * (2 * K - C i + e).choose e,
    Finset.sum_coe_sort S fun i => d i * (2 * K - C i + e).choose e] at b
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos K.succ_pos e)
  calc _ ≤ e.factorial * ∑ i ∈ S, d i * (2 * K - C i + e).choose e := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun i m => ?_
        rw [mul_left_comm, ← Nat.ascFactorial_eq_factorial_mul_choose]
        exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by have := mul_106 i m; omega) _).trans (Nat.pow_succ_le_ascFactorial _ _))
    _ ≤ e.factorial * (δ₀ * ((2 * w + 1) * (K + 1)) ^ e) := Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by nlinarith) _)))
    _ = _ := by rw [mul_pow, Nat.succ_eq_add_one]; ring

theorem prime_level_binary_polynomial_condition (cn : smooth_continuity_condition_2) (ch : holds_after_finite_extension.differential_continuity_condition_36) (exists_common_pullback_ring : prime_field_condition_10) (ad : dedekind_domain_condition_22) (dg : height_bound_condition_3) (ind : analytic_differentiability_condition_3) (bounded_aeval_int : absolute_value_hypothesis) (al : alg_of_size_of_invariant_siegel_quot) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy)
    (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : SiegelGeometry.F.prime_level_subgroup_1) (p2 : SiegelGeometry.F.BinaryPolynomial_1) : scaling_hypothesis := by
  refine fun n s => ⟨n * n * s + n + (n.factorial + 2 * n + (1 + n ^ 2 + 3 * n ^ 2)), fun D w r z Δ N M m x δ nn E M0 exists_monic_division_degree_bound h inj => ?_⟩
  classical
  obtain ⟨c, -⟩ := ch D
  have lie_word_functional_list := (dvd_mul_right 3 _).trans exists_monic_division_degree_bound
  obtain ⟨-, -, -, wei_121, wd⟩ := E.pos
  obtain ⟨_, θ, 𝒯, b⟩ := bounded_aeval_int D M M0 lie_word_functional_list
  obtain ⟨K, G⟩ := exists_projective_graded_generators b
  have I := fun i j => ordered_family_iso_of_lift ((h i).2 j).2.1.2.1.isUnit ((h i).2 j).1.1 ((h i).2 j).1.2
  choose A A' a1 a2 using fun i j => ((h i).2 j).2.1.2.2
  replace a1 : ∀ i j, finite_type_countable_fibre_relations _ (A i j) = N • δ i j := fun i j => (a1 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)
  replace a2 : ∀ i j, N • (δ i j)⁻¹ ∈ matrix_degree_condition_1 D.n := fun i j => ⟨_, (a2 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
  have l : ∀ i j, ∀ γ ∈ D.norm_kronecker_eq_mul M, ∃ β ∈ D.norm_kronecker_eq_mul 3, δ i j * inv_height_bound_iff_mul_mem γ = inv_height_bound_iff_mul_mem β * δ i j := fun i j γ g => by
    obtain ⟨S, s1, s2⟩ := affine_relation_arithmetic_action (I i j) ⟨_, a1 i j⟩ (a2 i j) exists_monic_division_degree_bound (exists_entry_sub_one_eq_mul g)
    obtain ⟨β, evr_100, blm_100⟩ := exists_witness_of_equiv_pullbacks (ordered_family_iso_mul_1 (ordered_family_iso_mul_1 (I i j) (congruence_subgroup_decomposition g)) (ordered_family_iso_inv (I i j))) s1 s2
    exact ⟨β, evr_100, by rw [blm_100, nonsing_inv_mul_cancel_right _ _ (is_unit_det_of_ordered_family_iso (I i j))]⟩
  have am := fun i => small_range_of_fixed_family (I i) (h i).1 fun j => ((h i).2 j).2.2
  have homogeneous_relation_matrix := fun i => fixed_point_theta_estimate (I i) (l i) al ad_mul_vec_eq_inclusion_mul_ad_mul_projection p2 M0 lie_word_functional_list b (h i).1 fun j => ((h i).2 j).2.2
  have mollify_support_and_fderiv := fun i => (al D M _ θ 𝒯 M0 lie_word_functional_list b _ _ (L.lie_compatible_of_small_range (am i))).2
  obtain ⟨t1, t2⟩ := al D M _ θ 𝒯 M0 lie_word_functional_list b ⊤ D.y₀ ⟨analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients, fun _ _ _ _ => trivial, fun _ _ => L.mem_derivation_residue_set_top⟩
  rw [show mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact rescaled_vector_mem g n.1)
    fun y n => mem_orbit_closure_of_mem ⟨n, L.mem_derivation_residue_set_top⟩] at t1 t2
  have de : D.dyadic_quadratic_valuation_bound ⊤ D.y₀ = W.differential_anticommutes_with_action D := by rw [IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, inf_eq_right.2 fun _ _ => L.mem_derivation_residue_set_top]; rfl
  have pow_mem_span_of_homogeneous : ∀ i e, ideal_tuple_condition (exists_local_analytic_test D (D.norm_kronecker_eq_mul M)) (⋃₀ {W | SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) W = e ∧ Maximal (fun W => SiegelGeometry.F.matrix_domain_condition D.X (exists_valuation_comparison_family θ) W ∧ W ⊆ integral_matrix_candidates (δ i)) W})
      e (Δ * M ^ D.n ^ 2 * ((w + w) * w + 1) ^ D.dyadic_quadratic_valuation_bound ⊤ D.y₀ ^ 2) := fun i e => by
    obtain ⟨T, u, v⟩ := exists_equations_for_integral_candidates (I i) (l i) cn c E lie_word_functional_list
    rw [← v, ← t2]
    refine exists_common_pullback_ring _ _ _ θ 𝒯 _ K G _ T _ w _ e t1 (fun k f a => by_contra fun n => ?_) u (by omega) wei_121 fun y n => ?_
    · refine (E.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
        (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
      rw [t2, de]
      exact Nat.lt_succ_self _
    · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z y = 0 => (E.exists_nilpotent_stabilizer y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
      exact ⟨_, analytic_tests_antitone (generated_le_of_subset lie_word_functional_list) (E.exists_valuation_comparison_family a), a0⟩
  choose d C _ d1 d2 _ using fun i => exists_uniform_height_constants dg ind count_le_succ_height_mul_pi E ⟨M0, lie_word_functional_list, le_rfl, generated_le_of_subset lie_word_functional_list⟩ (L.lie_compatible_of_small_range (am i)) fun k =>
    local_bound_mono (pow_mem_span_of_homogeneous i _ k) subset_rfl (fun y n => ⟨_, ⟨mollify_support_and_fderiv i, homogeneous_relation_matrix i⟩, mem_orbit_closure_of_mem n⟩) le_rfl
  refine ⟨d, ?_, fun i => ⟨am i, d1 i⟩⟩
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + M + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : ∀ t, t < Y ^ t := fun t => Nat.lt_pow_self (by omega)
  have projection_eq_of_bracket_eq_zero : ∀ e e', e ≤ e' → M ^ e ≤ Y ^ e' := fun e e' v => (p1 M 1 e e' (by rw [pow_one]; omega) v).trans_eq (by rw [one_mul])
  rw [← hY, ← Finset.sum_fiberwise Finset.univ fun i => ((fun j a b => (A i j a b : ZMod M), ⟨D.dyadic_quadratic_valuation_bound (fixes_complex_span (δ i)) (x i),
    Nat.lt_succ_of_le (sandwiched_adjoint_mem.trans nn)⟩) : (Fin s → Fin D.n → Fin D.n → ZMod M) × Fin (n + 1)), pow_add]
  refine (Finset.sum_le_card_nsmul _ _ _ fun q _ => ?_).trans (Nat.mul_le_mul_right _ ?_)
  swap
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, pow_add]
    exact Nat.mul_le_mul (projection_eq_of_bracket_eq_zero _ _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul nn nn))) (p2 n)
  refine (Finset.eq_empty_or_nonempty _).elim (fun e => (congrArg (∑ i ∈ ·, d i) e).trans_le (Nat.zero_le _)) fun ⟨i₀, m₀⟩ => ?_
  obtain rfl := (Finset.mem_filter.1 m₀).2
  have homogeneous_frobenius_lift : ∀ i i', (fun j a b => (A i j a b : ZMod M)) = (fun j a b => (A i' j a b : ZMod M)) → integral_matrix_candidates (δ i') ⊆ integral_matrix_candidates (δ i) :=
    fun i i' e => integral_matrix_candidates_mono fun j => by
      obtain ⟨S, s1, s2⟩ := substitution_sub_one_radius.1 (fib_100.conjugate_period_lattice_of_dvd_1 exists_monic_division_degree_bound (local_conjugacy_of_period_lattice.2 (congrFun e j)))
      have c' : δ i j = δ i' j + (3 * N) • S := eq_of_nsmul_eq_of_pos ((h i).2 j).2.1.1 (by
        rw [← a1, s2, a1, smul_add, smul_smul]; congr 2; ring)
      obtain ⟨β, evr_100, blm_100⟩ := exists_witness_of_equiv_pullbacks (M := 3) (ordered_family_iso_mul_1 (I i j) (ordered_family_iso_inv (I i' j))) (mul_mem s1 (a2 i' j)) (by
        rw [c', add_mul, mul_nonsing_inv _ (is_unit_det_of_ordered_family_iso (I i' j)), smul_mul_assoc, mul_smul_comm, smul_smul])
      exact ⟨β, evr_100, by rw [blm_100, nonsing_inv_mul_cancel_right _ _ (is_unit_det_of_ordered_family_iso (I i' j))]⟩
  have k : ∀ i, _ → D.dyadic_quadratic_valuation_bound (fixes_complex_span (δ i)) (x i) = D.dyadic_quadratic_valuation_bound (fixes_complex_span (δ i₀)) (x i₀) ∧ integral_matrix_candidates (δ i) = integral_matrix_candidates (δ i₀) := fun i (u : _ = _ ∧ _) =>
    ⟨u.2, (homogeneous_frobenius_lift _ _ u.1.symm).antisymm (homogeneous_frobenius_lift _ _ u.1)⟩
  refine (rel_index_bound_and_finite_cover (w := w) (C := C) ad G _ (fun i u => ?_) (pow_mem_span_of_homogeneous i₀ (D.dyadic_quadratic_valuation_bound (fixes_complex_span (δ i₀)) (x i₀)))
    (W := fun i => mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses (fixes_complex_span (δ i)) (x i)))).trans ?_
  · obtain ⟨e1, e2⟩ := k i ((Prod.ext_iff.1 (Finset.mem_filter.1 u).2).imp_right (congrArg Fin.val))
    refine ⟨(homogeneous_relation_matrix i).1.1, Set.subset_sUnion_of_mem ⟨(mollify_support_and_fderiv i).trans e1, e2 ▸ homogeneous_relation_matrix i⟩, fun j v le => inj (le.antisymm ((homogeneous_relation_matrix i).2
      ⟨(homogeneous_relation_matrix j).1.1, (homogeneous_relation_matrix j).1.2.trans ((k j ((Prod.ext_iff.1 (Finset.mem_filter.1 v).2).imp_right
        (congrArg Fin.val))).2.trans e2.symm).le⟩ le)), fun t => ?_⟩
    rw [← e1]
    exact (d2 i t).imp fun f a => ⟨a.1, fun t b => a.2 t fun y n => b y (mem_orbit_closure_of_mem n)⟩
  · have h_loc_11377 : w + 2 ≤ Y := by omega
    have q := fun t => Nat.pow_le_pow_left h_loc_11377 t
    rw [pow_add, pow_add, pow_add,  pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul ((Nat.factorial_le (sandwiched_adjoint_mem.trans nn)).trans (p2 _).le)
      (p1 _ 2 _ _ (le_trans (by     nlinarith) (q 2)) (sandwiched_adjoint_mem.trans nn))) (Nat.mul_le_mul (Nat.mul_le_mul (by omega)
        (projection_eq_of_bracket_eq_zero _ _ (Nat.pow_le_pow_left nn 2))) (p1 _ 3 _ _ (le_trans (by nlinarith [Nat.zero_le (w ^ 3)]) (q 3))
          (Nat.pow_le_pow_left      (sandwiched_adjoint_mem.trans nn) 2)))

end finite_scale_index.indexed_polynomial_row.differential_independence_3
