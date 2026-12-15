import P.ExistsLocalAnalyticTest_M73067
import P.ExistsUniformValuationBoundOfIsAlgebra_M69830
import P.NormKroneckerEqMul_M77653
import P.ExistsExponentialCountingParameters_M64142
import P.TrdegOfIndependentCoordinatePolynomial_M99357

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.differential_independence_3
open MvPolynomial hiding funext
open Matrix Complex finite_scale_index.Z.Ari_100 finite_scale_index.analytic_matrix_data.K
open finite_scale_index.L (exists_congruent_lift_of_small_coordinates lift_mul_eq_lift_add lie_norm_bound lie_matrix_norm_bound canonical_heights matrix_transform_mul_1)
open finite_scale_index.fib_100 (generated_le_of_subset inverse_action_action conjugate_period_lattice_mul conjugate_period_lattice_refl local_conjugacy_of_period_lattice)
open finite_scale_index.analytic_on_complex_ball (smooth_continuity_condition_2 differential_height_family_condition)
open finite_scale_index.analytic_on_complex_ball.P (intertwining_condition matrix_mul_action_eq_comp_apply one_matrix_action)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.analytic_matrix_data (height_estimate_of_quartic_duplication)
open SiegelGeometry.F (exists_valuation_comparison_family exists_intermediate_field_with_indep_generators)
variable {D : IsHypersurfacePresentation} {Γ Γ' : Subgroup (matrix_transformation_group D.n)} {M N k j : ℕ} {f : complex_coordinate_condition D.n ℝ → ℂ} {g g' : transform_compatible D.n ℝ} {β γ δ : matrix_transformation_group D.n}
  {x y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {B : Set (complex_coordinate_condition D.n ℝ)}

theorem transfer_invariant_valuation_predicate (D : IsHypersurfacePresentation) (Γ : Subgroup (matrix_transformation_group D.n)) : GradedFractionGenerators (exists_local_analytic_test D Γ) :=
  ⟨fun c => ⟨(intertwining_condition D).algebraMap_mem c, fun _ _ _ _ => by rw [pow_zero, one_mul]⟩,
    fun k => ⟨(intertwining_condition D).zero_mem, fun _ _ _ _ => (mul_zero _).symm⟩,
    fun k f a g b => ⟨(intertwining_condition D).add_mem a.1 b.1, fun γ c y m => by rw [Pi.add_apply, Pi.add_apply, a.2 γ c y m, b.2 γ c y m, mul_add]⟩,
    fun j k f a g b => ⟨(intertwining_condition D).mul_mem a.1 b.1, fun γ c y m => by
      rw [Pi.mul_apply, Pi.mul_apply, a.2 γ c y m, b.2 γ c y m]; ring⟩⟩
theorem analytic_tests_antitone (h : Γ ≤ Γ') : exists_local_analytic_test D Γ' k ⊆ exists_local_analytic_test D Γ k := fun f a => ⟨a.1, fun γ c => a.2 γ (h c)⟩
theorem exists_projective_graded_generators {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯} (h : D.Base M θ 𝒯) : ∃ k₀, ProjectiveGradedGenerators D.X θ 𝒯 (exists_local_analytic_test D (D.norm_kronecker_eq_mul M)) k₀ :=
  h.full.imp fun k a => ⟨transfer_invariant_valuation_predicate _ _, ⟨h.model, a.1, fun i => by
    have := (a.2 1 fun y => θ y i).2 ⟨_, isHomogeneous_X ℂ i, fun y _ => (eval_X _).symm⟩
    rw [mul_one] at this
    exact this⟩, fun j f b => (a.2 j f).1 b⟩
theorem field_condition_of_nonempty_compatible (h : D.root_algebra_compatibility B) (n : B.Nonempty) : function_family_on_set (exists_local_analytic_test D Γ) B := ⟨n, fun _ _ f a g b => h f g a.1.1 b.1.1⟩
theorem mem_orbit_closure_of_mem (h : y ∈ B) : y ∈ mem_of_iterate_smul_relation Γ B := ⟨1, one_mem _, y, h, (one_matrix_action y).symm⟩
theorem mem_own_neighborhood (h : y ∈ D.X) : y ∈ D.analytic_sequence_of_auxiliary_hypotheses U y := ⟨h, by rw [sub_self]; exact zero_mem _⟩
theorem vanishes_on_iterated_span (h : f ∈ exists_local_analytic_test D Γ k) (b : B ⊆ D.X) (z : ∀ y ∈ B, f y = 0) : ∀ y ∈ mem_of_iterate_smul_relation Γ B, f y = 0 := by
  rintro _ ⟨γ, a, y, m, rfl⟩
  rw [h.2 γ a y (b m), z y m, mul_zero]
theorem exists_uniform_valuation_power_bound (h : γ ∈ D.norm_kronecker_eq_mul M) : γ ∈ D.norm_kronecker_eq_mul 1 := generated_le_of_subset (one_dvd M) h
theorem conjugate_mem_level (b : β ∈ D.norm_kronecker_eq_mul N) (h : γ ∈ D.norm_kronecker_eq_mul M) : β * γ * β⁻¹ ∈ D.norm_kronecker_eq_mul M :=
  (mem_congruence_image_iff (mul_mem (exists_uniform_valuation_power_bound b) (exists_uniform_valuation_power_bound h)) (exists_uniform_valuation_power_bound b)).2 (by simpa only [mul_one, Units.val_mul] using conjugate_period_lattice_mul (conjugate_period_lattice_refl (A := β.1)) (exists_entry_sub_one_eq_mul h))
theorem arithmetic_action_free (h : γ ∈ D.norm_kronecker_eq_mul 3) (h' : δ ∈ D.norm_kronecker_eq_mul 3) (m : y ∈ D.X) (e : arithmeticAction_1 γ y = arithmeticAction_1 δ y) : γ = δ :=
  inv_mul_eq_one.1 (congrArg Subtype.val (analytic_on_complex_ball.P.exists_embedding_transcendental_image canonical_heights dvd_rfl m ⟨γ⁻¹ * δ, mul_mem (inv_mem h) h'⟩
    (by rw [matrix_mul_action_eq_comp_apply, ← e, inverse_action_action])))
theorem exists_edge_representatives (M0 : 0 < M) (h : D.norm_kronecker_eq_mul M ≤ Γ) (h' : Γ' ≤ D.norm_kronecker_eq_mul N) : ∃ (Q : Type) (_ : Fintype Q) (r : Q → matrix_transformation_group D.n),
    (∀ q, r q ∈ Γ') ∧ (∀ γ ∈ Γ', ∃ q, γ * (r q)⁻¹ ∈ Γ) ∧ ∀ q q', r q * (r q')⁻¹ ∈ Γ → q = q' := by
  haveI : NeZero M := ⟨M0.ne'⟩
  have k : ∀ q q' : Γ' ⧸ Γ.subgroupOf Γ', q.out.1⁻¹ * q'.out.1⁻¹⁻¹ ∈ Γ → q = q' := fun q q' a => by
    rw [inv_inv] at a
    exact q.out_eq'.symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 a)).trans q'.out_eq')
  haveI := Finite.of_injective (fun q : Γ' ⧸ Γ.subgroupOf Γ' => (q.out.1⁻¹).1.map (Int.castRingHom (ZMod M))) fun q q' e =>
    k q q' (h ((mem_congruence_image_iff (h' (inv_mem q.out.2)) (h' (inv_mem q'.out.2))).2 (local_conjugacy_of_period_lattice.2 e)))
  refine ⟨_, Fintype.ofFinite _, fun q => q.out.1⁻¹, fun q => inv_mem q.out.2, fun γ c =>
    ⟨QuotientGroup.mk (⟨γ, c⟩⁻¹ : Γ'), ?_⟩, k⟩
  have := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1
    (QuotientGroup.out_eq' (QuotientGroup.mk (⟨γ, c⟩⁻¹ : Γ') : Γ' ⧸ Γ.subgroupOf Γ')).symm)
  rw [inv_inv] at this ⊢
  exact this
theorem exists_iterated_relation_witness (bounded_aeval_int : absolute_value_hypothesis) (al : alg_of_size_of_invariant_siegel_quot) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (h : D.lie_subspace_compatible U x) (m : y ∈ D.X) (n : y ∉ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U x)) :
    ∃ j, ∃ f ∈ exists_local_analytic_test D (D.norm_kronecker_eq_mul M) j, (∀ z ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U x), f z = 0) ∧ f y ≠ 0 := by
  obtain ⟨r, θ, 𝒯, b⟩ := bounded_aeval_int D M M0 lie_word_functional_list
  obtain ⟨K, G⟩ := exists_projective_graded_generators b
  obtain ⟨_, ⟨d, P, p, -, rfl⟩, a⟩ := (closed_iff_separated_by_functions.1 (al D M _ θ 𝒯 M0 lie_word_functional_list b U x h).1.1).2 y m n
  exact ⟨_, _, map_pow_and_aeval_of_map_mul_right G.transfer_invariant_valuation_predicate G.dyadic_quadratic_valuation_bound.2.2 p, a⟩
theorem exists_ring_maps_with_nilpotent_images (b : β ∈ D.norm_kronecker_eq_mul N) (h : D.lie_subspace_compatible U x) : ∃ U', D.lie_subspace_compatible U' (arithmeticAction_1 β x) ∧ arithmeticAction_1 β '' D.analytic_sequence_of_auxiliary_hypotheses U x = D.analytic_sequence_of_auxiliary_hypotheses U' (arithmeticAction_1 β x) := by
  have := L.group_module_condition_2 D D _ U x (congruence_subgroup_decomposition b) h
  rw [show exists_positive_trace_ratio (inv_height_bound_iff_mul_mem β) *ᵥ x = arithmeticAction_1 β x from eval_mul_arithmetic_action β x, local_approximation_bound.action_matrix_mul_vec] at this
  exact ⟨_, this.1, this.2.1⟩

theorem algebraic_independence_of_dense_image (bounded_aeval_int : absolute_value_hypothesis) (al : alg_of_size_of_invariant_siegel_quot) (shifted_commutator_sandwich_eq_zero : SiegelGeometry.F.coordinate_field) (mul_106 : SiegelGeometry.F.projective_image_homogenization_principle) (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) : analytic_differentiability_condition_3 := by
  intro D M w r z Δ U x E h
  obtain ⟨-, M0, lie_word_functional_list, wei_121, -⟩ := E.pos
  obtain ⟨_, θ, 𝒯, b⟩ := bounded_aeval_int D M M0 lie_word_functional_list
  obtain ⟨K, G⟩ := exists_projective_graded_generators b
  obtain ⟨s, d⟩ := al D M _ θ 𝒯 M0 lie_word_functional_list b U x h
  obtain ⟨c₀, n⟩ := Function.ne_iff.1 (b.model.ne x h.1)
  have h_mem_1595 : x ∈ D.analytic_sequence_of_auxiliary_hypotheses U x := mem_own_neighborhood h.1
  obtain ⟨J, blo_104⟩ := ((shifted_commutator_sandwich_eq_zero _ _ (((mul_106 _ _ _ θ 𝒯 b.model).2 c₀).1 _ s ⟨x, mem_orbit_closure_of_mem h_mem_1595, n⟩).1).1 _).1
    (d.symm.trans ((exists_bounded_integer_kernel_generators _ _ _ θ 𝒯 b.model).2 _ c₀ s ⟨x, mem_orbit_closure_of_mem h_mem_1595, n⟩)).le
  have ir := (count_le_succ_height_mul_pi D U x h).2.2.2.2.2.2.2.1
  have variable_degree_and_coeff_sum_le : D.analytic_sequence_of_auxiliary_hypotheses U x ⊆ D.X := fun _ a => a.1
  generalize D.analytic_sequence_of_auxiliary_hypotheses U x = B at *
  generalize D.dyadic_quadratic_valuation_bound U x = e at *
  obtain ⟨ε, hε⟩ : ∃ ε : complex_coordinate_condition D.n ℝ → intertwining_condition D →ₐ[ℂ] ℂ, ∀ y f, ε y f = f.1 y :=
    ⟨fun y => (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (intertwining_condition D).val, fun _ _ => rfl⟩
  have pr : (⨅ y ∈ B, RingHom.ker (ε y)).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun a => one_ne_zero
    ((map_one _).symm.trans (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 a x) h_mem_1595)), fun {f g} a => by
      simp only [Ideal.mem_iInf, RingHom.mem_ker, hε] at a ⊢
      exact ir _ _ f.2.1 g.2.1 a⟩
  obtain ⟨R, _, _, _, π, hπ⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R) (π : intertwining_condition D →ₐ[ℂ] R),
      ∀ f, π f = 0 ↔ ∀ y ∈ B, ε y f = 0 := ⟨_, _, Ideal.Quotient.isDomain _, _, Ideal.Quotient.mkₐ ℂ (⨅ y ∈ B, RingHom.ker (ε y)),
        fun f => Ideal.Quotient.eq_zero_iff_mem.trans (by simp only [Ideal.mem_iInf, RingHom.mem_ker])⟩
  have e1 : ∀ {σ : Type} (u : σ → intertwining_condition D) y P, ε y (aeval u P) = eval (fun i => (u i).1 y) P := fun u y P =>
    (comp_aeval_apply u (ε y) P).trans (congrArg (aeval · P) (funext fun i => hε y _))
  have e2 : ∀ {σ : Type} (u : σ → intertwining_condition D) P, aeval (π ∘ u) P = π (aeval u P) := fun u P => (comp_aeval_apply u π P).symm
  obtain ⟨I, hI⟩ := homogeneous_evaluation_injectivity_criterion (π ∘ fun i => ⟨_, (E.exists_valuation_comparison_family i).1⟩) (π ∘ fun i : Fin (e + 1) => ⟨_, b.integral_of_derivation_valuation_bounds (Fin.cons (α := fun _ => _) c₀ J i)⟩)
    wei_121 G.dyadic_quadratic_valuation_bound.2.1 (fun m P p a => by
      simp only [e2, hπ, e1] at a
      have q : ∀ u : Fin (e + 1) → ℂ, u 0 ≠ 0 → eval (fun i => u (Fin.succ i) / u 0) (aeval (Fin.cons 1 MvPolynomial.X) P :
          MvPolynomial (Fin e) ℂ) = (u 0)⁻¹ ^ m * eval u P := fun u n =>
        (comp_aeval_apply _ (aeval _) P).trans ((congrArg (aeval · P) (funext (Fin.cases
          ((map_one _).trans (inv_mul_cancel₀ n).symm) fun i => (aeval_X _ i).trans (div_eq_inv_mul _ _)))).trans (scaled_from_cols_weight_le p _ u))
      have z := blo_104 (aeval (Fin.cons 1 MvPolynomial.X) P) (by
        rintro _ ⟨y, ⟨m, n⟩, rfl⟩
        exact (eval_rename _ _ _).trans ((q (fun i => θ y (Fin.cons (α := fun _ => _) c₀ J i)) n).trans (mul_eq_zero_of_right _
          (vanishes_on_iterated_span (map_pow_and_aeval_of_map_mul_right G.transfer_invariant_valuation_predicate (fun i => G.dyadic_quadratic_valuation_bound.2.2 (Fin.cons (α := fun _ => _) c₀ J i)) p) variable_degree_and_coeff_sum_le a y m))))
      refine (mul_eq_zero.1 (MvPolynomial.funext fun u => ?_ : MvPolynomial.X 0 * P = 0)).resolve_left (X_ne_zero _)
      rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
      exact fun n => (mul_eq_zero.1 ((q u n).symm.trans (by rw [z, map_zero]))).resolve_left (pow_ne_zero _ (inv_ne_zero n)))
    fun i => by
      obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := E.int M K _ M0 (mul_comm K w ▸ exists_uniform_valuation_bound_of_is_algebraic G.transfer_invariant_valuation_predicate (G.dyadic_quadratic_valuation_bound.2.2 (Fin.cons (α := fun _ => _) c₀ J i)) w)
      refine ⟨P, p1, fun m => (p2 m).1, ?_⟩
      rw [Function.comp_apply, ← map_pow, show (aeval (π ∘ _)).toRingHom = π.toRingHom.comp (aeval _).toRingHom from
        RingHom.ext (e2 _)]
      refine (Polynomial.hom_eval₂ P _ π.toRingHom _).symm.trans ((hπ _).2 fun y m =>
        (Polynomial.hom_eval₂ P _ (ε y).toRingHom _).trans (Eq.trans ?_ (projection_eq_of_bracket_eq_zero y (variable_degree_and_coeff_sum_le m))))
      exact congrArg₂ (P.eval₂ · ·) (RingHom.ext (e1 _ y)) (hε y _)
  exact ⟨I, fun m P p a => hI m P p ((e2 (fun i => ⟨_, (E.exists_valuation_comparison_family (I i)).1⟩) P).trans ((hπ _).2 fun y m => (e1 _ y P).trans (a y m)))⟩

variable (cn : smooth_continuity_condition_2)
include cn
theorem height_estimate_arithmetic_action (a : differential_height_family_condition D g) (a' : differential_height_family_condition D g') (c : γ ∈ D.norm_kronecker_eq_mul N) (e : g * exists_congruent_lift_of_small_coordinates ℝ γ = exists_congruent_lift_of_small_coordinates ℝ δ * g')
    (h : ∀ y ∈ D.X, f (arithmeticAction_1 δ y) = D.automorphy_factor_pow_ne_zero_and_continuous (δ.1.map Int.cast) y ^ k * f y) (m : y ∈ D.X) :
    height_estimate_of_quartic_duplication D g k f (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map Int.cast) y ^ k * height_estimate_of_quartic_duplication D g' k f y := by
  have z : ∀ γ : matrix_transformation_group D.n, (exists_congruent_lift_of_small_coordinates ℝ γ).map ofReal = γ.1.map (Int.cast : ℤ → ℂ) := fun γ => Matrix.ext fun _ _ => ofReal_intCast _
  have e0 := congrArg (fun A => A.map ofRealHom) e
  simp only [Matrix.map_mul] at e0
  have e1 := ((automorphy_factor_action cn (lift_satisfies_family_condition cn c) m).2 _).symm.trans ((congrArg (D.automorphy_factor_pow_ne_zero_and_continuous · y) e0).trans ((automorphy_factor_action cn a' m).2 _))
  have e2 : D.automorphy_factor_pow_ne_zero_and_continuous (g.map ofReal) (arithmeticAction_1 γ y) * D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map Int.cast) y =
      D.automorphy_factor_pow_ne_zero_and_continuous (δ.1.map Int.cast) (g' *ᵥ y) * D.automorphy_factor_pow_ne_zero_and_continuous (g'.map ofReal) y := by rw [← z, ← z]; exact e1
  have spe_100 : g *ᵥ arithmeticAction_1 γ y = arithmeticAction_1 δ (g' *ᵥ y) :=
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) e).trans (mulVec_mulVec _ _ _).symm)
  unfold height_estimate_of_quartic_duplication
  rw [spe_100, h _ (a'.2 y m), mul_div_assoc', div_eq_div_iff (pow_ne_zero _ (automorphy_factor_action cn a (rescaled_vector_mem c m)).1)
    (pow_ne_zero _ (automorphy_factor_action cn a' m).1), mul_right_comm, ← mul_pow, ← e2, mul_pow]
  ring
theorem transformed_eval_zero_iff (a : differential_height_family_condition D g) (m : y ∈ D.X) : height_estimate_of_quartic_duplication D g k f y = 0 ↔ f (g *ᵥ y) = 0 :=
  div_eq_zero_iff.trans (or_iff_left (pow_ne_zero _ (automorphy_factor_action cn a m).1))
theorem finite_type_of_differential_continuity (ch : holds_after_finite_extension.differential_continuity_condition_36) : differential_polynomial_condition_5 := fun D => ⟨transfer_invariant_valuation_predicate D, fun M κ _ θ 𝒯 => exists_projective_graded_generators, fun α Γ Γ' k f i _ l h a => by
  obtain ⟨c, -⟩ := ch D
  rw [show polynomial_differentiation_condition_1.com_124 α = (exists_positive_trace_ratio α).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm]
  refine ⟨automorphic_transform_mem cn lie_norm_bound lie_matrix_norm_bound c (finite_family_of_ordered_iso i) a.1, fun γ b y m => ?_⟩
  obtain ⟨δ, d, e⟩ := h γ b
  exact height_estimate_arithmetic_action cn (finite_family_of_ordered_iso i) (finite_family_of_ordered_iso i) (l b) (show exists_positive_trace_ratio α * _ = _ * exists_positive_trace_ratio α by
    rw [← action_matrix_mul_vec, ← action_matrix_mul_vec, ← matrix_transform_mul_1, ← matrix_transform_mul_1]; exact congrArg exists_positive_trace_ratio e.symm) (a.2 δ d) m⟩
variable (c : HomogeneousConePresentation D)
include c
theorem transformed_form_mem_analytic_space (b : β ∈ D.norm_kronecker_eq_mul N) (h : f ∈ exists_local_analytic_test D (D.norm_kronecker_eq_mul M) k) : height_estimate_of_quartic_duplication D (exists_congruent_lift_of_small_coordinates ℝ β) k f ∈ exists_local_analytic_test D (D.norm_kronecker_eq_mul M) k :=
  ⟨automorphic_transform_mem cn lie_norm_bound lie_matrix_norm_bound c (lift_satisfies_family_condition cn b) h.1, fun γ a y m => height_estimate_arithmetic_action cn (lift_satisfies_family_condition cn b) (lift_satisfies_family_condition cn b) a
    (by rw [← lift_mul_eq_lift_add, ← lift_mul_eq_lift_add, inv_mul_cancel_right]) (h.2 _ (conjugate_mem_level b a)) m⟩
theorem trace {Q : Type} [Fintype Q] {r : Q → matrix_transformation_group D.n} (l : Γ' ≤ D.norm_kronecker_eq_mul N) (r1 : ∀ q, r q ∈ Γ')
    (r2 : ∀ γ ∈ Γ', ∃ q, γ * (r q)⁻¹ ∈ Γ) (add_le_mul_add_div : ∀ q q', r q * (r q')⁻¹ ∈ Γ → q = q') (h : f ∈ exists_local_analytic_test D Γ k) :
    (fun y => ∑ q, height_estimate_of_quartic_duplication D (exists_congruent_lift_of_small_coordinates ℝ (r q)) k f y) ∈ exists_local_analytic_test D Γ' k := by
  refine ⟨analytic_on_complex_ball.P.pointwise_sum_mem _ fun q => automorphic_transform_mem cn lie_norm_bound lie_matrix_norm_bound c (lift_satisfies_family_condition cn (l (r1 q))) h.1, fun γ a y m => ?_⟩
  choose π hπ using fun q => r2 _ (mul_mem (r1 q) a)
  have inj : Function.Injective π := fun q q' e => add_le_mul_add_div q q' (by
    convert mul_mem (hπ q) (inv_mem (hπ q')) using 1
    rw [e]; group)
  beta_reduce
  rw [Finset.mul_sum]
  exact Fintype.sum_bijective π (Finite.injective_iff_bijective.1 inj) _ _ fun q => height_estimate_arithmetic_action cn (lift_satisfies_family_condition cn (l (r1 q)))
    (lift_satisfies_family_condition cn (l (r1 _))) (l a) (by rw [← lift_mul_eq_lift_add, ← lift_mul_eq_lift_add, inv_mul_cancel_right]) (h.2 _ (hπ q)) m
omit c

theorem local_polynomial_test_at_basepoint (ch : holds_after_finite_extension.differential_continuity_condition_36) (zero_free_polydisc_iff_ring_bifiltration : RationalBoxApproximation.analytic_differential_condition_15) (bounded_aeval_int : absolute_value_hypothesis) : ∀ (D : IsHypersurfacePresentation) Γ Γ' M B Z y₀ (s : Finset (matrix_transformation_group D.n)), Sig_100 D Γ M → Sig_100 D Γ' M →
    B ⊆ D.X → function_family_on_set (exists_local_analytic_test D (D.norm_kronecker_eq_mul M)) B → y₀ ∈ B → fib_100.SubspaceDivisorData D M Z → mem_of_iterate_smul_relation Γ Z = Z → (∀ a ∈ s, a ∈ Γ' ∧ arithmeticAction_1 a y₀ ∉ Z) →
    (∀ γ ∈ Γ', arithmeticAction_1 γ '' B ⊆ Z ∨ ∃ a ∈ s, γ * a⁻¹ ∈ Γ) → ∃ C, ∀ k m, log_height_le_finrank_mul (exists_local_analytic_test D Γ' (k + C)) B m →
      log_height_le_finrank_mul (exists_local_analytic_test D Γ k) (⋃ a ∈ s, arithmeticAction_1 a '' B) (s.card * m) := by
  rintro D Γ Γ' M B Z y₀ s ⟨M0, lie_word_functional_list, l1, exists_square_decomposition_of_quartic⟩ ⟨-, -, -, exi_119⟩ variable_degree_and_coeff_sum_le ir frame_residual cl inv hs local_orbit_comparison
  classical
  obtain ⟨c, -⟩ := ch D
  obtain ⟨Q, _, r, r1, r2, add_le_mul_add_div⟩ := exists_edge_representatives M0 l1 exi_119
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := zero_free_polydisc_iff_ring_bifiltration D Γ fun _ a => exists_uniform_valuation_power_bound (exists_square_decomposition_of_quartic a)
  obtain ⟨_, θ, 𝒯, b⟩ := bounded_aeval_int D 3 three_pos dvd_rfl
  obtain ⟨K, G⟩ := exists_projective_graded_generators b
  have mem_span_variables_of_constant_coeff_zero := fun q => rescaled_vector_mem (exi_119 (r1 q)) (variable_degree_and_coeff_sum_le frame_residual)
  have bounded_relation_complexity_of_section_coordinate := fun q => lift_satisfies_family_condition cn (exi_119 (r1 q))
  have sum_imaginary_smul_eq : ∀ γ ∈ Γ, ∀ y, arithmeticAction_1 γ y ∈ Z → y ∈ Z := fun γ a y m => inv.le ⟨γ⁻¹, inv_mem a, _, m, (inverse_action_action γ y).symm⟩
  obtain ⟨p, hp⟩ : ∃ p : Q → Prop, ∀ q, p q ↔ ¬ arithmeticAction_1 (r q) '' B ⊆ Z := ⟨_, fun _ => Iff.rfl⟩
  choose a a1 a2 using fun q : {q // p q} => (local_orbit_comparison _ (r1 q)).resolve_left ((hp _).1 q.2)
  have cd : Fintype.card {q // p q} ≤ s.card := Finset.card_le_card_of_injOn a (fun q _ => a1 q)
    fun q _ q' _ e => Subtype.ext (add_le_mul_add_div _ _ (by
      convert mul_mem (a2 q) (inv_mem (a2 q')) using 1
      rw [e]; group))
  have com_109 : ∀ i : {q // p q}, ∃ j, 0 < j ∧ ∃ χ ∈ exists_local_analytic_test D Γ j, (∀ y ∈ Z, χ y = 0) ∧ χ (arithmeticAction_1 (r i) y₀) ≠ 0 ∧
      ∀ q, q ≠ i.1 → χ (arithmeticAction_1 (r q) y₀) = 0 := fun i => by
    obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := (closed_iff_separated_by_functions.1 ((p2 Z).2 ⟨cl.1, inv⟩)).2 _ (mem_span_variables_of_constant_coeff_zero i) fun m => (hs _ (a1 i)).2
      (sum_imaginary_smul_eq _ (a2 i) _ (by rwa [← matrix_mul_action_eq_comp_apply, inv_mul_cancel_right]))
    obtain ⟨g, g1, g2, lift_compatibility_of_intertwining⟩ := projection_eq_of_bracket_eq_zero _ (mem_span_variables_of_constant_coeff_zero i) ((fun q => arithmeticAction_1 (r q) y₀) '' {q | q ≠ i.1}) (Set.image_subset_iff.2 fun q _ => mem_span_variables_of_constant_coeff_zero q)
      (Set.toFinite _) (by
        rintro ⟨γ, u, _, ⟨q, v, rfl⟩, e⟩
        refine v (add_le_mul_add_div _ _ ?_).symm
        rwa [arithmetic_action_free (exi_119 (r1 i)) (mul_mem (exists_square_decomposition_of_quartic u) (exi_119 (r1 q))) (variable_degree_and_coeff_sum_le frame_residual) (e.trans (matrix_mul_action_eq_comp_apply _ _ _).symm), mul_inv_cancel_right])
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (b.model.ne _ (mem_span_variables_of_constant_coeff_zero i))
    exact ⟨_, Nat.add_pos_right _ G.dyadic_quadratic_valuation_bound.2.1, _, mul (transfer_invariant_valuation_predicate D Γ) (mul (transfer_invariant_valuation_predicate D Γ) ⟨p1 f1, f1.choose_spec.2.1⟩ ⟨p1 g1, g1.choose_spec.2.1⟩
      rfl) (analytic_tests_antitone exists_square_decomposition_of_quartic (G.dyadic_quadratic_valuation_bound.2.2 t)) rfl, fun y m => by rw [f2 y m, zero_mul, zero_mul], mul_ne_zero (mul_ne_zero map_ring_bifiltration_exp_mul_exp g2) ht,
      fun q v => by rw [lift_compatibility_of_intertwining _ ⟨q, v, rfl⟩, mul_zero, zero_mul]⟩
  choose j eventually_eq_of_equal_invariants χ₀ evr_100 blm_100 def_100 par_102 using com_109
  have shifted_commutator_sandwich_eq_zero : ∀ i : {q // p q}, ∃ χ ∈ exists_local_analytic_test D Γ (∏ i, j i), (∀ y ∈ Z, χ y = 0) ∧ χ (arithmeticAction_1 (r i) y₀) ≠ 0 ∧
      ∀ q, q ≠ i.1 → χ (arithmeticAction_1 (r q) y₀) = 0 := fun i => by
    have := (Finset.prod_pos fun l (_ : l ∈ Finset.univ.erase i) => eventually_eq_of_equal_invariants l).ne'
    exact ⟨_, Finset.mul_prod_erase _ j (Finset.mem_univ i) ▸ exists_uniform_valuation_bound_of_is_algebraic (transfer_invariant_valuation_predicate D Γ) (evr_100 i) _, fun y m => by rw [blm_100 i y m, zero_pow this],
      pow_ne_zero _ (def_100 i), fun q v => by rw [par_102 i q v, zero_pow this]⟩
  generalize ∏ i, j i = C at shifted_commutator_sandwich_eq_zero
  choose χ c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation using shifted_commutator_sandwich_eq_zero
  refine ⟨C, fun k m h f hf => ?_⟩
  obtain ⟨u, u0, hu⟩ := exists_nontrivial_simultaneous_relation h _ (fun i t => trace cn c exi_119 r1 r2 add_le_mul_add_div (mul (transfer_invariant_valuation_predicate D Γ) (hf t) (c1 i) rfl))
    ((Nat.lt_succ_of_le (Nat.mul_le_mul_right m cd)).trans_eq (Fintype.card_fin _).symm)
  have hF := exists_simultaneous_valuation_witness (transfer_invariant_valuation_predicate D Γ) Finset.univ u fun t _ => hf t
  refine ⟨u, u0, fun x m => ?_⟩
  obtain ⟨a₀, m0, y', m', rfl⟩ := Set.mem_iUnion₂.1 m
  obtain ⟨q₀, hq⟩ := r2 a₀ (hs _ m0).1
  have e := hF.2 _ hq _ (rescaled_vector_mem (exi_119 (r1 q₀)) (variable_degree_and_coeff_sum_le m'))
  rw [← matrix_mul_action_eq_comp_apply, inv_mul_cancel_right] at e
  refine e.trans (mul_eq_zero_of_right _ ((transformed_eval_zero_iff cn (bounded_relation_complexity_of_section_coordinate q₀) (variable_degree_and_coeff_sum_le m')).1 ((ir.2 _ _ _ (det (transfer_invariant_valuation_predicate D _) fun i q : {q // p q} =>
    transformed_form_mem_analytic_space cn c (exi_119 (r1 q)) (analytic_tests_antitone l1 (c1 i))) _ (transformed_form_mem_analytic_space cn c (exi_119 (r1 q₀)) (analytic_tests_antitone l1 hF)) fun y m => mul_eq_zero.2
      (or_iff_not_imp_left.2 fun d => ?_)).resolve_left (fun z => ?_) y' m')))
  · exact congrFun (eq_zero_of_mulVec_eq_zero d (v := fun q => height_estimate_of_quartic_duplication D (exists_congruent_lift_of_small_coordinates ℝ (r q)) k (fun y => ∑ t, u t * f t y) y)
      (funext fun i => (Fintype.sum_of_injective _ Subtype.val_injective _ (fun q => height_estimate_of_quartic_duplication D (exists_congruent_lift_of_small_coordinates ℝ (r q)) C (χ i) y *
        height_estimate_of_quartic_duplication D (exists_congruent_lift_of_small_coordinates ℝ (r q)) k (fun y => ∑ t, u t * f t y) y) (fun q v => mul_eq_zero_of_left ((transformed_eval_zero_iff cn (bounded_relation_complexity_of_section_coordinate q) (variable_degree_and_coeff_sum_le m)).2
          (c2 i _ (by_contra fun n => v ⟨⟨q, (hp q).2 fun x => n (x ⟨y, m, rfl⟩)⟩, rfl⟩))) _) fun _ => rfl).trans (Eq.trans (by
            simp only [height_estimate_of_quartic_duplication, Finset.mul_sum, Finset.sum_div]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun q _ => by ring) (hu i y m))))
      ⟨q₀, (hp _).2 fun x => (hs _ m0).2 (inv.le ⟨_, hq, _, x ⟨y₀, frame_residual, rfl⟩, by rw [← matrix_mul_action_eq_comp_apply, inv_mul_cancel_right]⟩)⟩
  · have := z y₀ frame_residual
    rw [show (of fun i q : {q // p q} => height_estimate_of_quartic_duplication D (exists_congruent_lift_of_small_coordinates ℝ (r q)) C (χ i) y₀) = diagonal fun i =>
      height_estimate_of_quartic_duplication D (exists_congruent_lift_of_small_coordinates ℝ (r i.1)) C (χ i) y₀ from Matrix.ext fun i q => (eq_or_ne i q).elim (fun e => by rw [e, diagonal_apply_eq]; rfl)
        fun e => ((transformed_eval_zero_iff cn (bounded_relation_complexity_of_section_coordinate q) (variable_degree_and_coeff_sum_le frame_residual)).2 (integer_ring_criterion_of_saturation i q (Subtype.val_injective.ne e.symm))).trans (diagonal_apply_ne _ e).symm,
      det_diagonal] at this
    exact Finset.prod_ne_zero_iff.2 (fun i _ => mt (transformed_eval_zero_iff cn (bounded_relation_complexity_of_section_coordinate i.1) (variable_degree_and_coeff_sum_le frame_residual)).1 (curve_point_vanishing_of_fiber_hypotheses i)) this
theorem canonical_height_reduction (ch : holds_after_finite_extension.differential_continuity_condition_36) (zero_free_polydisc_iff_ring_bifiltration : RationalBoxApproximation.analytic_differential_condition_15) (bounded_aeval_int : absolute_value_hypothesis) : graded_vanishing_filtration_bound_2 := fun D Γ Γ' M B Z y₀ s l l' _ variable_degree_and_coeff_sum_le ir frame_residual cl inv hs n0 local_orbit_comparison => by
  obtain ⟨a, a1, a2⟩ := (local_orbit_comparison 1 (one_mem _)).resolve_left fun x => n0 (x ⟨y₀, frame_residual, one_matrix_action y₀⟩)
  rw [one_mul] at a2
  refine (local_polynomial_test_at_basepoint cn ch zero_free_polydisc_iff_ring_bifiltration bounded_aeval_int D Γ Γ' M B Z y₀ s l l' variable_degree_and_coeff_sum_le ir frame_residual cl inv hs local_orbit_comparison).imp fun C h k m b f hf =>
    (h k m b f hf).imp fun u e => ⟨e.1, fun y n => ?_⟩
  have := (exists_simultaneous_valuation_witness (transfer_invariant_valuation_predicate D Γ) Finset.univ u fun t _ => hf t).2 _ a2 _ (rescaled_vector_mem (l'.2.2.2 (hs a a1).1) (variable_degree_and_coeff_sum_le n))
  rw [inverse_action_action] at this
  exact this.trans (mul_eq_zero_of_right _ (e.2 _ (Set.mem_biUnion a1 ⟨y, n, rfl⟩)))

end finite_scale_index.indexed_polynomial_row.differential_independence_3
