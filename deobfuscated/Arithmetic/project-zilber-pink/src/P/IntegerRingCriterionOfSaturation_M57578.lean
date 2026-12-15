import P.WedgeDerivativePullbackSmul_M76441
import P.TrdegOfIndependentCoordinatePolynomial_M99357
import P.CurvePointVanishingOfFiberHypotheses_M68198

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.analytic_derivative_condition_6
open Matrix Module MvPolynomial finite_scale_index.IsHypersurfacePresentation
open SiegelGeometry.F (exists_valuation_comparison_family prime_degree_bounds_map_cast_int_matrix)
open finite_scale_index.L (canonical_heights)
open finite_scale_index.local_approximation_bound (subset_group_saturation mem_analytic_sequence_of_transform chart_fiber_eq)

section
variable {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} {f : A → ℂ}
theorem one_add_sqrt_le_two (h : f ∈ 𝓕) : SiegelGeometry.F.Closed_1 X 𝓕 {x ∈ X | f x = 0} := ⟨{f}, Set.singleton_subset_iff.2 h, by simp⟩
theorem closed_subset (h : SiegelGeometry.F.Closed_1 X 𝓕 W) : W ⊆ X := let ⟨_, _, e⟩ := h; fun _ a => (e.subset a).1
theorem zero_locus_closed_family_eq : SiegelGeometry.F.Closed_1 X {f | SiegelGeometry.F.Closed_1 X 𝓕 {x ∈ X | f x = 0}} = SiegelGeometry.F.Closed_1 X 𝓕 := by
  refine funext fun W => propext ⟨?_, fun ⟨T, a, e⟩ => ⟨T, fun f b => one_add_sqrt_le_two (a b), e⟩⟩
  rintro ⟨T, a, rfl⟩
  refine ⟨{g ∈ 𝓕 | ∀ x ∈ X, (∀ f ∈ T, f x = 0) → g x = 0}, fun _ => And.left, Set.ext fun x => and_congr_right fun m =>
    ⟨fun h g b => b.2 x m h, fun h f b => ?_⟩⟩
  obtain ⟨S, c, d⟩ := a b
  exact (d.symm.subset ⟨m, fun g k => h g ⟨c k, fun z p q => (d.subset ⟨p, q f b⟩).2 g k⟩⟩).2
end

section
variable {n : ℕ} {Γ : Subgroup (matrix_transformation_group n)} {γ : matrix_transformation_group n} {S S' : Set (complex_coordinate_condition n ℝ)}
theorem inverse_arithmetic_action_cancel (γ : matrix_transformation_group n) (x : complex_coordinate_condition n ℝ) : arithmeticAction_1 γ⁻¹ (arithmeticAction_1 γ x) = x := by rw [← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action]
theorem inverse_action_image_eq (h : arithmeticAction_1 γ⁻¹ '' S = S') : arithmeticAction_1 γ '' S' = S := by rw [← h, ← L.matrix_mul_action_eq_comp_apply, mul_inv_cancel, L.one_matrix_action]
theorem orbit_locus_mono (h : S ⊆ S') : mem_of_iterate_smul_relation Γ S ⊆ mem_of_iterate_smul_relation Γ S' := fun _ ⟨γ, a, x, b, e⟩ => ⟨γ, a, x, h b, e⟩
theorem period_domain_image_eq (h : γ ∈ Γ) : mem_of_iterate_smul_relation Γ (arithmeticAction_1 γ '' S) = mem_of_iterate_smul_relation Γ S := Set.ext fun _ =>
  ⟨fun ⟨δ, a, _, ⟨x, b, c⟩, e⟩ => ⟨δ * γ, Γ.mul_mem a h, x, b, by rw [local_approximation_bound.matrix_mul_action_eq_comp_apply, c, e]⟩,
    fun ⟨δ, a, x, b, e⟩ => ⟨δ * γ⁻¹, Γ.mul_mem a (Γ.inv_mem h), _, ⟨x, b, rfl⟩, by rw [local_approximation_bound.matrix_mul_action_eq_comp_apply, inverse_arithmetic_action_cancel, e]⟩⟩
theorem minor_rank_image_eq (γ : matrix_transformation_group n) (U : RootCorootAxioms n) : finrank ℚ (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) = finrank ℚ U :=
  (U.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (L.lift_mul_inv_and_inv_mul γ).1))).finrank_eq.symm
end

variable {D : IsHypersurfacePresentation} {T : CompatibleLevelSystem D} {σ : ℂ ≃+* ℂ} {x x' y y' : complex_coordinate_condition D.n ℝ} {u v : ℕ → transform_compatible D.n ℤ} {M N : ℕ} {γ : matrix_transformation_group D.n}
  {U V : RootCorootAxioms D.n} {B W : Set (complex_coordinate_condition D.n ℝ)}
theorem algebraic_adjoin_of_dimension_gap (h : γ ∈ D.norm_kronecker_eq_mul M) : real_matrix_condition D.L D.y₀ γ := (((canonical_heights D M).1 γ).1 h).1
theorem generated_le_of_subset (d : M ∣ N) : D.norm_kronecker_eq_mul N ≤ D.norm_kronecker_eq_mul M := Subgroup.closure_mono fun _ h => ⟨h.1, conjugate_period_lattice_of_dvd_1 d h.2⟩
theorem conjugate_orbit_level_three (m : T.GaloisLevelCompatibility σ y y' u) (k : T.conjugate_orbit_condition σ v N x x') : T.conjugate_orbit_condition σ u 3 x x' :=
  let ⟨w, k, _⟩ := k; ⟨w, k, conjugate_period_lattice_trans (T.wf _ _ _ _ k).2.2.1 (is_symm_congr (T.wf _ _ _ _ m).2.2.1)⟩
theorem conjugate_orbit_of_dvd (m : T.GaloisLevelCompatibility σ y y' u) (p : 0 < M) (d : N ∣ M) (k : T.conjugate_orbit_condition σ u M x x') : T.conjugate_orbit_condition σ u N x x' :=
  let ⟨w, k, c⟩ := k
  ⟨w, k, conjugate_period_lattice_trans ((T.wf _ _ _ _ k).2.2.2.1 N M p d) (conjugate_period_lattice_trans (conjugate_period_lattice_of_dvd_1 d c) (is_symm_congr ((T.wf _ _ _ _ m).2.2.2.1 N M p d)))⟩
theorem finite_arithmetic_orbit_images (h : RationalBoxApproximation.coordinate_expansion_condition D 1 (D.norm_kronecker_eq_mul M)) (S : Set (complex_coordinate_condition D.n ℝ)) :
    {Z | ∃ γ ∈ D.norm_kronecker_eq_mul 3, Z = mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (arithmeticAction_1 γ '' S)}.Finite := by
  have := h.2
  refine (Set.finite_range fun q : D.norm_kronecker_eq_mul 1 ⧸ (D.norm_kronecker_eq_mul M).subgroupOf (D.norm_kronecker_eq_mul 1) => mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (arithmeticAction_1 q.out.1⁻¹ '' S)).subset ?_
  rintro _ ⟨γ, a, rfl⟩
  obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul ((D.norm_kronecker_eq_mul M).subgroupOf (D.norm_kronecker_eq_mul 1)) ⟨γ⁻¹, inv_mem (generated_le_of_subset (one_dvd 3) a)⟩
  refine ⟨_, (congrArg (fun z : D.norm_kronecker_eq_mul 1 => mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (arithmeticAction_1 z.1⁻¹ '' S)) e).trans ?_⟩
  rw [Subgroup.coe_mul, _root_.mul_inv_rev, inv_inv, L.matrix_mul_action_eq_comp_apply, period_domain_image_eq (inv_mem δ.2)]
theorem exists_ring_model_of_galois_rat_func (hB : B ⊆ D.X) (ne : x ∈ B) (minimal_relation_of_independent_eval : D.root_algebra_compatibility B) {𝒞 : Set (Set (complex_coordinate_condition D.n ℝ))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, SiegelGeometry.F.Closed_1 D.X D.affine_pullback_mem Y) (local_orbit_comparison : B ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, B ⊆ Y := by
  by_contra! hc
  suffices ∃ f, D.DifferentiablePointGerm f ∧ (∀ Y ∈ 𝒞, ∀ x ∈ Y, f x = 0) ∧ ¬ ∀ x ∈ B, f x = 0 from
    let ⟨_, _, a, b⟩ := this; b fun x m => let ⟨Y, c, d⟩ := local_orbit_comparison m; a Y c x d
  clear local_orbit_comparison
  induction 𝒞, fin using Set.Finite.induction_on with
  | empty => exact ⟨1, ⟨1, differentiableOn_const 1, fun _ _ => rfl⟩, by simp, fun h => one_ne_zero (h _ ne)⟩
  | @insert Y s _ _ ih =>
    rw [Set.forall_mem_insert] at cl hc
    obtain ⟨f, ⟨φ, a, b⟩, pair_eq_code_of_equality, f1⟩ := ih cl.2 hc.2
    obtain ⟨S, c, e⟩ := cl.1
    obtain ⟨g, g1, g2⟩ : ∃ g ∈ S, ¬ ∀ x ∈ B, g x = 0 := by
      by_contra! k
      exact hc.1 fun x m => e.symm.subset ⟨hB m, fun g l => k g l x m⟩
    obtain ⟨ψ, a', b'⟩ := (c g1).1
    exact ⟨f * g, ⟨φ * ψ, a.mul a', fun y m => congrArg₂ (· * ·) (b y m) (b' y m)⟩, Set.forall_mem_insert.2
      ⟨fun x m => mul_eq_zero_of_right _ ((e.subset m).2 g g1), fun Z l x m => mul_eq_zero_of_left (pair_eq_code_of_equality Z l x m) _⟩,
      fun k => (minimal_relation_of_independent_eval f g ⟨φ, a, b⟩ ⟨ψ, a', b'⟩ k).elim f1 g2⟩

section
variable (m0 : integer_exponent_data) (m : T.GaloisLevelCompatibility σ y y' u)
include m0 m
theorem adjoin_generator_comparison : ∃ u', T.GaloisLevelCompatibility σ.symm y' y u' ∧ ∀ N, 0 < N → flip (T.conjugate_orbit_condition σ u N) = T.conjugate_orbit_condition σ.symm u' N :=
  let ⟨u', _, a, b⟩ := (m0 D T σ y y' u m).1
  ⟨u', a, fun N p => funext₂ fun x' x => propext (b N p x x')⟩
theorem exists_theta_mem_mul_with_smul_identity (p : 0 < M) (d : 3 ∣ M) (h : x' ∈ D.X) : ∃ x, T.conjugate_orbit_condition σ u M x x' :=
  let ⟨_, a, b⟩ := adjoin_generator_comparison m0 m
  (T.tot M _ _ _ _ p d a x' h).imp fun x => (congrFun₂ (b M p) x' x).mpr
theorem mem_conjugate_space_iff (p : 0 < M) (d : 3 ∣ M) (w : mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) W = W) (r : T.conjugate_orbit_condition σ u M x x') : x ∈ W ↔ x' ∈ prime_degree_bounds_map_cast_int_matrix (T.conjugate_orbit_condition σ u M) W :=
  ⟨fun a => ⟨x, a, r⟩, fun ⟨z, a, b⟩ => w.subset (orbit_locus_mono (Set.singleton_subset_iff.2 a)
    ((((m0 D T σ y y' u m).2.2.2 M z x' p d b).2 x x' r).2 (subset_group_saturation _ _ rfl)))⟩
end

open Classical in
theorem fraction_field_evaluation (tr : SiegelGeometry.F.monomial_parameter_count_condition) (homogeneous_pullback_vanishing : bounded_relation_of_valuation_cover) (m0 : integer_exponent_data) : analytic_polynomial_condition_92 := by
  intro D M κ _ θ 𝒯 p d b T σ y y' u co m W w
  have z := homogeneous_pullback_vanishing D M κ θ 𝒯 p d b
  have f : ∀ {σ y y' u}, T.GaloisLevelCompatibility σ y y' u → ∀ f : _ → ℂ, SiegelGeometry.F.Closed_1 D.X (exists_valuation_comparison_family θ) {x ∈ D.X | f x = 0} → ∃ f' : _ → ℂ,
      SiegelGeometry.F.Closed_1 D.X (exists_valuation_comparison_family θ) {x ∈ D.X | f' x = 0} ∧ ∀ x x', T.conjugate_orbit_condition σ u M x x' → (f x = 0 ↔ f' x' = 0) := fun {σ _ _ u} m f a => by
    have c := (z _).2 (co M _ _ _ _ p d m _ ((z _).1 a))
    have e := fun x x' => mem_conjugate_space_iff m0 m p d ((z _).1 a).2 (x := x) (x' := x')
    generalize prime_degree_bounds_map_cast_int_matrix (T.conjugate_orbit_condition σ u M) _ = Z at c e
    refine ⟨fun x => if x ∈ Z then 0 else 1, ?_, fun x x' r => ((and_iff_right (T.wf _ _ _ _ r.choose_spec.1).1).symm.trans
      (e x x' r)).trans (by simp)⟩
    convert c using 1
    exact Set.ext fun x => by simpa using @closed_subset _ _ _ _ c x
  obtain ⟨u', m', e⟩ := adjoin_generator_comparison m0 m
  have := (tr _ D.X {f | SiegelGeometry.F.Closed_1 D.X (exists_valuation_comparison_family θ) {x ∈ D.X | f x = 0}} _ ⟨fun _ _ ⟨_, a, _⟩ => (T.wf _ _ _ _ a).imp_right And.left,
    T.tot M _ _ _ _ p d m, fun _ => exists_theta_mem_mul_with_smul_identity m0 m p d, f m, fun g a => (f m' g a).imp fun _ => And.imp_right fun h x x' r =>
      (h x' x ((congrFun₂ (e M p) x' x).mp r)).symm⟩).2 W
  simp only [SiegelGeometry.F.exists_convex_interpolation_data, SiegelGeometry.F.matrix_domain_condition, zero_locus_closed_family_eq] at this ⊢
  exact ⟨(this w).1, (this w).2.1, (this w).2.2.2⟩

theorem semilinear_degree_transfer {κ : Type} [Fintype κ] (σ : ℂ ≃+* ℂ) (A : Matrix κ κ ℂ) {k : ℕ} {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (1 * k) ∧
      ∀ a b : κ → ℂ, SiegelGeometry.HomogeneousEliminationData (fun i => σ (a i)) (A *ᵥ b) → (eval a P = 0 ↔ eval b Q = 0) := by
  refine ⟨_, h.eval₂ (C.comp (σ : ℂ →+* ℂ)) (fun i => ∑ j, C (A i j) * MvPolynomial.X j) (fun _ => isHomogeneous_C _ _)
    fun i => IsHomogeneous.sum _ _ 1 fun j _ => (isHomogeneous_X ℂ j).C_mul _, fun a b ⟨s, s0, e⟩ => ?_⟩
  have e₁ : (eval b).comp (C.comp (σ : ℂ →+* ℂ)) = σ := RingHom.ext fun _ => eval_C _
  have e₂ : (fun i => eval b (∑ j, C (A i j) * MvPolynomial.X j)) = fun i => s * (σ ∘ a) i :=
    funext fun i => .trans (by simp [mulVec, dotProduct]) (congrFun e i)
  rw [eval_eval₂, e₁, e₂, SiegelGeometry.scaled_corrections_mem_valuation_subring.eval_homogeneous_mul_2 h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0), ← σ.map_eq_zero_iff]
  exact Eq.congr_left (eval₂_comp (σ : ℂ →+* ℂ) a P)

theorem box_divisibility_of_separation (homogeneous_pullback_vanishing : bounded_relation_of_valuation_cover) (m0 : integer_exponent_data) : exists_dvd_of_box_dimension := by
  intro D C M σ y y' u p d m W w
  have z := homogeneous_pullback_vanishing D M _ _ _ p d (C.base M p d).1
  obtain ⟨S, a, rfl⟩ := (z W).2 w
  obtain ⟨A, -, h⟩ := C.lin M σ y y' u p d m
  refine (z _).1 ⟨{g ∈ exists_valuation_comparison_family (C.θ M) | ∃ f ∈ S, ∀ x x', (graded_matrix_ring C).conjugate_orbit_condition σ u M x x' → (f x = 0 ↔ g x' = 0)}, fun _ => And.left,
    Set.ext fun x' => ⟨fun ⟨x, b, r⟩ => ⟨(C.wf _ _ _ _ r.choose_spec.1).2.1, fun g ⟨_, f, c, e⟩ => (e x x' r).1 (b.2 f c)⟩,
      fun b => ?_⟩⟩
  obtain ⟨x, r⟩ := exists_theta_mem_mul_with_smul_identity m0 m p d b.1
  refine ⟨x, ⟨(C.wf _ _ _ _ r.choose_spec.1).1, fun f c => ?_⟩, r⟩
  obtain ⟨k, P, h1, -, rfl⟩ := a c
  obtain ⟨Q, q, e⟩ := semilinear_degree_transfer σ A h1
  have e := fun x x' (r : (graded_matrix_ring C).conjugate_orbit_condition σ u M x x') => let ⟨v, k, c⟩ := r; e _ _ ((h x (C.wf _ _ _ _ k).1).2 x' v k c)
  exact (e x x' r).2 (b.2 _ ⟨⟨_, Q, q, fun _ => trivial, rfl⟩, _, c, e⟩)

theorem integer_ring_criterion_of_saturation (base : absolute_value_hypothesis) (homogeneous_pullback_vanishing : bounded_relation_of_valuation_cover) (alg : alg_of_size_of_invariant_siegel_quot) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (coordinate_bound_of_growth : F.mv_polynomial_elimination_property) (idx : RationalBoxApproximation.paired_indices_of_signed_level_realization) (m0 : integer_exponent_data) : exists_small_kernel_vector_3 := by
  intro D T σ x' x u U y B co m hn hx' hB minimal_relation_of_independent_eval h
  obtain ⟨u', m', fl⟩ := adjoin_generator_comparison m0 m
  suffices ∀ n, 0 < n → ∃ Y ∈ {Y | ∃ γ ∈ D.norm_kronecker_eq_mul 3, Y = arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y ∧ x ∈ Y}, ∀ b ∈ B, ∃ z ∈ Y, T.conjugate_orbit_condition σ u n b z by
    obtain ⟨_, ⟨γ, a, rfl, b⟩, c⟩ := SiegelGeometry.scaled_corrections_mem_valuation_subring.exists_small_relation_of_card_bound (((coordinate_bound_of_growth D U y hn).1 {x} (Set.singleton_subset_iff.2 (T.wf _ _ _ _ m).2.1)
      isCompact_singleton).subset (by exact fun Y ⟨γ, a, e, b⟩ => ⟨⟨γ, algebraic_adjoin_of_dimension_gap a, e⟩, x, b, rfl⟩))
      (fun Y n => ∀ b ∈ B, ∃ z ∈ Y, T.conjugate_orbit_condition σ u n b z) (fun Y n n' p d c b k => (c b k).imp fun _ => And.imp_right (conjugate_orbit_of_dvd m p d)) this
    exact ⟨γ, a, b, c⟩
  intro n form_nonneg_of_mem
  have p := Nat.mul_pos three_pos form_nonneg_of_mem
  have d := dvd_mul_right 3 n
  obtain ⟨_, θ, 𝒯, b⟩ := base D _ p d
  have cl : ∀ γ ∈ D.norm_kronecker_eq_mul 3, SubspaceDivisorData D (3 * n) (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul (3 * n)) (arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y)) := fun γ a =>
    let ⟨c, e, _⟩ := local_approximation_bound.trdeg_of_independent_coordinate_polynomials canonical_heights lie_compatible_arithmetic_action (algebraic_adjoin_of_dimension_gap a) hn
    e ▸ (homogeneous_pullback_vanishing D _ _ θ 𝒯 p d b _).1 (alg D _ _ θ 𝒯 p d b _ _ c).1.1
  obtain ⟨_, ⟨_, ⟨γ, a, rfl⟩, rfl⟩, s⟩ := exists_ring_model_of_galois_rat_func hB hx' minimal_relation_of_independent_eval ((finite_arithmetic_orbit_images ((idx D).1 _ p) (D.analytic_sequence_of_auxiliary_hypotheses U y)).image
    (prime_degree_bounds_map_cast_int_matrix (T.conjugate_orbit_condition σ.symm u' (3 * n)))) (by rintro _ ⟨_, ⟨γ, a, rfl⟩, rfl⟩; exact (co _ _ _ _ _ p d m' _ (cl γ a)).1) fun b k => by
      obtain ⟨_, ⟨γ, a, z, c, rfl⟩, r⟩ := h b k
      obtain ⟨_, r'⟩ := T.tot _ _ _ _ _ p d m b (hB k)
      obtain ⟨δ, a', _, rfl, rfl⟩ := (((m0 D T σ x' x u m).2.2.2 3 _ _ three_pos dvd_rfl r).2 _ _ (conjugate_orbit_level_three m r')).1 (subset_group_saturation _ _ rfl)
      exact ⟨_, ⟨_, ⟨δ * γ, mul_mem a' a, rfl⟩, rfl⟩, _, subset_group_saturation _ _ ⟨z, c, local_approximation_bound.matrix_mul_action_eq_comp_apply δ γ z⟩, (congrFun₂ (fl _ p) _ b).mp r'⟩
  obtain ⟨δ, a', z, c, e⟩ := (mem_conjugate_space_iff m0 m' p d (cl γ a).2 ⟨u', m', conjugate_period_lattice_refl⟩).2 (s hx')
  rw [← period_domain_image_eq a', ← L.matrix_mul_action_eq_comp_apply, ← fl _ p] at s
  refine ⟨_, ⟨δ * γ, mul_mem (generated_le_of_subset d a') a, rfl, L.matrix_mul_action_eq_comp_apply δ γ _ ▸ ⟨z, c, e.symm⟩⟩, fun b k => ?_⟩
  obtain ⟨_, ⟨ε, a₂, z, c, rfl⟩, v, k, r⟩ := s k
  exact ⟨z, c, conjugate_orbit_of_dvd m p (dvd_mul_left n 3) ⟨_, inverse_arithmetic_action_cancel ε z ▸ ((m0 D T σ _ _ v k).2.2.1 ε⁻¹ (inv_mem (generated_le_of_subset d a₂))).1,
    (one_mul (u (3 * n))).subst (conjugate_period_lattice_mul (((canonical_heights D _).1 _).1 (inv_mem a₂)).2 r)⟩⟩

theorem valuation_extension_of_approximation (base : absolute_value_hypothesis) (homogeneous_pullback_vanishing : bounded_relation_of_valuation_cover) (sum_range_mul_projector : local_approximation_bound) (alg : alg_of_size_of_invariant_siegel_quot) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (definable_of_prime_presentations : F.exists_general_position_point_in_open) (hx : RationalBoxApproximation.analytic_differential_condition_7) (m0 : integer_exponent_data) (tr : analytic_polynomial_condition_92)
    (integer_ring_criterion_of_saturation : exists_small_kernel_vector_3) (curve_point_bound_of_auxiliary_bounds : curve_point_bound_3) : degree_bound_of_mem_box_1 := by
  intro D T σ y' y u₀ U y₀ co m ht
  obtain ⟨_, θ, 𝒯, b⟩ := base D 3 three_pos dvd_rfl
  obtain ⟨u', m', fl⟩ := adjoin_generator_comparison m0 m
  replace alg := alg D 3 _ θ 𝒯 three_pos dvd_rfl b
  replace tr := tr D 3 _ θ 𝒯 three_pos dvd_rfl b T
  have PositiveCartanMatrix := (tr _ _ _ _ co m' _ (alg U y₀ ht.1).1.1).2.2.1 (alg U y₀ ht.1).1
  rw [← fl 3 three_pos] at PositiveCartanMatrix
  obtain ⟨B, h, U', hB, hh, ⟨w, hw, wei_121⟩, local_orbit_comparison, minimal_relation_of_independent_eval, inu_100, mono⟩ := sum_range_mul_projector D 3 _ θ 𝒯 three_pos dvd_rfl b _ PositiveCartanMatrix
  obtain ⟨c, e, -⟩ := tr _ _ _ _ co m _ (one_add_sqrt_le_two hh)
  obtain ⟨⟨S, s1, s2⟩, mul_vec_eq_zero_of_det_ne_zero⟩ := (homogeneous_pullback_vanishing D 3 _ θ 𝒯 three_pos dvd_rfl b _).1 c
  obtain ⟨f, f1, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ : ∃ f ∈ S, ∃ z ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₀, f z ≠ 0 := by
    by_contra! k
    obtain ⟨t, a, r⟩ := hw
    exact wei_121 ((e w t r).2 (mul_vec_eq_zero_of_det_ne_zero.subset (orbit_locus_mono (fun z a => s2.symm.subset ⟨a.1, fun f l => k f l z a⟩) a))).2
  obtain ⟨O, def_101, ist_100⟩ := continuousOn_iff'.1 ((hx D).2.1 f (s1 f1).1).1 {0}ᶜ isOpen_compl_singleton
  obtain ⟨x, x1, hg⟩ := definable_of_prime_presentations D U y₀ O ht.1 def_101 ⟨z, (ist_100.subset ⟨determinant_product_equations_of_fintype, map_zeta_ratio_inv_action.1⟩).1, map_zeta_ratio_inv_action⟩
  obtain ⟨x'', r⟩ := exists_theta_mem_mul_with_smul_identity m0 m three_pos dvd_rfl hg.1.1
  have k : x'' ∈ prime_degree_bounds_map_cast_int_matrix (flip (T.conjugate_orbit_condition σ u₀ 3)) (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U y₀)) := ⟨x, subset_group_saturation _ _ hg.1, r⟩
  obtain ⟨ε, a, x', hx', rfl⟩ := local_orbit_comparison x'' k fun h0 => (ist_100.symm.subset ⟨x1, hg.1.1⟩).1
    ((s2.subset ⟨x'', ⟨closed_subset PositiveCartanMatrix.1 k, h0⟩, r⟩).2 f f1)
  obtain ⟨v, m₁, -⟩ := r
  have m₂ := ((m0 D T σ _ x v m₁).2.2.1 ε⁻¹ (inv_mem a)).2
  rw [inverse_arithmetic_action_cancel] at m₂
  obtain ⟨δ, a', ⟨t, t1, t2⟩, lie_comparison_of_sequence_inclusion⟩ := integer_ring_criterion_of_saturation D T σ x' x _ U y₀ B co m₂ ht.1 hx' (hB.trans (closed_subset PositiveCartanMatrix.1)) minimal_relation_of_independent_eval fun b k =>
    (hB k).imp fun _ => And.imp_right (conjugate_orbit_level_three m₂)
  rw [inverse_action_image_eq (hg.2 δ⁻¹ (inv_mem a') (by rwa [← t2, inverse_arithmetic_action_cancel])), ← chart_fiber_eq hg.1.2] at lie_comparison_of_sequence_inclusion
  exact ⟨U', x', x, _, (inu_100 x' hx').1, hg, m₂, curve_point_bound_of_auxiliary_bounds D T σ x' x _ U U' B m₂ (((lie_normalizer_reduction_1 D U y₀).2 ht).1 x hg.1) (chart_fiber_eq hg.1.2 ▸ hg :)
    hx' lie_comparison_of_sequence_inclusion (inu_100 x' hx').1 mono, (PositiveCartanMatrix.2.2 _ _ (alg U' x' (inu_100 x' hx').1.1).1.1 (one_add_sqrt_le_two hh) fun t a => (em (h t = 0)).elim
      (fun z => .inr ⟨closed_subset PositiveCartanMatrix.1 a, z⟩) fun z => .inl (orbit_locus_mono (inu_100 x' hx').2 (local_orbit_comparison t a z))).resolve_right fun s => wei_121 (s hw).2⟩

end finite_scale_index.fib_100.analytic_derivative_condition_6
