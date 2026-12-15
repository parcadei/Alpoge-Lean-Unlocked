import P.Tower_M42126

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.Q
open Matrix finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.IntegralValuations
open finite_scale_index.ValuationLinearAlgebra.P hiding arithmetic_function_family_of_intertwining
open finite_scale_index.fib_100.int_102 (coordinate_map_mul_vec representation_ext)
open finite_scale_index.fib_100 (InvolutionPreservingRepresentation pairing_condition_of_abs_det_le map_ad_integral_lie_bracket conjugate_period_lattice_refl is_symm_congr conjugate_period_lattice_trans conjugate_period_lattice_mul conjugate_period_lattice_of_dvd_1 graded_matrix_ring local_matrix_mul_vec_mem generated_le_of_subset)
open finite_scale_index.integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv uniform_polynomial_criterion Gal_100 ContainsSpecialLinear_1 intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials arithmetic_function_family_of_intertwining filtered_action_condition admissible_real_coordinates GermExpressionBound)
variable {D : IsHypersurfacePresentation} {p d M N j e : ℕ} {v : PadicComplexValuation p} {V : ValuationSubring ℂ} {C : D.LevelIndexedCoordinateFamily} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {g g' : T.G}
  {γ γ' : matrix_transformation_group D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → transform_compatible D.n ℤ} {E : transform_compatible D.n ℂ} {c y y' : complex_coordinate_condition D.n ℝ} {𝔱 : RootCorootAxioms D.n}
open finite_scale_index.integral_matrix_polynomial_bound (ScaledLaurentMonomialData mem_and_fixed_by_compatible_automorphisms SublatticeShiftAndTailConditions graded_family_bound_2)

theorem conjugate_lattice_smul (l : Ari_100 m A) (a : g ∈ m.Γ) (h : m.ConjugatePeriodLattice V A x x') : m.ConjugatePeriodLattice V A (g • x) (g • x') := ⟨h.1.smul a, h.2.1.smul a, fun f r => by
  simpa only [eval_action, inv_inv] using h.2.2 _ ((P.arithmetic_function_family_of_intertwining l).trace_span_of_paired_scalars V (inv_mem a) r)⟩
theorem galois_compatibility_action (n : C.GaloisLevelCompatibility σ y y' u) (h : γ ∈ D.norm_kronecker_eq_mul 3) : C.GaloisLevelCompatibility σ (arithmeticAction_1 γ y) y' fun N => u N * γ⁻¹.1 := ((local_matrix_mul_vec_mem D (graded_matrix_ring C) σ y y' u n).2.2.1 γ h).2
theorem germ_expression_bound_refl (h : admissible_real_coordinates v C y) : GermExpressionBound v C N j y y := let ⟨i, c⟩ := h; ⟨i, c, c, fun _ _ _ => by simp⟩
theorem matrix_mul_action_eq_comp_apply (γ γ' : matrix_transformation_group D.n) (y) : arithmeticAction_1 (γ * γ') y = arithmeticAction_1 γ (arithmeticAction_1 γ' y) := by rw [← matrix_action_eq_arithmetic_action, ← matrix_action_eq_arithmetic_action, ← matrix_action_eq_arithmetic_action, ← action_iff_mul_action, ← coordinate_map_mul_vec]; rfl
def TorsionUniformization_1 (C : D.LevelIndexedCoordinateFamily) (o : ProjectiveRealization T D) (m : T.PadicComplexRealization) (v : PadicComplexValuation p) : Prop := ∀ N j A, N.Coprime p → lie_word_compatibility v o (3 * N) j A → m.SplitInvariantFrame v.V A →
  SublatticeShiftAndTailConditions v C (3 * N) j ∧ ∀ x x', GermExpressionBound v C (3 * N) j (o.pr x) (o.pr x') ↔ ∃ t t' : ℂˣ, m.ConjugatePeriodLattice v.V A (t • x) (t' • x')
structure IntegralMatrixHypotheses (C : D.LevelIndexedCoordinateFamily) (o : ProjectiveRealization T D) (m : T.PadicComplexRealization) (E : transform_compatible D.n ℂ) (v : PadicComplexValuation p) : Prop where
  is : Is o 1 C 3 m
  P : IsScaledOrthogonalProjection D E
  i : analytic_ideal_condition_1 v E
  G : PairedRepresentationBounds m v.V p
  projection_eq_of_bracket_eq_zero : 3 ∈ filtered_action_condition D.n p
  mk' : CompatibleLevelCorrespondences C o m v
  definable_vector_combination : TorsionUniformization_1 C o m v
  pt : ∀ x, admissible_real_coordinates v C (o.pr x) ↔ ∃ t : ℂˣ, m.WittCoordinateLift v.V (t • x)
  eta_100 : ∀ N j : ℕ, N.Coprime p → ∃ A, lie_word_compatibility v o (3 * N) j A ∧ Ari_100 m A ∧ (j = 0 → N ∈ filtered_action_condition D.n p → ¬ p ∣ A.relIndex m.Γ) ∧
    ∀ (d : ℕ) η A', d.Coprime p → WeightedPullbackData D D d (o.mat η) → lie_word_compatibility v o (3 * N * d ^ 2) j A' → A' ≤ exists_alg_equiv_of_fixed_values η A
theorem exists_eventual_integral_matrix (f670928 : analytic_matrix_data.idempotent_component_hom) (e2 : analytic_matrix_data.analytic_continuity_condition_6) (tendsto_padic_of_pow_dvd_sub : fib_100.polynomial_approximation_condition) (definable_vector_combination : unit_valuation_locus_realization) (eta_100 : kernel_vector_polynomial_valuation_condition) (mk : valuative_polynomial_bound_1) (is : Is o 1 C 3 m) :
    ∃ E, EventuallyRingHom fun _ v => IntegralMatrixHypotheses C o m E v := let ⟨E, P, h⟩ := proj_comp_smul_add f670928 e2 tendsto_padic_of_pow_dvd_sub D
  ⟨E, eventually_ring_hom_mono_1 (valuation_condition_and (valuation_condition_and (valuation_condition_and h (eventually_ring_hom_of_prime_condition (eventually_mem_of_pos D.n three_pos))) (definable_vector_combination D C 3 T o m three_pos dvd_rfl is).2)
    (valuation_condition_and (eta_100 D C 3 T o m three_pos dvd_rfl is).2.1 (mk D C 3 T o m three_pos dvd_rfl is))) fun _ _ _ ⟨⟨⟨a, b⟩, c⟩, d, e⟩ =>
      ⟨is, P, a, c.1, b, e, fun N j A r s t => (c.2.2.2.2 N j A r s t).imp_right And.left, c.2.1, d⟩⟩
def specialization_compatibility (C : D.LevelIndexedCoordinateFamily) (o : ProjectiveRealization T D) (m : T.PadicComplexRealization) (x : T.X) (σ : ℂ ≃+* ℂ) : Prop := σ (C.ζ 3) = C.ζ 3 ∧
  (∃ u, C.GaloisLevelCompatibility σ (o.pr x) (o.pr x) u) ∧ differential_realization_compatibility C o m x σ ∧ ∀ x' i, o.pr x' = o.pr x → T.ev x' (m.z i) = 1 → differential_realization_compatibility C o m x' σ
theorem eventual_integrality_after_extension (coordinate_bound_of_growth : parametrization_local_height_condition) (trace_mul_nilpotent_eq_zero : parametrization_local_field_condition) (is : Is o 1 C 3 m) (r : m.cartier_image_condition Alg_100 x) (cm : D.complex_matrix_function_condition (o.pr x)) :
    (EventuallyRingHom fun _ v => ∀ σ, section_coordinate_condition v.V 1 σ → specialization_compatibility C o m x σ) ∧ holds_after_finite_extension fun p v => ∀ σ, section_coordinate_condition v.V p σ → specialization_compatibility C o m x σ := by
  obtain ⟨K, _, h_loc_15430, fx⟩ := lie_comparison_vanishing_bound is r
  obtain ⟨K', _, fx'⟩ := trace_mul_nilpotent_eq_zero D C _ 3 cm three_pos dvd_rfl
  have k : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K ⊔ K', σ a = a) → specialization_compatibility C o m x σ := fun σ f => by
    have a := fx' σ fun a t => f a (le_sup_right (a := K) t)
    have b := fx σ fun a t => f a (le_sup_left (b := K') t)
    refine ⟨a.1, a.2.1, b x h_loc_15430, fun x' i q z => b x' fun l => ?_⟩
    obtain ⟨t, rfl⟩ := (o.im.2 _ _).1 q.symm
    have w := fun l => (m.map_zeta_ratio_inv_action l t x).trans (congrArg (· * _) (pow_one _))
    exact (w l).symm.subst (motive := (· ∈ K)) (mul_mem (eq_inv_of_mul_eq_one_left ((w i).symm.trans z) ▸ inv_mem (h_loc_15430 i)) (h_loc_15430 l))
  exact ⟨eventually_ring_hom_mono_1 (coordinate_bound_of_growth.1 _ inferInstance) fun _ _ _ f σ F => k σ (f σ (.inl F)),
    holds_after_finite_extension_mono (analytic_parametrization_and (analytic_parametrization_of_finite_data (coordinate_bound_of_growth.1 _ inferInstance)) (weight_splitting_after_extension _)) fun _ _ _ f σ F => k σ (f.1 σ (.inr ⟨f.2, F⟩))⟩
theorem galois_level_compatibility_lift (exists_residue_matrix_witness : even_theta_relations_condition_2) (ev : IntegralMatrixHypotheses C o m E v) {s Φ I τ w A' z} (B : monodromy_comparison_condition m v.V (p ^ e) s g Φ x I τ) (W : DifferentialHeightData m v.V τ w) (F : section_coordinate_condition v.V (p ^ e) σ)
    (f : differential_realization_compatibility C o m x σ) (n₀ : ∃ u, C.GaloisLevelCompatibility σ (o.pr x) (o.pr x) u) (rc : admissible_parameter_pair v C (o.pr x) (p ^ e) (o.mat g) (3 * N) j) (k : N.Coprime p)
    (l : lie_word_compatibility v o (3 * N) j A) (L : Ari_100 m A) (exists_unique_adic_variable_lift : m.SplitInvariantFrame v.V A) (le : A' ≤ A ⊓ exists_alg_equiv_of_fixed_values g A) (h : γ ∈ D.norm_kronecker_eq_mul 3) (q : o.pr z = arithmeticAction_1 γ y)
    (on : power_series_evaluation_condition m v.V w A' z) (pt : m.WittCoordinateLift v.V (s • g • z)) (weierstrass_invariants_and_torsion_mem : BoundedProductRing m v.V Φ A' z)
    (fr : ∀ f ∈ m.B v.V A, v.V.valuation (σ (T.ev z f) - T.ev z f ^ p ^ e) < 1) (n : C.GaloisLevelCompatibility σ y y' u) : ∃ β ∈ D.norm_kronecker_eq_mul 3,
      GermExpressionBound v C (3 * N) j (trdeg_of_independent_coordinate_polynomials (pairing_condition_of_abs_det_le β.1 * o.mat g * pairing_condition_of_abs_det_le γ.1) y) y' ∧ characters_agree_on_domain v (3 * N) j (pairing_condition_of_abs_det_le β.1 * o.mat g * pairing_condition_of_abs_det_le γ.1) (pairing_condition_of_abs_det_le (u (3 * N * p ^ j))) := by
  obtain ⟨u₀, n₀⟩ := n₀
  obtain ⟨Ψ, a⟩ := f.2 _ _ u₀ n₀
  have z0 := Nat.mul_pos (Nat.mul_pos three_pos (pos_of_coprime_prime ev.G.1 k)) (pow_pos ev.G.1.pos j)
  have map_zeta_ratio_inv_action := Nat.mul_pos three_pos z0
  obtain ⟨y₂, finite_index_system_data, n₂, c⟩ := (graded_matrix_ring C).tot _ σ _ _ u₀ map_zeta_ratio_inv_action (Dvd.intro _ rfl) n₀ _ (projection_mem_domain z)
  obtain ⟨β, b, rfl, c'⟩ := exists_action_and_conjugate_lattices n₂ (q ▸ galois_compatibility_action n h)
  obtain ⟨x₂, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n₂).2.1
  obtain ⟨s', mv⟩ := a.2.2 _ A z0 (mem_of_level_matrix_equality ev.P ev.i l) z x₂ finite_index_system_data n₂ c
  obtain ⟨t, cg⟩ := exists_residue_matrix_witness T m v.V p ev.G e s g Φ x I τ σ Ψ A B F (induced_specialization_of_admissible_action ev.P ev.i ev.G.1 ev.mk' f n₀ k l L.2.1 a) L exists_unique_adic_variable_lift w A' z _ W le on
    pt weierstrass_invariants_and_torsion_mem mv fr
  obtain ⟨b', r, r'⟩ := exists_group_matrix_lift ev.is b
  refine ⟨β, b, ?_, ?_⟩
  · have := ((ev.definable_vector_combination N j A k l exists_unique_adic_variable_lift).2 (b' • g • z) (b' • x₂)).2 ⟨t, s', by simpa only [T.adjoint_commutator_estimate] using conjugate_lattice_smul L r cg⟩
    rwa [projection_smul_eq_arithmetic_action r' x₂, o.eqv, o.eqv, q, r', ← matrix_action_eq_arithmetic_action, ← action_iff_mul_action, ← action_iff_mul_action] at this
  · have := character_agreement_mul_right ev.P ev.i γ h (characters_agree_trans ev.P ev.i (characters_agree_mul_left ev.P ev.i β.1 (rc σ u₀ F n₀)) (coordinate_map_mul_vec β.1 _ ▸ characters_agree_of_congruence ev.P ev.i (is_symm_congr
      (conjugate_period_lattice_trans (c' _ z0) (conjugate_period_lattice_mul conjugate_period_lattice_refl (conjugate_period_lattice_trans (cyclotomic_exponents_compatible n₂ _ _ map_zeta_ratio_inv_action (Dvd.intro_left _ rfl)) (conjugate_period_lattice_trans (conjugate_period_lattice_of_dvd_1 (Dvd.intro_left _ rfl) c)
        (is_symm_congr (cyclotomic_exponents_compatible n₀ _ _ map_zeta_ratio_inv_action (Dvd.intro_left _ rfl))))))))))
    rwa [← coordinate_map_mul_vec, Units.inv_mul_cancel_right] at this
theorem is_algebraic_eval_of_cartier_image_1 {k : BoundedLieFiltration} (r : m.cartier_image_condition k x) (f : T.R) : IsAlgebraic k (T.ev x f) :=
  IsIntegral.isAlgebraic ((SiegelGeometry.scalar_extension_condition_1.is_integral_adjoin_iff_monic_eval_eq_zero (algebraMap k ℂ)).2 fun O h => m.mem_valuation_subring_of_is_integral (T.ev x : T.R →+* ℂ) O
    (m.generated_subring_le (S := O.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c _ => ((T.ev x).commutes c).symm.subst (motive := (· ∈ O))
      ((SiegelGeometry.scalar_extension_condition_1.is_integral_adjoin_iff_monic_eval_eq_zero (algebraMap k ℂ)).1 ((mem_algebraicClosure_iff.1 c.2).tower_top k).isIntegral O h)) fun i => h ⟨_, r i⟩) (m.is_integral_over_top f))
theorem exists_normalized_scalar (h : m.WittCoordinateLift V x) {i} (u : V.valuation (T.ev x (m.z i)) = 1) : ∃ t : ℂˣ, m.WittCoordinateLift V (t • x) ∧
    ∀ l, T.ev (t • x) (m.z l) = T.ev x (m.z l) / T.ev x (m.z i) :=
  ⟨(Units.mk0 (T.ev x (m.z i)) fun z => by simp [z] at u)⁻¹, witt_coordinate_lift_unit_smul h (by simp [u]), fun l => (m.map_zeta_ratio_inv_action l _ x).trans (by simp [div_eq_inv_mul])⟩
theorem etale_generator_criterion (inj : ratio_data_of_finite_fiber_images) (structure_map_mem_centralizer : intermediate_field_valuation_condition_10) (generic_point_equations : intermediate_field_valuation_bounds) (exists_residue_matrix_witness : even_theta_relations_condition_2) (ev : IntegralMatrixHypotheses C o m E v) (r : m.cartier_image_condition Alg_100 x) (pt : m.WittCoordinateLift v.V x)
    (fx : ∀ σ, section_coordinate_condition v.V 1 σ → specialization_compatibility C o m x σ) (rc : admissible_parameter_pair v C (o.pr x) 1 1 (3 * N) j) (k : N.Coprime p) (l : lie_word_compatibility v o (3 * N) j A) (L : Ari_100 m A)
    (exists_unique_adic_variable_lift : m.SplitInvariantFrame v.V A) : mem_and_fixed_by_compatible_automorphisms v C N j := by
  intro K σ y u definable_coordinate_bounds successor_submodule_condition compatible_lift_of_unit_eval n
  have F : section_coordinate_condition v.V 1 σ := fun a h al => by rw [pow_one]; exact successor_submodule_condition a h (al.tower_top K)
  obtain ⟨I, τ, c⟩ := (inj T m v.V p ev.G _).1 pt
  obtain ⟨w, W⟩ := structure_map_mem_centralizer T m v.V p ev.G x I τ c
  obtain ⟨z, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n).1
  obtain ⟨t, h⟩ := (ev.pt z).1 compatible_lift_of_unit_eval
  obtain ⟨i, un⟩ := ratio_range_smul h
  obtain ⟨t', h', q⟩ := exists_normalized_scalar h un
  obtain ⟨g, a, on⟩ := generic_point_equations T m v.V p ev.G w W.1 A L.1 _ h'
  obtain ⟨γ, b, b'⟩ := (mem_level_group_iff ev.is).1 a
  have rk : m.cartier_image_condition K (g • t' • t • z) := fun l => by
    obtain ⟨_, ε, exists_veronese_factorization, -⟩ := ev.is.exists_veronese_factorization
    obtain ⟨s, exists_veronese_factorization⟩ := exists_veronese_factorization (t • z)
    rw [← m.mem_subgroup_space_of_mem_top l g a, T.eval_smul_transform, q, exists_veronese_factorization, exists_veronese_factorization, mul_div_mul_left _ _ fun z => by simp [exists_veronese_factorization, z] at un, ← Finset.prod_div_distrib, trace_one_ne_zero_of_finite_extension, projection_smul_2]
    exact prod_mem fun _ _ => definable_coordinate_bounds _ _
  obtain ⟨β, d, sp, integral_projection_criterion⟩ := galois_level_compatibility_lift exists_residue_matrix_witness ev (monodromy_comparison_identity inj ev.G c r) W (by simpa using F) (fx σ F).2.2.1 (fx σ F).2.1 (by simpa using rc) k l L exists_unique_adic_variable_lift
    (le_inf le_rfl fun _ h => by simpa using h) b (by rw [projection_smul_eq_arithmetic_action b', projection_smul_2, projection_smul_2]) on (by simpa using on.1)
    ⟨1, one_mem _, by simp, fun i => by simpa using m.top_bound_le_subgroup_bound L.2.1 (m.coordinate_mem_of_irreducible_chart _ i)⟩
    (fun f h => by simpa using successor_submodule_condition _ (eval_mem_of_generators_mem on.1.1 h) (is_algebraic_eval_of_cartier_image_1 rk f)) n
  rw [map_one, mul_one, ← coordinate_map_mul_vec, ← Units.val_mul] at sp integral_projection_criterion
  have := (uniform_polynomial_criteria ev.P ev.i ev.G.1 (Nat.mul_pos three_pos (pos_of_coprime_prime ev.G.1 k)) (cyclotomic_exponents_compatible n)).1 (characters_agree_trans ev.P ev.i (characters_agree_symm ev.P ev.i
    (characters_agree_with_identity (((ev.definable_vector_combination N j A k l exists_unique_adic_variable_lift).1 _ _ (germ_expression_bound_refl compatible_lift_of_unit_eval)).2 _ (mul_mem d b) (matrix_action_eq_arithmetic_action (β * γ) _ ▸ sp)))) integral_projection_criterion)
  exact ⟨(pullback_matrix_congruence (cyclotomic_exponents_compatible n) (Nat.mul_pos three_pos (pos_of_coprime_prime ev.G.1 k)) (Dvd.intro_left _ rfl)).2 (is_symm_congr (conjugate_period_lattice_of_equiv k (equivalence_of_level_dvd
    (Dvd.intro_left _ rfl) this.1))), det_bound_one (n := D.n) ▸ (uniform_criterion_iff_congruent ev.P ev.i).2 (((uniform_criterion_iff_congruent ev.P ev.i).1 this.2).exi_106.reindex_bounded_family (by noncomm_ring))⟩
theorem admissible_action {S : DerivationEmbeddingInvariance} (al : integral_matrix_polynomial_bound.even_theta_integrality S) (D : IsHypersurfacePresentation) :
    EventuallyRingHom fun _ v => ∀ d α y, WeightedPullbackData D D d α → admissible_real_coordinates v (S.C D) y → admissible_real_coordinates v (S.C D) (trdeg_of_independent_coordinate_polynomials α y) :=
  (al D D).imp fun _ h => ⟨h.1, fun p a b V _ l => (h.2 p a b ⟨V, l⟩).2.1⟩
theorem intermediate_valuation_of_continuity (f670928 : analytic_matrix_data.idempotent_component_hom) (e2 : analytic_matrix_data.analytic_continuity_condition_6) : valued_subfield_lifting := by
  intro _ tendsto_padic_of_pow_dvd_sub differential_system_pairing inertia_action_of_finite_order eventually_mem_span_over_subring _ inj _ structure_map_mem_centralizer generic_point_equations exists_residue_matrix_witness definable_vector_combination coordinate_bound_of_growth trace_mul_nilpotent_eq_zero partial_derivative_relations eta_100 mk rec valuation_specialization_of_integral_generator exists_polynomial_split_frame S al D c 𝔱 exi_138
  obtain ⟨T, o, m, is⟩ := tower_1 differential_system_pairing (S.C D)
  obtain ⟨x, rfl, r⟩ := (definable_vector_combination D _ 3 T o m three_pos dvd_rfl is).1 c (partial_derivative_relations D c 𝔱 exi_138).1
  obtain ⟨E, ev⟩ := exists_eventual_integral_matrix f670928 e2 tendsto_padic_of_pow_dvd_sub definable_vector_combination eta_100 mk is
  have h := valuation_condition_and (valuation_condition_and ev (eventually_ring_hom_of_prime_condition ((eventually_mem_span_over_subring T m m).2 x r))) (eventual_integrality_after_extension coordinate_bound_of_growth trace_mul_nilpotent_eq_zero is r (partial_derivative_relations D _ 𝔱 exi_138).1).1
  obtain ⟨⟨r1, r2⟩, -⟩ := rec D (S.C D) _ 𝔱 ⟨S⟩ exi_138
  refine ⟨eventually_ring_hom_mono_1 (valuation_condition_and h r1) ?_, holds_after_finite_extension_mono (analytic_parametrization_and (analytic_parametrization_and r2 (exists_polynomial_split_frame S al D _ 𝔱 3 T o m exi_138 three_pos dvd_rfl is))
    (analytic_parametrization_of_finite_data (valuation_condition_and h (valuation_condition_and (valuation_specialization_of_integral_generator D _ 3 T o m three_pos dvd_rfl is) (admissible_action al D))))) ?_⟩
  · rintro p v hp ⟨⟨⟨ev, pt⟩, fx⟩, rc⟩ M a
    obtain ⟨A, l, L, reindex_sigma_of_admissible, -⟩ := ev.eta_100 M 0 (coprime_of_mem_filtered_action hp a)
    exact etale_generator_criterion inj structure_map_mem_centralizer generic_point_equations exists_residue_matrix_witness ev r pt fx (rc _ (dependent_mul ev.projection_eq_of_bracket_eq_zero a)) (coprime_of_mem_filtered_action hp a) l L (inertia_action_of_finite_order T m v.V p ev.G A L (reindex_sigma_of_admissible rfl a))
  rintro p v hp ⟨⟨rc, exists_unique_adic_variable_lift⟩, ⟨⟨ev, pt⟩, fx⟩, valuation_specialization_of_integral_generator, norm_sq_mul_pow_le_sum_of_squares⟩ M j k
  obtain ⟨A, l, L, -, le⟩ := ev.eta_100 M j k
  have extend_rational_matrix_algebra := ev.definable_vector_combination M j A k l (exists_unique_adic_variable_lift M j A k l)
  refine ⟨extend_rational_matrix_algebra.1, etale_generator_criterion inj structure_map_mem_centralizer generic_point_equations exists_residue_matrix_witness ev r pt fx (rc _ j ((coprime_of_mem_filtered_action hp ev.projection_eq_of_bracket_eq_zero).mul_left k)).1 k l L (exists_unique_adic_variable_lift M j A k l),
    fun d k' α y y' hk sp => ?_⟩
  obtain ⟨η, rfl⟩ := (o.inj.2 α).2 ⟨d, hk⟩
  obtain ⟨z, rfl⟩ := o.im.1.ge sp.choose_spec.1.1
  obtain ⟨z', rfl⟩ := o.im.1.ge sp.choose_spec.2.1.1
  have mul_106 := k.mul_left (k'.pow_left 2)
  obtain ⟨A', l', -⟩ := ev.eta_100 _ j mul_106
  obtain ⟨t, t', cg⟩ := ((ev.definable_vector_combination _ j A' mul_106 l' (exists_unique_adic_variable_lift _ j A' mul_106 l')).2 z z').1 (mul_assoc 3 M _ ▸ sp)
  have iso := (valuation_specialization_of_integral_generator norm_sq_mul_pow_le_sum_of_squares d k' (.inr fun N => exists_unique_adic_variable_lift N 0) η hk η (Subgroup.mem_zpowers η)).1
  rw [← o.eqv, ← o.eqv]
  refine (extend_rational_matrix_algebra.2 _ _).2 ⟨t, t', T.adjoint_commutator_estimate η t z ▸ T.adjoint_commutator_estimate η t' z' ▸ ⟨(iso.2 _).2 cg.1, (iso.2 _).2 cg.2.1, fun f h => ?_⟩⟩
  simpa only [eval_action, inv_inv] using cg.2.2 (T.ρ η⁻¹ f) (m.sum_smul_div_pow_mem.2 ⟨fun a q => by
    rw [← rho_mul_apply, show a * η⁻¹ = η⁻¹ * (η * a * η⁻¹) by group, rho_mul_apply,
      (m.sum_smul_div_pow_mem.1 h).1 (η * a * η⁻¹) (le d η A' k' hk ((mul_assoc 3 M _).symm ▸ l') q)],
    (m.sum_smul_div_pow_mem.1 ((iso.1 _).1 ((action_inv_apply η f).symm ▸ weighted_log_prime_bound bot_le h))).2⟩)
theorem unit_norm_and_coeff_le {w A'} (le : A' ≤ A) (h : power_series_evaluation_condition m V w A' x) : power_series_evaluation_condition m V w A x := ⟨h.1, fun f r => h.2 f (weighted_log_prime_bound le r)⟩
theorem exists_translate_power_series_eval (generic_point_equations : intermediate_field_valuation_bounds) (G : PairedRepresentationBounds m V p) {w} (W : m.ValuationIntegralityCriterion V w) (op : A ∈ T.Op) (pt : m.WittCoordinateLift V x) :
    ∃ g ∈ m.Γ, ∀ A' ∈ T.Op, ∃ η ∈ A, power_series_evaluation_condition m V w A' ((η * g) • x) := by
  by_contra! h
  haveI := m.lie_germ_compatible op
  choose B evr_100 blm_100 using fun q : m.lie_germ_condition A => h _ (inv_mem q.out.2)
  obtain ⟨g, a, on⟩ := generic_point_equations T m V p G w W _ (m.inf_finite_iinf_mem_open B evr_100) x pt
  obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) ⟨g, a⟩⁻¹
  exact blm_100 (⟨g, a⟩⁻¹ : m.Γ) t.1.1 t.2 (by simpa [e] using unit_norm_and_coeff_le (inf_le_right.trans (iInf_le B _)) on)
theorem valuation_of_continuity (f670928 : analytic_matrix_data.idempotent_component_hom) (e2 : analytic_matrix_data.analytic_continuity_condition_6) : valuation_extension_bound_1 := by
  rintro _ tendsto_padic_of_pow_dvd_sub _ _ _ _ generic_point_equations exists_residue_matrix_witness definable_vector_combination coordinate_bound_of_growth trace_mul_nilpotent_eq_zero partial_derivative_relations eta_100 mk rec exists_polynomial_split_frame S al D c 𝔱 _ T o m exi_138 M0 lie_word_functional_list is rfl
  obtain ⟨x₀, rfl, r⟩ := (definable_vector_combination D _ 3 T o m M0 lie_word_functional_list is).1 c (partial_derivative_relations D c 𝔱 exi_138).1
  obtain ⟨E, ev⟩ := exists_eventual_integral_matrix f670928 e2 tendsto_padic_of_pow_dvd_sub definable_vector_combination eta_100 mk is
  refine holds_after_finite_extension_mono (analytic_parametrization_and (analytic_parametrization_and (rec D (S.C D) _ 𝔱 ⟨S⟩ exi_138).1.2 (exists_polynomial_split_frame S al D _ 𝔱 3 T o m exi_138 M0 lie_word_functional_list is))
    (analytic_parametrization_and (analytic_parametrization_of_finite_data ev) (eventual_integrality_after_extension coordinate_bound_of_growth trace_mul_nilpotent_eq_zero is r (partial_derivative_relations D _ 𝔱 exi_138).1).2)) ?_
  rintro p v hp ⟨⟨rc, exists_unique_adic_variable_lift⟩, ev, fx⟩ s δ Φ x I τ w y ty base_bound_of_witness map_zeta_ratio_inv_action B W pt h
  have op := (T.up _ m.op.1).2.1 _ (subspace_image_mem_open m.op.1 δ)
  obtain ⟨g, a, k⟩ := exists_translate_power_series_eval generic_point_equations ev.G W.1 op pt
  refine ⟨g, a, let ⟨η, b, on⟩ := k _ op; ⟨pt.smul a, fun f q l => by
    rw [← T.eval_smul_transform η, (m.sum_smul_div_pow_mem.1 q).1 η b, ← mul_smul]; exact on.2 f q l⟩, fun σ y' u F n M j c => ?_⟩
  obtain ⟨A, l, L, -⟩ := ev.eta_100 M j c
  obtain ⟨η, b, on⟩ := k _ ((T.up _ L.1).2.1 _ (subspace_image_mem_open L.1 δ))
  have le : A ⊓ exists_alg_equiv_of_fixed_values δ A ≤ m.Γ ⊓ exists_alg_equiv_of_fixed_values δ m.Γ := inf_le_inf L.2.1 (Subgroup.comap_mono L.2.1)
  obtain ⟨p1, ε, e1, e2, spe_100⟩ := h _ (mul_mem b.1 a) (unit_norm_and_coeff_le le on)
  obtain ⟨γ, d, d'⟩ := (mem_level_group_iff is).1 (mul_mem b.1 a)
  obtain ⟨γ', f, f'⟩ := (mem_level_group_iff is (g := δ * η * δ⁻¹)).1 b.2
  have F' : section_coordinate_condition v.V p σ := fun a h _ => F a h
  obtain ⟨β, q, sp, integral_projection_criterion⟩ := galois_level_compatibility_lift (e := 1) exists_residue_matrix_witness ev (by simpa using B) W (by simpa using F') ((fx σ F').2.2.2 x _ base_bound_of_witness map_zeta_ratio_inv_action) (base_bound_of_witness ▸ (fx σ F').2.1)
    (by simpa [base_bound_of_witness] using (rc _ j ((coprime_of_mem_filtered_action hp ev.projection_eq_of_bracket_eq_zero).mul_left c)).2 _ ty) c l L (exists_unique_adic_variable_lift M j A c l) le_rfl d (projection_smul_eq_arithmetic_action d' y) on p1
    ⟨ε, weighted_log_prime_bound le e1, e2, fun i => weighted_log_prime_bound le (spe_100 i)⟩ (fun f h => by simpa using F _ (eval_mem_of_generators_mem on.1.1 h)) n
  rw [show pairing_condition_of_abs_det_le β.1 * o.mat δ * pairing_condition_of_abs_det_le γ.1 = pairing_condition_of_abs_det_le (β * γ').1 * o.mat (δ * g) by
    rw [Units.val_mul, coordinate_map_mul_vec, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group] at sp integral_projection_criterion
  exact ⟨_, mul_mem q f, by rwa [← matrix_action_eq_arithmetic_action, ← action_iff_mul_action], (uniform_polynomial_criteria ev.P ev.i hp (Nat.mul_pos three_pos (pos_of_coprime_prime hp c)) (cyclotomic_exponents_compatible n)).1 integral_projection_criterion⟩

end finite_scale_index.ValuationLinearAlgebra.Q
