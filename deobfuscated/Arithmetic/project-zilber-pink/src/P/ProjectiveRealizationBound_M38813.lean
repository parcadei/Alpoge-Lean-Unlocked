import P.ValuationPowDegreeLeOfTotalDegreeLe_M92596
import P.PrimeAndAdicEstimate_M43835

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.observable_filtration_of_binary_height_bound.N
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.RankedValueSpace.K finite_scale_index.RankedValueSpace.A finite_scale_index.RankedValueSpace.MonotoneOrbitBounds finite_scale_index.valuation_polynomial_data_1
open integral_matrix_polynomial_bound (PadicComplexValuation AnalyticLocalSection WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses pairing_condition_of_abs_det_le SmoothCoordinateFrame)
open IntegralValuations (CompatibleRingLift WeightedIrreducibilityBounds valuation_relation_condition)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalBoxApproximation C p} {d : ℕ} {a : AnalyticLocalSection e.v C e.s 3} {α : transform_compatible D.n ℚ}
  {x : a.R →+* e.v.V} {y y' : complex_coordinate_condition D.n ℝ} {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {u : ℕ → transform_compatible D.n ℤ}

theorem exists_series_evaluation_of_galois (m : a ∈ e.𝒜 3) (o : a.power_series_evaluation_condition x y E) (h : C.GaloisLevelCompatibility e.σ y y' u) : ∃ E', a.power_series_evaluation_condition (e.σ'.comp x) y' E' := by
  obtain ⟨-, X, s, -, q⟩ := (C.ex 3 _ three_pos dvd_rfl (e.weighted_monomial_mem.fix _ (.inl e.ranked_height_criterion.1)).1).2 _ _ _ h (C.wf _ _ _ _ h).2.2.1
  obtain ⟨i, f, co, -⟩ := e.F.fn 3 a m
  obtain ⟨⟨-, n, -⟩, t⟩ := co _ _ _ o
  exact exists_series_evaluation_of_theta co m X (s := s * e.σ (C.θ 3 y i)) fun l => by
    rw [q, RingHom.comp_apply, e.ranked_height_criterion.2, t, mul_assoc, ← map_mul, mul_div_cancel₀ _ n]; rfl
theorem coefficient_bound_identity {δ₀} (c : d.Coprime p) (h : WeightedPullbackData D D d δ₀) (fx : trdeg_of_independent_coordinate_polynomials δ₀ e.c = e.c) (hd : WeightedPullbackData D D p e.δ) (exists_kernel_vector_or_bounded_multiplier : ∀ k, e.E₀ * intermediate_field_of_polynomial_hypotheses δ₀ = commuting_span_involution_bound e k * e.E₀ →
    ∃ g, (p : ℂ) • (e.E₀ * intermediate_field_of_polynomial_hypotheses e.δ) = commuting_span_involution_bound e (bounded_bilinear_relation_complexity p e.H e.μ _ * g) * e.E₀) : ∃ E' G, e.a₀.power_series_evaluation_condition (e.σ'.comp e.x₀) e.c E' ∧
      (p : ℂ) • (E' * intermediate_field_of_polynomial_hypotheses e.δ) = commuting_span_involution_bound e G * e.E₀ ∧ IsRegular G.det ∧ ∃ g, G = bounded_bilinear_relation_complexity p e.H e.μ _ * g := by
  obtain ⟨m, o⟩ := e.initial_evaluation
  obtain ⟨u, mk⟩ := (e.weighted_monomial_mem.fix _ (.inl e.ranked_height_criterion.1)).2
  obtain ⟨E', o'⟩ := exists_series_evaluation_of_galois m o mk
  obtain ⟨k, E₁, o₁, q₁⟩ := definable_of_coordinate_preservation m c h (fx.symm ▸ o)
  obtain ⟨g, q⟩ := exists_kernel_vector_or_bounded_multiplier k (lift_unique_of_jacobian m (fx ▸ o₁) o ▸ q₁)
  obtain ⟨k', t⟩ := definable_of_coordinate_preservation m c (weighted_pullback_self h.1) ((trace_one_ne_zero_of_finite_extension e.c).symm ▸ o')
  have f := (NumberFieldGenerationBounds.algebraic_adjoin_of_dimension_gap ⟨d, 1, c, weighted_pullback_self h.1, t⟩ m).2
  obtain ⟨E₂, o₂, q₂⟩ := t
  rw [trace_one_ne_zero_of_finite_extension] at o₂
  rw [transform_single_one, Matrix.mul_one] at q₂
  have z : (p : ℂ) • (E₂ * intermediate_field_of_polynomial_hypotheses e.δ) = commuting_span_involution_bound e (k' * (bounded_bilinear_relation_complexity p e.H e.μ _ * g)) * e.E₀ := by
    rw [q₂, Matrix.mul_assoc, ← Matrix.mul_smul, q, ← Matrix.mul_assoc, ← map_mul]
  refine ⟨E₂, _, o₂, z, .of_ne_zero fun n => ?_, _, by
    rw [← mul_assoc, (e.K.g_of_lefschetz_and_symmetric_operators _ _ e.pad.2 (Ideal.mem_span_singleton_self _)).directional_difference_product_bound f, mul_assoc]⟩
  obtain ⟨w, wei_121, tez_100⟩ := exists_vecMul_eq_zero_iff.2 ((e.v.V.subtype.map_det _).symm.trans ((congrArg _ n).trans (map_zero _)))
  have := congrArg (of (fun _ : Fin e.s.N => w) * · * intermediate_field_of_polynomial_hypotheses e.δ⁻¹) z
  simp only [← Matrix.mul_assoc _ _ e.E₀, show of (fun _ => w) * commuting_span_involution_bound e _ = 0 from Matrix.ext fun _ => congrFun tez_100, Matrix.zero_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, pullback_factor_mul_inv hd, Matrix.mul_one, smul_eq_zero, Nat.cast_eq_zero, hd.1.ne', false_or] at this
  exact wei_121 (funext fun i => congrFun₂ (mul_right_cancel_of_evaluation o₂ (this.trans (Matrix.zero_mul _).symm)) i i)
theorem residue_lift_and_section_bounds (mem_of_iterate_smul_relation : theta_locus_cardinality_criterion) (hd : WeightedPullbackData D D p e.δ) (fx : trdeg_of_independent_coordinate_polynomials e.δ e.c = e.c) (h_loc_18639 : e.a₀.power_series_evaluation_condition (e.σ'.comp e.x₀) e.c E')
    (q₀ : (p : ℂ) • (E' * intermediate_field_of_polynomial_hypotheses e.δ) = commuting_span_involution_bound e e.G₀ * e.E₀) : lift_residue_array D e.δ ∧ ∀ a ∈ e.𝒜 3, ∀ x d α k, Nat.Coprime d p → WeightedPullbackData D D d α → matrix_specialization_condition a x α k →
      ∃ α' β, WeightedPullbackData D D d α' ∧ β * α = α' * e.δ ∧ lift_residue_array D β ∧ PeriodGrowthBounds a β x k (trdeg_of_independent_coordinate_polynomials α e.c) := by
  obtain ⟨u, mk⟩ := (e.weighted_monomial_mem.fix _ (.inl e.ranked_height_criterion.1)).2
  refine (mem_of_iterate_smul_relation D C p _ _ _ _ _ _ _ u Fact.out e.K.hp.2 e.weighted_monomial_mem hd e.ranked_height_criterion.1 fx mk).imp_right fun t a m x d α k c h w => ?_
  obtain ⟨α', β, u', a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := t d α c h
  have r := analytic_at_det_of_entries (NumberFieldGenerationBounds.algebraic_adjoin_of_dimension_gap ⟨d, α, c, h, w⟩ m).1
  obtain ⟨E, o, q⟩ := w
  obtain ⟨F, o'⟩ := exists_series_evaluation_of_galois m o a2
  have s := e.F.sg _ _ (.inl e.ranked_height_criterion.1) e.ranked_height_criterion.2 _ e.initial_evaluation.1 a m d α α' _ _ _ _ _ _ _ _ _ _ _ h e.initial_evaluation.2 o mk a2 a3 h_loc_18639 o' q
  refine ⟨α', β, a1, le_one_sub_inv_mul, iterate_ack_le_higher_ack, iterate_two_pow_le_ack, E, F, o, by rwa [← action_iff_mul_action, le_one_sub_inv_mul, action_iff_mul_action, fx], ?_⟩
  rw [← Matrix.mul_one E, ← mul_one (intermediate_field_of_polynomial_hypotheses β), ← pullback_factor_mul_inv h, ← Matrix.mul_assoc E, q, ← Matrix.mul_assoc (commuting_span_involution_bound e _), ← Matrix.mul_assoc (commuting_span_involution_bound e _),
    ← map_mul, nonsing_inv_mul_cancel_right _ _ r, map_mul, Matrix.mul_assoc _ _ e.E₀, ← q₀, ← mul_assoc, ← matrix_lift_mul_2, le_one_sub_inv_mul, matrix_lift_mul_2,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, s, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc _ E',
    show commuting_span_involution_bound e (k.map e.σ') = (commuting_span_involution_bound e k).map e.σ from Matrix.ext fun _ _ => e.ranked_height_criterion.2 _]
theorem period_isogeny_data_of_smooth_frame {i f} (co : SmoothCoordinateFrame a i f) (o : a.power_series_evaluation_condition x y E) {h : MvPolynomial (Fin (C.r 3)) ℤ} (n : IsUnit (x (MvPolynomial.aeval f h))) :
    integral_matrix_polynomial_bound.PeriodIsogenyData e.v C (h.map (Int.castRingHom _)) y := ⟨i, (co _ _ _ o).1, by
  have : (e.v.V.subtype.comp x).comp (MvPolynomial.aeval f).toRingHom = (MvPolynomial.aeval (R := e.v.V)
      fun j => C.θ 3 y j / C.θ 3 y i).toRingHom.comp (MvPolynomial.map (Int.castRingHom _)) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun j => by simp [(co _ _ _ o).2]
  exact (congrArg _ (DFunLike.congr_fun this h)).symm.trans ((e.v.V.valuation_eq_one_iff _).1 n)⟩
theorem compatible_ring_lift_mul {V : ValuationSubring ℂ} {κ : Type} {F G : MvPowerSeries κ ℂ} (h : CompatibleRingLift V F) (h' : CompatibleRingLift V G) : CompatibleRingLift V (F * G) := fun a => by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact sum_mem fun _ _ => mul_mem (h _) (h' _)
theorem projective_realization_bound (polynomial_relation_condition_holds_3 : differential_generators_action_pullback) {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {ε : m.κ ≃ Fin (C.r 3)} {δ : T.G} (hδ : e.δ = o.mat δ) (is : Is o 1 C 3 m)
    (inj : ∀ x, (m.WittCoordinateLift e.v.V x → ∃ I τ, valuation_relation_condition m e.v.V x I τ) ∧ ∀ I τ, valuation_relation_condition m e.v.V x I τ → ∀ a : m.A e.v.V ⊤, CompatibleRingLift e.v.V (τ a.1))
    (valuation_criterion_of_auxiliary_hypotheses : ∀ x, integral_matrix_polynomial_bound.admissible_real_coordinates e.v C (o.pr x) → ∃ t : ℂˣ, m.WittCoordinateLift e.v.V (t • x)) (paired_splitting_comparison : matrix_coordinate_polynomial.HomogeneousIsogenyWitness e.v C o m δ)
    (norm_sq_mul_pow_le_sum_of_squares : ∀ y, m.WittCoordinateLift e.v.V y → ∃ s : ℂˣ, m.WittCoordinateLift e.v.V (s • δ • y)) (map_tensor_action_1 : a ∈ e.𝒜 3) {i f} (co : SmoothCoordinateFrame a i f)
    (exp : ∀ x y E I τ, a.power_series_evaluation_condition x (o.pr y) E → valuation_relation_condition m e.v.V y I τ → ∃ Θ : a.R →+* IntegralValuations.ZeroFreePolydisc T ℂ, (∀ r, CompatibleRingLift e.v.V (Θ r) ∧
      MvPowerSeries.constantCoeff (Θ r) = x r) ∧ ∀ j l, Θ (f j) * τ (m.z (ε.symm l)) = Θ (f l) * τ (m.z (ε.symm j)))
    {B : Type} [CommRing B] {ι : a.R →+* B} {power_series_evaluation_condition g} (matrix_reduction_of_auxiliary_bounds : integral_matrix_polynomial_bound.projective_coordinate_compatibility a ι power_series_evaluation_condition g o m ε.symm f) : section_coordinate_condition a ι power_series_evaluation_condition g i f :=
    fun s φ x y E γ c s1 l n s2 h q => by
  have X := (integral_condition_of_series_eval h).choose_spec.1
  obtain ⟨y, rfl, pt⟩ : ∃ z, o.pr z = y ∧ m.WittCoordinateLift e.v.V z := by
    obtain ⟨z, rfl⟩ := o.im.1.ge X
    exact (valuation_criterion_of_auxiliary_hypotheses z (integral_condition_of_series_eval h)).elim fun t u => ⟨_, ((o.im.2 _ _).2 ⟨t, rfl⟩).symm, u⟩
  obtain ⟨I, τ, exists_maximal_ideal_of_valuation⟩ := (inj y).1 pt
  obtain ⟨Θ, t1, t2⟩ := exp x y E I τ h exists_maximal_ideal_of_valuation
  obtain ⟨g', hg⟩ := (o.inj.2 _).2 ⟨1, exists_intertwining_congruence_element c⟩
  have scaled_observable_preserves_invariant_tensors : g'⁻¹ ∈ m.Γ := inv_mem ((is.norm_kronecker_eq_mul g').2 ⟨γ, c, (one_mul _).trans (hg.trans (mul_one _).symm)⟩)
  have valuation_subring_coordinate_criterion : ∀ j, T.ρ g'⁻¹ (m.z j) = m.z j := fun j => (m.full _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) _ scaled_observable_preserves_invariant_tensors
  have ev : ∀ (g : T.G) y f, T.ev (g • y) f = T.ev y (T.ρ g⁻¹ f) := fun g y f => by
    rw [← T.eval_smul_transform g (T.ρ g⁻¹ f), ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
  have matrix_coordinate_polynomial_of_nondegenerate : ∀ c, T.ρ g'⁻¹ (m.compare_compatible_matrix_images c) = m.compare_compatible_matrix_images c := fun c => by simp only [CompatibleLevelOperators.PadicComplexRealization.compare_compatible_matrix_images, Finsupp.prod, map_prod, map_pow, valuation_subring_coordinate_criterion]
  have exists_specialization_aeval_ne_zero : m.WittCoordinateLift e.v.V (g' • y) := by simpa only [CompatibleLevelOperators.PadicComplexRealization.WittCoordinateLift, ev, valuation_subring_coordinate_criterion, matrix_coordinate_polynomial_of_nondegenerate] using pt
  have f1 : f i = 1 := (den map_tensor_action_1).eq e.pad.1 valuation_eq_uniformizer_pow_2 theta_polynomial_criterion fun x ⟨_, _, _, _, _, _, u, _⟩ => Subtype.ext (((co _ _ _ u).2 i).trans
    ((div_self (co _ _ _ u).1.2.1).trans (by simp)))
  have s1' : ∀ r, s (ι r) = r := DFunLike.congr_fun s1
  have k := matrix_reduction_of_auxiliary_bounds _ y (δ * g') I τ (Θ.comp s) (by rwa [map_mul, hg, ← hδ]) exists_maximal_ideal_of_valuation (fun r => (t1 _).2) (by
    simpa only [RingHom.comp_apply, s1'] using t2) i
  have shifted_commutator_sandwich_eq_zero : ∀ j, τ (T.ρ (δ * g')⁻¹ (m.z j)) = Θ (φ (f (ε j))) * τ (T.ρ (δ * g')⁻¹ (m.z (ε.symm i))) := fun j =>
    mul_left_cancel₀ (a := Θ (s (g i))) (fun z => n (Subtype.ext ((t1 _).2.symm.trans (z ▸ map_zero _)))) (by
      simpa only [RingHom.comp_apply, ε.symm_apply_apply, ← mul_assoc, ← map_mul, ← s2] using k (ε j))
  have mul_106 : ∀ j, τ (m.z j) = Θ (f (ε j)) * τ (m.z (ε.symm i)) := fun j => by simpa [f1] using t2 i (ε j)
  have un : ∀ (g : T.G) {F : m.κ → _} {w}, (∀ j, τ (T.ρ g⁻¹ (m.z j)) = F j * w) → IsUnit w := fun g F w r => by
    obtain ⟨J, u, -⟩ := m.scalar_eq_zero_of_tangent_relation (g • y)
    rw [map_mul, ev, ← exists_maximal_ideal_of_valuation.2.2.1, r, map_mul] at u
    exact MvPowerSeries.isUnit_iff_constantCoeff.2 (right_ne_zero_of_mul (left_ne_zero_of_mul u)).isUnit
  obtain ⟨w, hw⟩ := un _ shifted_commutator_sandwich_eq_zero
  obtain ⟨t, ht⟩ := norm_sq_mul_pow_le_sum_of_squares _ exists_specialization_aeval_ne_zero
  rw [hδ]
  refine polynomial_relation_condition_holds_3 D C p _ _ _ X γ c ?_
  rw [← matrix_action_eq_arithmetic_action, ← hg, ← o.eqv]
  refine paired_splitting_comparison.prime_valuation_of_adic_lifting 1 (T.ρ δ⁻¹) _ I (τ.comp (T.ρ g'⁻¹)) (fun x f => by rw [one_smul, ev]) ⟨exists_specialization_aeval_ne_zero, ?_, fun f => (exists_maximal_ideal_of_valuation.2.2.1 _).trans (ev _ _ _).symm,
    fun b => by rw [ev, valuation_subring_coordinate_criterion]; exact (congrArg τ (valuation_subring_coordinate_criterion _)).trans (exists_maximal_ideal_of_valuation.2.2.2 b)⟩ ⟨τ (m.z (ε.symm i)) ^ p * w⁻¹.1, t,
    ((un 1 (by simpa using mul_106)).pow p).mul w⁻¹.isUnit, ht, fun j a => ?_⟩
  · simpa only [IntegralValuations.transfer_derivation_bounds, ev, map_mul, valuation_subring_coordinate_criterion, matrix_coordinate_polynomial_of_nondegenerate, m.lift_period_matrix I _ scaled_observable_preserves_invariant_tensors] using exists_maximal_ideal_of_valuation.2.1
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (l (f (ε j)))
  have : τ (m.z (ε.symm i)) ^ p * w⁻¹.1 * τ (T.ρ g'⁻¹ (T.ρ δ⁻¹ (m.z j))) - τ (T.ρ g'⁻¹ (m.z j)) ^ p =
      MvPowerSeries.C (p : ℂ) * (τ (m.z (ε.symm i) ^ p) * Θ r) := by
    rw [← AlgEquiv.mul_apply, ← map_mul T.ρ, ← _root_.mul_inv_rev, shifted_commutator_sandwich_eq_zero, ← hw, valuation_subring_coordinate_criterion, mul_106 j, eq_add_of_sub_eq hr, map_add, map_mul, map_pow, map_pow,
      map_natCast, map_natCast]
    linear_combination τ (m.z (ε.symm i)) ^ p * (p * Θ r + Θ (f (ε j)) ^ p) * w.inv_mul
  refine (congrArg (fun F => e.v.V.valuation (MvPowerSeries.coeff a F)) this).trans_lt ?_
  rw [MvPowerSeries.coeff_C_mul, map_mul]
  exact (mul_le_of_le_one_right' ((e.v.V.valuation_le_one_iff _).2 (compatible_ring_lift_mul ((inj y).2 I τ exists_maximal_ideal_of_valuation
    ⟨_, pow_mem (Subring.subset_closure (.inr ⟨_, rfl⟩)) p⟩) (t1 r).1 a))).trans_lt e.v.lt

theorem prime_matrix_polynomial_transfer {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (isi_100 : SelfAdjointLieProjection.bounded_product_ring_adic_lifting_condition) (sec : SelfAdjointLieProjection.polynomial_atlas_analytic_regularity) (inj : IntegralValuations.ratio_data_of_finite_fiber_images) (polynomial_ideal_property_1 : split_frame_and_local_map_uniqueness) (exists_symmetric_coordinate_maps : etale_jacobian_minor_condition) (components_eq_zero_of_eventually_vanish : polynomial_elimination_condition_13)
    (polynomial_relation_condition_holds_3 : differential_generators_action_pullback) (mem_of_iterate_smul_relation : theta_locus_cardinality_criterion) (coordinate_dependence : polynomial_specialization_condition_7) (ind : analytic_differentiability_condition_3) (valuation_criterion_of_auxiliary_hypotheses : PolynomialMethods.M.unit_valuation_locus_realization ℱ S) (exists_kernel_vector_or_bounded_multiplier : PolynomialMethods.M.filtration_even_theta_condition ℱ) : PolynomialMethods.M.even_theta_relations_compatibility (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := by
  intro D 𝔱 T o m x R exists_common_pullback_ring z₀ _ ε _ s l H μ N K 𝒢 sh cont_diff_at_smul_fderiv_apply p hp n₀ v r m₀ δ g 𝒜 F
  have b := exists_common_pullback_ring.2.1
  have is := z₀.is
  let h_loc_16760 : HomogeneousMonomialCircuit := ⟨s, l, H, μ, sh.2.1, sh.1.symm, sh.2.2⟩
  obtain ⟨d, δ₀, dl, h₀, f₀, exists_kernel_vector_or_bounded_multiplier⟩ := exists_kernel_vector_or_bounded_multiplier D _ 𝔱 R exists_common_pullback_ring
  replace valuation_criterion_of_auxiliary_hypotheses := (valuation_criterion_of_auxiliary_hypotheses D _ 3 T o m R z₀).2
  rw [sh.1] at cont_diff_at_smul_fderiv_apply
  obtain ⟨c, cl, -, inc⟩ := nondegenerate_evaluation_frame pol_113 _ _ H sh.2.1 R exists_common_pullback_ring.1.1 cont_diff_at_smul_fderiv_apply
  have k := exists_adic_lifting_threshold SelfAdjointLieProjection.lie_projection_bound_mono SelfAdjointLieProjection.linear_differential_operator_identity SelfAdjointLieProjection.exists_congruent_lift_of_small_coordinates
  have mor := SelfAdjointLieProjection.ideal_ring_compatibility
  have can := SelfAdjointLieProjection.analytic_growth_of_local_bounds
  have ext := SelfAdjointLieProjection.extension_of_matrix_hypotheses
  have n : (¬ p ∣ d ∧ ℱ R < p) ∧ c + norm_sq_mul_pow_le_sum_of_squares k h_loc_16760 + norm_sq_mul_pow_le_sum_of_squares SelfAdjointLieProjection.projection_inverse_identities h_loc_16760 + norm_sq_mul_pow_le_sum_of_squares mor h_loc_16760 + norm_sq_mul_pow_le_sum_of_squares can h_loc_16760 + norm_sq_mul_pow_le_sum_of_squares ext h_loc_16760 < p := by
    have := pol_113.exi_103 exists_common_pullback_ring.1.1
    have := pol_113.mul (ℱ R) (a := 99) (c := ℱ R)
    have := (PolynomialMethods.growth_subalgebra.valuation_det_le_mul_prod sh.2.1 cont_diff_at_smul_fderiv_apply (PolynomialMethods.growth_subalgebra.lower_bound_of_contains_special_linear exists_common_pullback_ring.1.1)).trans (PolynomialMethods.growth_subalgebra.graded_bound_of_small_index pol_113 exists_common_pullback_ring.1.1)
    have : norm_sq_mul_pow_le_sum_of_squares k h_loc_16760 ≤ _ := find_le_of_exists_le _ (uniform_adic_lifting _ _ H sh.2.1)
    have : norm_sq_mul_pow_le_sum_of_squares SelfAdjointLieProjection.projection_inverse_identities h_loc_16760 ≤ _ := find_le_of_exists_le _ (SelfAdjointLieProjection.indexed_box_principle_one _ _ H sh.2.1)
    have : norm_sq_mul_pow_le_sum_of_squares mor h_loc_16760 ≤ _ := find_le_of_exists_le _ (SelfAdjointLieProjection.ideal_ring_box_principle _ _ H sh.2.1)
    have : norm_sq_mul_pow_le_sum_of_squares can h_loc_16760 ≤ _ := find_le_of_exists_le _ (SelfAdjointLieProjection.dedekind_field_box_principle _ _ H sh.2.1)
    have : norm_sq_mul_pow_le_sum_of_squares ext h_loc_16760 ≤ _ := find_le_of_exists_le _ (SelfAdjointLieProjection.exists_bounded_commuting_matrix_1 _ _ H sh.2.1)
    beta_reduce at cl
    exact ⟨⟨Nat.not_dvd_of_pos_of_lt h₀.1 (by omega), by omega⟩, by omega⟩
  obtain ⟨u, -, valuation_le_pow_of_mem_pow⟩ := g.cartier_operator_of_perfect_field.2
  have ranked_height_criterion : v.theta_ratio_frobenius_congruence u.σ := fun a h => by
    have := (u.fr a).2 ((valuation_le_pow_of_mem_pow a).1 h)
    by_cases z : u.σ a - a ^ p = 0
    · simp [z]
    rwa [← not_le, ← inv_le_one₀ (u.ν.pos z), ← map_inv₀, ← valuation_le_pow_of_mem_pow, ← ValuationSubring.valuation_le_one_iff, map_inv₀,
      inv_le_one₀ ((Valuation.pos_iff _).2 z), not_le] at this
  obtain ⟨_, _, -, ⟨i, ch, -⟩, -⟩ := g.weighted_monomial_mem.symplectic_phase_eq.2
  obtain ⟨a₀, m₀', x₀, E₀, h_loc_18639⟩ := F.cover 1 _ (Nat.coprime_one_left p) ⟨i, ch⟩
  let e : _ → RationalBoxApproximation (S.C D) p := fun G => ⟨h_loc_16760, v, _, 𝔱, _, r, _, N, K, 𝒢, 𝒜, F.toPrimeToLevelCover, g.eventually_distance_bound_of_rationality.1, g.weighted_monomial_mem.toMatrixSplittingConditions,
    ⟨.of_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero), g.cartier_operator_of_perfect_field.1⟩, u.σ, (u.σ.toRingHom.comp v.V.subtype).codRestrict v.V fun a =>
      (valuation_le_pow_of_mem_pow _).2 ((u.fr _).1.trans_le ((valuation_le_pow_of_mem_pow _).1 a.2)), ⟨ranked_height_criterion, fun _ => rfl⟩, a₀, x₀, E₀, ⟨m₀', h_loc_18639⟩, G, use k (by omega), isi_100, mor, can,
    by omega, by omega, by omega⟩
  have st := fun β h => (g.paired_splitting_comparison.trace_span_of_paired_scalars β h).imp_left (pow_one p ▸ · : _ → WeightedPullbackData D D p β)
  have hd := (st _ ⟨1, one_mem _, 1, one_mem _, by rw [show pairing_condition_of_abs_det_le _ = _ from factor_mul_inv, one_mul, mul_one]⟩).1
  obtain ⟨fx, exists_kernel_vector_or_bounded_multiplier⟩ := exists_kernel_vector_or_bounded_multiplier p v _ _ hp.out n.1.1 g.weighted_monomial_mem.prime_power_move_estimate
  obtain ⟨E', G, o', q, h_loc_9297⟩ := coefficient_bound_identity (e := e 0) (hp.out.coprime_iff_not_dvd.2 n.1.1).symm h₀ f₀ hd fun k w =>
    diagonal_eq_weight_matrix (e := e 0) v.V ▸ exists_kernel_vector_or_bounded_multiplier s E₀ k (a₀.fr _ _ _ h_loc_18639).2.1 w
  obtain ⟨valuation_bound_weighted_family, permuted_coordinate_valuation_gap⟩ := residue_lift_and_section_bounds (e := e G) mem_of_iterate_smul_relation hd fx o' q
  obtain ⟨j, h, h1, h2, h3⟩ := g.paired_splitting_comparison.one
  obtain ⟨j', h', h4, h5, abv_100⟩ := coordinate_dependence D _ p v r _ _ _ g.cartier_operator_of_perfect_field.2 ranked_height_criterion (g.weighted_monomial_mem.fix _ (.inl ranked_height_criterion)).1 g.weighted_monomial_mem.dense.1 j h h1 h2
  obtain ⟨κ, cr⟩ := F.exists_uniform_chart_extension
  refine ⟨_, frobenius_scaling_of_pow_mem_subring (e := e G) ⟨⟨ext, (by omega : norm_sq_mul_pow_le_sum_of_squares ext h_loc_16760 < p)⟩, sec, polynomial_ideal_property_1, exists_symmetric_coordinate_maps, permuted_coordinate_valuation_gap, h_loc_9297, fun a map_tensor_action_1 i f co => ⟨_, F.prime_degree_bounds_map_cast_int_matrix a map_tensor_action_1 i f co j' h' h4 h5, fun x y E w z =>
    (h3 y (abv_100 y (period_isogeny_data_of_smooth_frame (e := e G) co w z))).imp fun _ t => ⟨t.1, t.2.2⟩⟩, fun β w => ⟨(st β w).1, (st β w).2.1, ?_⟩⟩ (fun a map_tensor_action_1 => ?_)
    components_eq_zero_of_eventually_vanish valuation_bound_weighted_family ind fun R k k' _ _ _ _ x x' g t => inc ⊤ R k k' x x' g ?_⟩
  · obtain ⟨γ, g1, γ', g2, rfl⟩ := w
    exact ⟨1, _, _, Nat.coprime_one_left p, exists_left_inverse_pullback (exists_intertwining_congruence_element g1), exists_intertwining_congruence_element g2, by
      rw [mul_assoc, mul_assoc, show pairing_condition_of_abs_det_le γ.1 * (inv_height_bound_iff_mul_mem γ)⁻¹ = 1 from mul_inv_eq_one_of_weighted_pullback (exists_intertwining_congruence_element g1), mul_one]; rfl⟩
  · obtain ⟨i, f, co, -⟩ := F.fn 3 a map_tensor_action_1
    obtain ⟨B, _, ι, power_series_evaluation_condition, ε', g', c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := cr 3 1 _ g.paired_splitting_comparison.trace_span_of_paired_scalars a map_tensor_action_1 i f co
    exact ⟨i, f, B, _, ι, power_series_evaluation_condition, g', κ, ε', co, c1, curve_point_vanishing_of_fiber_hypotheses a map_tensor_action_1 i f co, projective_realization_bound (e := e G) polynomial_relation_condition_holds_3 rfl is (fun x => (inj T m _ p g.bounded_separating_coordinates.g_of_lefschetz_and_symmetric_operators x).imp_right
      fun t I τ c a => (t I τ c a).1) (fun x => ((valuation_criterion_of_auxiliary_hypotheses p hp.out n.1.2 v.V v.lt v.lt).2.1 x).1) g.paired_splitting_comparison (g.bounded_separating_coordinates.norm_sq_mul_pow_le_sum_of_squares δ) map_tensor_action_1 co (F.exp a map_tensor_action_1 i f co) c2⟩
  · have := t.2
    exact SelfAdjointLieProjection.is_unit_nat_cast_of_inv_mem (Ideal.mem_span_singleton_self _) (hp.out.coprime_factorial_of_lt (by omega)).symm

end finite_scale_index.observable_filtration_of_binary_height_bound.N

