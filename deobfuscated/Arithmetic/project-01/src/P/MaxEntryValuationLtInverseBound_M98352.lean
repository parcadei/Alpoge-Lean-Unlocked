import P.ExistsUniformBoundOfSmallSqIntegral_M83250
import P.ExistsResidueSpecialization_M06746
import P.ExistsUniformTraceBound_M32552
import P.ExistsBoundedAnnihilatorOfAeval_M83881
import P.ExistsFiniteProjectiveEmbedding_M85115
import P.ExistsPartialSpecializationLift_M85219
set_option autoImplicit false

namespace CanonicalHeights_1.P.ArithmeticDifferentials_1
open int_106 DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap Matrix CategoryTheory AlgebraicGeometry CanonicalHeights_1.P.HolomorphicRegularity
variable {g h : ℕ}

theorem vanishing_of_monomial_relations {J : Type} [Fintype J] {Λ : AddSubgroup (Fin g → ℂ)} {X : (Fin g → ℂ) → J → ℂ} (integer_matrix_certificate_spec : ProjectiveLatticeEmbedding (RingHom.id ℂ) Λ X) : SubspaceDivisorData Λ X := by
  intro I _ β ⟨d, n0, valuation_bound_polynomial_eval⟩ p p0 p' h_lt_1216 h
  obtain ⟨K, submodule_size_bound, hK⟩ := integer_matrix_certificate_spec.exists_finite_valuation_cover_2
  have co : AnalyticFamilyOnDomain (ι := fun _ : Unit => J) Set.univ fun _ => X := by
    refine ⟨isOpen_univ, isPreconnected_univ, fun _ => ana_103 integer_matrix_certificate_spec.diff, fun u _ _ => integer_matrix_certificate_spec.ne u, ⟨K, submodule_size_bound, Set.subset_univ _, fun u _ => ?_⟩, fun u _ v r => ?_⟩
    · obtain ⟨w, m, l⟩ := hK u
      exact ⟨w, m, fun _ => (integer_matrix_certificate_spec.inj _ _).2 l⟩
    · obtain ⟨c, r⟩ := r ()
      exact integer_matrix_certificate_spec.scalar_eq_zero_of_tangent_relation u v c r
  obtain ⟨S, hS⟩ := AnalyticFamilyOnDomain.uniform_bound_of_compact_cover (ι := fun _ : Bool => J ⊕ I) (f := fun b z => exi_103 (X z) (β z) b) co (fun b => ana_103 (differentiable_oscillation_factor integer_matrix_certificate_spec.diff d b))
    (fun u _ => oscillation_bound_ne_zero (integer_matrix_certificate_spec.ne u) (n0 u)) ⟨K, submodule_size_bound, Set.subset_univ _, fun u _ => by
      obtain ⟨w, m, l⟩ := hK u
      have := valuation_bound_polynomial_eval w _ l
      rw [add_sub_cancel] at this
      exact ⟨w, m, pointwise_proportional_iff.2 ⟨(integer_matrix_certificate_spec.inj _ _).2 l, this⟩, fun _ => (integer_matrix_certificate_spec.inj _ _).2 l⟩⟩
  obtain ⟨z, -, hz⟩ := (hS (exi_103 p p') (oscillation_bound_ne_zero p0 h_lt_1216)).1 fun c m hm => by
    obtain ⟨m', a, a'⟩ := pull m c
    exact (a p p').symm.trans (h m' fun z s s' => (a' _ _ s s').trans
      ((hS (exi_103 (X z) (β z)) (oscillation_bound_ne_zero (integer_matrix_certificate_spec.ne z) (n0 z))).2 ⟨z, trivial, fun _ => ⟨1, (one_smul _ _).symm⟩⟩ (fun b => c b * cond b s s') m hm))
  exact ⟨z, pointwise_proportional_iff.1 hz⟩

theorem ext {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} (o : Adj_101 Ω) (o' : Adj_101 W) {f : auxiliary_index_type (Fin g) → auxiliary_index_type (Fin h)} (l : period_matrix_compatibility Ω W f) :
    ∃ (L : V (Fin g) →ₗ[ℝ] V (Fin h)) (N : Matrix (Fin h) (Fin g) ℂ), (∀ a, L (chain_of_injective_reindexing a) = chain_of_injective_reindexing (f a)) ∧ ∀ b, eve_101 W (L b) = N *ᵥ eve_101 Ω b := by
  obtain ⟨N, hN⟩ := l
  obtain ⟨P, hP⟩ := compatible_level_coordinates.exi_101 o
  obtain ⟨P', hP'⟩ := compatible_level_coordinates.exi_101 o'
  have k : ∀ b, P' ((P'.symm.toLinearMap ∘ₗ N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) b) = N *ᵥ eve_101 Ω b := fun b =>
    (P'.apply_symm_apply _).trans (congrArg (N *ᵥ ·) (hP b).symm)
  exact ⟨_, N, fun a => P'.injective ((k _).trans ((hN a).symm.trans (hP' _))), fun b => (hP' _).trans (k b)⟩

theorem abelian_point_image_map {K : Equ_100} (A : Abe_100 K) {e : Q →+* ℂ} {σ : ℂ ≃+* ℂ} (k : ∀ z ∈ K, σ (e z) = e z) (γ : compatible_group_actions K) (r : ∀ z, σ (e z) = e (γ.1 z)) (P : PairedCoreHypotheses.TranslatedThresholdFamily A) :
    exists_alg_equiv_of_fixed_values A k (PairedCoreHypotheses.WittCoordinateLift.map A e rfl P) = PairedCoreHypotheses.WittCoordinateLift.map A e rfl (γ • P) := by
  refine PairedCoreHypotheses.WittCoordinateLift.ext ?_
  show Spec.map (CommRingCat.ofHom (σ : ℂ →+* ℂ)) ≫ Spec.map (CommRingCat.ofHom e) ≫ P.derivation_compatibility_of_realizations = Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom (γ.1 : Q →+* Q)) ≫ P.derivation_compatibility_of_realizations
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    show (σ : ℂ →+* ℂ).comp e = e.comp (γ.1 : Q →+* Q) from RingHom.ext r]

theorem max_101 (exists_residue_matrix_witness : even_theta_relations_condition_2) {K : Ground_1} [NumberField K] {A : w_arith.AbelianHeights_1.AbelianVariety_1 K} {m : ℕ} (c : ProjectiveCoordinateCover A m) {e : Q →+* ℂ} {Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ}
    {j : V (Fin A.dim) →+ BoundedCoefficientFamily (measure_estimate_of_continuous_graph A) e} (t : PeriodUniformization (measure_estimate_of_continuous_graph A) Ω j) : Function.Surjective j ∧ ∃ Θ : (Fin A.dim → ℂ) → Fin m → ℂ, Differentiable ℂ Θ ∧ (∀ z, Θ z ≠ 0) ∧
      (∀ a a', j a = j a' → ∃ κ : ℂ, Θ (eve_101 Ω a) = κ • Θ (eve_101 Ω a')) ∧ ∀ (σ : ℂ ≃+* ℂ) (k : ∀ z ∈ K, σ (e z) = e z) a a', HeightGrowthBounds σ (Θ (eve_101 Ω a)) (Θ (eve_101 Ω a')) ↔ exists_alg_equiv_of_fixed_values (measure_estimate_of_continuous_graph A) k (j a) = j a' := by
  obtain ⟨U, t', u, N₀, x, d₀, hj⟩ := t.exp
  let mem : BoundedCoefficientFamily (measure_estimate_of_continuous_graph A) e → Fin m → Prop := fun P j => ⊤ ≤ P.derivation_compatibility_of_realizations ⁻¹ᵁ c.U j
  let val : BoundedCoefficientFamily (measure_estimate_of_continuous_graph A) e → Fin m → Fin m → ℂ := fun P j i => PairedCoreHypotheses.ev P.derivation_compatibility_of_realizations (c.U j) (c.s j i)
  have h0 : ∀ P, ∃ j, mem P j := fun P => SchemeDifferential.local_orbit_comparison P.derivation_compatibility_of_realizations c.U c.cover
  have h1 : ∀ P j, mem P j → val P j j = 1 := fun P j p => (congrArg (PairedCoreHypotheses.ev P.derivation_compatibility_of_realizations (c.U j)) (c.self j)).trans (SchemeDifferential.height_aeval_le P.derivation_compatibility_of_realizations _ p)
  have h2 : ∀ P j i, mem P j → val P j i ≠ 0 → mem P i := fun P j i p n => SchemeDifferential.exists_partial_specialization_lift P.derivation_compatibility_of_realizations p (c.s j i) n (c.inf i j)
  have h3 : ∀ P i j k, mem P i → mem P j → val P j k = val P j i * val P i k := fun P i j k p q =>
    c.mul ℂ (e.comp (algebraMap K Q)) P i j k p q
  have h4 : ∀ P P' j, mem P j → mem P' j → (∀ i, val P j i = val P' j i) → P = P' := fun P P' j p q h =>
    c.inj ℂ (e.comp (algebraMap K Q)) P P' j p q h
  obtain ⟨-, N, -, -, Λ, H, ϑ, -, dt, -, -, -, -, -, -, -, aeval_mem_span_of_quotient_span, -, t2, -, integral_base_of_positive_level⟩ :=
    SchemeDifferential.tor exists_residue_matrix_witness u (PairedCoreHypotheses.submodule_topology_property K (measure_estimate_of_continuous_graph A) U t' _ u x) mem val h0 h1 h2 h3 h4 fun j i => x.integral_of_derivation_valuation_bounds (c.U j) (c.s j i)
  have valuation_of_lie_reduction_1 : ∀ a i, mem (j a) i → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ (N⁻¹ *ᵥ (N₀ *ᵥ eve_101 Ω a)) = κ • val (j a) i := fun a i => by
    have := integral_base_of_positive_level (N⁻¹ *ᵥ (N₀ *ᵥ eve_101 Ω a)) i
    rwa [mulVec_mulVec _ N, mul_nonsing_inv _ dt.isUnit, one_mulVec, ← hj] at this
  refine ⟨fun P => ?_, fun z => ϑ (N⁻¹ *ᵥ (N₀ *ᵥ z)), aeval_mem_span_of_quotient_span.diff.comp ((stacked_period_matrix_action _).comp (stacked_period_matrix_action _)), fun _ => t2 _,
    fun a a' o => (coordinate_extensionality (σ := .refl ℂ) h0 h1 h2 h4 valuation_of_lie_reduction_1 (S := id) (fun _ _ p => ⟨p, fun _ => rfl⟩) a a').2 o,
    fun σ k => coordinate_extensionality h0 h1 h2 h4 valuation_of_lie_reduction_1 (S := exists_alg_equiv_of_fixed_values (measure_estimate_of_continuous_graph A) k) fun P i p => (SchemeDifferential.eval_jacobian_minor (measure_estimate_of_continuous_graph A) (σ : ℂ →+* ℂ) _ P (U := c.U i) p).imp_right fun q l => q (c.s i l)⟩
  obtain ⟨w, rfl⟩ := x.surj P
  obtain ⟨z, rfl⟩ := SchemeDifferential.lie_bracket_intertwining d₀ w
  obtain ⟨P, hP⟩ := compatible_level_coordinates.exi_101 t.sg
  exact ⟨P.symm z, by rw [hj, hP, P.apply_symm_apply]⟩

end CanonicalHeights_1.P.ArithmeticDifferentials_1
