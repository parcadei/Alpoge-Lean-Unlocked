import P.ExistsBalancedAffineRescaling_M49752
import P.LocalSqErrorCutoffEstimate_M29029
import P.Points_M71337
import P.LocalFactorCongruence_M96894
import P.SchemeIntegralityProperty_M49201
import P.ExistsChartForParameterFiber_M61539

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1.PolynomialAdjunction
open CategoryTheory SmoothCurve_1 AlgebraicGeometry EquivariantVectorCovectorFamily KaehlerDifferential
open wit_100 (local_sq_error_cutoff_estimate)
open UniformTestBounds (mem_open_of_valuation_criterion)
open scoped TensorProduct
variable {F K O : Type} [Field K] [CommRing O] [Algebra O K]

theorem dual_pairing_dimension_bound (hK : Scheme.Ari_101) {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] {x : K}
    (j : Spec (.of (exists_seq_lift_with_algebraic_extension O x)) ⟶ 𝒳) [IsOpenImmersion j] {ι : exists_seq_lift_with_algebraic_extension O x →+* 𝒳.functionField}
    (g : genericPoint 𝒳 ∈ j.opensRange) (h : spec ι ≫ j = 𝒳.fromSpecStalk (genericPoint 𝒳)) {z : 𝒳} {m}
    (h1 : ι ⟨x, m⟩ ^ 2 ∈ localRing_1 z) (h2 : ∀ a, ι (algebraMap O _ a) ∈ localRing_1 z) : z ∈ j.opensRange := by
  refine mem_open_of_valuation_criterion hK t (isAffineOpen_opensRange j) g fun W hW => ?_
  have int : ∀ f, _root_.IsIntegral W f → f ∈ W := fun f hf => by
    obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hf
    exact w.2
  have h3 := int _ (IsIntegral.of_pow two_pos (isIntegral_algebraMap (x := (⟨_, hW _ h1⟩ : W))))
  let χ : integralClosure (Algebra.adjoin O {x}) K →+* 𝒳.functionField := ι
  let χ' := χ.comp (algebraMap (Algebra.adjoin O {x}) _)
  let φ : Algebra.adjoin O {x} →+* W := χ'.codRestrict W
    fun ⟨a, ha⟩ => by
      induction ha using Algebra.adjoin_induction with
      | mem y hy => obtain rfl : y = x := hy; exact h3
      | algebraMap a => exact hW _ (h2 a)
      | add y w h h' hy hw => exact (congrArg (· ∈ W) (map_add χ' ⟨y, h⟩ ⟨w, h'⟩)).mpr (add_mem hy hw)
      | mul y w h h' hy hw => exact (congrArg (· ∈ W) (map_mul χ' ⟨y, h⟩ ⟨w, h'⟩)).mpr (mul_mem hy hw)
  rintro _ ⟨g, a, rfl⟩
  have le : ⊤ ≤ j ⁻¹ᵁ j.opensRange := fun q _ => ⟨q, rfl⟩
  have e : j.appLE _ _ le ≫ (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom ι = 𝒳.presheaf.germ _ _ g := by
    have e1 : ∀ f : Spec _ ⟶ 𝒳, f = 𝒳.fromSpecStalk (genericPoint 𝒳) → ∀ h', f.appLE j.opensRange ⊤ h' ≫
        (Scheme.ΓSpecIso _).hom = 𝒳.presheaf.germ _ _ g := by
      rintro _ rfl h'
      rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app g, Category.assoc, Category.assoc, Category.assoc,
        ← Functor.map_comp_assoc, Subsingleton.elim (_ ≫ _ : _ ⟶ Opposite.op ⊤) (𝟙 _)]
      simp
    rw [← e1 _ h fun q _ => ⟨_, rfl⟩, ← Scheme.ΓSpecIso_naturality, ← Category.assoc, Scheme.Hom.appTop,
      Scheme.Hom.app_eq_appLE]
    exact congrArg (· ≫ _) (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _)
  rw [← e]
  exact int _ ((integralClosure.isIntegral _).map_of_comp_eq φ χ rfl)

def PointTransferHypotheses (O : Type) [CommRing O] [Algebra O K] (x y : K) : Prop :=
  Module.Finite (Algebra.adjoin O {x}) (integralClosure (Algebra.adjoin O {x}) K) ∧
    (∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] exists_seq_lift_with_algebraic_extension O x)) ∧
    ∃ (δ : Derivation O (exists_seq_lift_with_algebraic_extension O x) (exists_seq_lift_with_algebraic_extension O x)) (m : x ∈ exists_seq_lift_with_algebraic_extension O x), (δ ⟨x, m⟩ : K) = -y ∧ relative_derivation_condition_1 δ ∧
      mordell_derivation_hypothesis δ

theorem flat [IsDedekindDomain O] (inj : Function.Injective (algebraMap O K)) {x : K} (G : ReciprocalAffineCharts O x) : Flat G.t := by
  have := G.first_chart_condition
  have := G.second_chart_condition
  have H : ∀ (S : Subalgebra O K) (j : Spec (.of S) ⟶ G.X) [IsOpenImmersion j], j ≫ G.t = spec (algebraMap O S) →
      Flat (j.opensRange.ι ≫ G.t) := fun S j _ h => by
    have : Module.IsTorsionFree O S := Module.isTorsionFree_iff_algebraMap_injective.mpr fun a b e =>
      inj (congrArg Subtype.val e)
    have : Flat (spec (algebraMap O S)) := by
      rw [HasRingHomProperty.Spec_iff (P := @Flat)]
      exact RingHom.flat_algebraMap_iff.2 inferInstance
    rw [← j.isoOpensRange_inv_comp, Category.assoc, h]
    infer_instance
  have : IsZariskiLocalAtSource @Flat.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat.{0})
    (fun b : Bool => cond b G.a.opensRange G.b.opensRange)
    (top_le_iff.mp fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ?_) ?_
  · rcases G.cover.ge (Set.mem_univ y) with h | h
    exacts [⟨true, h⟩, ⟨false, h⟩]
  · rintro (_ | _)
    exacts [H _ _ G.inr_desc_1, H _ _ G.reduced_period_matrix_estimate]

theorem transcendental_reciprocal_coprime (exists_map_of_projective_relations : NormalLevelSubgroup) (hB : SlopeComparisonHypotheses) (hC : witt_homogeneous_certificate.linear_system_solution_quot_size_bound) [Field F] [NumberField F] [IsDedekindDomain O]
    [Algebra O F] [IsFractionRing O F] [Algebra F K] [IsScalarTower O F K] {x y : K} (hK : IsFunctionField_1 F K)
    (hx : Transcendental F x) (hy : y ≠ 0) (h1 : PointTransferHypotheses O x y) (h2 : PointTransferHypotheses O x⁻¹ (y / x ^ 4)) :
    ∃ (C : SmoothCurve_1 F) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
      Nonempty (C.field ≃ₐ[F] K) ∧ ValuationPatchCover C f i := by
  have hk := exists_map_of_projective_relations.toAri_101
  classical
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx isAlgebraic_zero
  obtain ⟨G⟩ := hB.pole_bound_data O K x hx0
  obtain ⟨G', i, hi⟩ := exists_nearby_value_with_bounded_finset (F := F) hB.polynomial_data_14 G hx0
  obtain ⟨C, e, he, ⟨eK⟩, -⟩ := hB.scheme_data_3 F K x G' hK hx
  have hI := valuation_extension_condition_holds_11.finite_monomial_family_bound O K x G
  have h_loc_758 : IsProper G.t := (hB.valuation_geometry_data O K x G hx0).1 (by
    rintro ψ (rfl | rfl)
    exacts [h1.1, h2.1])
  have h_loc_10644 : GeometricallyReduced G.t := valuation_extension_condition_holds_11.geometrically_reduced_of_reduced_base_change O K x G (by
    rintro ψ (rfl | rfl) k _ _
    exacts [h1.2.1 k, h2.2.1 k])
  have hpb : IsPullback (e.hom ≫ i) C.hom G.t (Spec.map (CommRingCat.ofHom (algebraMap O F))) := by
    have h0 : IsPullback e.hom C.hom G'.t (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp [he]⟩
    simpa using h0.paste_horiz hi
  have := G.first_chart_condition
  have := G.second_chart_condition
  obtain ⟨δ, m, d, hD, hN⟩ := h1.2.2
  obtain ⟨δ', m', d', hD', hN'⟩ := h2.2.2
  have d0 : δ ⟨x, m⟩ ≠ 0 := fun h => hy (neg_eq_zero.1 (d.symm.trans (congrArg Subtype.val h)))
  have exists_continuous_polynomial_divided_difference : (δ' ⟨x⁻¹, m'⟩ : K) * x ^ 4 = δ ⟨x, m⟩ := by rw [d, d']; field_simp
  have h0 : δ ≠ 0 := fun h => d0 (by simp [h])
  obtain ⟨θ, ι, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := local_sq_error_cutoff_estimate hC G.t G.a δ G.reduced_period_matrix_estimate h0 hD hN
  obtain ⟨θ', ι', h_loc_7735, -, h_loc_17425, h_le_44, -⟩ := local_sq_error_cutoff_estimate hC G.t G.b δ' G.inr_desc_1
    (fun h => d0 (Subtype.ext (by simp [← exists_continuous_polynomial_divided_difference, h]))) hD' hN'
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (G.meet.lift _ _ (curve_point_vanishing_of_fiber_hypotheses.trans h_loc_17425.symm))
  have psi_middle_block := G.meet.lift_fst _ _ (curve_point_vanishing_of_fiber_hypotheses.trans h_loc_17425.symm)
  have psi_right_coordinate := G.meet.lift_snd _ _ (curve_point_vanishing_of_fiber_hypotheses.trans h_loc_17425.symm)
  rw [← hψ, ← Spec.map_comp, Spec.map_inj] at psi_middle_block psi_right_coordinate
  replace psi_middle_block : ∀ b, ι b = ψ.hom (Subalgebra.inclusion le_sup_left b) := fun b => (congrArg (·.hom b) psi_middle_block).symm
  replace psi_right_coordinate : ∀ b, ι' b = ψ.hom (Subalgebra.inclusion le_sup_right b) := fun b => (congrArg (·.hom b) psi_right_coordinate).symm
  have e1 : ι' ⟨x⁻¹, m'⟩ * ι ⟨x, m⟩ = 1 := by
    rw [psi_middle_block, psi_right_coordinate, ← map_mul, ← map_one ψ.hom]
    exact congrArg _ (Subtype.ext (inv_mul_cancel₀ hx0))
  have e2 : ι' (δ' ⟨x⁻¹, m'⟩) * ι ⟨x, m⟩ ^ 4 = ι (δ ⟨x, m⟩) := by
    rw [psi_middle_block, psi_middle_block, psi_right_coordinate, ← map_pow, ← map_mul]
    exact congrArg _ (Subtype.ext exists_continuous_polynomial_divided_difference)
  have spe_100 : θ' = -ι ⟨x, m⟩ ^ 2 • θ := by
    have h := congrArg (D (Base G.t) _) e1
    rw [Derivation.leibniz, (integer_ring_criterion_of_saturation _).2, (h_le_44 _).2, Derivation.map_one_eq_zero, smul_smul, smul_smul,
      add_eq_zero_iff_neg_eq] at h
    refine smul_right_injective _ ((map_ne_zero_iff ι c2).2 d0) ?_
    calc ι (δ ⟨x, m⟩) • θ' = ι ⟨x, m⟩ ^ 3 • (ι ⟨x, m⟩ * ι' (δ' ⟨x⁻¹, m'⟩)) • θ' := by
          rw [smul_smul, ← e2]; congr 1; ring
      _ = ι (δ ⟨x, m⟩) • -ι ⟨x, m⟩ ^ 2 • θ := by
          rw [← h, ← neg_smul, smul_smul, smul_smul]
          congr 1
          linear_combination -(ι ⟨x, m⟩ ^ 2 * ι (δ ⟨x, m⟩)) * e1
  have ga := Scheme.prime_independence_condition_holds_2.frame_generator_lift_property c1
  have gb := Scheme.prime_independence_condition_holds_2.frame_generator_lift_property h_loc_7735
  have la : ∀ z ∈ G.a.opensRange, ∀ b, ι b ∈ localRing_1 z := fun z hz b =>
    ((hk.sections O _ G.t _ ga).2.1 _).1 (integer_ring_criterion_of_saturation b).1 z hz
  have lb : ∀ z ∈ G.b.opensRange, ∀ b, ι' b ∈ localRing_1 z := fun z hz b =>
    ((hk.sections O _ G.t _ gb).2.1 _).1 (h_le_44 b).1 z hz
  have local_orbit_comparison : ∀ z ∉ G.a.opensRange, z ∈ G.b.opensRange := fun z => (G.cover.ge (Set.mem_univ z)).resolve_left
  have cc : ∀ a, ι' (algebraMap O _ a) = ι (algebraMap O _ a) := fun a => by
    rw [psi_middle_block, psi_right_coordinate, AlgHom.commutes, AlgHom.commutes]
  obtain ⟨u, hu⟩ : ∃ u, u = -ι ⟨x, m⟩ ^ 2 := ⟨_, rfl⟩
  have u0 : u ≠ 0 := hu ▸ neg_ne_zero.2 (pow_ne_zero 2 (right_ne_zero_of_mul_eq_one e1))
  have u1 : u⁻¹ = -ι' ⟨x⁻¹, m'⟩ ^ 2 := by rw [hu, eq_inv_of_mul_eq_one_left e1, inv_neg, inv_pow]
  have transform_germ_index : ∀ z, z ∈ G.a.opensRange ↔ u ∈ localRing_1 z := fun z => ⟨fun h => hu ▸ neg_mem (pow_mem (la z h _) 2),
    fun h => by_contra fun hz => hz (dual_pairing_dimension_bound hk G.t G.a ga curve_point_vanishing_of_fiber_hypotheses (neg_mem_iff.1 (hu ▸ h)) fun a =>
      cc a ▸ lb z (local_orbit_comparison z hz) _)⟩
  have ub : ∀ z, z ∈ G.b.opensRange ↔ u⁻¹ ∈ localRing_1 z := fun z => ⟨fun h => u1 ▸ neg_mem (pow_mem (lb z h _) 2),
    fun h => by_contra fun hz => hz (dual_pairing_dimension_bound hk G.t G.b gb h_loc_17425 (neg_mem_iff.1 (u1 ▸ h)) fun a =>
      cc a ▸ la z (by_contra fun h' => hz (local_orbit_comparison z h')) _)⟩
  have one : ∀ z : G.X, is_unit_at z 1 := fun z => ⟨one_ne_zero, one_mem _, by simp⟩
  rw [← hu] at spe_100
  obtain ⟨c, coeff_add_2, valuation_det_le_of_span⟩ : ∃ c : G.X → G.X.functionField, (∀ z ∈ G.a.opensRange, c z = 1) ∧ ∀ z ∉ G.a.opensRange, c z = u :=
    ⟨fun z => if z ∈ G.a.opensRange then 1 else u, fun z h => if_pos h, fun z h => if_neg h⟩
  have eventual_branched_fiber_bound : relative_function_field_condition c := fun y => by
    by_cases hy : y ∈ G.a.opensRange
    · refine ⟨1, one_pos, 1, _, hy, isAffineOpen_opensRange _, fun z => ?_⟩
      by_cases hz : z ∈ G.a.opensRange
      · rw [coeff_add_2 z hz, one_pow, div_one]
        exact ⟨one_mem _, iff_of_true hz (one z)⟩
      · rw [valuation_det_le_of_span z hz, pow_one, one_div]
        exact ⟨(ub z).1 (local_orbit_comparison z hz), iff_of_false hz fun h => hz ((transform_germ_index z).2 (inv_inv u ▸ h.2.2))⟩
    · refine ⟨1, one_pos, u, _, local_orbit_comparison y hy, isAffineOpen_opensRange _, fun z => ?_⟩
      by_cases hz : z ∈ G.a.opensRange
      · rw [coeff_add_2 z hz, one_pow, div_one, ub]
        exact ⟨(transform_germ_index z).1 hz, fun h => ⟨u0, (transform_germ_index z).1 hz, h⟩, fun h => h.2.2⟩
      · rw [valuation_det_le_of_span z hz, pow_one, div_self u0]
        exact ⟨one_mem _, iff_of_true (local_orbit_comparison z hz) (one z)⟩
  obtain ⟨U, hU⟩ : ∃ U : G.X → G.X.Opens, ∀ y, y ∈ U y ∧ regular_differential_on G.t (U y) (c y • θ) := by
    refine ⟨fun z => if z ∈ G.a.opensRange then G.a.opensRange else G.b.opensRange, fun y => ?_⟩
    dsimp only
    split_ifs with hy
    · rw [coeff_add_2 y hy, one_smul]
      exact ⟨hy, c1⟩
    · rw [valuation_det_le_of_span y hy, ← spe_100]
      exact ⟨local_orbit_comparison y hy, h_loc_7735⟩
  have hM : IntegralProjectiveFamily C G.t (e.hom ≫ i) := by
    refine ⟨hpb, h_loc_758, flat ?_ G, h_loc_10644, fun y => ?_⟩
    · rw [IsScalarTower.algebraMap_eq O F K]
      exact (algebraMap F K).injective.comp (IsFractionRing.injective O F)
    · obtain ⟨hy, V, h, g, hU, hV, δ, hD, hn, -⟩ := hU y
      exact ⟨U y, δ, hy, V, h, hU, hV, δ, fun _ => rfl, hD, hn⟩
  let : Algebra O C.field := ((algebraMap F C.field).comp (algebraMap O F)).toAlgebra
  have : IsScalarTower O F C.field := .of_algebraMap_eq fun _ => rfl
  exact ⟨C, G.X, G.t, _, ⟨eK⟩, (integrality_of_discrete_valuation.relative_function_field_iff_valuation_patch_cover exists_map_of_projective_relations (scheme_integrality_property exists_map_of_projective_relations) (function_field_valuation exists_map_of_projective_relations) hM hU).1 eventual_branched_fiber_bound⟩

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1.PolynomialAdjunction
