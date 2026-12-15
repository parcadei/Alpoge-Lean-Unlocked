import P.AuxiliaryPolynomialBounds_M53356
import P.ExistsResidueSpecialization_M71170

noncomputable section
namespace w_arith.UniformTestBounds.ExtensionValuation
open has_bounded_polynomial_representation.V Polynomial IntermediateField TensorProduct CategoryTheory AlgebraicGeometry SmoothCurve_1 Limits
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → PadicComplexValuation K L} {d : Derivation K L L} {k : ℕ}
  {A : PolynomialReconstructionConditions Q d k} (S : Space_1 A)

theorem tangent_finrank_eq_trdeg_of_adjoin_eq_top : spec S.X.ι ≫ S.X.X.fromSpecStalk (genericPoint S.X.X) ≫ S.π =
    spec (algebraMap K L) ≫ spec S.T.ι ≫ S.T.X.fromSpecStalk (genericPoint S.T.X) := by
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk
    ((genericPoint_spec S.T.X).specializes (y := S.π (genericPoint S.X.X)) trivial)]
  simp only [← Category.assoc, ← Spec.map_comp]
  congr 2
  ext a
  have := S.compat (genericPoint S.X.X) a
  simpa [RingHom.algebraMap_toAlgebra] using this

theorem is_unit_at_div {O : Subring L} {x y : L} (h : subring_element_condition O (x / y)) : subring_element_condition O x ↔ subring_element_condition O y := by
  obtain ⟨x0, frame_residual⟩ := div_ne_zero_iff.1 h.1
  refine ⟨fun u => ⟨frame_residual, ?_, ?_⟩, fun u => ⟨x0, ?_, ?_⟩⟩
  · convert mul_mem h.2.2 u.2.1 using 1; field_simp
  · convert mul_mem h.2.1 u.2.2 using 1; field_simp
  · convert mul_mem h.2.1 u.2.1 using 1; field_simp
  · convert mul_mem h.2.2 u.2.2 using 1; field_simp

section
variable {Δ : ApproximateRootTranslations K L m} {R : Subring K} {E : Type} [Field E]

theorem spec_factorization_of_differential_model {M : Type} [Field M] [Algebra E M] {P : Set (ValuationSubring M)} (φ : DifferentialMatrixModel Δ R Q E P)
    (g : Δ.Num_100 R Q d k) {Z T : Scheme.{0}} [Z.IsSeparated] (π : Z ⟶ T) (a : Spec (.of R) ⟶ T) [Mono a]
    (u : ∀ b, Spec (.of (Δ.ring R b)) ⟶ Z) (uo : ∀ b, IsOpenImmersion (u b))
    (invariant_form_functional : ∀ b b', spec (Subring.subtype _) ≫ u b = spec (Subring.subtype _) ≫ u b')
    (sq : ∀ b, u b ≫ π = spec (algebraMap _ _) ≫ a) (cover : ∀ y, π y ∈ Set.range a → ∃ b q, u b q = y) :
    ∃ w : ∀ b, Spec (.of (ring φ b)) ⟶ pullback π (spec φ.ψ ≫ a), AuxiliaryPolynomialBounds _ w ∧
      (∀ b, w b ≫ pullback.fst _ _ = spec (exists_residue_specialization φ b) ≫ u b) ∧ ∀ b, w b ≫ pullback.snd _ _ = spec (estimate_of_single_depth_weight φ b) := by
  let t := spec φ.ψ ≫ a
  have pb : ∀ b, IsPullback (spec (estimate_of_single_depth_weight φ b)) (spec (exists_residue_specialization φ b)) t (u b ≫ π) := fun b => by
    rw [sq]
    simpa only [Category.comp_id] using (isPullback_SpecMap_of_isPushout _ _ _ _ (principal_algebra_map_square φ b)).paste_vert
      (.of_vert_isIso_mono (f := a) ⟨(Category.id_comp _).symm⟩)
  have ex : ∀ b, ∃ w : Spec (.of (ring φ b)) ⟶ pullback π t, w ≫ pullback.fst _ _ = spec (exists_residue_specialization φ b) ≫ u b ∧
      w ≫ pullback.snd _ _ = spec (estimate_of_single_depth_weight φ b) := fun b => ⟨pullback.lift (spec (exists_residue_specialization φ b) ≫ u b) (spec (estimate_of_single_depth_weight φ b))
        (by rw [Category.assoc, (pb b).w]), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  choose w tez_100 twm_100 using ex
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ b, IsPullback (w b) (spec (exists_residue_specialization φ b)) (pullback.fst π t) (u b) := fun b =>
    .of_right (by rw [twm_100]; exact pb b) (tez_100 b) (IsPullback.of_hasPullback π t).flip
  obtain ⟨D, i, inj, hi⟩ := exists_common_field_of_same_relations φ g
  have agree : ∀ b b', spec (i b) ≫ u b = spec (i b') ≫ u b' := fun b b' => lift_unique_1 _ inj (by
    have : ∀ b, ((RingHom.fst _ _).comp D.subtype).comp (i b) = Subring.subtype _ := fun b =>
      RingHom.ext fun y => congrArg Prod.fst (hi b y)
    rw [← Category.assoc, ← Category.assoc, spec_map_comp_assoc, spec_map_comp_assoc, this, this, invariant_form_functional b b'])
  have local_orbit_comparison : AuxiliaryPolynomialBounds (pullback π t) w := by
    refine ⟨fun b => MorphismProperty.of_isPullback (P := @IsOpenImmersion) (exists_uniform_valuation_bound_of_is_algebraic b).flip (uo b), fun y => ?_,
      fun b b' => pullback.hom_ext ?_ ?_⟩
    · obtain ⟨b, q, hq⟩ := cover (pullback.fst π t y) (by
        rw [← Scheme.Hom.comp_apply, pullback.condition]
        exact ⟨(pullback.snd π t ≫ spec φ.ψ) y, by rw [← Scheme.Hom.comp_apply, Category.assoc]⟩)
      obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback (exists_uniform_valuation_bound_of_is_algebraic b) y q hq.symm
      exact ⟨b, z, hz⟩
    · have : ∀ b, (ring φ b).subtype.comp (exists_residue_specialization φ b) = ((RingHom.snd _ _).comp D.subtype).comp (i b) := fun b =>
        RingHom.ext fun y => (congrArg Prod.snd (hi b y)).symm
      rw [Category.assoc, Category.assoc, tez_100, tez_100, ← Category.assoc, ← Category.assoc, spec_map_comp_assoc, spec_map_comp_assoc, this, this,
        ← spec_map_comp_assoc (i b), ← spec_map_comp_assoc (i b'), Category.assoc, Category.assoc, agree b b']
    · rw [Category.assoc, Category.assoc, twm_100, twm_100, spec_map_comp_assoc, spec_map_comp_assoc, subtype_comp_scalar_map, subtype_comp_scalar_map]
  exact ⟨w, local_orbit_comparison, tez_100, twm_100⟩

theorem curve_chart_of_generic_point {C : SmoothCurve_1 E} {P : Set (ValuationSubring C.field)} (φ : DifferentialMatrixModel Δ R Q E P) (b : Bool)
    (c : Spec (.of (ring φ b)) ⟶ C.X) [IsOpenImmersion c]
    (cg : C.X.fromSpecStalk (genericPoint C.X) = spec (Subring.subtype _) ≫ c) (q : PrimeSpectrum (ring φ b))
    {ch : AnalyticLocalSection K L m} (hch : ch ∈ Δ.exists_curve_derivation_bound b) (h z : Δ.ring R b) (hh : h.1 = ch.val ch.h) (hz : z.1 = ch.alg_hom_eq_of_separable_pow Q)
    (hr : exists_residue_specialization φ b h ∉ q.asIdeal) : exists_residue_specialization φ b z ∈ q.asIdeal ↔ ∃ O ∈ P, O.toSubring = localRing_1 (c q) := by
  obtain ⟨-, l, hl⟩ := core_data_of_valuation_growth.dedekind_domain_data_1 E C
  have val := geometric_valuation_criterion_1.generic_point_open_immersion_criterion _ c (𝟙 _) (by rw [Category.comp_id, cg]) (c q) q rfl _ (hl (c q)).1
  have hx : ∀ y : C.field, y ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring E) y := fun y =>
    mem_integral_closure_adjoin_iff.2 (isIntegral_algebraMap (x := (⟨y, coordinate_mem_generated_field rfl⟩ : gen (⊤ : Subring E) {y})))
  have mk := φ.marks b ch hch h z (l (c q)).1 hh hz (l (c q)).2 (val ⟨_, hx _⟩).1
    (le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 (val (exists_residue_specialization φ b h)).1)
      (not_lt.1 fun n => hr ((val (exists_residue_specialization φ b h)).2.2 n)))
  refine ((val (exists_residue_specialization φ b z)).2.trans mk).trans ⟨fun o => ⟨_, o, (hl _).1⟩, fun ⟨O, o, e⟩ => ?_⟩
  rwa [ValuationSubring.toSubring_injective ((hl _).1.trans e.symm)]

end

end ExtensionValuation
open ExtensionValuation CategoryTheory AlgebraicGeometry SmoothCurve_1 Limits

theorem valued_field_of_coordinate_tests (_ : FiniteCoordinateTests) : reconstruction_pullback_with_nonunit_locus := by
  intro K L _ _ _ _ _ _ m Q d k A S _ _ j hj E _ _ C P f φ hf
  obtain ⟨hV, hU, hπ⟩ := S.exists_chart_for_parameter_fiber j hj
  obtain ⟨a, finite_maximal_orbit_subsets, ar, integral_projection_criterion, -⟩ := exists_affine_open_at_generic_point S.T hV
  choose u uo prime_condition_of_exponent_one invariant_form_functional eva_110 using fun b => exists_affine_open_at_generic_point S.X (hU b)
  have := lattice_condition_of_norm_data S.T.b
  have := lattice_condition_of_norm_data S.X.b
  have := lattice_condition_of_norm_data C.hom
  let t := spec φ.ψ ≫ a
  have := lattice_condition_of_norm_data (pullback.snd S.π t)
  have sq : ∀ b, u b ≫ S.π = spec (algebraMap _ _) ≫ a := fun b =>
    lift_unique_1 (Subring.subtype _) Subtype.val_injective (by
      rw [reassoc_of% invariant_form_functional, tangent_finrank_eq_trdeg_of_adjoin_eq_top, ← integral_projection_criterion, ← Category.assoc, ← Category.assoc, spec_map_comp_assoc, spec_map_comp_assoc]; rfl)
  obtain ⟨w, local_orbit_comparison, tez_100, twm_100⟩ := spec_factorization_of_differential_model φ (A.good j hj) S.π a u uo (fun b b' => (invariant_form_functional b).trans (invariant_form_functional b').symm) sq
    fun y h => by
      have : y ∈ S.π ⁻¹ᵁ S.V j := ar.le h
      rw [hπ] at this
      exact this.elim (fun h => ⟨false, (prime_condition_of_exponent_one false).ge h⟩) fun h => ⟨true, (prime_condition_of_exponent_one true).ge h⟩
  obtain ⟨c, hc, cg⟩ := exists_auxiliary_polynomial_model C φ.x φ.tr
  obtain ⟨e, he⟩ := hc.symplectic_similitude_product_transport local_orbit_comparison
  refine ⟨t, e.hom ≫ pullback.fst _ _, ?_, fun p => ?_⟩
  · have : e.hom ≫ pullback.snd _ _ = C.hom := hc.ext fun b => lift_unique_1 (Subring.subtype _) Subtype.val_injective (by
      rw [reassoc_of% he, twm_100, ← reassoc_of% cg, field_condition_of_valued_scheme.generic_stalk_comp_eq_spec_map_1, spec_map_comp_assoc, subtype_comp_scalar_map])
    exact .of_iso_pullback ⟨by rw [← this, Category.assoc, Category.assoc, pullback.condition]⟩ e rfl this
  obtain ⟨b, q, rfl⟩ := hc.cover p
  have := hc.isOpen b
  have e1 : (e.hom ≫ pullback.fst _ _) (c b q) = u b (PrimeSpectrum.comap (exists_residue_specialization φ b) q) := by
    rw [← Scheme.Hom.comp_apply, reassoc_of% he, tez_100]; rfl
  obtain ⟨ch, hch, h, z, hh, hz, hr, le⟩ := exists_siegel_combination_matrix (A.good j hj) b _ (PrimeSpectrum.comap (exists_residue_specialization φ b) q).2.ne_top
  have un := hf j hj b ch hch _ (le _ (((hU b).2.2.2 _).1 ((prime_condition_of_exponent_one b).le ⟨_, rfl⟩)) ((eva_110 b _ h).2 hr).2.2)
  rw [one_mul] at un
  rw [e1, ← is_unit_at_iff_valuation_eq_one, is_unit_at_div (y := ch.alg_hom_eq_of_separable_pow Q) un, ← hz, eva_110, not_not]
  exact curve_chart_of_generic_point φ b (c b) (cg b) q hch h z hh hz hr

end w_arith.UniformTestBounds
