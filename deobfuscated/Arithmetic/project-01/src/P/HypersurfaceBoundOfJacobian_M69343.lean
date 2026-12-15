import P.FieldRangeLeOfRatiosGenerate_M86899
import P.HypersurfaceBoundOfJacobian_M59274
import P.PolynomialExpressionBoundMapOfMonomial_M27013
import P.PolynomialExpressionBoundMapOfMonomial_M11368

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.FilteredSubspaces.exists_nonzero_scalar_of_auxiliary_matrix_minor
open IntermediateField Set GT UniformBounds_1
open UniformBounds_1.FilteredSubspaces (torus_realization_of_algebra_hom geometric_reduction_of_torus_coordinates)
variable {k Ω R : Type} [Field k] [Field Ω] [Field R]

theorem hom {W : Type} [Field W] [Algebra k W] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] (j : W →ₐ[k] R) (b : TorusCoordinateRealization Ω R) (S : Finset W) :
    Nonempty (Algebra.adjoin k (S : Set W) →ₐ[k] Ω) := by
  classical
  obtain ⟨T, t⟩ : ∃ T : Finset R, ∀ s ∈ S, j s ∈ T := ⟨S.image j, fun _ => Finset.mem_image_of_mem j⟩
  obtain ⟨φ⟩ := b T
  have l : Algebra.adjoin k (S : Set W) ≤ ((Algebra.adjoin Ω (T : Set R)).restrictScalars k).comap j := Algebra.adjoin_le fun s h => Algebra.subset_adjoin (R := Ω) (s := (T : Set R)) (t s h)
  obtain ⟨f, e⟩ : ∃ f : Algebra.adjoin k (S : Set W) →+* Algebra.adjoin Ω (T : Set R), ∀ c, f (algebraMap k _ c) = algebraMap Ω _ (algebraMap k Ω c) :=
    ⟨(j.toRingHom.comp (algebraMap _ W)).codRestrict _ fun x => l x.2, fun c => Subtype.ext ((j.commutes c).trans (IsScalarTower.algebraMap_apply k Ω R c))⟩
  exact ⟨⟨φ.toRingHom.comp f, fun c => (congrArg φ (e c)).trans (φ.commutes _)⟩⟩

theorem hypersurface_bound_of_jacobian (pow : differential_span_height_comparison) (sum_range_mul_projector : exists_general_type_subfield_algebraic_over_join) [CharZero k] [CharZero Ω] [Algebra k Ω] [Algebra Ω R]
    (block_diagonal_adjoint : ∀ (W : Type) [Field W] [Algebra k W], GeneralType_1 k W → (∀ S : Finset W, Nonempty (Algebra.adjoin k (S : Set W) →ₐ[k] Ω)) → Algebra.IsAlgebraic k W)
    (b : TorusCoordinateRealization Ω R) (g : GeneralType_1 Ω R) : Algebra.IsAlgebraic Ω R := by
  let _ : Algebra k R := ((algebraMap Ω R).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω R := .of_algebraMap_eq' rfl
  obtain ⟨n, h⟩ := sum_range_mul_projector k Ω R (geometric_reduction_of_torus_coordinates b) g
  obtain ⟨L, _, _, ι, p⟩ := pow.1 Ω R g.1 (Fin (n + 1))
  let _ : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq' rfl
  obtain ⟨W, inv_mem_and_exists_lift, al⟩ := h (n + 1) n.le_succ L ι p
  have w := block_diagonal_adjoint W inv_mem_and_exists_lift (hom W.val ((pow.2 Ω R g.1 (geometric_reduction_of_torus_coordinates b) L _ ι p).2.2.1 b))
  have := isAlgebraic_adjoin (K := Ω) (S := (W : Set L)) fun x m => (((w.1 ⟨x, m⟩).algHom W.val).tower_top Ω).isIntegral
  have := Algebra.IsAlgebraic.trans Ω (adjoin Ω (W : Set L)) L
  exact .of_injective (ι 0) (ι 0).injective

theorem geometric_reduction_of_coordinate_realization (exists_nonzero_specialization_factor : UniformPoints_1.valuative_field_condition_2) (lc : UniformPoints_1.complex_span_of_rational_vectors) (pow : differential_span_height_comparison) (sum_range_mul_projector : exists_general_type_subfield_algebraic_over_join) [CharZero Ω] [Algebra Ω R] {E : ℕ → ℕ} (a : UniformPoints_1.Lang_1 Ω E) (b : TorusCoordinateRealization Ω R) :
    GeometricReductionHypotheses Ω R ∧ ∀ C : IntermediateField Ω R, GeneralType_1 Ω C → C = ⊥ := by
  refine ⟨geometric_reduction_of_torus_coordinates b, fun C g => eq_bot_iff.2 fun x m => geometric_reduction_of_torus_coordinates b x (((hypersurface_bound_of_jacobian (k := ℚ) pow sum_range_mul_projector (fun W _ i => ?_) (torus_realization_of_algebra_hom C.val b) g).1 ⟨x, m⟩).algHom C.val)⟩
  have := charZero_of_injective_algebraMap (algebraMap ℚ W).injective
  obtain rfl := Subsingleton.elim i DivisionRing.toRatAlgebra
  exact fun g h => lc E W g (exists_nonzero_specialization_factor E W Ω h a)

theorem _root_.UniformPoints_1.FilteredSubspaces.uniform_submodule_of_bounds (exists_nonzero_specialization_factor : UniformPoints_1.valuative_field_condition_2) (lc : UniformPoints_1.complex_span_of_rational_vectors) (pow : UniformBounds_1.differential_span_height_comparison) (sub : UniformBounds_1.parabolic_automorphism_condition) (exists_independent_descent : UniformBounds_1.number_field_prime_condition_16) (sum_range_mul_projector : UniformBounds_1.exists_general_type_subfield_algebraic_over_join) : UniformPoints_1.general_type_eq_bot_of_lang_specialization := by
  intro E Ω F L _ _ _ _ _ _ _ _ ac pt U hU ν _ ξ top h W gt
  obtain ⟨K, M, _, _, _, _, _, _, j, C, φ, fg, pc, hl, hφ⟩ := PlaneCurveCoordinates.prime_specialization_of_uniformizer U hU ξ top h
  obtain ⟨j', h1, h2⟩ := IntermediateFieldGenerators_1.exists_generating_field_embedding j hl C
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  obtain ⟨φ'⟩ : Nonempty (L →ₐ[F] adjoin F (j '' C)) := ⟨φ.codRestrict (adjoin F (j '' C)).toSubalgebra hφ⟩
  have s := geometric_reduction_of_coordinate_realization exists_nonzero_specialization_factor lc pow sum_range_mul_projector pt pc
  have t : adjoin F (range (W.equivMap φ' : W →ₐ[F] W.map φ')) = ⊤ :=
    top_le_iff.1 fun a _ => subset_adjoin F _ ((W.equivMap φ').surjective a)
  have g' : GeneralType_1 F (W.map φ') := sub F F (W.map φ') W _ gt (IntermediateFieldGenerators_1.fg_of_adjoin_range_eq_top _ t gt.1) (IntermediateFieldGenerators_1.is_algebraic_of_adjoin_eq_top_1 _ t)
  obtain ⟨C', g, le⟩ := exists_independent_descent Ω F _ C j' ac (IntermediateFieldGenerators_1.fg_top_of_fg C fg) s.1 ⟨h1, h2⟩ _ g'
  rw [s.2 C' g] at le
  have b : adjoin F (j' '' (⊥ : IntermediateField Ω C)) ≤ ⊥ := adjoin_le_iff.2 (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨c, rfl⟩ := mem_bot.1 ha
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply Ω F]
    exact IntermediateField.algebraMap_mem _ _)
  refine le_bot_iff.1 fun w hw => ?_
  obtain ⟨c, e⟩ := mem_bot.1 (b (le ⟨w, hw, rfl⟩))
  exact mem_bot.2 ⟨c, φ'.injective ((φ'.commutes c).trans e)⟩

end UniformPoints_1.FilteredSubspaces.exists_nonzero_scalar_of_auxiliary_matrix_minor
