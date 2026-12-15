import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module w_arith.IntermediateFieldIndependence_2 IntermediateField

namespace field_extension_type

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem frame_coordinate_ne_constant (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := fun h => by
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem frame_coordinate_transcendental [IsAlgClosed Ω] (X : Frame Ω F) : Transcendental Ω X.x := fun h => by
  have := isAlgebraic_adjoin_simple h.isIntegral
  obtain ⟨c, hc⟩ := adjoin_simple_eq_bot_iff.1 (eq_bot_of_isAlgClosed_of_isAlgebraic Ω⟮X.x⟯)
  exact frame_coordinate_ne_constant X c hc.symm

theorem tensor_map_of_pure_tensor_formula {K : Type} [Field K] [Algebra Ω K] [Algebra F K] [IsScalarTower Ω F K] (x : F)
    (a : Ω⟮x⟯) : algebraMap F K a ∈ Ω⟮algebraMap F K x⟯ := by
  have h : (Ω⟮x⟯).map (IsScalarTower.toAlgHom Ω F K) = Ω⟮algebraMap F K x⟯ := by
    rw [adjoin_map, Set.image_singleton]
    rfl
  exact h ▸ (mem_map _).2 ⟨a, a.2, rfl⟩

theorem algebraic_adjoin_map {K : Type} [Field K] [Algebra Ω K] [Algebra F K] [IsScalarTower Ω F K]
    [Algebra.IsAlgebraic F K] (x : F) [FiniteDimensional Ω⟮x⟯ F] :
    Algebra.IsAlgebraic Ω⟮algebraMap F K x⟯ K := by
  have := Algebra.IsAlgebraic.trans Ω⟮x⟯ F K
  let φ : Ω⟮x⟯ →+* Ω⟮algebraMap F K x⟯ :=
    (algebraMap Ω⟮x⟯ K).codRestrict Ω⟮algebraMap F K x⟯ (tensor_map_of_pure_tensor_formula x)
  refine ⟨fun z => ?_⟩
  simpa using (Algebra.IsAlgebraic.isAlgebraic (R := Ω⟮x⟯) z).ringHom_of_comp_eq φ (RingHom.id K)
    φ.injective (by ext; rfl)

end field_extension_type

open field_extension_type in
theorem integral_extension_condition_holds : field_extension_type_of_theta_locus := by
  intro k L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE
  have : IsAlgClosed Ω := IsCurveFunctionField.is_alg_closed (k := Ω) (F := F)
  have : CharZero Ω := IsCurveFunctionField.field_identity_eq (k := Ω) (F := F)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  obtain ⟨hfin, -⟩ := k.has_100.divisor_degree_1 Ω F E.X.x (frame_coordinate_ne_constant E.X)
  refine ⟨⟨inferInstance, inferInstance, inferInstance,
    (transcendental_algebraMap_iff (algebraMap F (AlgebraicClosure F)).injective).2 (frame_coordinate_transcendental E.X),
    algebraic_adjoin_map E.X.x⟩, finrank_pos, ?_⟩
  obtain ⟨A, hA, -⟩ := k.has_100.algebraic_field_condition_2 F (AlgebraicClosure F) E.a
  obtain ⟨A', hA', -⟩ := k.has_100.algebraic_field_condition_2 F (AlgebraicClosure F) (E.X.D.restrictScalars ℤ)
  obtain ⟨d, exists_normalized_moment_derivative, h_le_6417, hlift⟩ := hE.lift
  have hA' : ∀ f, A' (algebraMap F _ f) = algebraMap F _ (E.X.D f) := hA'
  refine ⟨A, A', ⟨fun c => ?_, ?_, fun c => ?_, ?_⟩, fun f => ⟨hA f, hA' f⟩⟩
  · rw [algebraic_relation_of_cofinite_specializations, IsScalarTower.algebraMap_apply Ω F, hA, hlift, h_le_6417, map_zero, map_zero]
  · rw [IsScalarTower.algebraMap_apply Ω F, hA, hlift, exists_normalized_moment_derivative, map_one, map_one]
  · rw [IsScalarTower.algebraMap_apply Ω F, hA', Derivation.map_algebraMap, map_zero]
  · rw [hA', E.X.hD, map_one]

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
