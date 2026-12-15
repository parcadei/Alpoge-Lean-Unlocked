import P.DifferentialMembershipIff_M91202
import P.PrimeQuotientSubstitutionRelations_M39144

namespace ArithmeticLattices

open CategoryTheory AlgebraicGeometry MonObj NumberField Module Eff_100 NumberFieldEmbeddings_1 regular_derivation_fiberwise_tower_principle

def search_procedure_spec (Φ : ∀ {n}, (Fin n → Matrix (Fin n) (Fin n) ℤ) → (Fin n → ℚ) → ℕ → Part (Finset (Sea_100 (Fin n → ℚ)))) : Prop :=
  ∀ (K : Ground_1) n (β : Basis (Fin n) ℚ K) T (δ : 𝓞 K) b, integral_structure_matrices β T → δ ≠ 0 → ∃ out ∈ Φ T (β.equivFun δ) b,
    ∀ x ∈ out, ∃ A : AbelianVariety_1 K, A.ThetaValueCompatibility b δ ∧ CompatiblePolynomialPresentation (β.equivFun.symm ·) x A

def number_field_integrality_condition_41 : Prop :=
  (∀ (F : Type) [Field F] (A : AbelianVariety_1 F), ∃ n : ℕ, topologicalKrullDim A.X.left = n) ∧
    (∀ (K : Ground_1) (A : AbelianVariety_1 K), topologicalKrullDim A.X.left = A.relative_dimension_eq_one ∧ ∀ (B : AbelianVariety_1 K) m o
      (Z : Set (Fin m → _)), (A.toGrp ≅ B.toGrp) → B.BoxCone o Z → A.BoxCone o Z) ∧
    ∀ e C, search_procedure_spec fun T => compute_explicit_constants T e C

open PairedCoreHypotheses.AnalyticGeometry int_106.EffectiveFaltings_1 int_106.GeometricLimits in
theorem exists_nat_krull_dim {F : Type} [Field F] (A : AbelianVariety_1 F) : ∃ n : ℕ, topologicalKrullDim A.X.left = n := by
  obtain ⟨n, ⟨C⟩⟩ := exists_split_invariant_frame ⟨A.X, A.grp, A.proper, A.integral⟩
  refine ⟨n, le_antisymm ?_ ((krull_dimension_lower_bound C.o).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim C.S).symm.trans_le
      (affine_lie_morphism_of_torsion_fixed C.θ).isOpenEmbedding.isInducing.topologicalKrullDim_le))⟩
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨x, hx⟩ := Z.2.nonempty
  obtain ⟨R, θ, _, ⟨y, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := x) trivial
  obtain ⟨Z', int_109⟩ := (TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding θ
    θ.isOpenEmbedding).surjective ⟨Z, y, hx⟩
  rw [← show TopologicalSpace.IrreducibleCloseds.map θ θ.continuous Z' = Z from
    congrArg Subtype.val int_109, θ.isOpenEmbedding.coheight_map]
  exact (Order.coheight_le_krullDim Z').trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans_le (C.indicator_transform_mono θ y))

theorem krull_dim_eq_relative_dimension {K : Ground_1} (A : AbelianVariety_1 K) : topologicalKrullDim A.X.left = A.relative_dimension_eq_one := by
  obtain ⟨n, h⟩ := exists_nat_krull_dim A
  rw [AbelianVariety_1.relative_dimension_eq_one, h]
  rfl

theorem sound (e C) : search_procedure_spec fun T => compute_explicit_constants T e C := fun K n β T δ b table δ₀ => by
  have := Module.Finite.of_basis β
  have : NumberField K := {}
  have e₁ : (fun v => (β.equivFun.symm v : Algebraic_1)) = basis_coordinates_to_algebraic β := funext fun v => by
    rw [basis_coordinates_to_algebraic, Basis.equivFun_symm_apply]
  have e₂ : basis_coordinates_to_algebraic β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨out, mem, sound, -⟩ := theta_value_compatibility_of_bound table
    (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom) (recursive_integrality_bound e C (b + n)) b
  rw [e₂] at sound
  rw [e₁]
  exact ⟨out, mem, fun x hx => (sound x hx).elim fun A k => ⟨to_abelian_variety_1 A, double_mem_iff_local_condition.2 k.1, .compatible_presentation_of_map k.2⟩⟩

open private AffineRatioCover.exi_108 AffineRatioCover.pullback_point_condition_iff from P.ExistsBoundAfterMatrixMap_M10231 in
theorem box_cone_of_group_iso {K : Ground_1} {A B : AbelianVariety_1 K} (i : A.toGrp ≅ B.toGrp) {m} {o : Fin m → _} {Z}
    (h : B.BoxCone o Z) : A.BoxCone o Z := by
  let f : A.X ≅ B.X := (Grp.forget _).mapIso i
  obtain ⟨c, origin, points⟩ := box_cone_iff_affine_ratio_cover.1 h
  refine box_cone_iff_affine_ratio_cover.2 ⟨AffineRatioCover.exi_108 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [AffineRatioCover.pullback_point_condition_iff c]
    have : (0 : TranslatedThresholdFamily A.to_abelian_variety_2).derivation_compatibility_of_realizations ≫ f.hom.left = (0 : TranslatedThresholdFamily B.to_abelian_variety_2).derivation_compatibility_of_realizations :=
      congrArg CommaMorphism.left (MonObj.one_comp (f := i.hom.hom.hom) :)
    rw [this]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨Additive.ofMul (P.hom ≫ f.hom), (AffineRatioCover.pullback_point_condition_iff c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (AffineRatioCover.pullback_point_condition_iff c f _ y).2 ?_⟩
    have : P.derivation_compatibility_of_realizations = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

theorem number_field_integrality_3 : number_field_integrality_condition_41 :=
  ⟨fun _ _ => exists_nat_krull_dim, fun _ A => ⟨krull_dim_eq_relative_dimension A, fun _ _ _ _ i => box_cone_of_group_iso i⟩, sound⟩

end ArithmeticLattices
