import P.IntegralThetaFamily_M57593
import P.NonemptyComplexEmbedding_M35327

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.SchemeModel
namespace NumberFieldEmbeddings_1

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

theorem Isomorphic_1.group_iso_of_abelian_variety_iso {K : faltings_data} {A B : AbelianVariety_2 K} (h : Isomorphic_1 A B) :
    Nonempty (Grp.mk A.X ≅ Grp.mk B.X) := by
  obtain ⟨f, φ, h⟩ := h
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    hom_ext_of_points (S := Set.univ) (Set.image_univ ▸ finite_type_point_range
      (algebraMap K base_field) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans
        ((congrArg integral_realization_type.point_morphism_1 (φ.map_add (.ofMul (P ≫ fst _ _))
        (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm)
    mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one,
    _root_.mul_one]

theorem frobenius_lift_compatible_of_iso : arithmetic_geometry_reduction := fun _ _ _ _ _ h ⟨G, proper, smooth, ⟨ψ⟩⟩ =>
  ⟨G, proper, smooth, h.group_iso_of_abelian_variety_iso.map (· ≪≫ ψ)⟩

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.SchemeModel
namespace NumberFieldEmbeddings_1

open NumberField MvPolynomial TensorProduct

theorem WittLiftSubtractionCompatibility.exi_108 {K : faltings_data} {A : AbelianVariety_2 K} {ι F Ω : Type} [Field F] [Field Ω]
    {c : AffineRatioCover A.X ι} {O : Subring K}
    {π : O} {i : K →+* F} (ψ : F →+* Ω) {T : Subring Ω} (law : WittLiftSubtractionCompatibility c O π (ψ.comp i) T) :
    WittLiftSubtractionCompatibility c O π i (T.comap ψ) := by
  let c' : AffineCoordinateCover A.X ι := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  have gen : ∀ {x : ι → F}, projective_polynomial_condition (T.comap ψ) x 1 ↔ projective_polynomial_condition T (fun k => ψ (x k)) 1 := by
    simp [projective_polynomial_condition]
  have co : ∀ {P : integral_realization_type A i} {x}, c.represents_in_ratio_cover P.point_morphism x →
      c.represents_in_ratio_cover (integral_realization_type.map_abelian_variety_points A ψ rfl P).point_morphism fun k => ψ (x k) :=
        fun h => AffineCoordinateCover.has_point_coordinates.map c' ψ h
  refine ⟨fun P Q x y hx hy exists_uniform_factorial_threshold gy => ?_, fun Φ Ψ n m hΦ hΨ rel P x hx exists_uniform_factorial_threshold => ?_⟩
  · obtain ⟨z', hz', -, all, j, ne, inv⟩ := law.sub _ _ _ _ (co hx) (co hy) (gen.1 exists_uniform_factorial_threshold) (gen.1 gy)
    obtain ⟨z, hz⟩ := c'.exists_factorial_coordinates (P - Q).point_morphism
    obtain ⟨a, rfl⟩ :=
      (AffineCoordinateCover.has_point_coordinates.represents_iff_exists_unit_smul c' (co hz)).1
      (map_sub (integral_realization_type.map_abelian_variety_points A ψ rfl) P Q ▸ hz')
    have z₀ : z j ≠ 0 := fun h => ne (by simp [h])
    refine ⟨(Units.mk0 _ z₀)⁻¹ • z, (AffineCoordinateCover.has_point_coordinates.represents_iff_exists_unit_smul c' hz).2 ⟨_, rfl⟩,
      one_ne_zero, fun k => ?_, j,
      by simp [Units.smul_def, z₀]⟩
    refine Subring.mem_comap.2 (Set.mem_of_eq_of_mem ?_ (mul_mem (all k) inv))
    simp [Units.smul_def, field]
  · have := law.reduced Φ Ψ n m hΦ hΨ rel _ _ (co hx) (gen.1 exists_uniform_factorial_threshold)
    rwa [Subring.mem_comap, map_div₀, eval₂_comp_left]

theorem integral_cover_of_local_compatibility : arithmetic_geometry_bound_1 := by
  intro K _ A w E e ι c π law F _ _ _ _ R _ hR
  let := (e.comp (algebraMap K base_field)).toAlgebra
  have : Algebra.IsAlgebraic ℚ base_field := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K base_field := .tower_top (K := ℚ) K
  obtain ⟨ψ⟩ := nonempty_complex_embedding_2 K F
  have hw : w = Place_1.height_one_prime (E.e.comp (algebraMap K base_field)) := by
    ext z
    exact E.above z
  obtain ⟨T, _, rfl, hT⟩ :=
    valuation_tensor_extension ψ ⟨e, fun _ => rfl⟩ (S := finite_place_subring E.e) hR (Subring.ext fun z =>
    (Place_1.prime_valuation_le_one_iff_norm_le_one (E.e.comp (algebraMap K base_field))).symm.trans (hw ▸ .rfl))
  exact .exi_108 _ (ψ.comp_algebraMap.symm ▸ law T hT)

end NumberFieldEmbeddings_1

end
