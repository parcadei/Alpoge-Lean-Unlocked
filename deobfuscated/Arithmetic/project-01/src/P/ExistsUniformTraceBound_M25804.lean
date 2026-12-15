module
public import P.MatrixBoundsOfEntrywiseApprox_M48802

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1.ArithmeticBasis
open w_arith.AbelianHeights_1.Neron_1 w_arith.AbelianHeights_1.Dual w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39

private theorem algebra_hom_ext_of_proper_flat {K L F Ω : Type} [Field K] [Field L] [Algebra K L] [Field F] [Field Ω] [Algebra base_field F]
    [Algebra base_field Ω] {a : K →+* base_field} {ψ : L →+* F} (h : ProperFlatModel a ψ) {b c : F →ₐ[base_field] Ω}
    (e : (b : F →+* Ω).comp ψ = (c : F →+* Ω).comp ψ) : b = c := by
  refine AlgHom.coe_ringHom_injective (RingHom.eq_of_eqOn_of_field_closure_eq_top h.2.2 ?_)
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact (b.commutes x).trans (c.commutes x).symm
  · exact RingHom.congr_fun e x

attribute [local irreducible] point_character_compatible AbelianVariety_1.map_points in
theorem exi_114 (k : WittHomogeneityHypotheses) {K : Ground_1} [NumberField K] {A : AbelianVariety_1 K} {F : Type} [Field F] [Algebra base_field F]
    {ψ : A.coordinate_field_of_two_families →+* F} {g : ℕ} {φ : F} {x : Fin g → F} (hψ : ProperFlatModel (algebraMap K base_field) ψ)
    (r : plane_parametrization_condition φ x) (h : coordinate_field_hom_condition A (algebraMap K base_field) ψ g) :
    ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra base_field Φ) (i₁ i₂ μ : F →ₐ[base_field] Φ)
      (P Q : A.poi_100 ((algebraMap base_field Φ).comp (algebraMap K base_field))), independent_embeddings i₁ i₂ ∧
      point_character_compatible P ((i₁ : F →+* Φ).comp ψ) ∧ point_character_compatible Q ((i₂ : F →+* Φ).comp ψ) ∧
      point_character_compatible (P + Q) ((μ : F →+* Φ).comp ψ) ∧
      (paired_differential_wedge μ i₂ φ x = paired_differential_wedge i₁ i₂ φ x ∨ paired_differential_wedge μ i₂ φ x = -paired_differential_wedge i₁ i₂ φ x) := by
  obtain ⟨⟨Φ, _, _, i₁, i₂, μ, P, Q, φ', x', p, d, h₁, h₂, h₃, h_exists_141⟩, ι, R, r₁, r₂⟩ := h
  have up : ∀ {Ω : Type} [Field Ω] [Algebra base_field Ω] (b : F →ₐ[base_field] Ω),
      ((b : F →+* Ω).comp ψ).comp (algebraMap K _) = (algebraMap base_field Ω).comp (algebraMap K base_field) := fun b => by
    rw [RingHom.comp_assoc, hψ.1, ← RingHom.comp_assoc, b.comp_algebraMap]
  have base : ∀ {Ω Ω' : Type} [Field Ω] [Algebra base_field Ω] [Field Ω'] [Algebra base_field Ω'] (l : Ω →ₐ[base_field] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap base_field Ω).comp (algebraMap K base_field)) =
        (algebraMap base_field Ω').comp (algebraMap K base_field) := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  choose pt exists_ad_nilpotent_eigenvector_of_row_pairings uniq using fun (Ω : Type) [Field Ω] [Algebra base_field Ω] (b : F →ₐ[base_field] Ω) =>
    (k.finite_valuation_data K Ω A _).1 _ (up b)
  have map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra base_field Ω] [Field Ω'] [Algebra base_field Ω'] (l : Ω →ₐ[base_field] Ω')
      (b : F →ₐ[base_field] Ω), A.map_points (l : Ω →+* Ω') (base l) (pt Ω b) = pt Ω' (l.comp b) := fun l b =>
    uniq _ _ _ (((k.finite_valuation_data K _ A _).2.2.2 _ _ _ (base l)).2 _ _ (exists_ad_nilpotent_eigenvector_of_row_pairings _ b))
  let G : FieldPointFunctor F := ⟨fun Ω _ _ => .of (A.poi_100 ((algebraMap base_field Ω).comp (algebraMap K base_field))),
    fun l => A.map_points _ (base l), fun b => pt _ b,
    fun b c e => algebra_hom_ext_of_proper_flat hψ (((k.finite_valuation_data K _ A _).2.1 _ _ (exists_ad_nilpotent_eigenvector_of_row_pairings _ c)).2 _ (by have := exists_ad_nilpotent_eigenvector_of_row_pairings _ b; rwa [e] at this)),
    map, fun {Ω} _ _ b c h_arg_1069 => by
      obtain ⟨l, rfl, rfl⟩ := ((k.valuation_measure_criterion_1 F F).2 Ω b c).2.2 Φ i₁ i₂ p h_arg_1069
      refine ⟨l.comp μ, ?_, fun n y hy => ?_⟩
      · change pt Ω _ = pt Ω _ + pt Ω _
        rw [← map, ← map, ← map, ← uniq _ _ _ h₁, ← uniq _ _ _ h₂, ← uniq _ _ _ h₃, map_add]
      · let _ := (i₂ : F →+* Φ).toAlgebra
        let _ := (l.comp i₂ : F →+* Ω).toAlgebra
        exact (d n y hy).map' (⟨(l : Φ →+* Ω), fun _ => rfl⟩ : Φ →ₐ[F] Ω).toLinearMap
          (LinearMap.ker_eq_bot.2 l.injective),
    ι, by
      change pt F _ = -pt F _
      rw [← uniq _ _ _ r₂, ← uniq _ (AlgHom.id _ _) _ r₁]⟩
  obtain ⟨w⟩ : Nonempty (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) := by
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (NumberField.RingOfIntegers K)
    exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (NumberField.RingOfIntegers.not_isField K)⟩⟩
  obtain ⟨s, -⟩ := (k.dual_extends_number_field_embedding K (algebraMap K base_field)).1 w
  refine ⟨Φ, _, _, i₁, i₂, μ, P, Q, p, h₁, h₂, h₃, (k.intermediate_field_valuation_spec F G s g φ x Φ i₁ i₂ φ' x' r p h_exists_141).2.2 Φ i₁ i₂ μ p ?_⟩
  change pt Φ μ = pt Φ i₁ + pt Φ i₂
  rw [← uniq _ _ _ h₁, ← uniq _ _ _ h₂, ← uniq _ _ _ h₃]

end w_arith.AbelianHeights_1.RelativeForm_1.ArithmeticBasis
