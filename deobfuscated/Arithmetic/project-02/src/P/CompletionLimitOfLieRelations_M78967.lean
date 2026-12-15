import P.NumberFieldCoordinateConditions_M09847

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 Polynomial Val IntermediateField
open scoped NNReal Classical

namespace finite_bound_of_radial_contraction_1

variable {F K : Type} [Field F] [Algebra F base_field] [Field K] [Algebra base_field K] {n : ℕ} (C : GaloisEquivariantPlaneData F K n)

theorem derivation_aeval_eq_sum (γ : base_field ≃ₐ[F] base_field) (x : K) (hx : C.ρ γ x = x) (p : base_field[X]) :
    C.ρ γ (aeval x p) = aeval x (p.map (γ : base_field →+* base_field)) := by
  have h1 : ((C.ρ γ : K ≃+* K) : K →+* K).comp (algebraMap base_field K) =
      (algebraMap base_field K).comp (γ : base_field →+* base_field) := RingHom.ext fun c => C.map_aeval_eq_aeval_map_of_compatible γ c
  calc C.ρ γ (aeval x p) = ((C.ρ γ : K ≃+* K) : K →+* K) (p.eval₂ (algebraMap base_field K) x) := by
        rw [aeval_def]; rfl
    _ = p.eval₂ (((C.ρ γ : K ≃+* K) : K →+* K).comp (algebraMap base_field K)) (C.ρ γ x) := Polynomial.hom_eval₂ _ _ _ _
    _ = aeval x (p.map (γ : base_field →+* base_field)) := by rw [h1, hx, aeval_def, Polynomial.eval₂_map]

theorem completion_limit_of_lie_relations (x : K) (τ : K ≃+* K) (h1 : τ x = x)
    (h2 : ∀ c, ∃ c', τ (algebraMap base_field K c) = algebraMap base_field K c') : ∀ a ∈ base_field⟮x⟯, τ a ∈ base_field⟮x⟯ := by
  intro a ha
  let S' : IntermediateField base_field K := ((base_field⟮x⟯).toSubfield.comap (τ : K →+* K)).toIntermediateField
    (fun c => by
      obtain ⟨c', hc'⟩ := h2 c
      show τ (algebraMap base_field K c) ∈ base_field⟮x⟯
      rw [hc']
      exact (base_field⟮x⟯).algebraMap_mem c')
  have hle : base_field⟮x⟯ ≤ S' := adjoin_simple_le_iff.2 (show τ x ∈ base_field⟮x⟯ by
    rw [h1]; exact mem_adjoin_simple_self base_field x)
  exact hle ha

end finite_bound_of_radial_contraction_1

theorem radial_contraction_finite_bound : finite_bound_of_radial_contraction_1 := by
  intro V F K _ _ _ _ _ _ n C X s N b hP
  have hγ : ∀ γ : base_field ≃ₐ[F] base_field, ∀ a : F, γ (up a) = up a := fun γ a => γ.commutes a
  refine ⟨fun γ _ => ?_, fun φ hφ ht γ => ?_⟩
  · have hx : C.ρ γ X.x = X.x := hP.rat γ (hγ γ)
    have hs := hP.points.der_100 γ
    choose τ hτ using hs
    have hinj : Function.Injective τ := fun i j h => hP.points.inj (γ.injective (by rw [hτ, hτ, h]))
    unfold exists_real_invertible_intertwiner
    rw [map_prod]
    simp only [map_sub, C.map_aeval_eq_aeval_map_of_compatible, hx]
    exact Fintype.prod_bijective τ (Finite.injective_iff_bijective.1 hinj) _ _ (fun i => by rw [hτ])
  · have hx : C.ρ γ X.x = X.x := hP.rat γ (hγ γ)
    have hxs : (C.ρ γ).symm X.x = X.x := (C.ρ γ).symm_apply_eq.2 hx.symm
    have hcs : ∀ c, (C.ρ γ).symm (algebraMap base_field K c) = algebraMap base_field K (γ.symm c) := fun c =>
      (C.ρ γ).symm_apply_eq.2 (by rw [C.map_aeval_eq_aeval_map_of_compatible, γ.apply_symm_apply])
    have hA := finite_bound_of_radial_contraction_1.completion_limit_of_lie_relations X.x (C.ρ γ) hx (fun c => ⟨γ c, C.map_aeval_eq_aeval_map_of_compatible γ c⟩)
    have hA' := finite_bound_of_radial_contraction_1.completion_limit_of_lie_relations X.x (C.ρ γ).symm hxs (fun c => ⟨γ.symm c, hcs c⟩)
    let e₁ : base_field⟮X.x⟯ ≃+* base_field⟮X.x⟯ :=
      { toFun := fun a => ⟨C.ρ γ a, hA a.1 a.2⟩
        invFun := fun a => ⟨(C.ρ γ).symm a, hA' a.1 a.2⟩
        left_inv := fun a => Subtype.ext ((C.ρ γ).symm_apply_apply a.1)
        right_inv := fun a => Subtype.ext ((C.ρ γ).apply_symm_apply a.1)
        map_mul' := fun a b => Subtype.ext (map_mul (C.ρ γ) a.1 b.1)
        map_add' := fun a b => Subtype.ext (map_add (C.ρ γ) a.1 b.1) }
    have he : (algebraMap base_field⟮X.x⟯ K).comp (e₁ : base_field⟮X.x⟯ →+* base_field⟮X.x⟯) =
        ((C.ρ γ : K ≃+* K) : K →+* K).comp (algebraMap base_field⟮X.x⟯ K) := RingHom.ext fun a => rfl
    have trace_bound_of_entry_bounds := Algebra.trace_eq_of_equiv_equiv e₁ (C.ρ γ) he φ
    rw [hφ γ (hγ γ)] at trace_bound_of_entry_bounds
    have h2 : e₁ (Algebra.trace base_field⟮X.x⟯ K φ) = Algebra.trace base_field⟮X.x⟯ K φ := by
      conv_lhs => rw [trace_bound_of_entry_bounds]
      exact e₁.apply_symm_apply _
    have h3 : C.ρ γ ((Algebra.trace base_field⟮X.x⟯ K φ : base_field⟮X.x⟯) : K) = (Algebra.trace base_field⟮X.x⟯ K φ : K) :=
      congrArg Subtype.val h2
    have h4 : aeval X.x (trdeg_of_independent_coordinate_polynomials X φ) = ((Algebra.trace base_field⟮X.x⟯ K φ : base_field⟮X.x⟯) : K) := by
      calc aeval X.x (trdeg_of_independent_coordinate_polynomials X φ) = aeval (algebraMap base_field⟮X.x⟯ K (AdjoinSimple.gen base_field X.x)) (trdeg_of_independent_coordinate_polynomials X φ) := rfl
        _ = algebraMap base_field⟮X.x⟯ K (aeval (AdjoinSimple.gen base_field X.x) (trdeg_of_independent_coordinate_polynomials X φ)) :=
          Polynomial.aeval_algebraMap_apply K _ _
        _ = _ := by rw [ht]; rfl
    have h5 : aeval X.x ((trdeg_of_independent_coordinate_polynomials X φ).map (γ : base_field →+* base_field)) = aeval X.x (trdeg_of_independent_coordinate_polynomials X φ) := by
      rw [← finite_bound_of_radial_contraction_1.derivation_aeval_eq_sum C γ X.x hx, h4, h3]
    have h_loc_5323 := (V.relation_of_nonmembership base_field K X s b hP.branch).1
    exact transcendental_iff_injective.1 h_loc_5323 h5

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
