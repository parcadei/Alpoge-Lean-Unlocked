import P.WittCoordinateLift_M05499

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

namespace scheme_property_of_intermediate_field

theorem exists_projective_cover_equiv (hS : Scheme.Ari_101) (E K : Type) [Field E] [NumberField E] [Algebra E base_field]
    [Field K] [Algebra base_field K] (C : SmoothCurve_1 E) (j : C.field →+* K) (hj : ScaledFiltrationCompatibility C j)
    (σ : base_field →+* ℂ) :
    ∃ e : SmoothCurve_1.ProjectiveCoordinateCover K σ ≃ SmoothCurve_1.ProjectiveCoordinateCover C.field (σ.comp (algebraMap E base_field)),
      ∀ χ, (e χ).1 = χ.1.comp j := by
  let _ : Algebra C.field K := j.toAlgebra
  let _ : Algebra E K := ((algebraMap base_field K).comp (algebraMap E base_field)).toAlgebra
  have _ : IsScalarTower E base_field K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower E C.field K := IsScalarTower.of_algebraMap_eq fun a => (hj.1 a).symm
  have _ : Algebra.IsAlgebraic ℚ base_field := AlgebraicClosure.isAlgebraic ℚ
  have _ : Algebra.IsAlgebraic E base_field := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  have h_loc_24996 : SmoothCurve_1.IsFunctionField_1 E C.field := (hS.differential_membership_iff E C).1
  obtain ⟨h_loc_12400, -, -⟩ := hS.algebra_condition E C.field base_field K h_loc_24996 inferInstance hj.2
  have _ := h_loc_12400
  let _ : Algebra E ℂ := (σ.comp (algebraMap E base_field)).toAlgebra
  have back : ∀ ψ : SmoothCurve_1.ProjectiveCoordinateCover C.field (σ.comp (algebraMap E base_field)),
      ∃ χ : K →+* ℂ, χ.comp (algebraMap base_field K) = σ ∧ χ.comp j = ψ.1 := by
    intro ψ
    have hc : ∀ a : E, ψ.1 (algebraMap E C.field a) = algebraMap E ℂ a :=
      fun a => congrArg (fun g : E →+* ℂ => g a) ψ.2
    let f : C.field →ₐ[E] ℂ := { ψ.1 with commutes' := hc }
    let g : base_field →ₐ[E] ℂ := { σ with commutes' := fun a => rfl }
    refine ⟨(Algebra.pushoutDesc K f g fun x y => mul_comm _ _).toRingHom, ?_, ?_⟩
    · ext a
      exact Algebra.pushoutDesc_right K f g (fun x y => mul_comm _ _) a
    · ext a
      exact Algebra.pushoutDesc_left K f g (fun x y => mul_comm _ _) a
  have inj : ∀ χ₁ χ₂ : K →+* ℂ, χ₁.comp (algebraMap base_field K) = χ₂.comp (algebraMap base_field K) →
      χ₁.comp j = χ₂.comp j → χ₁ = χ₂ := by
    intro χ₁ χ₂ h₁ h₂
    ext x
    have hx : x ∈ IntermediateField.adjoin base_field (Set.range j) := by
      rw [hj.2]; exact IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact congrArg (fun g : C.field →+* ℂ => g y) h₂
    | algebraMap a => exact congrArg (fun g : base_field →+* ℂ => g a) h₁
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  refine ⟨{ toFun := fun χ => ⟨χ.1.comp j, ?_⟩
            invFun := fun ψ => ⟨(back ψ).choose, (back ψ).choose_spec.1⟩
            left_inv := ?_
            right_inv := ?_ }, fun χ => rfl⟩
  · ext a
    change χ.1 (j (algebraMap E C.field a)) = σ (algebraMap E base_field a)
    rw [hj.1 a]
    exact congrArg (fun g : base_field →+* ℂ => g (algebraMap E base_field a)) χ.2
  · intro χ
    apply Subtype.ext
    exact inj _ _ ((back _).choose_spec.1.trans χ.2.symm) (back _).choose_spec.2
  · intro ψ
    apply Subtype.ext
    exact (back ψ).choose_spec.2

end scheme_property_of_intermediate_field

theorem scheme_property_of_intermediate_field : scheme_local_bound := by
  intro hS E K _ _ _ _ _ _ C j hj σ m φ t
  obtain ⟨e, he⟩ := scheme_property_of_intermediate_field.exists_projective_cover_equiv hS E K C j hj σ
  have key : ∀ T : ℂ,
      (∑' χ : {χ : SmoothCurve_1.ProjectiveCoordinateCover K σ // χ.1 (j t) = T}, ‖χ.1.1 (j φ)‖ₑ ^ (2 / m : ℝ)) =
        ∑' ψ : {ψ : SmoothCurve_1.ProjectiveCoordinateCover C.field (σ.comp (algebraMap E base_field)) // ψ.1 t = T},
          ‖ψ.1.1 φ‖ₑ ^ (2 / m : ℝ) := by
    intro T
    rw [← (e.subtypeEquiv (p := fun χ => χ.1 (j t) = T) (q := fun ψ => ψ.1 t = T)
      fun χ => by rw [he, RingHom.comp_apply]).tsum_eq]
    refine tsum_congr fun χ => ?_
    rw [Equiv.subtypeEquiv_apply, he, RingHom.comp_apply]
  simp only [SmoothCurve_1.embedding_pair_size]
  exact MeasureTheory.lintegral_congr fun T => key T

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
