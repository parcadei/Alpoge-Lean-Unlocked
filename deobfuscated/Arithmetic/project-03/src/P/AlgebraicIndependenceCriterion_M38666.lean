module
public import P.DedekindExtensionCondition_M18511
import Mathlib.FieldTheory.LinearDisjoint

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open scoped TensorProduct

private theorem scalar_extension_hom_compatibility {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E')
    (hsq : φ.comp (algebraMap K E) = (algebraMap L E').comp (algebraMap K L))
    (hli : ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φ ∘ x))
    (nonvanishing_on_closed_ball_of_frequently : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤)
    (γ : L ≃ₐ[K] L) : ∃ Γ : E' ≃+* E', (∀ x, Γ (φ x) = φ x) ∧
      ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a) := by
  let _ : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let φK : E →ₐ[K] E' := { φ with commutes' := fun r => RingHom.congr_fun hsq r }
  let A := φK.fieldRange
  let antilinear_part_eq := Module.Basis.ofVectorSpace K E
  let norm_bound_operator_action : Module.Basis _ K A := antilinear_part_eq.map (AlgEquiv.ofInjectiveField φK).toLinearEquiv
  have hab : ∀ i, A.val (norm_bound_operator_action i) = φ (antilinear_part_eq i) := fun i => rfl
  have coefficient_linear_map_3 : LinearIndependent L (φ ∘ antilinear_part_eq) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have h := hli s.card (antilinear_part_eq ∘ Subtype.val ∘ s.equivFin.symm)
      (antilinear_part_eq.linearIndependent.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
    exact (linearIndependent_equiv s.equivFin.symm).1 h
  have hdis : A.LinearDisjoint L := by
    refine IntermediateField.LinearDisjoint.of_basis_left norm_bound_operator_action ?_
    convert coefficient_linear_map_3 using 1
    exact funext hab
  let AffineLieMorphism := (IsScalarTower.toAlgHom K L E').fieldRange
  have h_finite_79 : FiniteDimensional K AffineLieMorphism :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K L E')).toLinearEquiv.finiteDimensional
  have hlo_125 : A ⊔ AffineLieMorphism = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) :=
      nonvanishing_on_closed_ball_of_frequently ▸ Subfield.mem_top y
    refine (Subfield.closure_le (t := (A ⊔ AffineLieMorphism).toSubfield)).2 ?_ hy
    rintro y (⟨a, rfl⟩ | ⟨x, rfl⟩)
    · exact (le_sup_right : AffineLieMorphism ≤ A ⊔ AffineLieMorphism) ⟨a, rfl⟩
    · exact (le_sup_left : A ≤ A ⊔ AffineLieMorphism) ⟨x, rfl⟩
  have hsup : A.toSubalgebra ⊔ (IsScalarTower.toAlgHom K L E').range = ⊤ := by
    rw [← AlgHom.fieldRange_toSubalgebra, ← IntermediateField.sup_toSubalgebra_of_isAlgebraic_right,
      hlo_125, IntermediateField.top_toSubalgebra]
  let Φ := hdis.mulMapLeftOfSupEqTop hsup
  have hΦ : ∀ (u : A.toSubalgebra) (v : (IsScalarTower.toAlgHom K L E').range),
      Φ (u ⊗ₜ[K] v) = (u : E') * v := fun _ _ => rfl
  let eL := AlgEquiv.ofInjective (IsScalarTower.toAlgHom K L E') (algebraMap L E').injective
  let h_loc_25136 := eL.symm.trans (γ.trans eL)
  let T := Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[K] A) h_loc_25136
  refine ⟨Φ.symm.toRingEquiv.trans (T.toRingEquiv.trans Φ.toRingEquiv), fun x => ?_, fun a => ?_⟩
  · have h1 : Φ.symm (φ x) =
        (⟨φ x, x, rfl⟩ : A) ⊗ₜ[K] (1 : (IsScalarTower.toAlgHom K L E').range) := by
      rw [AlgEquiv.symm_apply_eq, hΦ]
      simp
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, h1]
    simp only [T, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    rw [hΦ]
    simp
  · have h1 : Φ.symm (algebraMap L E' a) = (1 : A) ⊗ₜ[K] eL a := by
      rw [AlgEquiv.symm_apply_eq, hΦ]
      simp only [OneMemClass.coe_one, one_mul]
      rfl
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, h1]
    simp only [T, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    rw [hΦ]
    simp [h_loc_25136, eL]
    rfl


theorem algebraic_independence_criterion : compositum_automorphism_extension := by
  intro K L E E' _ _ _ _ _ _ _ _ φ h γ
  obtain ⟨hsq, hli, nonvanishing_on_closed_ball_of_frequently⟩ := h
  refine scalar_extension_hom_compatibility φ hsq ?_ nonvanishing_on_closed_ball_of_frequently γ
  intro n x hx
  have e1 : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
  have e2 : (algebraMap L E').toAlgebra = ‹Algebra L E'› := Algebra.algebra_ext _ _ fun _ => rfl
  have h := hli n x
  rw [e1, e2] at h
  exact h hx

end w_arith.AbelianHeights_1
