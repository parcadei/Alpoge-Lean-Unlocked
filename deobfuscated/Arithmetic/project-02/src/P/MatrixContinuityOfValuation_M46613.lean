import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

theorem matrix_continuity_of_valuation : matrix_family_continuity_condition := by
  intro L K L' K' _ _ _ _ _ _ φ p t t' c y c' y' hφ h
  classical
  have hinj := (algebraMap L' K').injective
  choose h_loc_18120 h_loc_4232 using hφ
  let ψ : L →+* L' :=
    { toFun := h_loc_18120
      map_one' := hinj (by rw [h_loc_4232]; simp)
      map_mul' := fun a b => hinj (by rw [map_mul, h_loc_4232, h_loc_4232, h_loc_4232]; simp)
      map_zero' := hinj (by rw [h_loc_4232]; simp)
      map_add' := fun a b => hinj (by rw [map_add, h_loc_4232, h_loc_4232, h_loc_4232]; simp) }
  let _ : Algebra L L' := ψ.toAlgebra
  let _ : Algebra K K' := φ.toAlgebra
  let _ : Algebra L K' := (φ.comp (algebraMap L K)).toAlgebra
  have _ : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq (fun a => (h_loc_4232 a).symm)
  have _ : SMulCommClass L' K K' := ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩
  let M := KaehlerDifferential.map L L' K K'
  let G : Ω[K⁄L] [⋀^Fin p]→ₗ[K] ⋀[K']^p Ω[K'⁄L'] :=
    { ((exteriorPower.ιMulti K' p).toMultilinearMap.restrictScalars K).compLinearMap
        (fun _ => M) with
      map_eq_zero_of_eq' := fun v i j wed_100 hij =>
        (exteriorPower.ιMulti K' p).map_eq_zero_of_eq (fun k => M (v k)) (by simp [wed_100]) hij }
  let F := exteriorPower.alternatingMapLinearEquiv G
  have key : ∀ (d : K) (z : Fin p → K),
      F (d • V.SchemeSetting_1.wedgeD_1 L p z) = φ d • V.SchemeSetting_1.wedgeD_1 L' p (φ ∘ z) := by
    intro d z
    rw [map_smul]
    simp only [V.SchemeSetting_1.wedgeD_1, F, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    rw [← algebraMap_smul K']
    refine congrArg (algebraMap K K' d • ·) ?_
    show exteriorPower.ιMulti K' p (fun i => M (KaehlerDifferential.D L K (z i))) = _
    congr 1
    funext i
    exact KaehlerDifferential.map_D L L' K K' (z i)
  have hF : ∀ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K),
      F (gram_form_eq_quadratic_of_sum L c y) = gram_form_eq_quadratic_of_sum L' (φ ∘ c) (fun a => φ ∘ y a) := by
    intro t c y
    simp only [gram_form_eq_quadratic_of_sum, map_sum, key]
    rfl
  rw [← hF, ← hF, h]

end w_arith.uniform_bombieri_lang
