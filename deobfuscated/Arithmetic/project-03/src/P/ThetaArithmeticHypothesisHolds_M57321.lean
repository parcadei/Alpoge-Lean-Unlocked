module
public import P.DedekindExtensionCondition_M18511

@[expose] public section

namespace w_arith.AbelianHeights_1

open KaehlerDifferential

private theorem exists_map_exterior_kaehler_differentials {g : ℕ} {L₁ E₁ L₂ E₂ : Type} [Field L₁] [Field E₁]
    [Algebra L₁ E₁] [Field L₂] [Field E₂] [Algebra L₂ E₂] (γ : L₁ ≃+* L₂) (Γ : E₁ ≃+* E₂)
    (hΓ : ∀ a, Γ (algebraMap L₁ E₁ a) = algebraMap L₂ E₂ (γ a)) :
    ∃ f : ⋀[E₁]^g Ω[E₁⁄L₁] → ⋀[E₂]^g Ω[E₂⁄L₂],
      (∀ (a : E₁) x, f (a • x) = Γ a • f x) ∧
      ∀ u : Fin g → E₁, f (exteriorPower.ιMulti E₁ g fun j => D L₁ E₁ (u j)) =
        exteriorPower.ιMulti E₂ g fun j => D L₂ E₂ (Γ (u j)) := by
  let _ : Module E₁ Ω[E₂⁄L₂] := Module.compHom _ (Γ : E₁ →+* E₂)
  let _ : Module L₁ Ω[E₂⁄L₂] := Module.compHom _ ((Γ : E₁ →+* E₂).comp (algebraMap L₁ E₁))
  have : IsScalarTower L₁ E₁ Ω[E₂⁄L₂] := ⟨fun c a ω => by
    change Γ (c • a) • ω = Γ (algebraMap L₁ E₁ c) • Γ a • ω
    rw [Algebra.smul_def, map_mul, mul_smul]⟩
  let d : Derivation L₁ E₁ Ω[E₂⁄L₂] := Derivation.mk'
    { toFun := fun x => D L₂ E₂ (Γ x)
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun c x => by
        change D L₂ E₂ (Γ (c • x)) = Γ (algebraMap L₁ E₁ c) • D L₂ E₂ (Γ x)
        rw [Algebra.smul_def, map_mul, hΓ, ← Algebra.smul_def, Derivation.map_smul,
          algebraMap_smul] }
    (fun a b => by
      change D L₂ E₂ (Γ (a * b)) = Γ a • D L₂ E₂ (Γ b) + Γ b • D L₂ E₂ (Γ a)
      rw [map_mul, Derivation.leibniz])
  let T := d.liftKaehlerDifferential
  have hT : ∀ x, T (D L₁ E₁ x) = D L₂ E₂ (Γ x) := fun x =>
    d.liftKaehlerDifferential_comp_D x
  let _ : Module E₁ (⋀[E₂]^g Ω[E₂⁄L₂]) := Module.compHom _ (Γ : E₁ →+* E₂)
  have hu : ∀ [DecidableEq (Fin g)] (v : Fin g → Ω[E₁⁄L₁]) (i : Fin g) (x : Ω[E₁⁄L₁]),
      (fun j => T (Function.update v i x j)) = Function.update (fun j => T (v j)) i (T x) :=
    fun v i x => funext fun j => Function.apply_update (fun _ => T) v i x j
  let A : Ω[E₁⁄L₁] [⋀^Fin g]→ₗ[E₁] ⋀[E₂]^g Ω[E₂⁄L₂] :=
    { toFun := fun v => exteriorPower.ιMulti E₂ g fun j => T (v j)
      map_update_add' := fun v i x y => by
        rw [hu, hu, hu, map_add, AlternatingMap.map_update_add]
      map_update_smul' := fun v i c x => by
        rw [hu, hu, LinearMap.map_smul]
        exact (exteriorPower.ιMulti E₂ g).map_update_smul _ i (Γ c) _
      map_eq_zero_of_eq' := fun v i j wed_100 hij =>
        (exteriorPower.ιMulti E₂ g).map_eq_zero_of_eq _ (congrArg T wed_100) hij }
  refine ⟨fun x => exteriorPower.alternatingMapLinearEquiv A x, fun a x => ?_, fun u => ?_⟩
  · exact LinearMap.map_smul _ a x
  · simp only [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    change (exteriorPower.ιMulti E₂ g fun j => T (D L₁ E₁ (u j))) = _
    simp only [hT]

theorem theta_arithmetic_hypothesis_holds : theta_arithmetic_hypothesis := by
  intro g L E' _ _ _ γ Γ hΓ m m' n n' e hn hnc hn' h_loc_5992 hm
  obtain ⟨f, aeval_smul_of_homogeneous_2, hι⟩ := exists_map_exterior_kaehler_differentials (g := g) γ Γ hΓ
  have key : ∀ p q : AffineFunctionFieldModel L E' g, (∀ j, (q.coord j : E') = Γ (p.coord j)) →
      (q.coeff : E') = Γ p.coeff → f p.gram_form_eq_quadratic_of_sum = q.gram_form_eq_quadratic_of_sum := by
    intro p q hc hf
    rw [AffineFunctionFieldModel.gram_form_eq_quadratic_of_sum, AffineFunctionFieldModel.gram_form_eq_quadratic_of_sum, aeval_smul_of_homogeneous_2, hι, hf]
    simp only [hc]
  calc n.gram_form_eq_quadratic_of_sum = f m.gram_form_eq_quadratic_of_sum := (key m n hn hnc).symm
    _ = f (e • m'.gram_form_eq_quadratic_of_sum) := by rw [hm]
    _ = Γ e • n'.gram_form_eq_quadratic_of_sum := by rw [aeval_smul_of_homogeneous_2, key m' n' hn' h_loc_5992]

end w_arith.AbelianHeights_1
