module
public import P.NumberFieldDifferentialCondition_M52630

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ} {L : Type} [Field L]

private theorem function_relation_iff_pointwise (j : L →+* ℂ)
    (f : Der_100 g M → (Fin g → ℂ) → ℂ) (P : MvPolynomial (Der_100 g M) L) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp j) f P = 0 ↔
      ∀ z, eval (fun c => f c z) (P.map j) = 0 := by
  rw [funext_iff]
  refine forall_congr' fun z => ?_
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp j) f P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp j) = j := RingHom.ext fun _ => rfl
  rw [h3] at h2
  rw [MvPolynomial.eval_map]
  exact Iff.of_eq (congrArg (· = 0) h2)

theorem differential_height_condition_holds_1 : theta_value_scalar_transport := by
  intro g M L _ i s φ τ τ' σ ε hφ hrel
  have is_unit_of_matrix_base_change : ((φ : ℂ →+* ℂ)).comp i = s := RingHom.ext hφ
  refine ⟨?_, ?_⟩
  · ext P
    simp only [period_relation_ideal, twisted_theta_relation_ideal, RingHom.mem_ker]
    rw [function_relation_iff_pointwise, function_relation_iff_pointwise, hrel, MvPolynomial.map_map,
      is_unit_of_matrix_base_change]
    rfl
  · intro y infinite_place_bounds_1 κ₁ h0 h1
    funext c
    have hc := congrFun h1 c
    rw [h0] at hc
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, hφ] at hc ⊢
    rw [hc]
    ring

end w_arith.AbelianHeights_1
