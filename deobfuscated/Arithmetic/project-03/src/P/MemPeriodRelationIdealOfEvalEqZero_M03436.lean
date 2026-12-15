module
public import P.PolynomialTraceCondition_M63598

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

def homogeneous_equations_characterize_image_rays : Prop :=
  ∀ g N : ℕ, 0 < N → 2 ∣ N → ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ y : Der_100 g N → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (Der_100 g N) ℂ, G.IsHomogeneous k →
        (∀ z, eval (theta_coordinates N τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • theta_coordinates N τ z

theorem mem_period_relation_ideal_of_eval_eq_zero {g M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {G : MvPolynomial (Der_100 g M) ℂ}
    (hG : ∀ z, eval (theta_coordinates M τ z) G = 0) :
    G ∈ period_relation_ideal ℂ (RingHom.id ℂ) τ M := by
  rw [period_relation_ideal, RingHom.mem_ker]
  funext z
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
    (fun c z => the_102 M τ z c) G
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) = RingHom.id ℂ := by
    ext; rfl
  rw [hc] at h
  simpa [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval, theta_coordinates, Function.comp_def] using
    h.trans (hG z)

theorem analytic_condition_of_polynomial_relation (h_loc_2340 : homogeneous_equations_characterize_image_rays) : theta_values_up_to_scalar := by
  intro g
  refine ⟨2, two_pos, fun M hM hdvd τ hτ p hp hrel => ?_⟩
  obtain ⟨k, -, hk⟩ := h_loc_2340 g M hM hdvd
  obtain ⟨z, κ, hz⟩ := hk τ hτ p hp fun G _ hG =>
    hrel G (mem_period_relation_ideal_of_eval_eq_zero hG)
  refine ⟨z, κ, ?_, fun c => ?_⟩
  · rintro rfl
    exact hp (by simpa using hz)
  · simpa [theta_coordinates] using congrFun hz c

end w_arith.AbelianHeights_1
