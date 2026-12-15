module
public import P.AnalyticMatrixBoundTransfer_M01925

public section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory

private theorem analytic_eval_of_analytic {g : ℕ} {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (hf : ∀ c, AnalyticOnNhd ℂ (f c) Set.univ)
    (Q : MvPolynomial σ L) :
    AnalyticOnNhd ℂ (fun z => eval₂ i (fun c => f c z) Q) Set.univ := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using analyticOnNhd_const
  | add p q hp hq =>
    simp only [eval₂_add]
    exact fun z hz => (hp z hz).add (hq z hz)
  | mul_X p n hp =>
    simp only [eval₂_mul, eval₂_X]
    exact fun z hz => (hp z hz).mul (hf n z hz)

private theorem eval_function_ring_apply {g : ℕ} {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (Q : MvPolynomial σ L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f Q z = eval₂ i (fun c => f c z) Q :=
  eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f Q

theorem analytic_number_field_property : analytic_height_condition_1 := by
  intro hAn h_loc_622 g M τ hτ L _ i Q hQ
  have h_analytic_15 := analytic_eval_of_analytic i (fun c z => the_102 M τ z c)
    (fun c => hAn g M τ hτ c) Q
  have eva_108 : ∃ z, eval₂ i (fun c => the_102 M τ z c) Q ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    apply hQ
    rw [period_relation_ideal, RingHom.mem_ker]
    funext z
    rw [eval_function_ring_apply]
    exact hcon z
  have house_zero_2 := h_loc_622 g _ h_analytic_15 eva_108
  rw [ae_iff]
  simpa using house_zero_2

end w_arith.AbelianHeights_1
