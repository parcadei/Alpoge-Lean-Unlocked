module
public import P.UniformModelCondition_M38986

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Filter Topology

private theorem analytic_on_nhd_eval_polynomial {g : ℕ} {ι : Type} (v : ι → (Fin g → ℂ) → ℂ)
    (wed_100 : ∀ c, AnalyticOnNhd ℂ (v c) Set.univ) (P : MvPolynomial ι ℂ) :
    AnalyticOnNhd ℂ
      (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v P)
      Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂Hom_C]
    exact analyticOnNhd_const
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p c hp =>
    rw [map_mul, MvPolynomial.eval₂Hom_X']
    exact hp.mul (wed_100 c)

private theorem polynomial_evaluation_kernel_is_prime {g : ℕ} {ι : Type} (v : ι → (Fin g → ℂ) → ℂ)
    (wed_100 : ∀ c, AnalyticOnNhd ℂ (v c) Set.univ) :
    (RingHom.ker (MvPolynomial.eval₂Hom
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v)).IsPrime := by
  set φ := MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v
  refine (Ideal.isPrime_iff).2 ⟨RingHom.ker_ne_top φ, ?_⟩
  intro P Q hPQ
  rw [RingHom.mem_ker, map_mul] at hPQ
  by_contra eva_108
  rw [not_or, RingHom.mem_ker, RingHom.mem_ker] at eva_108
  obtain ⟨hP, hQ⟩ := eva_108
  obtain ⟨z₁, hz₁⟩ : ∃ z, φ P z ≠ 0 := Function.ne_iff.1 hP
  have h_loc_6647 := analytic_on_nhd_eval_polynomial v wed_100 P
  have h_loc_19459 := analytic_on_nhd_eval_polynomial v wed_100 Q
  have h_loc_19040 : ∀ᶠ z in 𝓝 z₁, φ P z ≠ 0 :=
    (h_loc_6647 z₁ (Set.mem_univ _)).continuousAt.eventually_ne hz₁
  have h_loc_23395 : φ Q =ᶠ[𝓝 z₁] 0 := by
    filter_upwards [h_loc_19040] with z hz
    have h0 : φ P z * φ Q z = 0 := congrFun hPQ z
    exact (mul_eq_zero.1 h0).resolve_left hz
  have szp_100 := h_loc_19459.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z₁) h_loc_23395
  exact hQ (funext fun z => szp_100 (Set.mem_univ z))

theorem number_field_measure_property : number_field_measure_of_matrix_bound := by
  intro hθ g M τ σ ε hτ
  refine polynomial_evaluation_kernel_is_prime _ fun c => ?_
  exact (analyticOnNhd_const.mul (hθ g M τ hτ (σ c)))

end w_arith.AbelianHeights_1
