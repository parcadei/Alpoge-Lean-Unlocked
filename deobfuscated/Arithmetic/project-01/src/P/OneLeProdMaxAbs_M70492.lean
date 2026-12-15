import P.ReducedPeriodMatrix_M04187

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open NumberField Module w_arith.V.CoprimeSumHypotheses
open AbcStatement_1 (ht)
open Fintype (card)

namespace is_integral_over_integers

theorem integral_monomial_bound {γ σ E : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [CharZero E]
    {s r r' : ℕ} (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) {c : γ → E} {t : Fin s → E} {ϑ : E} {z : Fin r' → γ → E} {D : ℕ}
    (hD : 0 < D) (h : 𝒮.IntegralSubsetMonomials c t ϑ z) : 𝒮.IntegralSubsetMonomials c t ϑ fun b k => (D : E) * z b k := by
  intro v
  obtain ⟨y, y', wed_100⟩ := h v
  have hD' : (D : E) ≠ 0 := by exact_mod_cast hD.ne'
  refine ⟨y, fun b => y' b / D, fun i => ?_⟩
  have hsum : (∑ b, (y' b / D) • fun k => (D : E) * z b k) = ∑ b, y' b • z b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    funext k
    show y' b / D * (D * z b k) = y' b * z b k
    field_simp
  rw [hsum]
  exact wed_100 i

theorem integral_exp_zero {E : Type} [Field E] (b : ℝ) : field_element_bound_1 b (0 : E) :=
  ⟨isIntegral_zero, fun τ => by simpa using (Real.exp_pos b).le⟩

theorem monic_system_estimate {F γ σ : Type} [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
    {s r : ℕ} {𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {c : γ → F} {t : Fin s → F}
    {ϑ : F} {z : γ → F} {Λ Λ' : ℝ} (h : polynomial_system_parameter_condition 𝒮 ρ c t ϑ z Λ) (hΛ : Λ ≤ Λ') :
    polynomial_system_parameter_condition 𝒮 ρ c t ϑ z Λ' :=
  ⟨h.1, fun I v hI wed_100 l => ⟨(h.2 I v hI wed_100 l).1,
    fun w hw => ((h.2 I v hI wed_100 l).2 w hw).trans (Real.exp_le_exp.2 hΛ)⟩⟩

theorem siegel_generator_growth_bound (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (2 * (N : ℝ) + 1) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) ^ 5 * h := by
  have hb : 0 ≤ ((N : ℝ) + 2) ^ 4 * h := by positivity
  have hN : (2 * (N : ℝ) + 1) ≤ 3 * (N + 2) := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  calc (2 * (N : ℝ) + 1) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) * ((N + 2) ^ 4 * h) :=
        mul_le_mul_of_nonneg_right hN hb
    _ = 3 * (N + 2) ^ 5 * h := by ring

theorem mul_quartic_le_quintic (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (3 * (N : ℝ) + 3) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) ^ 5 * h := by
  have hb : 0 ≤ ((N : ℝ) + 2) ^ 4 * h := by positivity
  have hN : (3 * (N : ℝ) + 3) ≤ 3 * (N + 2) := by linarith
  calc (3 * (N : ℝ) + 3) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) * ((N + 2) ^ 4 * h) :=
        mul_le_mul_of_nonneg_right hN hb
    _ = 3 * (N + 2) ^ 5 * h := by ring

theorem one_le_prod_max_abs_1 (N : ℕ) {h : ℝ} (hh : 1 ≤ h) : 1 ≤ ((N : ℝ) + 2) ^ 4 * h := by
  have h2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2) hh

end is_integral_over_integers

open is_integral_over_integers in
theorem integral_over_integers : is_integral_over_integers := by
  intro h_loc_2886 h_arg_1037 h_arg_4026 γ σ _ _ _ s r N 𝒮 ρ c h hh h_arg_14229
  obtain ⟨E, _, _, n, y, z, q, t₀, h_loc_18741, hW, hE, hy, hn, hyh, hzy, hq⟩ := h_arg_14229
  obtain ⟨D, hD, h_le_6487, hlo_117⟩ := h_loc_2886 E N h y hE hy hh hyh
  have hb := one_le_prod_max_abs_1 N hh
  have log_height_linear_family : (0 : ℝ) ≤ h := by linarith
  obtain ⟨ω, i, z', hz', hlo_136⟩ := h_arg_1037 γ σ E s r N 𝒮 (algebraMap ℚ E ∘ c) (fun i k => (D : E) * z i k) t₀ h_loc_18741
    _ hb hE (fun i k => hlo_117 _ (hzy i k)) (integral_monomial_bound 𝒮 hD hW.2.2.1)
  refine ⟨z', fun p k => ((hz' p).2 k).2.trans (siegel_generator_growth_bound N log_height_linear_family), ⟨E, inferInstance, inferInstance, t₀, h_loc_18741,
    hW.2.1, hlo_136⟩, fun F _ _ t ϑ hreg p => ?_⟩
  have hcoeff : ∀ I l k α, field_element_bound_1 (((N : ℝ) + 2) ^ 4 * h) ((D : E) * (q (i p) I l k).coeff α) := by
    intro I l k α
    rcases Set.mem_insert_iff.1 (hq (i p) I l k α) with h0 | hmem
    · rw [h0, mul_zero]
      exact integral_exp_zero _
    · exact hlo_117 _ hmem
  exact monic_system_estimate (h_arg_4026 F γ σ E s r n N D 𝒮 ρ c z q t₀ h_loc_18741 _ (ω p) (i p) (z' p) t ϑ hW hE hn hb hD h_le_6487
    hcoeff (hz' p).1 (fun k => ((hz' p).2 k).1) hreg) (mul_quartic_le_quintic N log_height_linear_family)

end w_arith.V.number_field_polynomial_2
