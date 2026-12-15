import P.SqLeOfPowMulLe_M00370
import P.EqOfCofiniteEvalEq_M35663
import P.FinrankSpanAevalLe_M48703

noncomputable section

open Set Filter Topology Polynomial
open scoped LaurentSeries ENNReal

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
open Genus_1 ArithmeticProducts

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ a : A} {b : Fin k → A} {D : ℂ[X]}

theorem exists_pole_lower_bound {P D : ℂ[X]} (hD : D ≠ 0) (h : ¬D ∣ P) :
    ∃ β : ℂ, ∃ c > (0 : ℝ), ∀ᶠ T in 𝓝[≠] β, c ≤ ‖(T - β) * (P.eval T / D.eval T)‖ := by
  classical
  obtain ⟨P', D', hP, hD', hc⟩ := extract_gcd P D
  set g := gcd P D
  have h_loc_8654 : D' ≠ 0 := fun h₀ => hD (by rw [hD', h₀, mul_zero])
  have hu : ¬IsUnit D' := fun hu => h (by rw [hD', hP]; exact mul_dvd_mul_left _ hu.dvd)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root D' fun h₀ => hu (isUnit_iff_degree_eq_zero.2 h₀)
  obtain ⟨E, hE⟩ := dvd_iff_isRoot.2 hβ
  have h_le_4358 : 0 < ‖P'.eval β‖ := norm_pos_iff.2 fun h₀ =>
    not_isUnit_X_sub_C β (isUnit_of_dvd_unit (dvd_gcd (dvd_iff_isRoot.2 h₀) ⟨E, hE⟩) hc)
  refine ⟨β, ‖P'.eval β‖ / 2 / (‖E.eval β‖ + 1), by positivity, ?_⟩
  have h₁ : ∀ᶠ T in 𝓝 β, ‖P'.eval β‖ / 2 < ‖P'.eval T‖ :=
    P'.continuous.norm.continuousAt.eventually (lt_mem_nhds (half_lt_self h_le_4358))
  have h₂ : ∀ᶠ T in 𝓝 β, ‖E.eval T‖ < ‖E.eval β‖ + 1 :=
    E.continuous.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  have h₃ : ∀ᶠ T in cofinite, D.eval T ≠ 0 := D.eventually_eval_ne_zero_cofinite hD
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds, h₂.filter_mono nhdsWithin_le_nhds,
    h₃.filter_mono (nhdsNE_le_cofinite β)] with T h₁ h₂ h₃
  rw [hP, hD', hE] at *
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_ne_zero_iff] at h₃ ⊢
  obtain ⟨h₄, h₅, h₆⟩ := h₃
  rw [show (T - β) * (g.eval T * P'.eval T / (g.eval T * ((T - β) * E.eval T))) = P'.eval T / E.eval T by field_simp,
    norm_div]
  exact div_le_div₀ (norm_nonneg _) h₁.le (norm_pos_iff.2 h₆) h₂.le

theorem exists_product_eq_denominator_mul (hb : Dua_100 φ b) (hk : 0 < k) (exi_115 : ∀ᶠ T in cofinite, (homogeneous_system_of_integral_extension φ T).ncard = k)
    (hD : D ≠ 0) (h : lattice_weight_sum φ a D < ⊤) (y : A) :
    ∃ Q : ℂ[X], ∀ᶠ T in cofinite, ∑ᶠ x ∈ homogeneous_system_of_integral_extension φ T, x y * x a = D.eval T * Q.eval T := by
  obtain ⟨N, hN⟩ := hb.projective_matrix_descent fun l => y * a * b l
  have trace_bound_of_entry_bounds : ∀ T, (homogeneous_system_of_integral_extension φ T).ncard = k → ∑ᶠ x ∈ homogeneous_system_of_integral_extension φ T, x y * x a = N.trace.eval T := fun T hT => by
    simpa only [map_mul] using fiber_sum_eq_trace hk hT (hb.relation_pairing_ne_zero hk hT) hN
  by_cases hd : D ∣ N.trace
  · obtain ⟨Q, hQ⟩ := hd
    exact ⟨Q, exi_115.mono fun T hT => by rw [trace_bound_of_entry_bounds T hT, hQ, eval_mul]⟩
  obtain ⟨β, c, hc, hβ⟩ := exists_pole_lower_bound hD hd
  obtain ⟨C, n, hC, hy⟩ := hb.finrank_span_aeval_le y
  set M := C * (1 + ‖β‖ ^ 2) ^ n + 1
  have hM : 0 < M := by positivity
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h₁ : ∀ᶠ T in 𝓝 β, C * (1 + ‖T‖ ^ 2) ^ n < M :=
    (by fun_prop : Continuous fun T : ℂ => C * (1 + ‖T‖ ^ 2) ^ n).continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  refine absurd (weight_sum_top_of_pole (β := β) (c := c / (k * M)) (by positivity) ?_) h.ne
  filter_upwards [hβ, h₁.filter_mono nhdsWithin_le_nhds, exi_115.filter_mono (nhdsNE_le_cofinite β)] with T h₂ h₃ hT
  obtain ⟨w, hw, hr⟩ := exists_injective_homogeneous_enumeration hk hT
  have hmem : ∀ i, w i ∈ homogeneous_system_of_integral_extension φ T := fun i => hr ▸ mem_range_self i
  rw [← trace_bound_of_entry_bounds T hT, ← hr, finsum_mem_range hw, finsum_eq_sum_of_fintype, Finset.sum_div, Finset.mul_sum] at h₂
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (f := fun _ : Fin k => c / k)
    (g := fun i => M * ‖(T - β) * (w i a / D.eval T)‖) (by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hk'.ne']
      refine h₂.trans (norm_sum_le_of_le _ fun i _ => ?_)
      rw [mul_div_assoc, mul_left_comm, norm_mul]
      refine mul_le_mul_of_nonneg_right ((hy _).trans ?_) (norm_nonneg _)
      rw [show w i φ = T from hmem i]
      exact h₃.le)
  exact ⟨w i, hmem i, by rwa [← div_div, div_le_iff₀' hM]⟩

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
