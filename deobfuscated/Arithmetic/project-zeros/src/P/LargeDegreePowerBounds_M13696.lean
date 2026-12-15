module

public import P.RationalBoxApproximation_M51188
public import P.DetOneFamilyEstimate_M26220
public import P.LocusMeasureMono_M58155
import P.IndependentShiftEstimate_M23879

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.PrimeConfiguration

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem uniformization_row_sum {q : σ → ℕ} [∀ α, NeZero (q α)] {X : characteristic_locus → Box q} (hX : siegel_uniformization_1 X) (α : σ) :
    siegel_uniformization_1 fun o => X o α := by
  exact ((Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := fun β o => X o β)).mp hX).1 α

theorem not_torus_realization_lower (e : endpoint_order_condition Unit Empty σ) : ¬ e.torus_realization_condition (e.lo ()) := by
  rintro ⟨π, h⟩
  simp [endpoint_order_condition.up, endpoint_order_condition.lo] at h

theorem eq_upper_or_lower_endpoint (e : endpoint_order_condition Unit Empty σ) (α : σ) : α = e.up () ∨ α = e.lo () := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨⟨⟩, i⟩ | x
  · fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact x.elim

theorem two_endpoint_trace_bound (e : endpoint_order_condition Unit Empty σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : characteristic_locus → Box q}
    (hX : siegel_uniformization_1 X) : siegel_uniformization_1 (exi_114 (fun o => X o (e.up ())) (fun o => X o (e.lo ()))) := by
  have eva_108 : e.up () ≠ e.lo () := fun h => not_torus_realization_lower e ⟨(), h⟩
  have hbij : Function.Bijective fun b : Box q => (b (e.up ()), b (e.lo ())) := by
    constructor
    · intro b b' h
      simp only [Prod.mk.injEq] at h
      funext α
      rcases eq_upper_or_lower_endpoint e α with rfl | rfl
      · exact h.1
      · exact h.2
    · rintro ⟨x, y⟩
      refine ⟨Function.update (Function.update (0 : Box q) (e.up ()) x) (e.lo ()) y, ?_⟩
      simp [Function.update_of_ne eva_108]
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv hX (Equiv.ofBijective _ hbij)

theorem weighted_product_prime_estimate (e : endpoint_order_condition Unit Empty σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {sc : RationalUltrascale}
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (q α) (st α)) (s : ℤ) (X : characteristic_locus → Box q) :
    (exi_108 (e.finite_polynomial_system_estimate s) (e.prime_system_estimate s) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)).Y X =
      (J (e.up ())).Y (fun o => e.finite_polynomial_system_estimate s (X o) (e.up ())) ⊞₂ (J (e.lo ())).Y (fun o => X o (e.lo ())) := by
  have hlo : (fun o => e.finite_polynomial_system_estimate s (X o) (e.lo ())) = fun o => X o (e.lo ()) :=
    funext fun o => endpoint_order_condition.box_update_apply_of_inactive e s (X o) (e.lo ()) (not_torus_realization_lower e)
  show (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => e.finite_polynomial_system_estimate s (X o)) = _
  rw [coordinatewise_pair_eq e]
  exact congrArg (_ ⊞₂ ·) (congrArg (J (e.lo ())).Y hlo)

theorem exists_prime_uniformization_events (e : endpoint_order_condition Unit Empty σ) {sc : RationalUltrascale} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (q α) (st α)) {X : characteristic_locus → Box q} (hX : siegel_uniformization_1 X)
    {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E₁ E₂ : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (exi_114 E₁ E₂) ∧
      thi_100 (fun o => E₁ o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound fun o => X o (e.up ())) o) ≤ sc.τ ∧
      thi_100 (fun o => E₂ o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound fun o => X o (e.lo ())) o) ≤ sc.τ := by
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
  have h_mem_1963 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_loc_19448 _
  have h_ne_zero_1186 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  have hq : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (q α) ≤ sc.τ := by
    intro α
    have tan_101 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [div_le_iff₀ tan_101]
    push_cast
    linarith only [h_mem_1963, h_ne_zero_1186, (J α).hat]
  obtain ⟨E₁, E₂, hE, h₁, h₂, -⟩ := uniformization_nonzero_frame (two_endpoint_trace_bound e hX) ((P : ℕ) ^ sc.n)
  exact ⟨E₁, E₂, hE, h₁.trans (hq _), h₂.trans (hq _)⟩

theorem ultrascale_error_bounds {T : ℝ} (hT : 100 ≤ T) : 30 / T ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have adj_101 : 0 < T := by linarith
  have h_loc_3903 : Real.log 100 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have h4 : 4 * Real.log 30 ≤ 3 * Real.log 100 := by
    have h1 : Real.log ((30 : ℝ) ^ 4) ≤ Real.log ((100 : ℝ) ^ 3) :=
      Real.log_le_log (by norm_num) (by norm_num)
    simpa [Real.log_pow] using h1
  have h_le_5037 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have e1 : 30 / T = Real.exp (Real.log 30 - Real.log T) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log adj_101]
  have e2 : ((1 / 3 : ℝ)) ^ 5 = 1 / 243 := by norm_num
  rw [e1, Real.rpow_def_of_pos adj_101, e2]
  apply Real.exp_le_exp.2
  linarith

theorem large_degree_power_bounds {T G t Λ : ℝ} (hT : 100 ≤ T) (hle_120 : T ≤ G) (ht : 1 ≤ t) (hΛ : (t * G * T) ^ 1000 ≤ Λ) :
    (G * T ^ 2) ^ 10 ≤ Λ ∧
    (t * ((G + G + 1 / (G * T ^ 2)) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log (G * T ^ 2)) + 1) * T) ^ 100 ≤ Λ ∧
    ((t * ((G + G + 1 / (G * T ^ 2)) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log (G * T ^ 2)) + 1) * T) ^ 10 +
        (G + G + 10 ^ 4 * (G + G + 1) * Real.log (G * T ^ 2)) + 2000 * (3 * G) * (2 * (3 * G) / (1 / T))) /
      ((8 * (3 * G) * T ^ 2)⁻¹ * Λ) ≤ 1 / 4 ∧
    T ^ 6 ≤ Λ / 100 := by
  have hG : 100 ≤ G := hT.trans hle_120
  have adj_101 : 0 ≤ T := by linarith
  have hne_106 : 0 ≤ G := by linarith
  have exc_101 : 0 ≤ t := by linarith
  have htT : 1 ≤ t * T := by nlinarith
  have h_le_4013 : 1 ≤ t * G := by nlinarith
  have h_ne_zero_1114 : G ≤ t * G * T := by
    calc G = G * 1 := by ring
      _ ≤ G * (t * T) := mul_le_mul_of_nonneg_left htT hne_106
      _ = t * G * T := by ring
  have h_loc_8028 : T ≤ t * G * T := by
    calc T = T * 1 := by ring
      _ ≤ T * (t * G) := mul_le_mul_of_nonneg_left h_le_4013 adj_101
      _ = t * G * T := by ring
  have h_le_4008 : t * T ≤ t * G * T := by
    calc t * T = t * T * 1 := by ring
      _ ≤ t * T * G := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = t * G * T := by ring
  have h_loc_5913 : 100 * 100 ≤ G * T := mul_le_mul hG hT (by norm_num) hne_106
  have h_le_8616 : G * T ≤ t * G * T := by
    calc G * T = G * T * 1 := by ring
      _ ≤ G * T * t := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = t * G * T := by ring
  have h_le_6945 : G * T ^ 2 ≤ (t * G * T) ^ 2 := by
    have e : G * T ^ 2 = (G * T) * T := by ring
    rw [e, sq]
    exact mul_le_mul h_le_8616 h_loc_8028 adj_101 (by positivity)
  have h_lt_1187 : 0 < G * T ^ 2 := by positivity
  have h_le_3274 : 1 ≤ G * T ^ 2 := by nlinarith
  have hK : 2000 * (3 * G) * (2 * (3 * G) / (1 / T)) = 36000 * (G * (G * T)) := by
    have h_loc_8855 : T ≠ 0 := by positivity
    field_simp
    ring
  have hK1 : G * (G * T) ≤ (t * G * T) ^ 2 := by
    rw [sq]; exact mul_le_mul h_ne_zero_1114 h_le_8616 (by positivity) (by positivity)
  have hc0 : 0 < 8 * (3 * G) * T ^ 2 := by positivity
  have hcx : 8 * (3 * G) * T ^ 2 ≤ 24 * (t * G * T) ^ 2 := by nlinarith
  have hinv : 1 / (G * T ^ 2) ≤ 1 := by rw [div_le_iff₀ h_lt_1187]; linarith
  have h_loc_2861 : 0 ≤ 1 / (G * T ^ 2) := by positivity
  have h_lt_325 : 0 ≤ Real.log (G * T ^ 2) := Real.log_nonneg h_le_3274
  have h_le_2899 : Real.log (G * T ^ 2) ≤ (t * G * T) ^ 2 := by
    have := Real.log_le_sub_one_of_pos h_lt_1187
    linarith
  rw [hK]
  generalize Real.log (G * T ^ 2) = L at h_lt_325 h_le_2899 ⊢
  generalize 1 / (G * T ^ 2) = I at hinv h_loc_2861 ⊢
  generalize 8 * (3 * G) * T ^ 2 = c at hc0 hcx ⊢
  generalize t * G * T = x at h_ne_zero_1114 h_loc_8028 h_le_4008 h_le_8616 h_le_6945 hK1 hcx h_le_2899 hΛ ⊢
  have hx : 10000 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hlo_148 : ∀ {a b : ℕ}, a ≤ b → x ^ a ≤ x ^ b := fun h => pow_le_pow_right₀ hx1 h
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_le_4468 : x ≤ x ^ 4 := by simpa using hlo_148 (a := 1) (b := 4) (by norm_num)
  have height_bound_prod : (10 : ℝ) ^ 4 * (G + G + 1) * L ≤ x * (3 * x) * x ^ 2 :=
    mul_le_mul (mul_le_mul (by linarith [show (10 : ℝ) ^ 4 = 10000 by norm_num]) (by linarith)
      (by positivity) hx0) h_le_2899 h_lt_325 (by positivity)
  have hB0 : 0 ≤ G + G + 10 ^ 4 * (G + G + 1) * L := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 4) (by linarith : (0 : ℝ) ≤ G + G + 1)) h_lt_325
    linarith
  have h_loc_11024 : G + G + 10 ^ 4 * (G + G + 1) * L ≤ 5 * x ^ 4 := by
    have e : x * (3 * x) * x ^ 2 = 3 * x ^ 4 := by ring
    linarith
  generalize G + G + 10 ^ 4 * (G + G + 1) * L = B at hB0 h_loc_11024 ⊢
  have hS0 : 0 ≤ G + G + I + B + 1 := by linarith
  have h_le_2334 : G + G + I + B + 1 ≤ 9 * x ^ 4 := by linarith
  have first_period_eq : 0 ≤ t * (G + G + I + B + 1) * T := by positivity
  have h_le_69 : t * (G + G + I + B + 1) * T ≤ x ^ 6 := by
    calc t * (G + G + I + B + 1) * T = (G + G + I + B + 1) * (t * T) := by ring
      _ ≤ (9 * x ^ 4) * x := mul_le_mul h_le_2334 h_le_4008 (by positivity) (by positivity)
      _ = 9 * x ^ 5 := by ring
      _ ≤ x * x ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = x ^ 6 := by ring
  generalize t * (G + G + I + B + 1) * T = M at first_period_eq h_le_69 ⊢
  have hK2 : 36000 * (G * (G * T)) ≤ 4 * x ^ 4 := by
    have hx2 : 10000 ≤ x ^ 2 := by nlinarith
    have e : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ x ^ 2 - 9000)]
  generalize 36000 * (G * (G * T)) = K at hK2 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (G * T ^ 2) ^ 10 ≤ (x ^ 2) ^ 10 := pow_le_pow_left₀ h_lt_1187.le h_le_6945 10
      _ = x ^ 20 := by ring
      _ ≤ x ^ 1000 := hlo_148 (by norm_num)
      _ ≤ Λ := hΛ
  · calc M ^ 100 ≤ (x ^ 6) ^ 100 := pow_le_pow_left₀ first_period_eq h_le_69 100
      _ = x ^ 600 := by ring
      _ ≤ x ^ 1000 := hlo_148 (by norm_num)
      _ ≤ Λ := hΛ
  · have h_le_6607 : M ^ 10 ≤ x ^ 60 := by
      calc M ^ 10 ≤ (x ^ 6) ^ 10 := pow_le_pow_left₀ first_period_eq h_le_69 10
        _ = x ^ 60 := by ring
    have h_loc_102 : 9 * x ^ 4 ≤ x ^ 60 := by
      calc 9 * x ^ 4 ≤ x * x ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = x ^ 5 := by ring
        _ ≤ x ^ 60 := hlo_148 (by norm_num)
    have hN : M ^ 10 + B + K ≤ 2 * x ^ 60 := by linarith
    have key : 4 * (M ^ 10 + B + K) * c ≤ Λ := by
      calc 4 * (M ^ 10 + B + K) * c ≤ 4 * (2 * x ^ 60) * (24 * x ^ 2) :=
            mul_le_mul (by linarith) hcx hc0.le (by positivity)
        _ = 192 * x ^ 62 := by ring
        _ ≤ x * x ^ 62 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = x ^ 63 := by ring
        _ ≤ x ^ 1000 := hlo_148 (by norm_num)
        _ ≤ Λ := hΛ
    rw [div_le_iff₀ (mul_pos (inv_pos.2 hc0) h_le_3902)]
    calc M ^ 10 + B + K = 1 / 4 * (c⁻¹ * (4 * (M ^ 10 + B + K) * c)) := by
          rw [mul_comm (4 * (M ^ 10 + B + K)) c, ← mul_assoc c⁻¹ c, inv_mul_cancel₀ hc0.ne', one_mul]; ring
      _ ≤ 1 / 4 * (c⁻¹ * Λ) := by gcongr
  · rw [le_div_iff₀ (by norm_num)]
    calc T ^ 6 * 100 ≤ x ^ 6 * x := mul_le_mul (pow_le_pow_left₀ adj_101 h_loc_8028 6) (by linarith) (by norm_num) (by positivity)
      _ = x ^ 7 := by ring
      _ ≤ x ^ 1000 := hlo_148 (by norm_num)
      _ ≤ Λ := hΛ

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.PrimeConfiguration
