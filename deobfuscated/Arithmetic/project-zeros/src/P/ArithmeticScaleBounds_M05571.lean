module
public import P.LargeScaleUniformEstimate_M53687
public import P.ValuationMatrixSqLeLogCard_M35476
public import P.SevenLeScale_M02033
public import P.NonnegOfInvariantApproximation_M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ModularScaleBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem endpoint_weight_estimate {c c' : ℕ} (hcc : c ≤ c') {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (hT : (100 : ℝ) ≤ sc.T)
    (h_mem_2083 : 1 ≤ g.β * sc.T) (hY : 0 ≤ sc.Y) {Pl h_arg_11590 σ : Type} [Fintype σ] {e : endpoint_order_condition Pl h_arg_11590 σ} {st : σ → ℕ → ℝ → ℝ≥0}
    {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (h : PrimeUltrascaleBounds c' sc g e st m l L q₀ N Q H) :
    PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have hme_102 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ pol_110 hcc
  have h_le_8613 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_mem_2083 hcc
  refine { h with eight_le_level := fun α => ?_, hundred_le_Q := fun α => ?_, measure_family := fun α => ?_, mul_weight_bound := fun π => ?_ }
  · have h1 := h.eight_le_level α
    have h2 : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
    nlinarith
  · have h1 := h.hundred_le_Q α
    have h2 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := h.measure_family α
    have h2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg hY _
    nlinarith
  · have h1 := h.mul_weight_bound π
    have hH : 0 ≤ H := le_trans zero_le_one h.one_le_height_3
    have h2 : (0 : ℝ) ≤ (Q (e.lo π) : ℝ) := Nat.cast_nonneg _
    have h3 : H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) ≤ H * (g.β * sc.T) ^ c' * 1 * Q (e.lo π) := by gcongr
    linarith

theorem ari_101 {c : ℕ} (hc : 1 ≤ c) {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (hR : FiniteMeasureScaleBounds c sc g) {σ' : ℝ≥0}
    (hσ1 : 1 ≤ σ') {Θ : ℝ} (h_mem_2083 : Real.log (g.β * sc.T) ≤ Θ) (h_loc_24771 : sc.n * Real.log sc.Y ≤ Θ)
    (hΛ : ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ) :
    (100 : ℝ) ≤ sc.T ∧ 1 ≤ g.β * sc.T ∧ 0 ≤ sc.Y ∧ 2 ≤ Θ ∧ (sc.n : ℝ) ≤ Θ ∧
      ∀ c' : ℕ, c' ≤ c → ((σ' : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ := by
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_loc_22210
  have hβ : sc.T ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hR.2.2.2.1
    have h2 : sc.T ≤ sc.T ^ c := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 hc
    linarith
  have h_loc_8098 : 100 * 100 ≤ g.β * sc.T := by nlinarith
  refine ⟨h_loc_22210, by linarith, ?_, ?_, ?_, ?_⟩
  · have h1 : (g.β * sc.T) ^ c ≤ sc.lo := hR.2.2.2.2.1
    have h2 : sc.lo ≤ sc.Y := sc.lower_scale_le_height
    have h3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := by positivity
    linarith
  · have h1 : (2 : ℝ) ≤ Real.log (g.β * sc.T) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp 2 ≤ 10000 := by
        have h0 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      linarith
    linarith
  · have h1 : (1 : ℝ) ≤ Real.log sc.Y := sc.one_le_log_scale_1
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith
  · intro c' hc'
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G * sc.T := by
      have ha : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
      have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := le_trans pol_110 sc.cubic_splitting_bound
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha continuous_matrix_eq) pol_110
    exact le_trans (pow_le_pow_right₀ h1 hc') hΛ

theorem nat_mul_pow_le_pow {K a c : ℕ} (hc : a + K ≤ c) {Θ : ℝ} (hΘ : 2 ≤ Θ) : (K : ℝ) * Θ ^ a ≤ Θ ^ c := by
  have hcs : c = a + (c - a) := by omega
  rw [hcs, pow_add, mul_comm (Θ ^ a)]
  have h1 : (K : ℝ) ≤ Θ ^ (c - a) := by
    have h2 : (K : ℝ) ≤ 2 ^ (c - a) := by
      have h3 : K < 2 ^ K := Nat.lt_two_pow_self
      have h4 : 2 ^ K ≤ 2 ^ (c - a) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (le_of_lt (lt_of_lt_of_le h3 h4))
    exact le_trans h2 (pow_le_pow_left₀ (by norm_num) hΘ _)
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) _)

theorem local_test_square_lower_bound (w : com_125.FlatUltrafilterModel) (f C : w.A.M.F) {a : ℝ} (ha : 0 ≤ a) :
    2 * a * matrix_family_bilinear_form f C - a ^ 2 * isi_100 C ^ 2 ≤ isi_100 f ^ 2 := by
  have h1 : matrix_family_bilinear_form f C ≤ isi_100 f * isi_100 C := le_trans (le_abs_self _) (abs_bilinear_form_le_1 f C)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * a)
  nlinarith [sq_nonneg (isi_100 f - a * isi_100 C)]

theorem siz_101 (w : com_125.FlatUltrafilterModel) (x y : w.A.M.F) : isi_100 x ≤ isi_100 y + dist x y := by
  have h1 := dist_sq_eq_symm_integral x y
  have h2 := (abs_le.1 (abs_bilinear_form_le_1 x y)).2
  have h3 := dist_nonneg (x := x) (y := y)
  have h4 := matrix_norm_nonneg x
  have h5 := matrix_norm_nonneg y
  nlinarith [sq_nonneg (isi_100 x - isi_100 y - dist x y), sq_nonneg (isi_100 x - isi_100 y + dist x y)]

theorem log_card_box_le_sq {σ : Type} [Fintype σ] [DecidableEq σ] (N : σ → ℕ) [∀ α, NeZero (N α)] {Θ : ℝ}
    (hN : ∀ α, Real.log (N α) ≤ Θ) : Real.log (Fintype.card (ScaledFiltrationCompatibility.Box N)) ≤ Fintype.card σ * Θ := by
  have hc : (Fintype.card (ScaledFiltrationCompatibility.Box N) : ℝ) = ∏ α, (N α : ℝ) := by
    simp [ScaledFiltrationCompatibility.Box, Fintype.card_pi, ZMod.card]
  rw [hc, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]
  calc ∑ α, Real.log (N α) ≤ ∑ _α : σ, Θ := Finset.sum_le_sum fun α _ => hN α
    _ = Fintype.card σ * Θ := by simp

end ExtendedRiemannHypothesis_1.BlockNormalForm.ModularScaleBounds
