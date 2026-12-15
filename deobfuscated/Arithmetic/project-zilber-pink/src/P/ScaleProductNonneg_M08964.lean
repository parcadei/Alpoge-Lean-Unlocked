module

public import P.PeriodUniformization_M53389
public import P.PrimeWindowTransformEstimate_M76655
public import P.RationalPointDistanceBound_M23593
public import P.GaloisOptionIndexBound_M99251
public import P.ExistsBoundedResidueCoefficients_M90386
public import P.ScaledCoefficientErrorEstimate_M12954
public import P.ArithmeticScaleBounds_M43624
public import P.ExceptionalFiberHeightLeSum_M16567
public import P.NonnegOfInvariantApproximation_M63565
public import P.ResidueParameterEstimate_M71572
public import P.EqZeroOfDerivationRelation_M87397

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
namespace ResidueWeight
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

theorem auxiliary_polynomial_pow_ten_le_lambda {t G e M Λ A K R : ℝ} {c' m : ℕ} (ht : 100 ≤ t) (hG : t ≤ G) (he : 0 < e)
    (lie_bracket_eq_zero_of_ne : e ≤ 1 / t) (hM : t ≤ M) (h_ne_zero_861 : 0 ≤ A) (hA : A ≤ M ^ 2) (hK0 : 0 ≤ K) (hK : K ≤ M ^ 61) (hlo_118 : 0 ≤ R)
    (hR : R ≤ 7 * M ^ 6) (hm : 10 * c' + 670 ≤ m) (h_le_4055 : (G / e) ^ 20 ≤ Λ) (h_le_861 : M ^ (2 * m) ≤ Λ) :
    ((K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100)) ^ 10 ≤ Λ := by
  have hM1 : 1 ≤ M := by linarith
  have hne_106 : 0 ≤ G := by linarith
  have hP : ∀ {a b : ℕ}, a ≤ b → M ^ a ≤ M ^ b := fun h => pow_le_pow_right₀ hM1 h
  have h_loc_10337 : 0 ≤ M ^ (c' + 6) := by positivity
  have h_le_2619 : 1 ≤ M ^ (c' + 6) := one_le_pow₀ hM1
  have hb1 : M ^ 2 ≤ M ^ (c' + 6) := hP (by omega)
  have hb2 : M ^ 6 ≤ M ^ (c' + 6) := hP (by omega)
  have h_mem_2364 : M ^ c' ≤ M ^ (c' + 6) := hP (by omega)
  have height_pair_one : t ^ 2 + 100 ≤ 2 * M ^ 2 := by nlinarith
  have hS : (A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100 ≤ 13 * G * M ^ (c' + 6) := by
    have h1 : A * G ≤ G * M ^ (c' + 6) := by
      have := mul_le_mul_of_nonneg_left (hA.trans hb1) hne_106
      linarith [mul_comm A G]
    have h2 : R ≤ 7 * G * M ^ (c' + 6) := by nlinarith
    have h3 : M ^ c' ≤ G * M ^ (c' + 6) := by nlinarith
    have h4 : t ^ 2 + 100 ≤ 2 * G * M ^ (c' + 6) := by nlinarith
    nlinarith
  have hK2 : K + 2 ≤ 3 * M ^ 61 := by
    have : 1 ≤ M ^ 61 := one_le_pow₀ hM1
    linarith
  have h_le_4095 : 0 ≤ (A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100 := by positivity
  have hX : (K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100) ≤ 39 * G * M ^ (c' + 67) := by
    calc (K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100)
        ≤ (3 * M ^ 61) * (13 * G * M ^ (c' + 6)) := mul_le_mul hK2 hS h_le_4095 (by positivity)
      _ = 39 * G * M ^ (c' + 67) := by ring
  have h_loc_24386 : 0 ≤ (K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100) := by positivity
  have hte : t ≤ 1 / e := by
    rw [le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_left lie_bracket_eq_zero_of_ne (by linarith : (0 : ℝ) ≤ t)
    rw [mul_one_div_cancel (by linarith)] at this
    linarith
  have h_loc_18377 : (39 : ℝ) * G ≤ G / e := by
    rw [div_eq_mul_one_div]
    nlinarith
  have hQ : (39 * G * M ^ (c' + 67)) ^ 10 ≤ (G / e) ^ 10 * M ^ m := by
    calc (39 * G * M ^ (c' + 67)) ^ 10 = (39 * G) ^ 10 * M ^ (10 * c' + 670) := by ring
      _ ≤ (G / e) ^ 10 * M ^ m :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h_loc_18377 10) (hP hm) (by positivity) (by positivity)
  have h_le_3902 : 0 ≤ Λ := le_trans (by positivity) h_le_4055
  have h_le_8163 : (G / e) ^ 10 * M ^ m ≤ Λ := by
    have hsq : ((G / e) ^ 10 * M ^ m) ^ 2 ≤ Λ ^ 2 := by
      calc ((G / e) ^ 10 * M ^ m) ^ 2 = (G / e) ^ 20 * M ^ (2 * m) := by ring
        _ ≤ Λ * Λ := mul_le_mul h_le_4055 h_le_861 (by positivity) h_le_3902
        _ = Λ ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero h_le_3902 hsq
  calc ((K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100)) ^ 10
      ≤ (39 * G * M ^ (c' + 67)) ^ 10 := pow_le_pow_left₀ h_loc_24386 hX 10
    _ ≤ Λ := hQ.trans h_le_8163

theorem combined_error_le_half {t K Λ : ℝ} (ht : 100 ≤ t) (hK0 : 0 ≤ K) (hK : K ≤ t ^ 61) (hΛ : t ^ 187 ≤ Λ) :
    1 / 10 + (K + 1) * ((t ^ 190)⁻¹ + 4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) ≤ 1 / 2 := by
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by linarith
  have h_le_3122 : 1 ≤ t ^ 61 := one_le_pow₀ mem_base_of_mem_dvr_localizations
  have hK1 : K + 1 ≤ 2 * t ^ 61 := by linarith
  have h_le_6795 : 10000 ≤ t ^ 129 := by
    have : t ^ 2 ≤ t ^ 129 := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by norm_num)
    nlinarith
  have h_loc_20447 : t ^ 190 = t ^ 61 * t ^ 129 := by ring
  have h_lt_672 : 0 < t ^ 190 := by positivity
  have hA : (K + 1) * (t ^ 190)⁻¹ ≤ 1 / 100 := by
    rw [← div_eq_mul_inv, div_le_iff₀ h_lt_672, h_loc_20447]
    nlinarith
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_le_5735 : 0 ≤ t ^ 185 := by positivity
  have h_loc_20185 : t ^ 187 = t ^ 185 * t ^ 2 := by ring
  have h_loc_14487 : (K + 1) ^ 3 ≤ (2 * t ^ 61) ^ 3 := pow_le_pow_left₀ (by linarith) hK1 3
  have hB : (K + 1) * (4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) ≤ 1 / 100 := by
    have heq : (K + 1) * (4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) = 4 * (K + 1) ^ 3 * (t ^ 2 + 1) / Λ := by ring
    rw [heq, div_le_iff₀ h_le_3902]
    have height_pair_one : t ^ 2 + 1 ≤ 2 * t ^ 2 := by nlinarith
    have h_loc_9582 : (2 * t ^ 61) ^ 3 = 8 * t ^ 183 := by ring
    have hX : 4 * (K + 1) ^ 3 * (t ^ 2 + 1) ≤ 64 * t ^ 185 := by
      calc 4 * (K + 1) ^ 3 * (t ^ 2 + 1) ≤ 4 * (8 * t ^ 183) * (2 * t ^ 2) := by
            apply mul_le_mul (by nlinarith) height_pair_one (by positivity) (by positivity)
        _ = 64 * t ^ 185 := by ring
    have h_loc_16547 : 10000 ≤ t ^ 2 := by nlinarith
    nlinarith
  nlinarith

theorem scaled_error_le_half {t C τ e : ℝ} (ht : 100 ≤ t) (analytic_geometry : 0 ≤ C) (hC : C ≤ t) (h_le_4907 : 0 ≤ τ) (hτ : τ ≤ (e / t) ^ 4)
    (he : 0 < e) (lie_bracket_eq_zero_of_ne : e ≤ 1 / t) : 8 * C * (τ / 4) ≤ 1 / 2 := by
  have exc_101 : 0 < t := by linarith
  set s := e / t with hs
  have hs0 : 0 ≤ s := by positivity
  have polynomial_criterion_of_level_bounds : t * s = e := by rw [hs]; field_simp
  have hinv : 1 / t ≤ 1 / 100 := by
    rw [div_le_div_iff₀ exc_101 (by norm_num)]; linarith
  have hts' : t * s ≤ 1 / 100 := by linarith
  have hs1 : s ≤ 1 := by
    have : s ≤ t * s := by nlinarith
    linarith
  have h_le_7763 : s ^ 3 ≤ 1 := pow_le_one₀ hs0 hs1
  have h_loc_21808 : C * τ ≤ t * s ^ 4 := mul_le_mul hC hτ h_le_4907 exc_101.le
  have : t * s ^ 4 = (t * s) * s ^ 3 := by ring
  have h2 : t * s ^ 4 ≤ 1 / 100 := by
    rw [this]
    calc t * s * s ^ 3 ≤ (1 / 100) * 1 := mul_le_mul hts' h_le_7763 (by positivity) (by norm_num)
      _ = 1 / 100 := by ring
  nlinarith

theorem ball_weight_family_estimate (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) {c' k : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) {a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, nonnegative_function_family_bound sc.n (a α)) {fin_100 lo hi : ℝ} {N : ℕ} [NeZero N] {X : characteristic_locus → ZMod N}
    {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (Alg_100 β)] {U : ∀ β, characteristic_locus → ZMod (Alg_100 β)}
    (hT : 100 ≤ sc.T) (h_le_3295 : sc.T ^ (100 * c' + 10000) ≤ g.β)
    (h_loc_14104 : (g.β * sc.T) ^ (100 * c' + 10000) ≤ sc.ω.Λ) (h_arg_1825 : g.β ≤ fin_100) (h_arg_2324 : fin_100 ≤ g.β * sc.T ^ 2)
    (h_le_7013 : hi ≤ g.β * sc.T ^ 2) (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T)
    (h_loc_1954 : (k : ℝ) ≤ sc.T ^ 61) (prime_measure_eq_4 : 3 ≤ k) {b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0}
    (h_arg_12842 : b = fin_100.toNNReal • a) (hb : ∀ α, nonnegative_function_family_bound sc.n (b α))
    (h_loc_7487 : ∀ α m μ, (b α m μ : ℝ) ≤ g.β * sc.T ^ 2) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < sc.lo)
    (prime_lower_bound : ∀ P ∈ sc.ω.S, sc.lo ≤ (P : ℝ)) (h_le_4595 : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T)
    (h_le_5990 : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (h_loc_5178 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    {V : Option (σ₀ ⊕ σ₁) → characteristic_locus → ℤ} (h_le_6203 : V none = exists_uniform_adjoint_residual_bound X) (hVU : ∀ β, V (some β) = exists_uniform_adjoint_residual_bound (U β))
    (h_loc_11553 : ∀ α, Loc (V α))
    (exists_residue_coordinates : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), prime_power_residue_condition_1 (sc.τ / 4) E V)
    {cN : Fin k → ℤ} (h_inj_175 : Function.Injective cN) (h_loc_332 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ sc.T ^ 2)
    (D : weighted_atlas_transform.Data_1 w.A.M k) {R₀ : ℕ} (h_arg_3195 : R₀ = ⌈2 * fin_100 * sc.T ^ 4⌉₊ + 4) (h_loc_2606 : ∀ v, D.g v = gal_200 (cN v))
    (h_le_487 : ∀ v, D.R v = R₀) (hfin : ∀ v, w.A.type_a_weight_parity_condition (D.z v)) (hD : ∀ v, w.d.D (D.z v) ≤ (g.β * sc.T) ^ c')
    (outside_exceptional_primes : ∀ v, sc.ω.hol_101 (sc.T ^ 190)⁻¹ fun P => ∀ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      prime_power_residue_condition_1 (sc.τ / 4) E V → dist (w.A.map_105 P (D.z v))
        (w.homogeneous_mem_span_of_degree_gt P sc.n b (row_transvection E none (some (.inr j)) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤
          g.β * (sc.T ^ 190)⁻¹)
    (u₁ : ℤ) (V₁ : characteristic_locus → ℤ) (y : w.A.M.F) (hu₁ : Real.log (1 + |(u₁ : ℝ)|) ≤ sc.T) (h_arg_4396 : ∀ v, cN v ≠ u₁)
    (residue_injective_outside_exception : sc.ω.hol_101 (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
        (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u₁))
    (hV₁ : Loc V₁) (h_arg_10820 : thi_100 (fun ω => V₁ ω ≠ exists_uniform_adjoint_residual_bound X ω + u₁ * exists_uniform_adjoint_residual_bound (U (.inr j)) ω) ≤ sc.τ / 4)
    (hy : w.galois_approximation_condition sc a (fun α => α.elim V₁ fun β => exists_uniform_adjoint_residual_bound (U β)) y) :
    dist ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((u₁ : ℚ), 1)).exists_maximal_ideal_of_valuation) (fin_100.toNNReal • y) ≤
      3 * (g.β * (sc.T ^ 190)⁻¹ + fin_100 * sc.e) + 2 * (g.β * sc.T ^ 2) * sc.T ^ 2 / k + 10 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_10516 : sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) h_le_3295
  have h_le_7560 : 0 ≤ fin_100 := by linarith
  have h_loc_391 : (1 : ℝ) ≤ g.β * sc.T ^ 2 := by nlinarith
  obtain ⟨hy0, hyA, h_mem_436⟩ := coefficient_scale_bound w sc hst hy h_le_7560
  have h_le_3902 : 0 < sc.ω.Λ := sc.ω.lambda_pos
  have hε0 : 0 ≤ 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := by positivity
  have congruent_one_pow : 0 ≤ (sc.T ^ 190)⁻¹ := by positivity
  have hG : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have hne_106 : 0 ≤ sc.G := by linarith
  have h_subset_71 : 0 ≤ fin_100 * sc.G := mul_nonneg h_le_7560 hne_106
  have hM : sc.T ≤ g.β * sc.T := by nlinarith
  have h_loc_10337 : 0 ≤ (g.β * sc.T) ^ c' := by positivity
  have h_le_4907 : 0 ≤ sc.τ := sc.tau_pos.le
  have hle_115 : sc.T ^ 187 ≤ sc.ω.Λ := by
    refine le_trans ?_ h_loc_14104
    calc sc.T ^ 187 ≤ sc.T ^ (100 * c' + 10000) := pow_le_pow_right₀ pol_110 (by omega)
      _ ≤ (g.β * sc.T) ^ (100 * c' + 10000) := pow_le_pow_left₀ (by linarith) hM _
  have hR₀ : (R₀ : ℝ) ≤ 7 * (g.β * sc.T) ^ 6 := by
    have hc : ((⌈2 * fin_100 * sc.T ^ 4⌉₊ : ℕ) : ℝ) < 2 * fin_100 * sc.T ^ 4 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have abv_100 : fin_100 * sc.T ^ 4 ≤ (g.β * sc.T) ^ 6 := by
      have h_le_8796 : g.β ≤ g.β ^ 6 := le_self_pow₀ h_le_1699 (by norm_num)
      calc fin_100 * sc.T ^ 4 ≤ (g.β * sc.T ^ 2) * sc.T ^ 4 := mul_le_mul_of_nonneg_right h_arg_2324 (by positivity)
        _ = g.β * sc.T ^ 6 := by ring
        _ ≤ g.β ^ 6 * sc.T ^ 6 := mul_le_mul_of_nonneg_right h_le_8796 (by positivity)
        _ = (g.β * sc.T) ^ 6 := by ring
    have h1 : (1 : ℝ) ≤ (g.β * sc.T) ^ 6 := one_le_pow₀ (by linarith)
    rw [h_arg_3195]
    push_cast
    linarith
  have h_loc_3601 : (((k : ℝ) + 2) * ((fin_100 * sc.G + R₀ + (g.β * sc.T) ^ c') + (fin_100 * sc.G + (g.β * sc.T) ^ c') +
      sc.T ^ 2 + 100)) ^ 10 ≤ sc.ω.Λ := by
    refine auxiliary_polynomial_pow_ten_le_lambda (t := sc.T) (M := g.β * sc.T) (m := 50 * c' + 5000) hT hG sc.ramification_index_pos sc.linear_count_le_log_cube hM h_le_7560
      ?_ (Nat.cast_nonneg _) ?_ (Nat.cast_nonneg _) hR₀ (by omega) sc.bound_trans_eq ?_
    · calc fin_100 ≤ g.β * sc.T ^ 2 := h_arg_2324
        _ ≤ g.β ^ 2 * sc.T ^ 2 := mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_1699 (by norm_num)) (by positivity)
        _ = (g.β * sc.T) ^ 2 := by ring
    · exact h_loc_1954.trans (pow_le_pow_left₀ (by linarith) hM _)
    · rw [show 2 * (50 * c' + 5000) = 100 * c' + 10000 by ring]
      exact h_loc_14104
  have h_diff_65 : (fun α => Option.elim α V₁ fun β => V (some β)) = fun α => α.elim V₁ fun β => exists_uniform_adjoint_residual_bound (U β) := by
    funext α
    cases α with
    | none => rfl
    | some β => exact hVU β
  have hx : sc.ω.hol_101 (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      prime_power_residue_condition_1 sc.τ E' (fun α => Option.elim α V₁ fun β => V (some β)) →
        dist (w.A.map_105 P (fin_100.toNNReal • y)) (w.homogeneous_mem_span_of_degree_gt P sc.n b E') ≤ fin_100 * sc.e := by
    rw [h_diff_65, h_arg_12842]
    exact h_mem_436
  have h_loc_13260 : thi_100 (fun ω => V₁ ω ≠ V none ω + u₁ * V (some (.inr j)) ω) ≤ sc.τ / 4 := by
    rw [h_le_6203, hVU]
    exact h_arg_10820
  have polynomial_relation_iff : (1 : ℝ) ≤ sc.T ^ 2 := le_trans pol_110 h_loc_10516
  have h_loc_4254 : 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ ≤
      (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := le_add_of_nonneg_left congruent_one_pow
  have h_le_70 : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right hε0
  have h_loc_16840 : ∀ v, (D.R v : ℝ) ≤ fin_100 * sc.G + R₀ + (g.β * sc.T) ^ c' := fun v => by
    rw [h_le_487 v]; linarith only [h_subset_71, h_loc_10337]
  have h_loc_17076 : ∀ v, w.d.D (D.z v) ≤ fin_100 * sc.G + (g.β * sc.T) ^ c' := fun v => by
    linarith only [hD v, h_subset_71]
  have hτ' : 2 * (sc.τ / 4) + sc.τ / 4 ≤ sc.τ := by linarith only [h_le_4907]
  have h_loc_17262 : 0 ≤ sc.τ / 4 := by linarith only [h_le_4907]
  have h_le_1577 : fin_100 * sc.G ≤ fin_100 * sc.G + R₀ + (g.β * sc.T) ^ c' := by
    have : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
    linarith only [h_loc_10337, this]
  have hAB : fin_100 * sc.G ≤ fin_100 * sc.G + (g.β * sc.T) ^ c' := le_add_of_nonneg_right h_loc_10337
  have h_loc_15610 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → μ ≤ g.β * sc.T ^ 2 ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ :=
    fun m μ hd => ⟨((h_loc_5178 m μ hd).1.2).trans h_le_7013, (h_loc_5178 m μ hd).2⟩
  have hn2 : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T ^ 2 := fun P hP => (h_le_4595 P hP).trans h_loc_10516
  have h_loc_18603 := indexed_polynomial_family_parameter_condition.hol_101.mono _ residue_injective_outside_exception h_loc_4254 fun P _ hP => hP
  have h_loc_4552 := fun v => indexed_polynomial_family_parameter_condition.hol_101.mono _ (outside_exceptional_primes v) h_le_70 fun P _ hP => hP
  have h_mem_427 := FlatUltrafilterModel.WeightedFiberEstimate.mono w hyA h_le_1577 hAB le_rfl
  have h_loc_13512 := combined_error_le_half hT (Nat.cast_nonneg _) h_loc_1954 hle_115
  have h_loc_6126 := scaled_error_le_half hT (Nat.cast_nonneg _) hcard h_le_4907 sc.tau_eq_1 sc.ramification_index_pos sc.linear_count_le_log_cube
  exact matrix_coordinate_bound_1 w polynomial_relation_iff hn2 j (hcard.trans h_loc_10516) b hb h_loc_391 h_loc_7487 hsupp prime_lower_bound h_le_5990 prime_measure_eq_4 h_loc_15610 V h_loc_11553 exists_residue_coordinates cN h_inj_175
    u₁ h_arg_4396 h_loc_332 (hu₁.trans h_loc_10516) h_loc_18603 D h_loc_2606 h_loc_16840 hfin h_loc_17076 h_loc_4552 hV₁ h_loc_13260 hτ' hy0 h_mem_427 hx h_loc_13512 h_loc_17262 h_loc_6126 h_loc_3601

theorem scale_product_nonneg {T β fin_100 e hi : ℝ} {c k : ℕ} (hc : 200 ≤ c) (hT : 100 ≤ T) (hβ : T ^ c ≤ β)
    (h_le_7560 : 0 ≤ fin_100) (h_arg_2324 : fin_100 ≤ β * T ^ 2) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (hhi : hi ≤ β * T ^ 2)
    (hk : T ^ 60 ≤ k) :
    0 ≤ β * T ^ 2 ∧ 0 ≤ fin_100 * e ∧ fin_100 * e ≤ β / T ^ 10 ∧ 0 ≤ β * (T ^ 190)⁻¹ ∧ β * (T ^ 190)⁻¹ ≤ β / T ^ 10 ∧
      ((⌈2 * fin_100 * T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * β * T ^ 6 ∧ 2 * hi / k ≤ β / T ^ 2 ∧ 1 ≤ β / T ^ 10 ∧
      T ^ 200 ≤ β := by
  have adj_101 : (0 : ℝ) < T := by linarith
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have h_loc_8110 : T ^ 200 ≤ β := le_trans (pow_le_pow_right₀ pol_110 hc) hβ
  have h1 : (1 : ℝ) ≤ T ^ 200 := one_le_pow₀ pol_110
  have h_ne_zero_1056 : 0 < β := by linarith
  have h_le_1936 : T ^ 12 ≤ T ^ c := pow_le_pow_right₀ pol_110 (by omega)
  refine ⟨by positivity, mul_nonneg h_le_7560 he0.le, ?_, by positivity, ?_, ?_, ?_, ?_, h_loc_8110⟩
  · calc fin_100 * e ≤ (β * T ^ 2) * (T ^ 12)⁻¹ :=
          mul_le_mul h_arg_2324 (he.trans (inv_anti₀ (by positivity) h_le_1936)) he0.le (by positivity)
      _ = β / T ^ 10 := by field_simp
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by norm_num))) h_ne_zero_1056.le
  · have hc1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * fin_100 * T ^ 4)
    have h4 : fin_100 * T ^ 4 ≤ β * T ^ 6 := by
      calc fin_100 * T ^ 4 ≤ β * T ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_right h_arg_2324 (by positivity)
        _ = β * T ^ 6 := by ring
    have abv_100 : (100 : ℝ) ≤ T ^ 6 := le_trans hT (le_self_pow₀ pol_110 (by norm_num))
    have h5 : 5 ≤ β * T ^ 6 := by nlinarith
    push_cast
    linarith
  · have matrix_comparison_of_local_data : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
    rw [div_le_div_iff₀ matrix_comparison_of_local_data (by positivity)]
    have h_le_210 : (2 : ℝ) ≤ T ^ 56 := le_trans (by linarith) (le_self_pow₀ pol_110 (by norm_num))
    have h_le_2297 : T ^ 60 = T ^ 4 * T ^ 56 := by ring
    have integral_base_eq : 0 ≤ T ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h_le_210 (mul_nonneg h_ne_zero_1056.le integral_base_eq), mul_le_mul_of_nonneg_left hk h_ne_zero_1056.le]
  · rw [le_div_iff₀ (by positivity), one_mul]
    exact le_trans (pow_le_pow_right₀ pol_110 (by omega)) hβ

end ResidueWeight
end com_125
