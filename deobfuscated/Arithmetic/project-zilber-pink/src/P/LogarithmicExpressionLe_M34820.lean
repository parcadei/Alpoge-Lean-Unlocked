module
public import P.MapProductLeDegreeFiltration_M98476
public import P.GaloisScaleData_M64671
public import P.GaloisOptionLeftEstimate_M47688
public import P.GaloisOptionRightEstimate_M75239
public import P.GaloisApproximationErrorEstimate_M41656
public import P.PlaceBoundOutsideSmallException_M44868
public import P.HouseGaloisSmul_M34954
public import P.WeightedFiberComparison_M05796
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.ScaleProductNonneg_M08964
public import P.EventuallyAndOfFieldExtensions_M51302

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.ArithmeticMeasureBounds
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.Quantitative_1

theorem logarithmic_expression_le {X Y Λ G M : ℝ} (h_loc_24386 : 0 ≤ X) (h_mem_1528 : 0 ≤ Y) (hX : X ^ 90 ≤ Λ) (h4 : (4 : ℝ) ^ 10 ≤ Λ)
    (hG : G ^ 20 ≤ Λ) (hM : M ^ 1280 ≤ Λ) (h_le_854 : 2 * Y ≤ G * M ^ 64) :
    (X + Y) ^ 10 ≤ Λ := by
  have h_le_3902 : 0 ≤ Λ := le_trans (by positivity) h4
  rcases le_total X Y with hXY | hXY
  · have h1 : (X + Y) ^ 10 ≤ (G * M ^ 64) ^ 10 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 10
    have h2 : ((G * M ^ 64) ^ 10) ^ 2 ≤ Λ ^ 2 := by
      calc ((G * M ^ 64) ^ 10) ^ 2 = G ^ 20 * M ^ 1280 := by ring
        _ ≤ Λ * Λ := mul_le_mul hG hM (by positivity) h_le_3902
        _ = Λ ^ 2 := by ring
    exact h1.trans (le_of_pow_le_pow_left₀ two_ne_zero h_le_3902 h2)
  · have h1 : (X + Y) ^ 10 ≤ (2 * X) ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
    refine h1.trans ?_
    rcases le_total X 2 with hX2 | hX2
    · exact le_trans (pow_le_pow_left₀ (by positivity) (by linarith) 10) h4
    · have h80 : (2 : ℝ) ^ 10 ≤ X ^ 80 := by
        calc (2 : ℝ) ^ 10 ≤ 2 ^ 80 := pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ ≤ X ^ 80 := pow_le_pow_left₀ (by norm_num) hX2 80
      calc (2 * X) ^ 10 = 2 ^ 10 * X ^ 10 := by ring
        _ ≤ X ^ 80 * X ^ 10 := mul_le_mul_of_nonneg_right h80 (by positivity)
        _ = X ^ 90 := by ring
        _ ≤ Λ := hX

theorem inverse_power_error_bound {T β fin_100 e : ℝ} {c k : ℕ} (hc : 200 ≤ c) (hT : 100 ≤ T) (hβ : T ^ c ≤ β) (h_le_7560 : 0 ≤ fin_100)
    (h_arg_2324 : fin_100 ≤ β * T ^ 2) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (hk : T ^ 60 ≤ k) :
    3 * (β * (T ^ 190)⁻¹ + fin_100 * e) + 2 * (β * T ^ 2) * T ^ 2 / k + 10 ≤ β / T ^ 9 := by
  obtain ⟨-, -, h_loc_4851, -, hε, -, -, h1, -⟩ :=
    _root_.com_125.ResidueWeight.scale_product_nonneg (hi := β * T ^ 2) hc hT hβ h_le_7560 h_arg_2324 he0 he le_rfl hk
  have adj_101 : (0 : ℝ) < T := by linarith
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have h_ne_zero_1056 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have matrix_comparison_of_local_data : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have hq : 2 * (β * T ^ 2) * T ^ 2 / k ≤ β / T ^ 10 := by
    rw [div_le_div_iff₀ matrix_comparison_of_local_data (by positivity)]
    have large_degree : 2 * T ^ 14 ≤ T ^ 60 := by
      have : (2 : ℝ) ≤ T ^ 46 := le_trans (by linarith) (le_self_pow₀ pol_110 (by norm_num))
      calc 2 * T ^ 14 ≤ T ^ 46 * T ^ 14 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = T ^ 60 := by ring
    calc 2 * (β * T ^ 2) * T ^ 2 * T ^ 10 = β * (2 * T ^ 14) := by ring
      _ ≤ β * k := mul_le_mul_of_nonneg_left (large_degree.trans hk) h_ne_zero_1056.le
  have hsplit : β / T ^ 9 = T * (β / T ^ 10) := by field_simp
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_right hT (by linarith : (0 : ℝ) ≤ β / T ^ 10)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
  {N : ℕ} [NeZero N] {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)]

open Classical in
theorem ultrascale_polynomial_transform_bound {c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) (h_loc_2028 : w.ball_scale_condition c sc g)
    (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : weighted_atlas_transform.Data_1 w.W.M k} {R B : ℝ}
    (hI : GaloisScaleData w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B integer_index_set.j integer_index_set.τ integer_index_set.b k integer_index_set.V cN D) :
    0 ≤ integer_index_set.fin_100 ∧ 0 ≤ integer_index_set.fin_100 * sc.G ∧ 0 ≤ R ∧ 0 ≤ B ∧ sc.T ^ 60 ≤ (k : ℝ) ∧
    1 / 10 + ((k : ℝ) + 1) * ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) ≤ 1 / 2 ∧
    (((k : ℝ) + 2) * (R + integer_index_set.fin_100 * sc.G + (B + integer_index_set.fin_100 * sc.G) + sc.T ^ 2 + 100)) ^ 10 ≤ sc.ω.Λ ∧
    3 * (g.β * (sc.T ^ 190)⁻¹ + integer_index_set.fin_100 * sc.e) + 2 * (g.β * sc.T ^ 2) * sc.T ^ 2 / k + 10 ≤
      g.β / sc.T ^ 9 := by
  obtain ⟨⟨⟨he, -⟩, -, -, h_loc_22088, -, h_mem_1573, -⟩, -⟩ := h_loc_2028
  have hT := hI.hT
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_6697 : 200 ≤ c := by omega
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_le_7560 : 0 ≤ integer_index_set.fin_100 := g.beta_condition.le.trans integer_index_set.beta_le_mul
  have hG : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have hne_106 : 0 ≤ sc.G := by linarith
  have h_subset_71 : 0 ≤ integer_index_set.fin_100 * sc.G := mul_nonneg h_le_7560 hne_106
  have hlo_118 : 0 ≤ R := le_trans (by positivity) hI.quadratic_scale_le_radius
  have prime_measure_eq_4 := hI.hk
  have hB0 : 0 ≤ B := (w.lie_word_height_nonneg (hI.hfin ⟨0, by omega⟩)).trans (hI.hD _)
  have h_le_498 : sc.T ^ 60 ≤ (k : ℝ) := by rw [hk]; exact Nat.le_ceil _
  have h_loc_1954 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 : (k : ℝ) < sc.T ^ 60 + 1 := by rw [hk]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : sc.T ^ 60 + 1 ≤ sc.T ^ 61 := by
      have : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ pol_110
      rw [pow_succ]; nlinarith
    linarith
  have hM1 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_le_1348 : ∀ m : ℕ, m ≤ c → (g.β * sc.T) ^ m ≤ sc.ω.Λ := fun m hm =>
    (pow_le_pow_right₀ hM1 hm).trans h_mem_1573
  have h_le_1485 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left adj_101.le h_le_1699
  have h_le_109 : sc.T ^ 187 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ adj_101.le h_le_1485 187).trans (h_le_1348 187 (by omega))
  have he0 := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 := sc.linear_count_le_log_cube.trans ((div_le_one adj_101).mpr pol_110)
  refine ⟨h_le_7560, h_subset_71, hlo_118, hB0, h_le_498, _root_.com_125.ResidueWeight.combined_error_le_half hT (Nat.cast_nonneg k) h_loc_1954 h_le_109, ?_,
    inverse_power_error_bound h_le_6697 hT h_loc_22088 h_le_7560 integer_index_set.le_scaled_bound he0 he h_le_498⟩
  have h_loc_10516 : sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_loc_24386 : 0 ≤ ((k : ℝ) + 2) * (R + B + sc.T + 100) := mul_nonneg (by positivity) (by linarith)
  have h_loc_2407 : 0 ≤ 2 * (integer_index_set.fin_100 * sc.G) + (sc.T ^ 2 - sc.T) := by linarith
  have h_mem_1528 : 0 ≤ ((k : ℝ) + 2) * (2 * (integer_index_set.fin_100 * sc.G) + (sc.T ^ 2 - sc.T)) := mul_nonneg (by positivity) h_loc_2407
  have h4 : (4 : ℝ) ^ 10 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_left₀ (by norm_num) (by linarith) 10) (h_le_1348 10 (by omega))
  have h_le_4697 : sc.G ^ 20 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ hne_106 (le_div_self hne_106 he0 he1) 20).trans sc.bound_trans_eq
  have h_le_854 : 2 * (((k : ℝ) + 2) * (2 * (integer_index_set.fin_100 * sc.G) + (sc.T ^ 2 - sc.T))) ≤ sc.G * (g.β * sc.T) ^ 64 := by
    have valuation_condition_of_analytic_hypotheses : (k : ℝ) + 2 ≤ 3 * sc.T ^ 61 := by
      have : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ pol_110
      linarith
    have combine_arithmetic_bounds : 2 * (integer_index_set.fin_100 * sc.G) + (sc.T ^ 2 - sc.T) ≤ 3 * g.β * sc.T ^ 2 * sc.G := by
      have h1 : integer_index_set.fin_100 * sc.G ≤ g.β * sc.T ^ 2 * sc.G := mul_le_mul_of_nonneg_right integer_index_set.le_scaled_bound hne_106
      have h2 : sc.T ^ 2 ≤ g.β * sc.T ^ 2 * sc.G := by
        have : 1 ≤ g.β * sc.G := one_le_mul_of_one_le_of_one_le h_le_1699 (by linarith)
        nlinarith [sq_nonneg sc.T]
      nlinarith
    have h_le_5742 : 18 * g.β * sc.T ^ 63 ≤ (g.β * sc.T) ^ 64 := by
      have hb : g.β ≤ g.β ^ 64 := le_self_pow₀ h_le_1699 (by norm_num)
      have ht : 18 * sc.T ^ 63 ≤ sc.T ^ 64 := by
        rw [pow_succ]; nlinarith [pow_pos adj_101 63]
      calc 18 * g.β * sc.T ^ 63 = g.β * (18 * sc.T ^ 63) := by ring
        _ ≤ g.β ^ 64 * sc.T ^ 64 := mul_le_mul hb ht (by positivity) (by positivity)
        _ = (g.β * sc.T) ^ 64 := by ring
    calc 2 * (((k : ℝ) + 2) * (2 * (integer_index_set.fin_100 * sc.G) + (sc.T ^ 2 - sc.T)))
        ≤ 2 * ((3 * sc.T ^ 61) * (3 * g.β * sc.T ^ 2 * sc.G)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul valuation_condition_of_analytic_hypotheses combine_arithmetic_bounds h_loc_2407 (by positivity)) (by norm_num)
      _ = sc.G * (18 * g.β * sc.T ^ 63) := by ring
      _ ≤ sc.G * (g.β * sc.T) ^ 64 := mul_le_mul_of_nonneg_left h_le_5742 hne_106
  have h_loc_18941 := logarithmic_expression_le h_loc_24386 h_mem_1528 hI.hΛ h4 h_le_4697 (h_le_1348 1280 (by omega)) h_le_854
  have hsum : ((k : ℝ) + 2) * (R + integer_index_set.fin_100 * sc.G + (B + integer_index_set.fin_100 * sc.G) + sc.T ^ 2 + 100) =
      ((k : ℝ) + 2) * (R + B + sc.T + 100) + ((k : ℝ) + 2) * (2 * (integer_index_set.fin_100 * sc.G) + (sc.T ^ 2 - sc.T)) := by
    ring
  rw [hsum]
  exact h_loc_18941

end com_125.Field.Quantitative_1.ArithmeticMeasureBounds

namespace com_125.Field.Quantitative_1.MeasureExtension
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
  {N : ℕ} [NeZero N] {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)]

open Classical in
theorem weighted_transform_scale_bound {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (h_loc_2028 : w.ball_scale_condition c sc g)
    (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : weighted_atlas_transform.Data_1 w.W.M k} {R B : ℝ}
    (hI : GaloisScaleData w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B integer_index_set.j integer_index_set.τ integer_index_set.b k integer_index_set.V cN D) :
    ∀ u : 𝓞 L, (∀ v, integer_index_set.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ V₀ : characteristic_locus → 𝓞 L, Loc V₀ → thi_100 (fun o => V₀ o ≠ integer_index_set.V none o + u * integer_index_set.V (some (.inr integer_index_set.j)) o) ≤ sc.τ / 4 →
    ∀ x : w.W.M.F, w.galois_approximation_condition sc integer_index_set.a (fun α => α.elim V₀ fun γ => w.conjugate_integer_family 1 (integer_index_set.U γ)) x →
      dist (((k : ℝ≥0))⁻¹ • (D.exi_107.exi_113 ((((integer_index_set.τ • u : 𝓞 L)) : L), 1)).exists_maximal_ideal_of_valuation) (integer_index_set.fin_100.toNNReal • x) ≤
        g.β / sc.T ^ 9 := by
  intro u hu h_loc_5751 V₀ h_ne_zero_1096 h_arg_528 x hx
  obtain ⟨h_le_7560, h_subset_71, hlo_118, hB0, h_le_498, h_loc_13512, hΛ, hnum⟩ := ArithmeticMeasureBounds.ultrascale_polynomial_transform_bound hc h_loc_2028 integer_index_set hk hI
  have hT := hI.hT
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have h_loc_10516 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ pol_110 (by norm_num)
  have h_le_3902 : 0 < sc.ω.Λ := sc.ω.lambda_pos
  obtain ⟨hx0, hxA, h_loc_19113⟩ := FlatUltrafilterModel.galois_approximation_error_estimate w sc integer_index_set.concatenate_intervals hx h_le_7560
  have h_loc_5200 : (integer_index_set.fin_100.toNNReal • integer_index_set.a) = integer_index_set.b := by
    funext i m μ
    rfl
  have h_loc_10487 : sc.ω.hol_101 (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      w.prime_power_approximation_1 P sc.n sc.τ E' (fun α => Option.elim α V₀ fun γ => integer_index_set.V (some γ)) →
      dist (w.dist_le_of_rare_residue_error P (integer_index_set.fin_100.toNNReal • x)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n integer_index_set.b E') ≤ integer_index_set.fin_100 * sc.e := by
    rw [← h_loc_5200]
    exact h_loc_19113
  have hd : (Fintype.card w.D : ℝ) ≤ k := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
    have h2 := hI.hcard
    have h3 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ pol_110 (by norm_num)
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have h4 := mul_le_mul_of_nonneg_left h1 has_matrix_derivative_at_ratio
    linarith only [h2, h3, h4, h_le_498]
  have wed_100 : ∀ v ∈ (Finset.univ : Finset (Fin k)),
      sc.ω.hol_101 (2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ)
        (fun P => w.pow_100 P 1 (integer_index_set.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1))) := by
    intro v _
    have eva_108 : integer_index_set.τ • u - ((cN v : ℤ) : 𝓞 L) ≠ 0 := sub_ne_zero.mpr (hu v)
    have hH : Real.log (1 + NumberField.house (((integer_index_set.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)) ≤
        2 * sc.T ^ 2 := by
      have hcast : (((integer_index_set.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) =
          ((integer_index_set.τ • u : 𝓞 L) : L) + (((-cN v : ℤ)) : L) := by
        simp [sub_eq_add_neg]
      have h1 := NumberField.house_add_le (((integer_index_set.τ • u : 𝓞 L)) : L) (((-cN v : ℤ)) : L)
      rw [NumberField.house_intCast, GaloisDistributions.house_galois_smul, ← hcast] at h1
      have habs : (((|-cN v| : ℤ)) : ℝ) = |(cN v : ℝ)| := by push_cast; exact abs_neg _
      rw [habs] at h1
      have log_height_linear_family := NumberField.house_nonneg (u : L)
      have hpos : 0 < 1 + NumberField.house (((integer_index_set.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) :=
        add_pos_of_pos_of_nonneg one_pos (NumberField.house_nonneg _)
      have ha0 := abs_nonneg (cN v : ℝ)
      calc Real.log (1 + NumberField.house (((integer_index_set.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L))
          ≤ Real.log ((1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|)) :=
            Real.log_le_log hpos (by nlinarith only [h1, log_height_linear_family, ha0, mul_nonneg log_height_linear_family ha0])
        _ = Real.log (1 + NumberField.house (u : L)) + Real.log (1 + |(cN v : ℝ)|) :=
            Real.log_mul (by linarith only [log_height_linear_family] : (0 : ℝ) < 1 + NumberField.house (u : L)).ne'
              (by linarith only [ha0] : (0 : ℝ) < 1 + |(cN v : ℝ)|).ne'
        _ ≤ sc.T ^ 2 + sc.T ^ 2 := add_le_add h_loc_5751 (hI.exh_100 v)
        _ = 2 * sc.T ^ 2 := by ring
    refine indexed_polynomial_family_parameter_condition.hol_101.mono _ (place_bound_outside_small_exception w hI.hω eva_108 (by positivity) hH) le_rfl fun P hP h => ?_
    intro heq
    apply h
    rw [map_sub, heq, w.residue_map_int_cast (hI.hω (Finset.mem_coe.mpr hP)) 1 (cN v), sub_self]
  have szp_100 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset sc.ω Finset.univ
    (fun _ => 2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ)
    (fun v P => w.pow_100 P 1 (integer_index_set.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1))) wed_100
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at szp_100
  have galois_compatibility_of_surjective_hom : (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ) ≤
      4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := by
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ h_le_3902.le
    have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hdk := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ k * (2 * sc.T ^ 2 + 1))
    nlinarith only [hdk, matrix_comparison_of_local_data, mul_nonneg matrix_comparison_of_local_data (sq_nonneg sc.T), sq_nonneg sc.T]
  have h_le_3761 : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right (div_nonneg (by positivity) h_le_3902.le)
  have residue_injective_outside_exception : sc.ω.hol_101 ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      Function.Injective (fun v => (cN v : ZMod P)) ∧
        ∀ v, w.pow_100 P 1 (integer_index_set.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1)) :=
    indexed_polynomial_family_parameter_condition.hol_101.mono _ (indexed_polynomial_family_parameter_condition.hol_101.eve_100 _ hI.residue_injective_outside_exception szp_100) (by linarith only [galois_compatibility_of_surjective_hom]) fun P _ hP =>
      ⟨hP.1, fun v => hP.2 v (Finset.mem_univ v)⟩
  have outside_exceptional_primes := fun v => indexed_polynomial_family_parameter_condition.hol_101.mono _ (hI.outside_exceptional_primes v) h_le_3761 fun P _ hP => hP
  have hlo_133 := galois_option_left_estimate w (T := sc.T ^ 2) (pair_indexed_matrix := g.β * sc.T ^ 2)
    (e := integer_index_set.fin_100 * sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹) (R := R + integer_index_set.fin_100 * sc.G) (B := B + integer_index_set.fin_100 * sc.G)
    (τ₀ := sc.τ / 4) (τ' := sc.τ) (h_arg_7965 := 1 / 10) (one_le_pow₀ pol_110) (fun P hP => (hI.hn P hP).trans h_loc_10516)
    integer_index_set.j integer_index_set.τ (hI.hcard.trans h_loc_10516) integer_index_set.b hI.hb (le_trans (by norm_num) hI.hundred_le_matrix_index) hI.weight_le hI.hsupp hI.prime_lower_bound hI.hint
    hI.hk hI.weight_difference_bound hI.heq integer_index_set.V hI.hV hI.hω (hI.extension_size_le.trans h_loc_10516) hI.exists_residue_coordinates cN hI.hc hI.exh_100 u hu h_loc_5751 residue_injective_outside_exception D
    hI.hg (fun v => le_add_of_le_of_nonneg (hI.hR v) h_subset_71) hI.hfin
    (fun v => le_add_of_le_of_nonneg (hI.hD v) h_subset_71) outside_exceptional_primes h_ne_zero_1096 h_arg_528 (by linarith only [sc.tau_pos]) hx0
    (FlatUltrafilterModel.WeightedFiberEstimate.mono w hxA (le_add_of_nonneg_left hlo_118) (le_add_of_nonneg_left hB0) le_rfl) h_loc_10487 h_loc_13512
    (by linarith only [sc.tau_pos]) (le_trans (mul_le_mul_of_nonneg_left hI.tau_le (by positivity)) hI.galois_error_le_half) hΛ
  exact hlo_133.trans hnum

open Classical in
theorem weighted_transform_scale_estimate {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (h_loc_2028 : w.ball_scale_condition c sc g)
    (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : weighted_atlas_transform.Data_1 w.W.M k} {R B : ℝ}
    (hI : GaloisScaleData w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B integer_index_set.j integer_index_set.τ integer_index_set.b k integer_index_set.V cN D) :
    ∀ x : w.W.M.F,
    w.galois_approximation_condition sc (integer_index_set.a ∘ @Equiv.swap _ (Classical.decEq _) (none, integer_index_set.τ) (some (.inr integer_index_set.j), integer_index_set.τ)) integer_index_set.V x →
      dist (((k : ℝ≥0))⁻¹ • (D.exi_107.exi_113 (1, 0)).exists_maximal_ideal_of_valuation) (integer_index_set.fin_100.toNNReal • x) ≤ g.β / sc.T ^ 9 := by
  intro x hx
  obtain ⟨h_le_7560, h_subset_71, hlo_118, hB0, -, h_loc_13512, hΛ, hnum⟩ := ArithmeticMeasureBounds.ultrascale_polynomial_transform_bound hc h_loc_2028 integer_index_set hk hI
  have hT := hI.hT
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have h_loc_10516 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ pol_110 (by norm_num)
  have h_le_3902 : 0 < sc.ω.Λ := sc.ω.lambda_pos
  obtain ⟨hx0, hxA, h_loc_19113⟩ := FlatUltrafilterModel.galois_approximation_error_estimate w sc (fun i => integer_index_set.concatenate_intervals _) hx h_le_7560
  have h_loc_5200 : (integer_index_set.fin_100.toNNReal •
      (integer_index_set.a ∘ @Equiv.swap _ (Classical.decEq _) (none, integer_index_set.τ) (some (.inr integer_index_set.j), integer_index_set.τ))) =
      integer_index_set.b ∘ Equiv.swap (none, integer_index_set.τ) (some (.inr integer_index_set.j), integer_index_set.τ) := by
    have hlo_119 : @Equiv.swap (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) (Classical.decEq _) (none, integer_index_set.τ)
        (some (Sum.inr integer_index_set.j), integer_index_set.τ) = Equiv.swap (none, integer_index_set.τ) (some (Sum.inr integer_index_set.j), integer_index_set.τ) := by
      convert rfl
    rw [hlo_119]
    funext i m μ
    rfl
  have h_loc_10487 : sc.ω.hol_101 (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      w.prime_power_approximation_1 P sc.n (sc.τ / 4) E' integer_index_set.V →
      dist (w.dist_le_of_rare_residue_error P (integer_index_set.fin_100.toNNReal • x))
        (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n (integer_index_set.b ∘ Equiv.swap (none, integer_index_set.τ) (some (.inr integer_index_set.j), integer_index_set.τ)) E') ≤ integer_index_set.fin_100 * sc.e := by
    rw [← h_loc_5200]
    refine indexed_polynomial_family_parameter_condition.hol_101.mono _ h_loc_19113 le_rfl fun P _ hP E' hle_121 => hP E' ⟨hle_121.1, fun α τ' => ?_⟩
    exact (hle_121.2 α τ').trans (by linarith only [sc.tau_pos])
  have h_le_3761 : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right (div_nonneg (by positivity) h_le_3902.le)
  have residue_injective_outside_exception := indexed_polynomial_family_parameter_condition.hol_101.mono _ hI.residue_injective_outside_exception h_le_3761 fun P _ hP => hP
  have outside_exceptional_primes := fun v => indexed_polynomial_family_parameter_condition.hol_101.mono _ (hI.outside_exceptional_primes v) h_le_3761 fun P _ hP => hP
  have hlo_133 := galois_option_right_estimate w (T := sc.T ^ 2) (pair_indexed_matrix := g.β * sc.T ^ 2)
    (e := integer_index_set.fin_100 * sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹) (R := R + integer_index_set.fin_100 * sc.G) (B := B + integer_index_set.fin_100 * sc.G)
    (h_arg_7965 := 1 / 10) (one_le_pow₀ pol_110) (fun P hP => (hI.hn P hP).trans h_loc_10516)
    integer_index_set.j integer_index_set.τ (hI.hcard.trans h_loc_10516) integer_index_set.b hI.hb (le_trans (by norm_num) hI.hundred_le_matrix_index) hI.weight_le hI.hsupp hI.prime_lower_bound hI.hint
    hI.hk hI.weight_difference_bound hI.heq integer_index_set.V hI.hV hI.hω (hI.extension_size_le.trans h_loc_10516) hI.exists_residue_coordinates cN hI.hc hI.exh_100 residue_injective_outside_exception D
    hI.hg (fun v => le_add_of_le_of_nonneg (hI.hR v) h_subset_71) hI.hfin
    (fun v => le_add_of_le_of_nonneg (hI.hD v) h_subset_71) outside_exceptional_primes hx0
    (FlatUltrafilterModel.WeightedFiberEstimate.mono w hxA (le_add_of_nonneg_left hlo_118) (le_add_of_nonneg_left hB0) le_rfl) h_loc_10487 h_loc_13512
    (by linarith only [sc.tau_pos]) (le_trans (mul_le_mul_of_nonneg_left hI.tau_le (by positivity)) hI.galois_error_le_half) hΛ
  exact hlo_133.trans hnum

end com_125.Field.Quantitative_1.MeasureExtension
