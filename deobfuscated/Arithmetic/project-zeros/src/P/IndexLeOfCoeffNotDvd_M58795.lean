module
public import P.FieldRangeLeOfRatiosGenerate_M97185
public import P.WeightedMatrixConditionResidue_M40657
public import P.BoundedFiltrationResidueDistance_M47964
public import P.OnePointFactorNeZero_M36251
public import P.ResidueMapPreservesInvariants_M93060
public import P.PairingSingletonEqIntegral_M94734

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ResidueMeasureParameters

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : LocallyPermutationInducedMap w.toExt} {p : PadicComplexValuation L}
  {S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p} (D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S)

variable {D}

theorem index_le_of_coeff_not_dvd : D.coordinate_derivation.coefficient_bound_of_algebraic_independence ≤ (D.cur.k * D.integer_index_set.D₁ + D.cur.err) / (D.cur.k * D.integer_index_set.fin_100) := by
  have hA : 0 ≤ D.integer_index_set.fin_100 := le_trans g.beta_condition.le D.integer_index_set.beta_le_mul
  have h1 := S.res.equivariant_coefficient_bound D.cur.D.exi_107 D.cur.k D.integer_index_set.fin_100.toNNReal
  rw [Real.coe_toNNReal _ hA] at h1
  exact h1.trans (div_le_div_of_nonneg_right D.cur.index_le_of_coeff_not_dvd (by positivity))

variable (D) in
theorem coordinate_sq_le_of_dist_le (q : L × L) (hq : q ≠ 0) (x : w.W.M.F)
    (hd : dist (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.exi_107.exi_113 q).exists_maximal_ideal_of_valuation) (D.integer_index_set.fin_100.toNNReal • x) ≤ g.β / sc.T ^ 9) :
    isi_100 D.coordinate_derivation ^ 2 ≤ isi_100 (S.dist_le_of_rare_residue_error x) ^ 2 + (isi_100 (S.dist_le_of_rare_residue_error x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hξ : isi_100 D.coordinate_derivation = isi_100 (D.cur.D.exi_107.exi_113 q) / ((D.cur.k : ℝ) * (D.integer_index_set.fin_100.toNNReal : ℝ)) := by
    rw [ResidueMeasureParameters.coordinate_derivation, GradedCoefficientSystem.normalized_parameter_norm, GradedCoefficientSystem.pair_local_tests _ _ hq]
  have h_loc_10644 : isi_100 (S.dist_le_of_rare_residue_error x) = isi_100 x := (S.res.residue_map_preserves_invariants x).2
  rw [hξ, h_loc_10644]
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hβ : 0 < g.β := g.beta_condition
  have h_measurable_7 : g.β ≤ D.integer_index_set.fin_100 := D.integer_index_set.beta_le_mul
  have h_ne_zero_861 : 0 < D.integer_index_set.fin_100 := lt_of_lt_of_le hβ h_measurable_7
  have h_loc_13737 : ((D.integer_index_set.fin_100.toNNReal : ℝ)) = D.integer_index_set.fin_100 := Real.coe_toNNReal _ h_ne_zero_861.le
  have hk : (1 : ℝ) ≤ D.cur.k := by
    rw [D.cur.hk]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have adj_101 : 0 < sc.T := by linarith
  have h1 : isi_100 (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.exi_107.exi_113 q).exists_maximal_ideal_of_valuation) ≤ isi_100 (D.integer_index_set.fin_100.toNNReal • x) + g.β / sc.T ^ 9 := by
    unfold isi_100
    have h2 := dist_triangle (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.exi_107.exi_113 q).exists_maximal_ideal_of_valuation) (D.integer_index_set.fin_100.toNNReal • x) 0
    linarith
  rw [MetricCone.gauss_valuation_smul, MetricCone.gauss_valuation_smul, h_loc_13737] at h1
  push_cast at h1
  have hsq : isi_100 (D.cur.D.exi_107.exi_113 q) ≤ isi_100 (D.cur.D.exi_107.exi_113 q).exists_maximal_ideal_of_valuation + |(D.cur.D.exi_107.exi_113 q).mul_volume_ball_le_lintegral_of_circle_average| := by
    unfold isi_100
    rw [← Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep.dist_normalized_eq_abs_shift (W := w.W) (D.cur.D.exi_107.exi_113 q)]
    have := dist_triangle (D.cur.D.exi_107.exi_113 q) (D.cur.D.exi_107.exi_113 q).exists_maximal_ideal_of_valuation 0
    rw [dist_comm (D.cur.D.exi_107.exi_113 q) (D.cur.D.exi_107.exi_113 q).exists_maximal_ideal_of_valuation] at this
    linarith
  have hF0 : 0 ≤ isi_100 (D.cur.D.exi_107.exi_113 q) := dist_nonneg
  have hm := D.cur.mean q hq
  rw [h_loc_13737]
  have hc0 : 0 ≤ isi_100 (D.cur.D.exi_107.exi_113 q).exists_maximal_ideal_of_valuation := dist_nonneg
  have form_nonneg_of_mem : 0 ≤ isi_100 x := dist_nonneg
  generalize isi_100 (D.cur.D.exi_107.exi_113 q) = F at hsq hF0 ⊢
  generalize isi_100 (D.cur.D.exi_107.exi_113 q).exists_maximal_ideal_of_valuation = c at hsq h1 hc0
  generalize (D.cur.D.exi_107.exi_113 q).mul_volume_ball_le_lintegral_of_circle_average = μ at hsq hm
  generalize isi_100 x = n at h1 form_nonneg_of_mem ⊢
  generalize (D.cur.k : ℝ) = K at hk h1 hm ⊢
  generalize D.integer_index_set.fin_100 = A at h_measurable_7 h_ne_zero_861 h1 ⊢
  have hK0 : 0 < K := by linarith
  have he0 : 0 < (sc.T ^ 9)⁻¹ := by positivity
  have h_le_5977 : sc.T ^ (-8 : ℤ) = sc.T * (sc.T ^ 9)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]; field_simp
  have he1 : (sc.T ^ 9)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have h_loc_13520 : g.β / sc.T ^ 9 ≤ A * (sc.T ^ 9)⁻¹ := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right h_measurable_7 he0.le
  have h_le_8378 : g.β / sc.T ^ 100 ≤ A * (sc.T ^ 9)⁻¹ :=
    le_trans (div_le_div_of_nonneg_left hβ.le (by positivity)
      (pow_le_pow_right₀ (by linarith) (by norm_num))) h_loc_13520
  generalize (sc.T ^ 9)⁻¹ = e at he0 h_le_5977 he1 h_loc_13520 h_le_8378
  have hc1 : c ≤ K * A * (n + e) := by
    have h3 : c = K * (K⁻¹ * c) := by field_simp
    rw [h3]
    have h4 : K⁻¹ * c ≤ A * (n + e) := by nlinarith
    calc K * (K⁻¹ * c) ≤ K * (A * (n + e)) := mul_le_mul_of_nonneg_left h4 hK0.le
      _ = K * A * (n + e) := by ring
  have hμ1 : |μ| ≤ K * A * e := by
    calc |μ| ≤ K * g.β / sc.T ^ 100 := hm
      _ = K * (g.β / sc.T ^ 100) := by ring
      _ ≤ K * (A * e) := mul_le_mul_of_nonneg_left h_le_8378 hK0.le
      _ = K * A * e := by ring
  have hS : 0 < K * A := by positivity
  rw [div_pow, div_le_iff₀ (by positivity), h_le_5977]
  have hu : F ^ 2 ≤ (K * A) ^ 2 * (n + 2 * e) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hF0 (by nlinarith) 2
  have hlo_102 : (n + 2 * e) ^ 2 ≤ n ^ 2 + (n + 1) * (sc.T * e) := by
    nlinarith [mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ n * e),
      mul_le_mul_of_nonneg_right hT he0.le]
  nlinarith [mul_le_mul_of_nonneg_left hlo_102 (by positivity : 0 ≤ (K * A) ^ 2)]

theorem integer_shift_estimate (u : 𝓞 L) (hu : ∀ v', D.integer_index_set.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : characteristic_locus → 𝓞 L) (h_ne_zero_1096 : Loc V₀)
    (hpr : thi_100 (fun o => V₀ o ≠ D.integer_index_set.V none o + u * D.integer_index_set.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.galois_approximation_condition sc D.integer_index_set.a (fun α => α.elim V₀ fun γ => w.conjugate_integer_family 1 (D.integer_index_set.U γ)) x) :
    isi_100 D.coordinate_derivation ^ 2 ≤ isi_100 (S.dist_le_of_rare_residue_error x) ^ 2 + (isi_100 (S.dist_le_of_rare_residue_error x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hq : ((((D.integer_index_set.τ • u : 𝓞 L)) : L), (1 : L)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  exact D.coordinate_sq_le_of_dist_le _ hq x (D.cur.fixed_point_eq u hu hh V₀ h_ne_zero_1096 hpr x hx)

theorem residue_square_estimate (x : w.W.M.F)
    (hx : w.galois_approximation_condition sc (D.integer_index_set.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.integer_index_set.τ) (some (.inr ()), D.integer_index_set.τ)) D.integer_index_set.V x) :
    isi_100 D.coordinate_derivation ^ 2 ≤ isi_100 (S.dist_le_of_rare_residue_error x) ^ 2 + (isi_100 (S.dist_le_of_rare_residue_error x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hq : ((1 : L), (0 : L)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  exact D.coordinate_sq_le_of_dist_le _ hq x (D.cur.fiber_eq_1 x hx)

end ResidueMeasureParameters

end ExtendedRiemannHypothesis_1.GaloisAction
