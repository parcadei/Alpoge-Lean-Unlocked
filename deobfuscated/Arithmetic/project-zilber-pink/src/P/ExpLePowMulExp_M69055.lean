module
public import P.MapProductLeDegreeFiltration_M98476
public import P.GaloisScaleData_M64671
public import P.GaloisApproximationErrorEstimate_M41656
public import P.CardCoordinateExtension_M32419
public import P.ResidueParameterEstimate_M71572
public import P.ScaleProductNonneg_M08964

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.MeasureExtension
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
  {N : ℕ} [NeZero N] {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)]

namespace FieldMeasureComparison

theorem exp_le_pow_mul_exp {c c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) : (62 + (c' + 7)) * 90 ≤ c := by
  have h1 : 62 + (c' + 7) ≤ c' + 100 := by
    rw [Nat.add_comm 62 (c' + 7), Nat.add_assoc]; exact Nat.add_le_add_left (by norm_num) c'
  have h2 : (62 + (c' + 7)) * 90 ≤ (c' + 100) * 2000 := Nat.mul_le_mul h1 (by norm_num)
  exact h2.trans (by rw [Nat.mul_comm]; exact hc)

theorem logarithmic_expression_le {T β R₀ transfer_of_algebraic_independent_images : ℝ} {c c' : ℕ} (hT : 100 ≤ T) (h_le_1699 : 1 ≤ β) (h_loc_1249 : transfer_of_algebraic_independent_images + 2 ≤ T ^ 62)
    (matrix_comparison_of_local_data : 0 ≤ transfer_of_algebraic_independent_images) (hlo_118 : 0 ≤ R₀) (h_loc_13880 : R₀ ≤ 3 * β * T ^ 6) (hc : 2000 * (c' + 100) ≤ c) :
    ((transfer_of_algebraic_independent_images + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 90 ≤ (β * T) ^ c := by
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (62 + (c' + 7)) * 90 ≤ c := exp_le_pow_mul_exp hc
  have abv_100 : 6 ≤ c' + 6 := Nat.le_add_left 6 c'
  have h_ne_zero_575 : c' ≤ c' + 6 := Nat.le_add_right c' 6
  have adj_101 : (0 : ℝ) < T := by linarith
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have h_loc_8098 : 1 ≤ β * T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_le_169 : T ≤ β * T := le_mul_of_one_le_left adj_101.le h_le_1699
  have h_le_6370 : β ^ 6 * T ^ 6 = (β * T) ^ 6 := by ring
  have h_le_8796 : β ≤ β ^ 6 := le_self_pow₀ h_le_1699 (by norm_num)
  have h_le_4462 : β ^ 2 ≤ β ^ 6 := pow_le_pow_right₀ h_le_1699 (by norm_num)
  have matrix_submodule_eq : 0 < T ^ 6 := by positivity
  have hA : (β * T ^ 2) ^ 2 * T ^ 2 ≤ (β * T) ^ 6 := by
    rw [← h_le_6370]
    have : (β * T ^ 2) ^ 2 * T ^ 2 = β ^ 2 * T ^ 6 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h_le_4462 matrix_submodule_eq.le
  have hR : R₀ ≤ 3 * (β * T) ^ 6 := by
    have : 3 * β * T ^ 6 ≤ 3 * (β * T) ^ 6 := by
      rw [← h_le_6370, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_8796 matrix_submodule_eq.le) (by norm_num)
    exact h_loc_13880.trans this
  have h_loc_10496 : (1 : ℝ) ≤ (β * T) ^ 6 := one_le_pow₀ h_loc_8098
  have h_le_1014 : β * T ≤ (β * T) ^ 6 := le_self_pow₀ h_loc_8098 (by norm_num)
  have h_le_2351 : (β * T) ^ 6 ≤ (β * T) ^ (c' + 6) := pow_le_pow_right₀ h_loc_8098 abv_100
  have hpc : (β * T) ^ c' ≤ (β * T) ^ (c' + 6) := pow_le_pow_right₀ h_loc_8098 h_ne_zero_575
  have h_le_1056 : (β * T) ^ (c' + 7) = (β * T) ^ (c' + 6) * (β * T) := pow_succ _ _
  have hS : ((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100 ≤ (β * T) ^ (c' + 7) := by
    have h_loc_9582 : 8 * (β * T) ^ (c' + 6) ≤ (β * T) ^ (c' + 6) * (β * T) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [h_le_1056]; linarith
  have hS0 : 0 ≤ ((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100 := by positivity
  have h_le_5107 : transfer_of_algebraic_independent_images + 2 ≤ (β * T) ^ 62 := h_loc_1249.trans (pow_le_pow_left₀ adj_101.le h_le_169 62)
  have height_bound_prod : (transfer_of_algebraic_independent_images + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) ≤
      (β * T) ^ (62 + (c' + 7)) := by
    rw [pow_add]; exact mul_le_mul h_le_5107 hS hS0 (by positivity)
  calc _ ≤ ((β * T) ^ (62 + (c' + 7))) ^ 90 := pow_le_pow_left₀ (by positivity) height_bound_prod 90
    _ = (β * T) ^ ((62 + (c' + 7)) * 90) := (pow_mul _ _ _).symm
    _ ≤ (β * T) ^ c := pow_le_pow_right₀ h_loc_8098 parabolic_lie_automorphism_exp_of_nilpotent_ad

theorem weierstrass_bound_of_root_heights {T e τ : ℝ} {c : ℕ} (hT : 100 ≤ T) (he0 : 0 < e) (h_loc_6344 : e ≤ 1 / T) (he : e ≤ (T ^ c)⁻¹)
    (hτ : τ ≤ (e / T) ^ 4) (hc : 900 ≤ c) : τ / 4 ≤ (T ^ 900)⁻¹ := by
  have adj_101 : (0 : ℝ) < T := by linarith
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have h_loc_24037 : 1 / T ≤ 1 := by rw [div_le_one adj_101]; exact pol_110
  have h_le_4145 : e / T ≤ 1 := (div_le_self he0.le pol_110).trans (h_loc_6344.trans h_loc_24037)
  have h1 : (e / T) ^ 4 ≤ e / T := pow_le_of_le_one (by positivity) h_le_4145 (by norm_num)
  have h2 : e / T ≤ e := div_le_self he0.le pol_110
  have h3 : (T ^ c)⁻¹ ≤ (T ^ 900)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hc)
  linarith

theorem scaled_inv_pow_le_half {T x : ℝ} (hT : 100 ≤ T) (hx : x ≤ T) : 8 * x * (T ^ 900)⁻¹ ≤ 1 / 2 := by
  have adj_101 : (0 : ℝ) < T := by linarith
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have h_le_5692 : 16 * T ≤ T ^ 900 :=
    calc 16 * T ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) adj_101.le
      _ = T ^ 2 := (_root_.sq T).symm
      _ ≤ T ^ 900 := pow_le_pow_right₀ pol_110 (by norm_num)
  have hp0 : 0 < T ^ 900 := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hp0]
  linarith

theorem add_two_le_next_pow {T transfer_of_algebraic_independent_images : ℝ} (hT : 100 ≤ T) (h_loc_1954 : transfer_of_algebraic_independent_images ≤ T ^ 61) : transfer_of_algebraic_independent_images + 2 ≤ T ^ 62 := by
  have adj_101 : (0 : ℝ) < T := by linarith
  have h1 : 100 * T ^ 61 ≤ T ^ 62 := by
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
  have h2 : (1 : ℝ) ≤ T ^ 61 := one_le_pow₀ (by linarith)
  linarith

theorem subgradient_estimate_of_antitone {T transfer_of_algebraic_independent_images : ℝ} (hT : 100 ≤ T) (h_loc_1249 : transfer_of_algebraic_independent_images + 2 ≤ T ^ 62) : (transfer_of_algebraic_independent_images + 2) * (T ^ 190)⁻¹ ≤ 1 / 2 := by
  have adj_101 : (0 : ℝ) < T := by linarith
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have hp0 : 0 < T ^ 190 := by positivity
  have h_le_3346 : 100 ≤ T ^ 128 := hT.trans (le_self_pow₀ pol_110 (by norm_num))
  have hsplit : T ^ 190 = T ^ 62 * T ^ 128 := by rw [← pow_add]
  have h_le_5537 : 2 * T ^ 62 ≤ T ^ 190 := by
    rw [hsplit]
    calc 2 * T ^ 62 ≤ T ^ 128 * T ^ 62 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = T ^ 62 * T ^ 128 := mul_comm _ _
  rw [← div_eq_mul_inv, div_le_iff₀ hp0]
  linarith

theorem log_one_add_abs_le_sq {T x : ℝ} (hT : 100 ≤ T) (hx : 1 + |x| ≤ T ^ 62) : Real.log (1 + |x|) ≤ T ^ 2 := by
  have adj_101 : (0 : ℝ) < T := by linarith
  have hpos : 0 < 1 + |x| := by positivity
  calc Real.log (1 + |x|) ≤ Real.log (T ^ 62) := Real.log_le_log hpos hx
    _ = 62 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 62 * T := by have := Real.log_le_sub_one_of_pos adj_101; linarith
    _ ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) adj_101.le
    _ = T ^ 2 := (_root_.sq T).symm

end FieldMeasureComparison

open Classical in
theorem coordinate_injective {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (h_loc_2028 : w.ball_scale_condition c sc g)
    (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) (cN : Fin k → ℤ)
    (hinj : Function.Injective cN) (hrange : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1) (D : weighted_atlas_transform.Data_1 w.W.M k)
    (hg : ∀ v, D.g v = toF (weighted_incidence_operator ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, D.R v = integer_index_set.R₀) (hfin : ∀ v, w.type_a_weight_parity_condition (D.z v))
    (hD : ∀ v, w.height_1 (D.z v) ≤ (g.β * sc.T) ^ c')
    (outside_exceptional_primes : ∀ v, sc.ω.hol_101 (sc.T ^ 190)⁻¹ fun P =>
      ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), w.prime_power_approximation_1 P sc.n (sc.τ / 4) E integer_index_set.V →
        dist (w.dist_le_of_rare_residue_error P (D.z v)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n integer_index_set.b
          (row_transvection E (none, integer_index_set.τ) (some (.inr integer_index_set.j), integer_index_set.τ) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤
          g.β * (sc.T ^ 190)⁻¹) :
    GaloisScaleData w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) ((g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + integer_index_set.R₀) ((g.β * sc.T) ^ c') integer_index_set.j integer_index_set.τ integer_index_set.b k integer_index_set.V cN D ∧
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨⟨he, -⟩, -, h_loc_12435, h_loc_22088, h_le_6179, h_mem_1573, -, -, -⟩ := h_loc_2028.1
  have hω : w.GeneratedFunctionAlgebra sc.ω := h_loc_2028.2.2.1.generated_algebra_of_ideal_bounds
  have h_le_7833 : w.extension_set_of_finset ^ 10 ≤ sc.T := h_loc_2028.2.2.2
  have nor_101 : 2 ≤ c := by omega
  have h_le_8795 : 62 ≤ c := by omega
  have h_le_6697 : 200 ≤ c := by omega
  have h_le_8290 : 900 ≤ c := by omega
  have hc1 : 1 < c := by omega
  have h_ne_zero_1056 : 0 < g.β := g.beta_condition
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_loc_8098 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_le_7560 : 0 < integer_index_set.fin_100 := lt_of_lt_of_le h_ne_zero_1056 integer_index_set.beta_le_mul
  have h_le_498 : sc.T ^ 60 ≤ k := hk ▸ Nat.le_ceil _
  have h_loc_1954 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ pol_110
    rw [hk]; linarith only [h1, h2, h3]
  have prime_measure_eq_4 : 3 ≤ k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ pol_110 (by norm_num)
    have : (3 : ℝ) ≤ k := by linarith only [h1, h_le_498, hT]
    exact_mod_cast this
  have matrix_comparison_of_local_data : 0 < k := by omega
  have h_loc_1249 : (k : ℝ) + 2 ≤ sc.T ^ 62 := FieldMeasureComparison.add_two_le_next_pow hT h_loc_1954
  have h_le_144 : sc.T ^ 62 ≤ (g.β * sc.T) ^ c :=
    (pow_le_pow_left₀ adj_101.le (le_mul_of_one_le_left adj_101.le h_le_1699) 62).trans (pow_le_pow_right₀ h_loc_8098 h_le_8795)
  have hhi : 2 * g.β * sc.T ≤ g.β * sc.T ^ 2 := by
    have : 2 * sc.T ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) adj_101.le
    have h := mul_le_mul_of_nonneg_left this h_ne_zero_1056.le
    rw [_root_.sq]; linarith
  obtain ⟨-, -, -, -, -, h_loc_13880, valuation_condition_of_analytic_hypotheses, -, -⟩ := com_125.ResidueWeight.scale_product_nonneg (c := c) (k := k) (hi := 2 * g.β * sc.T)
    h_le_6697 hT h_loc_22088 h_le_7560.le integer_index_set.le_scaled_bound sc.ramification_index_pos he hhi h_le_498
  have h_lt_763 : g.β * Real.exp (g.K * g.η) < sc.lo := by
    have h1 : 1 < g.β * sc.T := one_lt_mul_of_le_of_lt h_le_1699 (by linarith)
    calc g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_loc_12435 h_ne_zero_1056.le
      _ < (g.β * sc.T) ^ c := lt_self_pow₀ h1 hc1
      _ ≤ sc.lo := h_le_6179
  have aev_102 := com_125.residue_parameter_estimate integer_index_set.concatenate_intervals integer_index_set.scaled_pair_bound integer_index_set.le_one (h_le_7469 := sc.lo) h_le_7560.le h_le_1699 h_lt_763
  have h_loc_20578 := com_125.residue_parameter_estimate integer_index_set.concatenate_intervals integer_index_set.scaled_pair_bound integer_index_set.le_one (h_le_7469 := g.β * sc.T + 1) (fin_100 := 1) zero_le_one h_le_1699
    (by have := mul_le_mul_of_nonneg_left h_loc_12435 h_ne_zero_1056.le; linarith)
  have h_le_5720 : ∀ α m μ, integer_index_set.a α m μ ≠ 0 → μ < g.β * sc.T + 1 := by
    intro α m μ eva_108
    refine (h_loc_20578.2.2 α m μ ?_).2
    show (1 : ℝ).toNNReal * integer_index_set.a α m μ ≠ 0
    simpa using eva_108
  have h_loc_24328 : ∀ m μ, (integer_index_set.a (none, integer_index_set.τ) m μ : ℝ) - integer_index_set.a (some (.inr integer_index_set.j), integer_index_set.τ) m μ ≠ 0 →
      (0 ≤ μ ∧ μ ≤ 2 * g.β * sc.T) ∧
        g.β / sc.T ^ 2 ≤ integer_index_set.fin_100 * ((integer_index_set.a (none, integer_index_set.τ) m μ : ℝ) - integer_index_set.a (some (.inr integer_index_set.j), integer_index_set.τ) m μ) ∧
        integer_index_set.fin_100 * ((integer_index_set.a (none, integer_index_set.τ) m μ : ℝ) - integer_index_set.a (some (.inr integer_index_set.j), integer_index_set.τ) m μ) ≤ μ := by
    intro m μ eva_108
    obtain ⟨h1, h2⟩ := integer_index_set.field_tower_derivation_property_of_uniformity m μ eva_108
    have hμ : μ < g.β * sc.T + 1 := by
      by_cases ha : integer_index_set.a (none, integer_index_set.τ) m μ = 0
      · have hb : integer_index_set.a (some (.inr integer_index_set.j), integer_index_set.τ) m μ ≠ 0 := by
          intro hb; apply eva_108; rw [ha, hb]; simp
        exact h_le_5720 _ m μ hb
      · exact h_le_5720 _ m μ ha
    have : 0 < g.β / sc.T ^ 2 := by positivity
    exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩
  have hsg := com_125.ordered_weight_scale_estimate (n := sc.n) (i := ((none : Option (σ₀ ⊕ σ₁)), integer_index_set.τ))
    (j := (some (Sum.inr integer_index_set.j), integer_index_set.τ)) (pair_indexed_matrix := g.β * sc.T ^ 2) (lo := 0) (hi := 2 * g.β * sc.T) h_le_7560 hhi
    matrix_comparison_of_local_data valuation_condition_of_analytic_hypotheses integer_index_set.int h_loc_24328
  have h_loc_25005 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    have hd : (Fintype.card w.D : ℝ) = Module.finrank ℚ L := by
      exact_mod_cast (Module.finrank_eq_card_basis w.b).symm
    have hg' : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [Fintype.card_eq_nat_card]; exact IsGalois.card_aut_eq_finrank ℚ L
    rw [Fintype.card_prod, Nat.cast_mul, hg', ← hd, mul_comm]
    exact integer_index_set.card
  have hundred_le_matrix_index : (100 : ℝ) ≤ g.β * sc.T ^ 2 := by
    have h1 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ pol_110 (by norm_num)
    have h2 : sc.T ^ 2 ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_left (by positivity) h_le_1699
    linarith
  have residue_injective_outside_exception : sc.ω.hol_101 (sc.T ^ 190)⁻¹ fun P => Function.Injective fun v => (cN v : ZMod P) := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono _ (indexed_polynomial_family_parameter_condition.holds_outside_small_exception_of_forall _ fun P hP => ?_) (by positivity) fun _ _ h => h
    intro v v' h_loc_23247
    have h_lt_244 : sc.lo ≤ (P : ℝ) := (sc.exists_computable_growth_exponent P hP).1
    have ultrafilter_prime_weight : (k : ℝ) + 2 < ((P : ℕ) : ℝ) := by
      have h1 : sc.T ^ 62 < (g.β * sc.T) ^ c + 1 := by linarith
      have : (k : ℝ) + 2 < sc.lo + 1 := by linarith
      have h_le_5537 : (k : ℝ) + 2 < sc.T ^ 62 + 1 := by linarith
      have hlo : sc.T ^ 62 ≤ sc.lo := h_le_144.trans h_le_6179
      have h_loc_3387 : (k : ℝ) + 2 ≤ sc.lo := h_loc_1249.trans hlo
      have h_loc_10060 : (k : ℝ) + 2 < (k : ℝ) + 3 := by linarith
      have h_loc_11924 : (k : ℝ) + 3 ≤ sc.T ^ 62 := by
        have h1 : 100 * sc.T ^ 61 ≤ sc.T ^ 62 := by
          rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
        have h2 : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ pol_110
        linarith
      linarith
    have h_loc_5457 : (k : ℤ) + 2 < ((P : ℕ) : ℤ) := by exact_mod_cast ultrafilter_prime_weight
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h_loc_23247
    have h0 : cN v' - cN v = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd hd ?_
      obtain ⟨a1, a2⟩ := hrange v
      obtain ⟨evr_100, blm_100⟩ := hrange v'
      rw [abs_lt]; constructor <;> omega
    exact hinj (by omega)
  have exh_100 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ sc.T ^ 2 := by
    intro v
    obtain ⟨h1, h2⟩ := hrange v
    have h_loc_21736 : -((k : ℝ) + 2) ≤ (cN v : ℝ) := by exact_mod_cast h1
    have h2' : (cN v : ℝ) ≤ -1 := by exact_mod_cast h2
    have habs : |(cN v : ℝ)| ≤ k + 2 := by rw [abs_le]; constructor <;> linarith
    have h_loc_11924 : (k : ℝ) + 3 ≤ sc.T ^ 62 := by
      have h1 : 100 * sc.T ^ 61 ≤ sc.T ^ 62 := by
        rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
      have h2 : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ pol_110
      linarith
    exact FieldMeasureComparison.log_one_add_abs_le_sq hT (by linarith)
  have extension_size_le : w.extension_set_of_finset ≤ sc.T := by
    by_cases h : 1 ≤ w.extension_set_of_finset
    · exact (le_self_pow₀ h (by norm_num)).trans h_le_7833
    · push Not at h; linarith
  have hn : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    calc sc.n * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.exists_computable_growth_exponent P hP).2) (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.log_bound_eq
  have hV : ∀ α, Loc (integer_index_set.V α) := by
    intro α
    cases α with
    | none => exact w.conjugate_local 1 (X := integer_index_set.X) (integer_index_set.eventually_norm_sub_fderiv_le_second_variable.1.comp Prod.fst)
    | some γ => exact w.conjugate_local 1 (integer_index_set.uniform_comparison γ).1
  have heq : ∀ τ', τ' ≠ integer_index_set.τ → integer_index_set.b (none, τ') = integer_index_set.b (some (.inr integer_index_set.j), τ') := by
    intro τ' h
    show (fun m μ => integer_index_set.fin_100.toNNReal * integer_index_set.a (none, τ') m μ) =
      fun m μ => integer_index_set.fin_100.toNNReal * integer_index_set.a (some (.inr integer_index_set.j), τ') m μ
    rw [integer_index_set.eq τ' h]
  have h_loc_16840 : ∀ v, (D.R v : ℝ) ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + integer_index_set.R₀ := by
    intro v
    rw [hR v]; have : 0 ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 := by positivity
    linarith
  have he₁ : g.β * (sc.T ^ 190)⁻¹ ≤ g.β * sc.T ^ 2 :=
    mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)).trans (one_le_pow₀ pol_110)) h_ne_zero_1056.le
  have quadratic_scale_le_radius : (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + integer_index_set.R₀ := by
    have := Nat.cast_nonneg (α := ℝ) integer_index_set.R₀; linarith
  have hτ : 0 ≤ sc.τ / 4 := by have := sc.tau_pos; linarith
  have tau_le := FieldMeasureComparison.weierstrass_bound_of_root_heights hT sc.ramification_index_pos sc.linear_count_le_log_cube he sc.tau_eq_1 h_le_8290
  exact ⟨{
    hT := hT
    hn := hn
    hcard := integer_index_set.card
    hb := aev_102.1
    hundred_le_matrix_index := hundred_le_matrix_index
    weight_le := fun i m μ => (aev_102.2.1 i m μ).trans integer_index_set.le_scaled_bound
    he₁ := he₁
    quadratic_scale_le_radius := quadratic_scale_le_radius
    hsupp := aev_102.2.2
    prime_lower_bound := fun P hP => (sc.exists_computable_growth_exponent P hP).1
    hint := hsg.1
    hk := prime_measure_eq_4
    weight_difference_bound := hsg.2.2
    heq := heq
    hV := hV
    hω := hω
    extension_size_le := extension_size_le
    exists_residue_coordinates := FlatUltrafilterModel.ball_scale_family_comparison nor_101 h_loc_2028 hω integer_index_set
    hτ := hτ
    tau_le := tau_le
    galois_error_le_half := FieldMeasureComparison.scaled_inv_pow_le_half hT h_loc_25005
    hc := hinj
    hneg := hrange
    exh_100 := exh_100
    residue_injective_outside_exception := residue_injective_outside_exception
    hg := hg
    hR := h_loc_16840
    hfin := hfin
    hD := hD
    outside_exceptional_primes := outside_exceptional_primes
    hε := FieldMeasureComparison.subgradient_estimate_of_antitone hT h_loc_1249
    hΛ := (FieldMeasureComparison.logarithmic_expression_le hT h_le_1699 h_loc_1249 (Nat.cast_nonneg k) (Nat.cast_nonneg integer_index_set.R₀) h_loc_13880 hc).trans h_mem_1573 }, h_loc_25005⟩

end com_125.Field.Quantitative_1.MeasureExtension
