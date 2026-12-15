module
public import P.HeightMarginInequality_M06988
public import P.CombinedErrorLeInvCbrt_M82878
public import P.LargeLambdaModulusEstimate_M98200
import P.SiegelUniformizationFstOfProd_M67785
import P.SeparatedScaleBounds_M23067

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1
namespace ContainsSpecialLinear_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

theorem le_real_power_of_pow_le {x T a : ℝ} {N : ℕ} (hN : N ≠ 0) (hx : 0 ≤ x) (hT : 1 ≤ T) (h_loc_6446 : x ^ N ≤ T)
    (ha : (N : ℝ)⁻¹ ≤ a) : x ≤ T ^ a :=
  calc x = (x ^ N) ^ ((N : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hx hN).symm
    _ ≤ T ^ ((N : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg hx N) h_loc_6446 (by positivity)
    _ ≤ T ^ a := Real.rpow_le_rpow_of_exponent_le hT ha

theorem one_le_ultrascale_threshold (sc : RationalUltrascale) : 1 ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]

theorem root_abs_le_of_coeff_bound (sc : RationalUltrascale) : sc.T ^ (1 / 200 : ℝ) ≤ sc.T :=
  calc sc.T ^ (1 / 200 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_ultrascale_threshold sc) (by norm_num)
    _ = sc.T := Real.rpow_one _

theorem hundred_le_scale_root (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) : 100 ≤ sc.T ^ (1 / 200 : ℝ) := by
  refine le_real_power_of_pow_le (N := 200) (by norm_num) (by norm_num) (one_le_ultrascale_threshold sc) ?_ (by norm_num)
  calc (100 : ℝ) ^ 200 = 10 ^ 400 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ ≤ sc.T := hT.1

def rescale_ultrascale (sc : RationalUltrascale) (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) : RationalUltrascale where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ (1 / 200 : ℝ)
  e := sc.e
  τ := sc.τ
  G := sc.G ^ 31
  lo := sc.lo
  Y := sc.Y
  exists_computable_growth_exponent := sc.exists_computable_growth_exponent
  one_le_parameter := sc.one_le_parameter
  log_bound_eq := hT.2.1.trans (Real.rpow_le_rpow_of_exponent_le (one_le_ultrascale_threshold sc) (by norm_num))
  hundred_le_thirtieth_power := hundred_le_scale_root hT
  cubic_splitting_bound := (root_abs_le_of_coeff_bound sc).trans (sc.cubic_splitting_bound.trans (le_self_pow₀ (by linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound]) (by norm_num)))
  ramification_index_pos := sc.ramification_index_pos
  linear_count_le_log_cube := sc.linear_count_le_log_cube.trans (one_div_le_one_div_of_le (by linarith [hundred_le_scale_root hT]) (root_abs_le_of_coeff_bound sc))
  tau_pos := sc.tau_pos
  tau_eq_1 := sc.tau_eq_1.trans (pow_le_pow_left₀ (div_nonneg sc.ramification_index_pos.le (by linarith [sc.hundred_le_thirtieth_power]))
    (div_le_div_of_nonneg_left sc.ramification_index_pos.le (by linarith [hundred_le_scale_root hT]) (root_abs_le_of_coeff_bound sc)) 4)
  bound_trans_eq := hΛ

theorem scale_ratio_pow_le_lambda {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹) (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) :
    (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ := by
  have adj_101 : 0 ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hne_106 : 0 ≤ sc.G := by linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound]
  have continuous_matrix_eq : 1 ≤ sc.G := by linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound]
  rw [he, div_inv_eq_mul]
  calc (sc.G ^ 31 * sc.T ^ ce) ^ 20 ≤ (sc.G ^ 31 * sc.G ^ ce) ^ 20 :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hne_106 _) (pow_nonneg adj_101 _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ adj_101 sc.cubic_splitting_bound ce) (pow_nonneg hne_106 _)) 20
    _ = sc.G ^ (620 + 20 * ce) := by ring
    _ ≤ sc.G ^ (10000 + 20 * ce) := pow_le_pow_right₀ continuous_matrix_eq (by omega)
    _ ≤ sc.ω.Λ := hΛ

theorem divisibility_rescale (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {Z : ℝ} (int_109 : 100 ≤ Z)
    (hZT : Z ^ 1000000 ≤ sc.T) (h_loc_24771 : sc.n * Real.log sc.Y ≤ Z) : prime_power_residue_family_condition.modular_divisibility_data_condition_1 (rescale_ultrascale sc hT hΛ) := by
  have pol_110 := one_le_ultrascale_threshold sc
  have adj_101 : 0 ≤ sc.T := by linarith
  refine ⟨?_, ?_, ?_⟩
  · show (10 : ℝ) ^ 5000 ≤ sc.T ^ (1 / 200 : ℝ)
    calc (10 : ℝ) ^ 5000 ≤ Z ^ 5000 := pow_le_pow_left₀ (by norm_num) (by linarith) 5000
      _ ≤ sc.T ^ (1 / 200 : ℝ) := le_real_power_of_pow_le (N := 200) (by norm_num) (by positivity) pol_110
          (by rw [← pow_mul]; exact hZT) (by norm_num)
  · show sc.n * Real.log sc.Y ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (1 / 1000 : ℝ)
    rw [← Real.rpow_mul adj_101]
    exact h_loc_24771.trans (le_real_power_of_pow_le (N := 1000000) (by norm_num) (by linarith) pol_110 hZT (by norm_num))
  · show sc.e ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (-20 : ℝ)
    rw [← Real.rpow_mul adj_101]
    exact hT.2.2.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))

theorem le_rescaled_time_root (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {Z : ℝ} (int_109 : 0 ≤ Z)
    (hZT : Z ^ 1000000 ≤ sc.T) {x : ℝ} (hx : x ≤ Z) : x ≤ (rescale_ultrascale sc hT hΛ).T ^ (1 / 1000 : ℝ) := by
  show x ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (1 / 1000 : ℝ)
  rw [← Real.rpow_mul (by linarith [sc.hundred_le_thirtieth_power])]
  exact hx.trans (le_real_power_of_pow_le (N := 1000000) (by norm_num) int_109 (one_le_ultrascale_threshold sc) hZT (by norm_num))

theorem le_rescaled_inv_sqrt (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {o : ℝ}
    (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) : o ≤ (rescale_ultrascale sc hT hΛ).T ^ (-(1 / 2 : ℝ)) := by
  show o ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (-(1 / 2 : ℝ))
  rw [← Real.rpow_mul (by linarith [sc.hundred_le_thirtieth_power])]
  convert ho using 2
  norm_num

theorem rescaled_error_le (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) :
    prime_power_residue_family_condition.neg_mul_error_bound (rescale_ultrascale sc hT hΛ) 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  show (sc.T ^ (1 / 200 : ℝ)) ^ (-((1 / 3 : ℝ) ^ 1)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6))
  rw [← Real.rpow_mul (by linarith [sc.hundred_le_thirtieth_power])]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_ultrascale_threshold sc) (by norm_num)

theorem pow_le_rescaled_scale (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) :
    sc.G ^ 5 ≤ (rescale_ultrascale sc hT hΛ).G :=
  pow_le_pow_right₀ (by linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound]) (by norm_num)

theorem rescaled_product_pow_le_lambda (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (h_cont_85 : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {ce : ℕ}
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) :
    ((rescale_ultrascale sc hT h_cont_85).G * (rescale_ultrascale sc hT h_cont_85).T) ^ 280 ≤ (rescale_ultrascale sc hT h_cont_85).ω.Λ := by
  show (sc.G ^ 31 * sc.T ^ (1 / 200 : ℝ)) ^ 280 ≤ sc.ω.Λ
  have hne_106 : 0 ≤ sc.G := by linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound]
  have continuous_matrix_eq : 1 ≤ sc.G := by linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound]
  calc (sc.G ^ 31 * sc.T ^ (1 / 200 : ℝ)) ^ 280 ≤ (sc.G ^ 31 * sc.G) ^ 280 :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hne_106 _) (Real.rpow_nonneg (by linarith [sc.hundred_le_thirtieth_power]) _))
          (mul_le_mul_of_nonneg_left ((root_abs_le_of_coeff_bound sc).trans sc.cubic_splitting_bound) (pow_nonneg hne_106 _)) 280
    _ = sc.G ^ 8960 := by ring
    _ ≤ sc.G ^ (10000 + 20 * ce) := pow_le_pow_right₀ continuous_matrix_eq (by omega)
    _ ≤ sc.ω.Λ := hΛ

theorem exists_prime_le_of_derivative_det_not_mem (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (int_109 : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (h_loc_24771 : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (h_mem_2368 : τ' ≤ sc.τ) (h_cont_80 : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_le_4437 : ∀ α, Real.log (Q α) ≤ Z)
    {ξ : Inv_100 w (∀ α, ZMod (Q α))} {y : Inv_100 w (∀ α, ZMod (q α))} {δ ε : ℝ} (hle : Le combine_residue_families_1 ξ y δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) (h_loc_11378 : FiniteIndexData.cartier_image_condition ξ (sc.G ^ 5) (sc.G ^ 31) o)
    (hyR : FiniteIndexData.cartier_image_condition y (sc.G ^ 5) (sc.G ^ 31) o)
    {h_loc_14195 yp : ∀ P : Nat.Primes, (characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_mem_2080 : ∀ P, Eqv (h_loc_14195 P)) (h_loc_18099 : ∀ P, Eqv (yp P)) (hξ : siegel_scale_estimate sc τ' ξ h_loc_14195 ε) (hy : siegel_scale_estimate sc τ' y yp ε) :
    sc.ω.hol_101 (2 * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 6) fun P => observable_family_close (δ + 4 * ε + 4 * o + prime_power_residue_family_condition.neg_mul_error_bound sc 6) (h_loc_14195 P) (yp P) := by
  have h_cont_85 := scale_ratio_pow_le_lambda he hΛ
  have h_diff : 0 ≤ Z := by linarith
  have hlo_101 := rescaled_error_le hT h_cont_85
  have hD := residue_bound_of_divisibility (sc := rescale_ultrascale sc hT h_cont_85) (divisibility_rescale hT h_cont_85 int_109 hZT h_loc_24771) hτ h_mem_2368
    (le_rescaled_time_root hT h_cont_85 h_diff hZT h_cont_80) hq (fun α => le_rescaled_time_root hT h_cont_85 h_diff hZT (hlq α)) hQ
    (fun α => le_rescaled_time_root hT h_cont_85 h_diff hZT (h_le_4437 α)) hle (le_rescaled_inv_sqrt hT h_cont_85 ho)
    (FiniteIndexData.cartier_image_condition_mono h_loc_11378 (pow_le_rescaled_scale hT h_cont_85) le_rfl le_rfl)
    (FiniteIndexData.cartier_image_condition_mono hyR (pow_le_rescaled_scale hT h_cont_85) le_rfl le_rfl) h_mem_2080 h_loc_18099 hξ hy
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω hD (by linarith) fun P _ hP => ?_
  intro E E' hE
  exact (hP E E' hE).trans (by linarith)

theorem ultrascale_log_error_bound (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (int_109 : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (h_loc_24771 : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (h_mem_2368 : τ' ≤ sc.τ) (h_cont_80 : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_le_4437 : ∀ α, Real.log (Q α) ≤ Z)
    {ξ : Inv_100 w (∀ α, ZMod (Q α))} {y : Inv_100 w (∀ α, ZMod (q α))} (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ Z)
    {δ ε : ℝ} (hle : Le combine_residue_families_1 ξ (Inv_100.combine_siegel_families (Inv_100.wei_100 fun _ : σ => Inv_100.differential_height_data_of_coordinates_2 θ) y) δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) (h_loc_11378 : FiniteIndexData.cartier_image_condition ξ (sc.G ^ 5) (sc.G ^ 31) o)
    (hyR : FiniteIndexData.cartier_image_condition y (sc.G ^ 5) (sc.G ^ 31) o)
    {h_loc_14195 yp : ∀ P : Nat.Primes, (characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_mem_2080 : ∀ P, Eqv (h_loc_14195 P)) (h_loc_18099 : ∀ P, Eqv (yp P)) (hξ : siegel_scale_estimate sc τ' ξ h_loc_14195 ε) (hy : siegel_scale_estimate sc τ' y yp ε) :
    sc.ω.hol_101 (2 * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 6) fun P => observable_family_close (δ + 4 * ε + 4 * o + prime_power_residue_family_condition.neg_mul_error_bound sc 6) (h_loc_14195 P)
      (fun E => prime_power_fiber_scaling_finset_sum Finset.univ (fun α => θ • witt_lift_matrix_condition (w.core P).W' fun o => E o α) ⊞₂ yp P E) := by
  have h_cont_85 := scale_ratio_pow_le_lambda he hΛ
  have h_diff : 0 ≤ Z := by linarith
  have hlo_101 := rescaled_error_le hT h_cont_85
  have hD := large_modulus_scale_estimate (sc := rescale_ultrascale sc hT h_cont_85) (divisibility_rescale hT h_cont_85 int_109 hZT h_loc_24771) hτ h_mem_2368
    (le_rescaled_time_root hT h_cont_85 h_diff hZT h_cont_80) hq (fun α => le_rescaled_time_root hT h_cont_85 h_diff hZT (hlq α)) hQ
    (fun α => le_rescaled_time_root hT h_cont_85 h_diff hZT (h_le_4437 α)) θ (le_rescaled_time_root hT h_cont_85 h_diff hZT hθ) hle (le_rescaled_inv_sqrt hT h_cont_85 ho)
    (FiniteIndexData.cartier_image_condition_mono h_loc_11378 (pow_le_rescaled_scale hT h_cont_85) le_rfl le_rfl)
    (FiniteIndexData.cartier_image_condition_mono hyR (pow_le_rescaled_scale hT h_cont_85) le_rfl le_rfl) h_mem_2080 h_loc_18099 hξ hy
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω hD (by linarith) fun P _ hP => ?_
  intro E E' hE
  exact (hP E E' hE).trans (by linarith)

theorem up (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (int_109 : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (h_loc_24771 : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (h_mem_2368 : τ' ≤ sc.τ) (h_cont_80 : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_le_4437 : ∀ α, Real.log (Q α) ≤ Z)
    {ξ : Inv_100 w (∀ α, ZMod (Q α))} {y : Inv_100 w (∀ α, ZMod (q α))} {δ ε : ℝ} (hε : ε ≤ 1 / 10)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) (h_loc_11378 : FiniteIndexData.cartier_image_condition ξ (sc.G ^ 5) (sc.G ^ 31) o)
    (hyR : FiniteIndexData.cartier_image_condition y (sc.G ^ 5) (sc.G ^ 31) o)
    {h_loc_14195 yp : ∀ P : Nat.Primes, (characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_mem_2080 : ∀ P, Eqv (h_loc_14195 P)) (h_loc_18099 : ∀ P, Eqv (yp P)) (hξ : siegel_scale_estimate sc τ' ξ h_loc_14195 ε) (hy : siegel_scale_estimate sc τ' y yp ε)
    (hD : sc.ω.hol_101 (1 / 4) fun P => observable_family_close δ (h_loc_14195 P) (yp P)) :
    Le combine_residue_families_1 ξ y (δ + 4 * ε + 4 * o + prime_power_residue_family_condition.neg_mul_error_bound sc 6) := by
  have h_cont_85 := scale_ratio_pow_le_lambda he hΛ
  have h_diff : 0 ≤ Z := by linarith
  have hlo_101 := rescaled_error_le hT h_cont_85
  have hU := small_family_modulus_estimate (sc := rescale_ultrascale sc hT h_cont_85) (divisibility_rescale hT h_cont_85 int_109 hZT h_loc_24771) hτ h_mem_2368
    (le_rescaled_time_root hT h_cont_85 h_diff hZT h_cont_80) hq (fun α => le_rescaled_time_root hT h_cont_85 h_diff hZT (hlq α)) hQ
    (fun α => le_rescaled_time_root hT h_cont_85 h_diff hZT (h_le_4437 α)) hε (le_rescaled_inv_sqrt hT h_cont_85 ho)
    (FiniteIndexData.cartier_image_condition_mono h_loc_11378 (pow_le_rescaled_scale hT h_cont_85) le_rfl le_rfl)
    (FiniteIndexData.cartier_image_condition_mono hyR (pow_le_rescaled_scale hT h_cont_85) le_rfl le_rfl) h_mem_2080 h_loc_18099 hξ hy hD
  exact FiniteIndexData.family_le_mono hU (by linarith)

theorem ultrascale_log_parameter_bound (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (int_109 : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (h_loc_24771 : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (h_mem_2368 : τ' ≤ sc.τ) (h_cont_80 : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    {y : Inv_100 w (∀ α, ZMod (q α))} {ε o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ)))
    (hyR : FiniteIndexData.cartier_image_condition y (sc.G ^ 5) (sc.G ^ 31) o)
    {yp : ∀ P : Nat.Primes, (characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} (h_loc_18099 : ∀ P, Eqv (yp P))
    (hy : siegel_scale_estimate sc τ' y yp ε) :
    sc.ω.hol_101 (ε + prime_power_residue_family_condition.neg_mul_error_bound sc 6) fun P =>
      ∀ E : characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 E → isi_100 (exi_148 (yp P E)) ≤ ε + 4 * o + prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
  have h_cont_85 := scale_ratio_pow_le_lambda he hΛ
  have h_diff : 0 ≤ Z := by linarith
  have hlo_101 := rescaled_error_le hT h_cont_85
  have hN := large_lambda_modulus_estimate (sc := rescale_ultrascale sc hT h_cont_85) (divisibility_rescale hT h_cont_85 int_109 hZT h_loc_24771)
    (rescaled_product_pow_le_lambda hT h_cont_85 hΛ) hτ h_mem_2368
    (le_rescaled_time_root hT h_cont_85 h_diff hZT h_cont_80) hq (fun α => le_rescaled_time_root hT h_cont_85 h_diff hZT (hlq α)) (le_rescaled_inv_sqrt hT h_cont_85 ho)
    (FiniteIndexData.cartier_image_condition_mono hyR (pow_le_rescaled_scale hT h_cont_85) le_rfl le_rfl) h_loc_18099 hy
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω hN (by linarith) fun P _ hP E hE => ?_
  exact (hP E hE).trans (by linarith)

end ContainsSpecialLinear_1
end ExtendedRiemannHypothesis_1.Full_1
