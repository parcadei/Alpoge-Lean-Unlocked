module
public import P.ErrorBoundTransform_M77087
public import P.ExistsRelationWithNonzeroConstant_M30952
public import P.ExistsSeparatedIntegerMatrices_M50435
public import P.LocalComponentLifting_M51577

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace PrimePlaceMeasure

theorem small_ratio_sum_bound {S p a b q₁ specialize_first_variable : ℝ} (hS : 100 ≤ S) (hp : 0 ≤ p) (h_loc_15050 : 0 < specialize_first_variable)
    (ha : a ≤ p / q₁) (hb : b ≤ p / specialize_first_variable) (hq₁ : 100 * p * S ^ 60 ≤ q₁) (h_le_6392 : 4 * p * S ^ 20 ≤ specialize_first_variable)
    (hlo_172 : specialize_first_variable * S ^ 40 ≤ q₁) : a + b + 12 * specialize_first_variable / q₁ ≤ local_component_lifting S := by
  have hS1 : 1 ≤ S := by linarith
  set T : ℝ := S ^ 20 with hT
  have h_le_5100 : 48 ≤ T := by
    have : S ≤ S ^ 20 := le_self_pow₀ hS1 (by norm_num)
    linarith
  have adj_101 : 0 < T := by linarith
  have hlo_139 : S ^ 40 = T * T := by rw [hT]; ring
  have h_le_2297 : S ^ 60 = T * T * T := by rw [hT]; ring
  have h_ne_zero_1000 : 0 < q₁ := by
    have : 0 < specialize_first_variable * S ^ 40 := by rw [hlo_139]; positivity
    linarith
  have e1 : p / q₁ ≤ 1 / (4 * T) := by
    rw [div_le_div_iff₀ h_ne_zero_1000 (by positivity)]
    rw [h_le_2297] at hq₁
    nlinarith [mul_nonneg hp adj_101.le, mul_nonneg (mul_nonneg hp adj_101.le) adj_101.le]
  have e2 : p / specialize_first_variable ≤ 1 / (4 * T) := by
    rw [div_le_div_iff₀ h_loc_15050 (by positivity)]
    linarith
  have spe_100 : 12 * specialize_first_variable / q₁ ≤ 1 / (4 * T) := by
    rw [div_le_div_iff₀ h_ne_zero_1000 (by positivity)]
    rw [hlo_139] at hlo_172
    nlinarith [mul_nonneg h_loc_15050.le adj_101.le]
  have h_loc_6126 : local_component_lifting S = 1 / T := by
    unfold local_component_lifting
    rw [inv_pow, hT, one_div]
  rw [h_loc_6126]
  have finite_prime_condition_of_max_valuation_diff : 1 / (4 * T) = 1 / 4 * (1 / T) := (one_div_mul_one_div 4 T).symm
  have integral_polynomial_hypothesis_of_aux_conditions : 0 < 1 / T := by positivity
  linarith

theorem log_scale_two_sided_bound {S L : ℝ} (hL : 2 ≤ L) (hS : 1 ≤ S) (h_le_6265 : Real.log S ≤ L) :
    0 ≤ 20 * √L * √(1 + Real.log (√L * S)) + 2 ∧ 20 * √L * √(1 + Real.log (√L * S)) + 2 ≤ 41 * L := by
  have h_lt_325 : 0 < L := by linarith
  have hsL : 0 < √L := Real.sqrt_pos.mpr h_lt_325
  have h_le_2590 : 1 ≤ √L := Real.one_le_sqrt.mpr (by linarith)
  have h_le_2696 : √L ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h_loc_12726 : Real.log (√L * S) = Real.log √L + Real.log S := Real.log_mul hsL.ne' (by linarith)
  have h_le_2667 : Real.log √L ≤ L := (Real.log_le_sub_one_of_pos hsL).trans (by linarith)
  have h0 : 0 ≤ Real.log (√L * S) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h_le_2590 hS)
  have combine_arithmetic_bounds : 1 + Real.log (√L * S) ≤ 3 * L := by linarith
  have key : √L * √(1 + Real.log (√L * S)) ≤ 2 * L := by
    rw [← Real.sqrt_mul h_lt_325.le]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  refine ⟨by positivity, ?_⟩
  have e : 20 * √L * √(1 + Real.log (√L * S)) = 20 * (√L * √(1 + Real.log (√L * S))) := by ring
  rw [e]
  linarith

theorem prime_counting_scale_bound {L l R : ℝ} {c₀ : ℕ} (hL : 2 ≤ L) (hl : 2 ≤ l) (h_le_7037 : Real.log l ≤ L)
    (hlo_118 : 0 ≤ R) (hR : R ≤ 41 * L) :
    (l⁻¹.toNNReal : ℝ) * (∑ _v : Fin 3, l * (l * L ^ c₀) +
      4000 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))) ≤
      l * L ^ (c₀ + 40) := by
  have hlo_200 : 0 < l := by linarith
  have h_lt_325 : 0 < L := by linarith
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hlo_200.le), inv_mul_le_iff₀ hlo_200]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  set T : ℝ := l * R + 3 with hT
  have combined_bound_eq : 3 ≤ T := by have : 0 ≤ l * R := mul_nonneg hlo_200.le hlo_118; linarith
  have h_le_3913 : T ≤ 42 * (l * L) := by
    have h1 : l * R ≤ l * (41 * L) := mul_le_mul_of_nonneg_left hR hlo_200.le
    have h2 : 4 ≤ l * L := by nlinarith
    linarith
  have polynomial_matrix_data_4 : (1512 : ℝ) ≤ L ^ 11 := by
    have : (2 : ℝ) ^ 11 ≤ L ^ 11 := pow_le_pow_left₀ (by norm_num) hL 11
    norm_num at this ⊢; linarith
  have h_loc_8655 : Real.log L ≤ L := (Real.log_le_sub_one_of_pos h_lt_325).trans (by linarith)
  have h_loc_9650 : 2 * 6 * (3 * T) ≤ L ^ 11 * l * L := by
    have h1 : 2 * 6 * (3 * T) ≤ 1512 * (l * L) := by linarith
    have h2 : 1512 * (l * L) ≤ L ^ 11 * (l * L) := mul_le_mul_of_nonneg_right polynomial_matrix_data_4 (by positivity)
    linarith
  have exh_100 : Real.log (2 * 6 * (3 * T)) ≤ 13 * L := by
    have h1 := Real.log_le_log (by positivity) h_loc_9650
    rw [Real.log_mul (by positivity) h_lt_325.ne', Real.log_mul (by positivity) hlo_200.ne', Real.log_pow] at h1
    push_cast at h1
    linarith
  have hle_124 : 0 ≤ Real.log (2 * 6 * (3 * T)) := Real.log_nonneg (by linarith)
  have hsq : (3 * T) ^ 2 ≤ (126 * (l * L)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hX : 4000 * (3 * T) ^ 2 * Real.log (2 * 6 * (3 * T)) ≤ 4000 * (126 * (l * L)) ^ 2 * (13 * L) := by
    have := mul_le_mul hsq exh_100 hle_124 (by positivity)
    nlinarith
  set M : ℝ := L ^ c₀ with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by linarith)
  have hK : (2 : ℝ) ^ 37 ≤ L ^ 37 := pow_le_pow_left₀ (by norm_num) hL 37
  have hC : 8 ≤ L ^ 3 := by
    have : (2 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
    norm_num at this; linarith
  have hsplit : L ^ (c₀ + 40) = M * L ^ 37 * L ^ 3 := by rw [hM, ← pow_add, ← pow_add]
  have period_coordinates_2 : L * L * L = L ^ 3 := by ring
  have key : 3 * M + 825552000 * L ^ 3 ≤ M * L ^ 37 * L ^ 3 := by
    have h1 : M * L ^ 3 * 2 ^ 37 ≤ M * L ^ 3 * L ^ 37 :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    have h2 : M ≤ M * L ^ 3 := by nlinarith
    have h3 : L ^ 3 ≤ M * L ^ 3 := by nlinarith
    nlinarith
  have exc_100 : 0 ≤ l * l := by positivity
  calc (3 : ℝ) * (l * (l * M)) + 4000 * (3 * T) ^ 2 * Real.log (2 * 6 * (3 * T))
      ≤ 3 * (l * (l * M)) + 4000 * (126 * (l * L)) ^ 2 * (13 * L) := by linarith
    _ = (l * l) * (3 * M + 825552000 * L ^ 3) := by rw [← period_coordinates_2]; ring
    _ ≤ (l * l) * (M * L ^ 37 * L ^ 3) := mul_le_mul_of_nonneg_left key exc_100
    _ = l * (l * L ^ (c₀ + 40)) := by rw [hsplit]; ring

theorem scaled_length_le_pow {S L l R : ℝ} (hS : 100 ≤ S) (h_loc_3728 : L ≤ S) (hl : 1 ≤ l) (hR : R ≤ 41 * L) :
    (l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3) + 2 * ((3 : ℕ) : ℝ)) ≤ S ^ 7 := by
  have hlo_200 : 0 < l := by linarith
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hlo_200.le), inv_mul_le_iff₀ hlo_200]
  push_cast
  have h_le_1860 : 138 ≤ S ^ 6 := by
    have : (100 : ℝ) ^ 6 ≤ S ^ 6 := pow_le_pow_left₀ (by norm_num) hS 6
    norm_num at this; linarith
  have h_loc_2888 : 138 * S ≤ S ^ 7 := by
    have : S ^ 7 = S ^ 6 * S := by ring
    rw [this]; nlinarith
  have h1 : l * R ≤ l * (41 * S) := mul_le_mul_of_nonneg_left (by linarith) hlo_200.le
  have h2 : l * (138 * S) ≤ l * S ^ 7 := mul_le_mul_of_nonneg_left h_loc_2888 hlo_200.le
  nlinarith

open Classical in
theorem weighted_measure_comparison (w : FlatUltrafilterModel) {P : Nat.Primes} (h_le_1176 : 7 ≤ (P : ℕ)) {l : ℝ} (exc_100 : 2 ≤ l)
    {U : ℝ → ℝ≥0} (h_loc_6669 : Measurable U) (dedekind_valuation : ∀ μ, U μ ≤ 1) {f g : ℝ → ℝ≥0} (hfm : Measurable f)
    (hgm : Measurable g) (h_loc_17662 : ∀ μ, (f μ : ℝ) ≤ 3) (hg3 : ∀ μ, (g μ : ℝ) ≤ 3)
    (h_loc_11649 : ∀ e₁ e₂ : characteristic_locus → ZMod (P : ℕ), siegel_uniformization_1 (exi_114 e₁ e₂) →
      int_109 (P : ℕ) (fun i => ((polynomial_bound_by_sixth_power i : ℕ) : ℤ))
               (fun v => l.toNNReal • w.indicator_transform_at_six P U fun ω => e₁ ω + ((polynomial_bound_by_sixth_power v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
        l.toNNReal • (w.indicator_transform_at_six P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.indicator_transform_at_six P g (fun ω => e₁ ω + 2 * e₂ ω)))
    {E₆ E' : characteristic_locus → ZMod ((P : ℕ) ^ 1)} (hE : siegel_uniformization_1 (exi_114 E₆ E')) {y : Fin 3 → w.A.M.F} {d : Fin 3 → ℝ}
    (hy : ∀ v, dist (w.A.map_105 P (y v)) (w.homogeneous_mem_span_of_degree_gt P 1 (fun (_ : Unit) => profile_sequence U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - polynomial_bound_by_sixth_power v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω)) ≤ d v)
    {combine_invariant_families : w.A.M.F} {δ : ℝ}
    (hF : ∀ nd : Fin 3 → OnePoint (prime_field_alg_closure P), Function.Injective nd →
      (∀ v, homogeneous_polynomial_of_coeffs (PrimeDistribution_10.integer_matrix (polynomial_bound_by_sixth_power v)) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) → ∀ s : OnePoint (prime_field_alg_closure P), s ∉ Set.range nd →
      (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : prime_field_alg_closure P) = (weighted_atlas_transform.field_range_le_of_ratios_generate s).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : prime_field_alg_closure P) →
      ∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F,
        dist (w.A.map_105 P combine_invariant_families) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ≤
          ∑ v, dist (w.A.map_105 P (l.toNNReal • y v)) (z (nd v)) + 2 * ((3 : ℕ) : ℝ) + δ + |∑ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average|) :
    dist (w.A.map_105 P (l⁻¹.toNNReal • combine_invariant_families))
        (w.homogeneous_mem_span_of_degree_gt P 1 (Sum.elim (fun (_ : Unit) => profile_sequence f) (fun (_ : Unit) => profile_sequence g))
          (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))) ≤
      ∑ v, d v + (6 + δ) / l := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hlo_200 : 0 < l := by linarith
  set χ : ZMod ((P : ℕ) ^ 1) ≃+* ZMod (P : ℕ) := ZMod.ringEquivCongr (pow_one (P : ℕ)) with hχ
  have h_loc_10909 : ∀ x : ZMod ((P : ℕ) ^ 1), admissible_ray_of_local_bounds (P : ℕ) 0 x = χ x := by
    intro x
    rw [admissible_ray_zero_eq_cast (p := (P : ℕ)) (n := 0) x]
    exact RingHom.congr_fun (RingHom.ext_zmod (ZMod.castHom _ (ZMod (P : ℕ)))
      (χ : ZMod ((P : ℕ) ^ 1) →+* ZMod (P : ℕ))) x
  set e₁ : characteristic_locus → ZMod (P : ℕ) := fun ω => χ (E₆ ω - 6 * E' ω) with he₁
  set e₂ : characteristic_locus → ZMod (P : ℕ) := fun ω => χ (E' ω) with he₂
  have h_loc_7251 : siegel_uniformization_1 (exi_114 e₁ e₂) := by
    let g : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ ZMod (P : ℕ) × ZMod (P : ℕ) :=
      { toFun := fun x => (χ (x.1 - 6 * x.2), χ x.2)
        invFun := fun x => (χ.symm x.1 + 6 * χ.symm x.2, χ.symm x.2)
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
    exact hE.comp (uniform_fibers_of_equiv g)
  have h_loc_17868 : ∀ k : ℕ, k ≤ 6 → ∀ ω,
      admissible_ray_of_local_bounds (P : ℕ) 0 (E₆ ω - ((6 - k : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) = e₁ ω + (k : ZMod (P : ℕ)) * e₂ ω := by
    intro k hk ω
    rw [h_loc_10909]
    simp only [he₁, he₂, Nat.cast_sub hk, map_sub, map_mul, map_natCast, map_ofNat]
    ring
  have h_loc_17930 : ∀ ω, admissible_ray_of_local_bounds (P : ℕ) 0 (E₆ ω) = e₁ ω + 6 * e₂ ω := by
    intro ω
    rw [h_loc_10909]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have htwo : ∀ ω, admissible_ray_of_local_bounds (P : ℕ) 0 (E₆ ω - 4 * E' ω) = e₁ ω + 2 * e₂ ω := by
    intro ω
    rw [h_loc_10909]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have h_loc_25247 : ∀ c : ZMod ((P : ℕ) ^ 1), siegel_uniformization_1 fun ω => E₆ ω - c * E' ω := by
    intro c
    have h := PrimeDistribution_10.uniform_add_mul hE (-c)
    have e : (fun ω => E₆ ω - c * E' ω) = fun ω => E₆ ω + -c * E' ω := by
      funext ω; ring
    rw [e]; exact h
  have hn3 : ∀ v : Fin 3, polynomial_bound_by_sixth_power v ≤ 6 := by
    intro v; fin_cases v <;> simp [polynomial_bound_by_sixth_power]
  have h_cont_63 : ∀ v : Fin 3, w.homogeneous_mem_span_of_degree_gt P 1 (fun (_ : Unit) => profile_sequence U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - polynomial_bound_by_sixth_power v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) =
        w.indicator_transform_at_six P U (fun ω => e₁ ω + ((polynomial_bound_by_sixth_power v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
    intro v
    rw [FlatUltrafilterModel.cone_unit_eq, FlatUltrafilterModel.cone_eq_indicator_transform w h_le_1176 h_loc_6669 ⟨1, dedekind_valuation⟩ (h_loc_25247 _)]
    congr 1
    funext ω
    simp only [Function.comp_apply]
    exact h_loc_17868 _ (hn3 v) ω
  have h_le_1930 : ∀ μ, f μ ≤ 3 := fun μ => by exact_mod_cast h_loc_17662 μ
  have h_le_8637 : ∀ μ, g μ ≤ 3 := fun μ => by exact_mod_cast hg3 μ
  have hT : w.homogeneous_mem_span_of_degree_gt P 1 (Sum.elim (fun (_ : Unit) => profile_sequence f) (fun (_ : Unit) => profile_sequence g))
        (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω)) =
      w.indicator_transform_at_six P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.indicator_transform_at_six P g (fun ω => e₁ ω + 2 * e₂ ω) := by
    rw [FlatUltrafilterModel.two_component_family_eq_cone_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [FlatUltrafilterModel.cone_eq_indicator_transform w h_le_1176 hfm ⟨3, h_le_1930⟩ (siegel_uniformization_1.exists_level_three_translate hE),
      FlatUltrafilterModel.cone_eq_indicator_transform w h_le_1176 hgm ⟨3, h_le_8637⟩ (h_loc_25247 4)]
    have h_loc_21023 : (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E₆) = fun ω => e₁ ω + 6 * e₂ ω := funext h_loc_17930
    have nor_101 : (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ fun ω => E₆ ω - 4 * E' ω) = fun ω => e₁ ω + 2 * e₂ ω := funext htwo
    rw [h_loc_21023, nor_101]
  set nd : Fin 3 → OnePoint (prime_field_alg_closure P) := fun v => ((((polynomial_bound_by_sixth_power v : ℕ) : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) with hnd
  set scaled_pair_sum : Fin 3 → (w.A.res P).M.F :=
    fun v => l.toNNReal • w.indicator_transform_at_six P U fun ω => e₁ ω + ((polynomial_bound_by_sixth_power v : ℕ) : ZMod (P : ℕ)) * e₂ ω with outside_exceptional_primes
  have hinj : Function.Injective nd := OnePoint.coe_injective.comp (int_cast_injective_of_seven_le h_le_1176)
  set z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := fun x => scaled_pair_sum (Function.invFun nd x) with h_arg_1171
  have bounded_specialize_integer_variables : ∀ v, z (nd v) = scaled_pair_sum v := by
    intro v
    show scaled_pair_sum (Function.invFun nd (nd v)) = scaled_pair_sum v
    rw [Function.leftInverse_invFun hinj v]
  have height_bihomogeneous_le : ∀ v, homogeneous_polynomial_of_coeffs (PrimeDistribution_10.integer_matrix (polynomial_bound_by_sixth_power v)) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0 := by
    intro v
    simp [homogeneous_polynomial_of_coeffs, PrimeDistribution_10.integer_matrix, weighted_atlas_transform.field_range_le_of_ratios_generate, hnd]
  have h_loc_13763 : (((6 : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) ∉ Set.range nd := by
    rintro ⟨v, wed_100⟩
    have h1 : (((polynomial_bound_by_sixth_power v : ℕ) : ℤ) : prime_field_alg_closure P) = ((6 : ℤ) : prime_field_alg_closure P) := OnePoint.coe_injective wed_100
    have h3 : (((6 - ((polynomial_bound_by_sixth_power v : ℕ) : ℤ)) : ℤ) : prime_field_alg_closure P) = 0 := by
      rw [Int.cast_sub, ← h1, sub_self]
    rw [CharP.intCast_eq_zero_iff (prime_field_alg_closure P) (P : ℕ)] at h3
    have h_le_6051 : polynomial_bound_by_sixth_power v ≤ 3 := by fin_cases v <;> simp [polynomial_bound_by_sixth_power]
    have hpos : (0 : ℤ) < 6 - ((polynomial_bound_by_sixth_power v : ℕ) : ℤ) := by omega
    have hle := Int.le_of_dvd hpos h3
    have hP : (7 : ℤ) ≤ ((P : ℕ) : ℤ) := by exact_mod_cast h_le_1176
    omega
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (weighted_atlas_transform.field_range_le_of_ratios_generate (((6 : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : prime_field_alg_closure P) =
      (weighted_atlas_transform.field_range_le_of_ratios_generate (((6 : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : prime_field_alg_closure P) := by
    simp [weighted_atlas_transform.field_range_le_of_ratios_generate]
  have h_ne_zero_193 := hF nd hinj height_bihomogeneous_le _ h_loc_13763 exists_ad_nilpotent_eigenvector_of_row_pairings z
  have hinf : finite_point_modification (P : ℕ) (Finset.univ.image nd) z (((6 : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) =
      l.toNNReal • (w.indicator_transform_at_six P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.indicator_transform_at_six P g (fun ω => e₁ ω + 2 * e₂ ω)) := by
    rw [hnd, PrimeDistribution_10.finite_point_modification_of_agreement P scaled_pair_sum z bounded_specialize_integer_variables]
    exact h_loc_11649 e₁ e₂ h_loc_7251
  rw [hinf] at h_ne_zero_193
  have hsum : ∑ v, dist (w.A.map_105 P (l.toNNReal • y v)) (z (nd v)) ≤ l * ∑ v, d v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [bounded_specialize_integer_variables]
    simp only [outside_exceptional_primes]
    rw [← h_cont_63 v, DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul, Real.coe_toNNReal _ hlo_200.le]
    exact mul_le_mul_of_nonneg_left (hy v) hlo_200.le
  have h_loc_21451 : ∑ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [bounded_specialize_integer_variables]
    simp only [outside_exceptional_primes]
    rw [← h_cont_63 v, Mri_100.residue_weight_eq_succ,
      w.projection_coloring_eq_zero_1 P h_le_1176 (fun _ => profile_sequence_bound h_loc_6669 ⟨1, dedekind_valuation⟩) (PrimeDistribution_10.uniform_single_coordinate (h_loc_25247 _)), mul_zero]
  rw [h_loc_21451, abs_zero, add_zero] at h_ne_zero_193
  have hinv : l⁻¹.toNNReal * l.toNNReal = 1 := by
    rw [← Real.toNNReal_mul (inv_nonneg.mpr hlo_200.le), inv_mul_cancel₀ hlo_200.ne', Real.toNNReal_one]
  have hlo_120 : w.indicator_transform_at_six P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.indicator_transform_at_six P g (fun ω => e₁ ω + 2 * e₂ ω) =
      l⁻¹.toNNReal • (l.toNNReal • (w.indicator_transform_at_six P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
        w.indicator_transform_at_six P g (fun ω => e₁ ω + 2 * e₂ ω))) := by
    rw [smul_smul, hinv, one_smul]
  rw [hT, hlo_120, DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul, Real.toNNReal_inv, NNReal.coe_inv,
    Real.coe_toNNReal _ hlo_200.le]
  have key : dist (w.A.map_105 P combine_invariant_families) (l.toNNReal • (w.indicator_transform_at_six P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
      w.indicator_transform_at_six P g (fun ω => e₁ ω + 2 * e₂ ω))) ≤ l * ∑ v, d v + (6 + δ) := by
    have abv_100 : (2 : ℝ) * ((3 : ℕ) : ℝ) = 6 := by norm_num
    linarith
  calc l⁻¹ * dist (w.A.map_105 P combine_invariant_families) _ ≤ l⁻¹ * (l * ∑ v, d v + (6 + δ)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.mpr hlo_200.le)
    _ = ∑ v, d v + (6 + δ) / l := by field_simp

end PrimePlaceMeasure

end com_125
