module
public import P.SiegelScaleEstimate_M48164
import P.ResidueCarryProbabilityLe_M19820
import P.UniformBoundOfGeneratedAlgebra_M34049
import P.DistResidueMapLe_M30227
import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

theorem weighted_fiber_estimate_add_1 (ω : indexed_polynomial_family_parameter_condition) {a b : w.A.M.F} {G o : ℝ} (hG : 100 ≤ G) (hΛ : G ^ 10 ≤ ω.Λ)
    (ha : w.WeightedFiberEstimate a G G o) (hb : w.WeightedFiberEstimate b G G o) :
    w.WeightedFiberEstimate (a ⊞₂ b) (G + G + 1 / G) (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) (2 * o + 1 / G) ∧
      ω.hol_101 (1 / G) fun P => dist (w.A.map_105 P (a ⊞₂ b)) (w.A.map_105 P a ⊞₂ w.A.map_105 P b) ≤ 4 * o + 2 / G := by
  obtain ⟨u, hu, hua⟩ := ha
  obtain ⟨v, wed_100, hvb⟩ := hb
  have hne_106 : 0 < G := by linarith
  have hδ1 : 1 / G ≤ 1 := by rw [div_le_one hne_106]; linarith
  obtain ⟨z, hz, h_diff_64, h_le_1494⟩ :=
    uniform_bound_of_generated_algebra w.exists_bihomogeneous_coordinates ω hG le_rfl hδ1 le_rfl le_rfl le_rfl le_rfl hΛ hu wed_100
  have height_bound_scaled_monomial : dist (u ⊞₂ v) (a ⊞₂ b) ≤ o + o := (dist_translate_scaled_sum u v a b).trans (add_le_add hua hvb)
  have hd : dist z (a ⊞₂ b) ≤ 2 * o + 1 / G := by
    have := dist_triangle z (u ⊞₂ v) (a ⊞₂ b)
    linarith
  refine ⟨⟨z, hz, hd⟩, indexed_polynomial_family_parameter_condition.hol_101.mono ω h_le_1494 le_rfl fun P _ hP => ?_⟩
  have h1 : dist (w.A.map_105 P (a ⊞₂ b)) (w.A.map_105 P z) ≤ 2 * o + 1 / G := by
    rw [dist_comm]; exact (w.dist_residue_map_le_1 P z (a ⊞₂ b)).trans hd
  have h2 : dist (w.A.map_105 P u ⊞₂ w.A.map_105 P v) (w.A.map_105 P a ⊞₂ w.A.map_105 P b) ≤ o + o :=
    (dist_translate_scaled_sum _ _ _ _).trans (add_le_add ((w.dist_residue_map_le_1 P u a).trans hua) ((w.dist_residue_map_le_1 P v b).trans hvb))
  have h3 := dist_triangle4 (w.A.map_105 P (a ⊞₂ b)) (w.A.map_105 P z) (w.A.map_105 P u ⊞₂ w.A.map_105 P v)
    (w.A.map_105 P a ⊞₂ w.A.map_105 P b)
  have e2 : 2 / G = 2 * (1 / G) := by ring
  linarith [hP.1]

theorem log_growth_polynomial_bound {G Λ ε : ℝ} (hG : 100 ≤ G) (hΛ : G ^ 20 ≤ Λ) (hε : ε ≤ 1 / 10) :
    1 / 4 + ε + ε + ε + 1 / G + 1 / G +
        ((G + G + 10 ^ 4 * (G + G + 1) * Real.log G) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) +
            2000 * G ^ 2 * (2 * G ^ 2 / (1 / G))) / (1 / (8 * G ^ 4) * Λ) < 1 := by
  have hne_106 : 0 < G := by linarith
  have exh_100 : Real.log G ≤ G := (Real.log_le_sub_one_of_pos hne_106).trans (by linarith)
  have hle_124 : 0 ≤ Real.log G := Real.log_nonneg (by linarith)
  have lift_compatibility_1 : (10 : ℝ) ^ 6 ≤ G ^ 3 := by
    have : (100 : ℝ) ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ (by norm_num) hG 3
    norm_num at this ⊢; linarith
  have hB : (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) ≤ 10 ^ 5 * G ^ 2 := by
    have : 10 ^ 4 * (G + G + 1) * Real.log G ≤ 10 ^ 4 * (G + G + 1) * G :=
      mul_le_mul_of_nonneg_left exh_100 (by positivity)
    nlinarith
  have hnum : (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) +
      2000 * G ^ 2 * (2 * G ^ 2 / (1 / G)) ≤ 5000 * G ^ 5 := by
    have e1 : 2000 * G ^ 2 * (2 * G ^ 2 / (1 / G)) = 4000 * G ^ 5 := by field_simp; ring
    have e2 : 2 * (10 ^ 5 * G ^ 2) ≤ 1000 * G ^ 5 := by
      have : G ^ 5 = G ^ 2 * G ^ 3 := by ring
      rw [this]; nlinarith [pow_pos hne_106 2]
    rw [e1]; linarith
  have h_loc_1520 : (10 : ℝ) ^ 22 ≤ G ^ 11 := by
    have : (100 : ℝ) ^ 11 ≤ G ^ 11 := pow_le_pow_left₀ (by norm_num) hG 11
    norm_num at this ⊢; linarith
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < 1 / (8 * G ^ 4) * Λ := by positivity
  have h_loc_19293 : ((G + G + 10 ^ 4 * (G + G + 1) * Real.log G) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) +
      2000 * G ^ 2 * (2 * G ^ 2 / (1 / G))) / (1 / (8 * G ^ 4) * Λ) ≤ 1 / 100 := by
    rw [div_le_iff₀ hden]
    have : 5000 * G ^ 5 ≤ 1 / 100 * (1 / (8 * G ^ 4) * Λ) := by
      rw [show 1 / 100 * (1 / (8 * G ^ 4) * Λ) = Λ / (800 * G ^ 4) by field_simp <;> norm_num]
      rw [le_div_iff₀ (by positivity)]
      have : 5000 * G ^ 5 * (800 * G ^ 4) = 4000000 * G ^ 9 := by ring
      rw [this]
      have h_le_6587 : G ^ 20 = G ^ 9 * G ^ 11 := by ring
      have : 4000000 * G ^ 9 ≤ G ^ 9 * G ^ 11 := by nlinarith [pow_pos hne_106 9]
      linarith
    linarith
  have h_ne_zero_631 : 1 / G ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hne_106 (by norm_num)]; linarith
  linarith

theorem combined_error_le_inv_cbrt {T G o : ℝ} (hT : (10 : ℝ) ^ 12 ≤ T) (hle_120 : T ≤ G) (ho : o ≤ T ^ (-(1 / 2 : ℝ))) :
    12 * o + 17 / G ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have adj_101 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hs : (100 : ℝ) ≤ T ^ (1 / 6 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hT (show (0 : ℝ) ≤ 1 / 6 by norm_num)
    have e : ((10 : ℝ) ^ 12) ^ (1 / 6 : ℝ) = 100 := by
      rw [show ((10 : ℝ) ^ 12) = (100 : ℝ) ^ (6 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  set t := T ^ (-(1 / 3 : ℝ)) with ht
  have exc_101 : 0 < t := Real.rpow_pos_of_pos adj_101 _
  have h12 : T ^ (-(1 / 2 : ℝ)) = t * (T ^ (1 / 6 : ℝ))⁻¹ := by
    rw [ht, ← Real.rpow_neg adj_101.le, ← Real.rpow_add adj_101]; norm_num
  have h1 : (T ^ (1 / 6 : ℝ))⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hG : 1 / G ≤ t * (1 / 100) := by
    have hTi : T⁻¹ = t * (T ^ (2 / 3 : ℝ))⁻¹ := by
      rw [ht, ← Real.rpow_neg adj_101.le, ← Real.rpow_add adj_101, ← Real.rpow_neg_one]; norm_num
    have h23 : (100 : ℝ) ≤ T ^ (2 / 3 : ℝ) := by
      have : T ^ (2 / 3 : ℝ) = (T ^ (1 / 6 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
      rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num) hs 4]
    have : 1 / G ≤ T⁻¹ := by
      rw [one_div]; exact inv_anti₀ adj_101 hle_120
    rw [hTi] at this
    have h2 : (T ^ (2 / 3 : ℝ))⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have ho' : o ≤ t * (1 / 100) := ho.trans (by rw [h12]; exact mul_le_mul_of_nonneg_left h1 exc_101.le)
  rw [pow_one]
  have : 17 / G = 17 * (1 / G) := by ring
  rw [this]; nlinarith

theorem small_family_modulus_estimate (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {τ' : ℝ} (hτ : 0 < τ') (h_mem_2368 : τ' ≤ sc.τ)
    (h_cont_80 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_le_4437 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : Inv_100 w (∀ α, ZMod (Q α))} {y : Inv_100 w (∀ α, ZMod (q α))} {δ ε : ℝ} (hε : ε ≤ 1 / 10)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (h_loc_11378 : FiniteIndexData.cartier_image_condition ξ sc.G sc.G o) (hyR : FiniteIndexData.cartier_image_condition y sc.G sc.G o)
    {h_loc_14195 yp : ∀ P : Nat.Primes, (characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_mem_2080 : ∀ P, Eqv (h_loc_14195 P)) (h_loc_18099 : ∀ P, Eqv (yp P)) (hξ : siegel_scale_estimate sc τ' ξ h_loc_14195 ε) (hy : siegel_scale_estimate sc τ' y yp ε)
    (hD : sc.ω.hol_101 (1 / 4) fun P => observable_family_close δ (h_loc_14195 P) (yp P)) :
    Le combine_residue_families_1 ξ y (δ + 4 * ε + 4 * o + prime_power_residue_family_condition.neg_mul_error_bound sc 1) := by
  have hG : 100 ≤ sc.G := sc.hundred_le_thirtieth_power.trans sc.cubic_splitting_bound
  have hne_106 : 0 < sc.G := by linarith
  have h_le_1936 : (10 : ℝ) ^ 12 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have he1 : sc.e ≤ 1 := sc.linear_count_le_log_cube.trans (by rw [div_le_one (by linarith [sc.hundred_le_thirtieth_power])]; linarith [sc.hundred_le_thirtieth_power])
  have h_le_8214 : sc.G ^ 20 ≤ sc.ω.Λ := by
    refine le_trans (pow_le_pow_left₀ hne_106.le ?_ 20) sc.bound_trans_eq
    rw [le_div_iff₀ sc.ramification_index_pos]; nlinarith [mul_le_mul_of_nonneg_left he1 hne_106.le]
  have h_loc_3601 : sc.G ^ 10 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) h_le_8214
  have hτ1 : τ' ≤ 1 := by
    refine h_mem_2368.trans (le_trans sc.tau_eq_1 (pow_le_one₀ (div_nonneg sc.ramification_index_pos.le (by linarith [sc.hundred_le_thirtieth_power])) ?_))
    rw [div_le_one (by linarith [sc.hundred_le_thirtieth_power])]; linarith [sc.hundred_le_thirtieth_power]
  refine ⟨fun d => ?_, fun A X h_le_5470 => ?_⟩
  · have : (fun a : ∀ α, ZMod (Q α) => combine_residue_families_1 a d) = fun a => a + fun α => ((d α).val : ZMod (Q α)) := by
      funext a; rfl
    rw [this]
    exact (Equiv.addRight _).bijective
  ·
    let sh : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun p => (combine_residue_families_1 p.1 p.2, p.2)
        invFun := fun p => (p.1 - fun α => ((p.2 α).val : ZMod (Q α)), p.2)
        left_inv := fun p => Prod.ext (funext fun α => by simp [combine_residue_families_1]) rfl
        right_inv := fun p => Prod.ext (funext fun α => by simp [combine_residue_families_1]) rfl }
    have h_loc_143 : siegel_uniformization_1 (exi_114 (fun o => combine_residue_families_1 (A o) (X o)) X) := FiniteMeasureModels.siegel_uniformization_comp_equiv h_le_5470 sh
    have hA : siegel_uniformization_1 A := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_le_5470
    have hX : siegel_uniformization_1 X := FiniteMeasureModels.uniformization_right h_le_5470
    have hAs : siegel_uniformization_1 fun o => combine_residue_families_1 (A o) (X o) := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_143
    obtain ⟨hx, h_le_8669⟩ := weighted_fiber_estimate_add_1 sc.ω hG h_loc_3601 (h_loc_11378 A hA) (hyR X hX)
    obtain ⟨hx', h_loc_3092⟩ := weighted_fiber_estimate_add_1 sc.ω hG h_loc_3601 (h_loc_11378 _ hAs) (hyR X hX)
    have h1 := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω hD (hξ A hA)
    have h2 := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω h1 (hξ _ hAs)
    have h3 := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω h2 (hy X hX)
    have h4 := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω h3 h_le_8669
    have szp_100 := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω h4 h_loc_3092
    have h_loc_10644 : sc.ω.hol_101 (1 / 4 + ε + ε + ε + 1 / sc.G + 1 / sc.G) fun P =>
        dist (w.A.map_105 P (ξ.Y A ⊞₂ y.Y X)) (w.A.map_105 P (ξ.Y (fun o => combine_residue_families_1 (A o) (X o)) ⊞₂ y.Y X)) ≤
          δ + 4 * ε + 8 * o + 4 / sc.G := by
      refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω szp_100 le_rfl fun P hP h => ?_
      obtain ⟨⟨⟨⟨⟨h_loc_16413, hsA⟩, h_arg_11183⟩, h_le_2865⟩, hr0⟩, hr1⟩ := h
      have h_loc_19448 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.exists_computable_growth_exponent P hP).2 _
      have hm : ∀ α, 10 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ τ' * q α := fun α => by
        push_cast; linarith [hq α]
      obtain ⟨E, E', h_loc_108, h_loc_3274, h_loc_16937, h_mem_1776⟩ := ResidueIntervals.uniform_pair_residue_bound h_le_5470 hτ1 hm hQ
      have h_loc_22855 : siegel_uniformization_1 E := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_108
      have h_loc_19829 : siegel_uniformization_1 E' := FiniteMeasureModels.uniformization_right h_loc_108
      let pl : (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) ≃
          (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) :=
        { toFun := fun p => (p.1 + p.2, p.2)
          invFun := fun p => (p.1 - p.2, p.2)
          left_inv := fun p => Prod.ext (by simp) rfl
          right_inv := fun p => Prod.ext (by simp) rfl }
      have h_surj_19 : siegel_uniformization_1 (exi_114 (fun o => E o + E' o) E') := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_108 pl
      have h_ne_zero_275 : siegel_uniformization_1 fun o => E o + E' o := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_surj_19
      have d1 := hsA E h_loc_22855 h_loc_3274
      have d2 := h_le_2865 E' h_loc_19829 h_loc_16937
      have d3 := h_arg_11183 (fun o => E o + E' o) h_ne_zero_275 h_mem_1776
      have analytic_complexity_bound := h_loc_16413 E E' h_loc_108
      have adjoin_bound_of_polynomial_relation : dist (w.A.map_105 P (ξ.Y A) ⊞₂ w.A.map_105 P (y.Y X))
          ((w.core P).exi_102 (h_loc_14195 P E ⊞₂ yp P E')) ≤ ε + ε := by
        rw [(w.core P).map_pair_add]; exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add d1 d2)
      have pulled_back_operator_condition : dist (w.A.map_105 P (ξ.Y (fun o => combine_residue_families_1 (A o) (X o))) ⊞₂ w.A.map_105 P (y.Y X))
          ((w.core P).exi_102 (h_loc_14195 P (fun o => E o + E' o) ⊞₂ yp P E')) ≤ ε + ε := by
        rw [(w.core P).map_pair_add]; exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add d3 d2)
      have bounded_polynomial_projection : dist ((w.core P).exi_102 (h_loc_14195 P E ⊞₂ yp P E'))
          ((w.core P).exi_102 (h_loc_14195 P (fun o => E o + E' o) ⊞₂ yp P E')) ≤ δ := by
        rw [(w.core P).coordinate_map_isometry.dist_eq, dist_comm]; exact analytic_complexity_bound
      have t1 := dist_triangle4 (w.A.map_105 P (ξ.Y A ⊞₂ y.Y X)) (w.A.map_105 P (ξ.Y A) ⊞₂ w.A.map_105 P (y.Y X))
        ((w.core P).exi_102 (h_loc_14195 P E ⊞₂ yp P E')) ((w.core P).exi_102 (h_loc_14195 P (fun o => E o + E' o) ⊞₂ yp P E'))
      have h_loc_7124 := (dist_comm _ _).le.trans pulled_back_operator_condition
      have h_le_6257 := (dist_comm _ _).le.trans hr1
      have t2 := dist_triangle ((w.core P).exi_102 (h_loc_14195 P (fun o => E o + E' o) ⊞₂ yp P E'))
        (w.A.map_105 P (ξ.Y (fun o => combine_residue_families_1 (A o) (X o))) ⊞₂ w.A.map_105 P (y.Y X))
        (w.A.map_105 P (ξ.Y (fun o => combine_residue_families_1 (A o) (X o)) ⊞₂ y.Y X))
      have matrix_submodule_bound_combined := dist_triangle (w.A.map_105 P (ξ.Y A ⊞₂ y.Y X))
        ((w.core P).exi_102 (h_loc_14195 P (fun o => E o + E' o) ⊞₂ yp P E'))
        (w.A.map_105 P (ξ.Y (fun o => combine_residue_families_1 (A o) (X o)) ⊞₂ y.Y X))
      have e2 : 2 / sc.G = 2 * (1 / sc.G) := by ring
      have finite_prime_condition_of_max_valuation_diff : 4 / sc.G = 4 * (1 / sc.G) := by ring
      linarith
    have hS : sc.G + sc.G + 1 / sc.G + 2 * (1 / sc.G) ≤ sc.G ^ 2 := by
      have : 1 / sc.G ≤ 1 := by rw [div_le_one hne_106]; linarith
      nlinarith
    have key := w.weighted_fiber_comparison (δ := 1 / sc.G) (S := sc.G ^ 2) (K := 1 / (8 * sc.G ^ 4)) hx hx'
      (by positivity) hS hS (by positivity) sc.ω h_loc_10644 (log_growth_polynomial_bound hG h_le_8214 hε)
    have hsq : Real.sqrt (8 * sc.G ^ 2 * (1 / (8 * sc.G ^ 4))) = 1 / sc.G := by
      rw [show 8 * sc.G ^ 2 * (1 / (8 * sc.G ^ 4)) = (1 / sc.G) ^ 2 by field_simp]
      exact Real.sqrt_sq (by positivity)
    have hlo_101 := combined_error_le_inv_cbrt h_le_1936 sc.cubic_splitting_bound ho
    have : prime_power_residue_family_condition.neg_mul_error_bound sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
    rw [hsq] at key
    rw [this]
    have finite_prime_condition_of_max_valuation_diff : 4 / sc.G = 4 * (1 / sc.G) := by ring
    have h_le_6009 : 17 / sc.G = 17 * (1 / sc.G) := by ring
    linarith

end ExtendedRiemannHypothesis_1.Full_1
