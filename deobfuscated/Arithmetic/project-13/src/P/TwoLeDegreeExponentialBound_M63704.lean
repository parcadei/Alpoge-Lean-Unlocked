import P.FiniteIndexData_M35784
import P.TwoLeAbsNormMaximalIdeal_M95314

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error
open NumberField Module w_arith.translated_modular_norm
open scoped nonZeroDivisors

namespace absolute_value_reduction

variable {F : Type} [Field F] [NumberField F]

theorem house_le_of_forall_infinite_place_1 (x : F) (B : ℝ) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ x‖₊)
  rw [house_eq_sup', hφ, coe_nnnorm, ← InfinitePlace.apply]
  exact h _

theorem log_discriminant_nonneg_3 : 0 ≤ log_discriminant F :=
  div_nonneg w_arith.IndependentTriple.polynomial_global_condition.log_abs_number_field_discr_nonneg_1 (Nat.cast_nonneg _)

theorem log_degree_bound_le_twice_height : Real.log (degree_exponential_bound F) ≤ 2 * logarithmic_field_height F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hL := log_discriminant_nonneg_3 (F := F)
  have hl := Real.log_nonneg hd
  have h2 := Real.log_two_lt_d9
  rw [degree_exponential_bound, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
    Real.log_exp, Real.log_pow, logarithmic_field_height]
  push_cast
  nlinarith

theorem two_le_degree_exponential_bound : 2 ≤ degree_exponential_bound F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have he : 1 ≤ Real.exp (log_discriminant F) := Real.one_le_exp log_discriminant_nonneg_3
  have has_deriv_at_linear_mul_difference : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  rw [degree_exponential_bound]
  nlinarith

end absolute_value_reduction

open w_arith.IndependentTriple.polynomial_global_condition absolute_value_reduction in
theorem absolute_value_reduction_holds : absolute_value_reduction := by
  intro h_loc_3699 F _ _ n A hA hfin hn
  classical
  have form_nonneg_of_mem : ∀ w, 0 ≤ n w := fun w => (hn w).elim (fun h => h.ge)
      (fun h => (log_abs_norm_pos_1 w).le.trans h)
  set T := hfin.toFinset with hT
  have hsum : ∑ᶠ w, n w = ∑ w ∈ T, n w := finsum_eq_sum _ hfin
  have h_loc_544 : 0 ≤ ∑ᶠ w, n w := finsum_nonneg form_nonneg_of_mem
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hd : (0 : ℝ) < finrank ℚ F := by linarith
  have hE : 0 ≤ logarithmic_field_height F :=
    add_nonneg (by linarith [Real.log_nonneg exists_normalized_moment_derivative]) (log_discriminant_nonneg_3 (F := F))
  have hrhs : 0 ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F := div_nonneg (by linarith) hd.le
  by_cases h_loc_17865 : T = ∅
  · refine ⟨1, ∅, one_ne_zero, ?_, by simp, ?_, ?_⟩
    · have h1 : lie_hom_of_commutator (1 : 𝓞 F) = 0 := by
        rw [lie_hom_of_commutator, max_eq_left (house_le_of_forall_infinite_place_1 _ _ fun w => by simp), Real.log_one]
      rw [h1]
      linarith
    · intro w _
      left
      by_contra h
      have hw : w ∈ T := hfin.mem_toFinset.mpr h
      rw [h_loc_17865] at hw
      exact absurd hw (Finset.notMem_empty w)
    · rw [Finset.sum_empty]
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  set k : FinitePlace F → ℕ := fun w =>
    ⌈n w / (A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))⌉₊ with hk
  choose a ha ha' using fun w => exists_mem_pow_not_mem_succ w (k w)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T)
      (fun w => w.maximalIdeal.asIdeal)
    (fun w => k w + 1) (fun w _ => w.maximalIdeal.prime)
    (fun i _ j _ hij h => hij (FinitePlace.maximalIdeal_injective
        (IsDedekindDomain.HeightOneSpectrum.ext h)))
    (fun w => a w)
  set J : Ideal (𝓞 F) := ∏ w ∈ T, w.maximalIdeal.asIdeal ^ (k w + 1) with blo_104
  have h_loc_16021 : J ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun w _ =>
        pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact w.maximalIdeal.ne_bot)
  have h_le_7274 : ∀ w ∈ T, J ≤ w.maximalIdeal.asIdeal ^ (k w + 1) := fun w hw =>
    Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun v => v.maximalIdeal.asIdeal ^ (k v + 1)) hw)
  have hx1 : (1 : ℝ) ≤ (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => h_loc_16021 (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  set N₀ : ℝ := (Ideal.absNorm J : ℝ) ^ ((finrank ℚ F : ℝ)⁻¹) with hN₀
  have h_le_7843 : 1 ≤ N₀ := Real.one_le_rpow hx1 (inv_nonneg.mpr hd.le)
  have height_bound_prod : ∏ w : InfinitePlace F, N₀ ^ w.mult = (Ideal.absNorm J : ℝ) := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      Real.rpow_inv_natCast_pow (by linarith) finrank_pos.ne']
  have h_lt_781 : (J : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := (FractionalIdeal.coeIdeal_ne_zero).mpr h_loc_16021
  obtain ⟨u', hu', nonvanishing_on_closed_ball_of_frequently⟩ := h_loc_3699 F (J : FractionalIdeal (𝓞 F)⁰ F) (fun _ => N₀) h_lt_781
      (fun _ => by linarith)
    (by rw [FractionalIdeal.coeIdeal_absNorm, height_bound_prod, Rat.cast_natCast]) (mixedEmbedding F (y : F))
  obtain ⟨j, hj, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu'
  set z : 𝓞 F := y - j with hz
  have hzw : ∀ w ∈ T, z ∈ w.maximalIdeal.asIdeal ^ k w ∧
      z ∉ w.maximalIdeal.asIdeal ^ (k w + 1) := by
    intro w hw
    have hy' := exact_ideal_order_of_congr _ _ (ha w) (ha' w) (hy w hw)
    apply exact_ideal_order_of_congr _ _ hy'.1 hy'.2
    have hzy : z - y = -j := by rw [hz]; ring
    rw [hzy]
    exact neg_mem (h_le_7274 w hw hj)
  have h_loc_2755 : ∀ w : InfinitePlace F, w (z : F) ≤ degree_exponential_bound F * N₀ := by
    intro w
    have h := nonvanishing_on_closed_ball_of_frequently w
    have e : ((z : 𝓞 F) : F) = (y : F) - algebraMap (𝓞 F) F j := by rw [hz]; push_cast; rfl
    rwa [← map_sub, mixedEmbedding.normAtPlace_apply, ← e] at h
  obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr h_loc_17865
  have h_loc_8439 : z ≠ 0 := by
    intro h0
    exact (hzw w₀ hw₀).2 (h0 ▸ Ideal.zero_mem _)
  have com_102 : ∀ w ∈ T, w (z : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k w)⁻¹ :=
    fun w hw => finite_place_eq_inv_norm_pow w z _ (hzw w hw).1 (hzw w hw).2
  have exh_100 : ∀ w ∈ T, -Real.log (w (z : F)) =
      k w * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    intro w hw
    rw [com_102 w hw, Real.log_inv, Real.log_pow, neg_neg]
  have hpos : ∀ w ∈ T, 0 < n w := fun w hw =>
    lt_of_le_of_ne (form_nonneg_of_mem w) (Ne.symm (hfin.mem_toFinset.mp hw))
  have h_loc_15676 : ∀ w ∈ T, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w := fun w hw =>
    (hn w).resolve_left (hpos w hw).ne'
  have hb := fun w (hw : w ∈ T) => ceil_interval_bounds hA (hpos w hw) (log_abs_norm_pos_1 w)
  have val_151 : ∀ w ∈ T, 1 ≤ k w := fun w hw =>
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos (hpos w hw) (by
      have := log_abs_norm_pos_1 w
      have : (0 : ℝ) < A := by exact_mod_cast hA
      positivity))).ne'
  refine ⟨z, T.filter fun w => 2 ≤ k w, h_loc_8439, ?_, ?_, ?_, ?_⟩
  · have h_le_8402 : Real.log (Ideal.absNorm J : ℝ) ≤ 3 * ∑ᶠ w, n w := by
      rw [blo_104, map_prod]
      simp_rw [map_pow]
      rw [Nat.cast_prod, Real.log_prod (fun w _ => by
        have := two_le_abs_norm_maximal_ideal w
        exact_mod_cast pow_ne_zero _ (by omega : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0)), hsum,
            Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w hw
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      exact (hb w hw).2.1 (h_loc_15676 w hw)
    have hμ := two_le_degree_exponential_bound (F := F)
    have hlh : lie_hom_of_commutator z ≤ Real.log (degree_exponential_bound F) + Real.log N₀ := by
      rw [lie_hom_of_commutator, ← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by positivity)
          (max_le (by nlinarith) (house_le_of_forall_infinite_place_1 _ _ h_loc_2755))
    have hN : Real.log N₀ ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F := by
      rw [hN₀, Real.log_rpow (by linarith), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right h_le_8402 hd.le
    linarith [log_degree_bound_le_twice_height (F := F)]
  · intro w hw
    obtain ⟨h_mem_1890, valuation_condition_of_analytic_hypotheses⟩ := Finset.mem_filter.mp hw
    refine ⟨?_, ?_⟩
    · rw [com_102 w h_mem_1890]
      apply inv_lt_one_of_one_lt₀
      apply one_lt_pow₀ _ (by omega)
      have := two_le_abs_norm_maximal_ideal w
      exact_mod_cast (show 1 < Ideal.absNorm w.maximalIdeal.asIdeal by omega)
    · rw [exh_100 w h_mem_1890]
      exact (hb w h_mem_1890).1
  · intro w hw
    by_cases h_mem_1890 : w ∈ T
    · right
      have valuation_condition_of_analytic_hypotheses : k w = 1 := by
        have := val_151 w h_mem_1890
        by_contra h
        exact hw (Finset.mem_filter.mpr ⟨h_mem_1890, by omega⟩)
      refine ⟨by rw [com_102 w h_mem_1890, valuation_condition_of_analytic_hypotheses, pow_one], ?_⟩
      have := (hb w h_mem_1890).1
      rw [show ⌈n w / (A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))⌉₊ = 1 from valuation_condition_of_analytic_hypotheses] at this
      simpa using this
    · left
      by_contra h
      exact h_mem_1890 (hfin.mem_toFinset.mpr h)
  · calc ∑ w ∈ T.filter (fun w => 2 ≤ k w), -Real.log (w (z : F))
        ≤ ∑ w ∈ T.filter (fun w => 2 ≤ k w), 2 * n w / A := by
          apply Finset.sum_le_sum
          intro w hw
          obtain ⟨h_mem_1890, valuation_condition_of_analytic_hypotheses⟩ := Finset.mem_filter.mp hw
          rw [exh_100 w h_mem_1890]
          exact (hb w h_mem_1890).2.2 valuation_condition_of_analytic_hypotheses
      _ ≤ ∑ w ∈ T, 2 * n w / A :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun w _ _ => div_nonneg (by linarith [form_nonneg_of_mem w]) (Nat.cast_nonneg _))
      _ = 2 * (∑ᶠ w, n w) / A := by
          rw [hsum, Finset.mul_sum, Finset.sum_div]

end w_arith.AllDegreesForm_1.height_bound_with_error
