import P.FiniteIndexData_M35784

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error
open NumberField Module w_arith.AllDegreesForm_1
open AbcStatement_1 (ht)
open w_arith.translated_modular_norm (lie_hom_of_commutator)
open scoped nonZeroDivisors

namespace finite_bound_of_ideal_bounds

variable {F : Type} [Field F] [NumberField F]

theorem log_height_le_log_add_log {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ v : InfinitePlace F, v (x : F) ≤ B) :
    lie_hom_of_commutator x ≤ Real.log B := by
  unfold lie_hom_of_commutator
  refine Real.log_le_log (by positivity) (max_le hB ?_)
  rw [house, pi_norm_le_iff_of_nonneg (by linarith)]
  intro φ
  rw [canonicalEmbedding.apply_at]
  simpa [InfinitePlace.apply] using h (InfinitePlace.mk φ)

theorem finite_place_eval_bound (w : FinitePlace F) (t : 𝓞 F) : w (t : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) t

def extended_coordinate {φ : Type} (x : φ → F) : Option φ → F := fun i => i.elim 1 x

theorem exists_clear_denominators {φ : Type} [Fintype φ] (x : φ → F) :
    ∃ (n : ℕ) (y : Option φ → 𝓞 F), n ≠ 0 ∧ ∀ i, (y i : F) = n * extended_coordinate x i := by
  classical
  choose m hm _ hmi using fun f => exists_nat_le_mulHeight₁ (x f)
  have log_height_nat_cast_le_finrank_mul : ∀ k : ℕ, IsIntegral ℤ (k : F) := fun k => by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := F) (x := (k : ℤ)))
  have hint : ∀ i, IsIntegral ℤ (((∏ f, m f : ℕ) : F) * extended_coordinate x i) := by
    intro i
    rcases i with _ | f
    · simpa [extended_coordinate] using log_height_nat_cast_le_finrank_mul (∏ f, m f)
    · have hsplit : ((∏ f, m f : ℕ) : F) * extended_coordinate x (some f) =
          ((∏ g ∈ Finset.univ.erase f, m g : ℕ) : F) * (m f * x f) := by
        rw [← Finset.mul_prod_erase Finset.univ m (Finset.mem_univ f)]
        simp only [extended_coordinate, Option.elim, Nat.cast_mul]
        ring
      rw [hsplit]
      exact (log_height_nat_cast_le_finrank_mul _).mul (hmi f)
  exact ⟨∏ f, m f, fun i => ⟨_, hint i⟩,
    Finset.prod_ne_zero_iff.mpr fun f _ => hm f, fun i => rfl⟩

theorem mul_height_extend_le_prod {φ : Type} [Fintype φ] (x : φ → F) :
    Height.mulHeight (extended_coordinate x) ≤ ∏ f, Height.mulHeight₁ (x f) := by
  classical
  have hx : ∀ f, (![x f, 1] : Fin 2 → F) ≠ 0 := fun f h => by simpa using congrFun h 1
  rw [Finset.prod_congr rfl fun f _ => Height.mulHeight₁_eq_mulHeight (x f),
      ← Height.mulHeight_fun_prod_eq hx]
  let complexity_select_option : Option φ → φ → Fin 2 := fun i => i.elim (fun _ => 1) fun f g => if g = f then 0 else 1
  have : extended_coordinate x = (fun I : φ → Fin 2 => ∏ a, (![x a, 1] : Fin 2 → F) (I a)) ∘ complexity_select_option := by
    funext i
    rcases i with _ | f
    · simp [extended_coordinate, complexity_select_option]
    · simp only [extended_coordinate, Option.elim, Function.comp, complexity_select_option]
      rw [Finset.prod_eq_single f (fun g _ hg => by simp [hg]) (by simp)]
      simp
  rw [this]
  exact Height.mulHeight_comp_le _ _

theorem exists_integral_linear_form {φ : Type} [Fintype φ] (x : φ → F) : ∃ K : FractionalIdeal (𝓞 F)⁰ F,
    K ≠ 0 ∧ 1 ∈ K ∧
    (∀ f, x f ∈ K) ∧ (∀ k ∈ K, ∃ a : Option φ → 𝓞 F, k = a none + ∑ f, (a (some f) : F) * x f) ∧
    1 ≤ ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) ∧
    ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) * ∏ v : InfinitePlace F,
        (⨆ i, v (extended_coordinate x i)) ^ v.mult =
      Height.mulHeight (extended_coordinate x) := by
  classical
  obtain ⟨n, y, hn, hy⟩ := exists_clear_denominators x
  have h_loc_12245 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h_loc_21860 : (fun i => (y i : F)) ≠ 0 :=
      fun h => h_loc_12245 (by simpa [hy, extended_coordinate] using congrFun h none)
  have hy_ne : y ≠ 0 := fun h => h_loc_21860 (by funext i; simp [h])
  set S := Ideal.span (Set.range y) with h_loc_17124
  have hy0 : y none = (n : 𝓞 F) := RingOfIntegers.ext (by rw [hy]; simp [extended_coordinate])
  have hnS : (n : 𝓞 F) ∈ S := hy0 ▸ Ideal.subset_span ⟨none, rfl⟩
  have hS : S ≠ ⊥ := fun h => h_loc_12245 (by
    have h0 : (n : 𝓞 F) = 0 := by simpa [h] using hnS
    simpa using congrArg (fun t : 𝓞 F => (t : F)) h0)
  set K : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton _ ((n : F)⁻¹) *
      (S : FractionalIdeal (𝓞 F)⁰ F)
    with h_loc_10744
  have hmem : ∀ k, k ∈ K ↔ ∃ t ∈ S, k = (n : F)⁻¹ * algebraMap (𝓞 F) F t := by
    intro k
    rw [h_loc_10744, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨t, ht, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy'
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, (FractionalIdeal.mem_coeIdeal _).mpr ⟨t, ht, rfl⟩, rfl⟩
  have h_lt_1189 : 0 < Ideal.absNorm S := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have h_le_7875 : Ideal.absNorm S ≤ n ^ finrank ℚ F := by
    rw [← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
    refine Nat.le_of_dvd ?_ (Ideal.absNorm_dvd_absNorm_of_le
        (Ideal.span_le.mpr (by simpa using hnS)))
    rw [Ideal.absNorm_span_natCast]
    positivity
  have hK : FractionalIdeal.absNorm K = ((n : ℚ)⁻¹) ^ finrank ℚ F * Ideal.absNorm S := by
    have h1 : ((n : F)⁻¹) = algebraMap ℚ F ((n : ℚ)⁻¹) := by simp
    rw [h_loc_10744, map_mul, FractionalIdeal.absNorm_span_singleton (𝓞 F),
        FractionalIdeal.coeIdeal_absNorm, h1,
      Algebra.norm_algebraMap, abs_of_nonneg (by positivity)]
  have h_loc_8466 : ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) =
      (n : ℝ) ^ finrank ℚ F / Ideal.absNorm S := by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [map_inv₀, hK]
    push_cast
    rw [mul_inv, inv_pow, inv_inv, div_eq_mul_inv]
  refine ⟨K, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_loc_10744]
    exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (inv_ne_zero h_loc_12245))
      (FractionalIdeal.coeIdeal_ne_zero.mpr hS)
  · exact (hmem 1).mpr ⟨_, hnS, by simp [h_loc_12245]⟩
  · intro f
    refine (hmem _).mpr ⟨y (some f), Ideal.subset_span ⟨some f, rfl⟩, ?_⟩
    rw [← RingOfIntegers.coe_eq_algebraMap, hy]
    simp [extended_coordinate, h_loc_12245]
  · intro k hk
    obtain ⟨t, ht, rfl⟩ := (hmem k).mp hk
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp ht
    refine ⟨c, ?_⟩
    rw [map_sum]
    simp only [map_mul]
    simp only [← RingOfIntegers.coe_eq_algebraMap, hy, Fintype.sum_option, extended_coordinate, Option.elim]
    field_simp
    rw [mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  · rw [h_loc_8466, le_div_iff₀ (by exact_mod_cast h_lt_1189), one_mul]
    exact_mod_cast h_le_7875
  · have hfin := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy_ne
    have h_loc_24996 : (n : F) • extended_coordinate x = fun i => ((y i : 𝓞 F) : F) := funext fun i => by simp [hy]
    rw [← Height.mulHeight_smul_eq_mulHeight (extended_coordinate x) h_loc_12245, h_loc_24996, NumberField.mulHeight_eq h_loc_21860]
    have hsup : ∀ v : InfinitePlace F, (⨆ i, v (y i : F)) = n * ⨆ i, v (extended_coordinate x i) := by
      intro v
      simp_rw [hy, map_mul]
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp
    simp_rw [hsup, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, h_loc_8466]
    have hSR : (0 : ℝ) < Ideal.absNorm S := by exact_mod_cast h_lt_1189
    have h_loc_13710 : ∏ᶠ v : FinitePlace F, ⨆ i, v (y i : F) = (Ideal.absNorm S : ℝ)⁻¹ := by
      exact eq_inv_of_mul_eq_one_right hfin
    rw [h_loc_13710]
    field_simp

theorem log_degree_exponential_bound : Real.log (degree_exponential_bound F) =
    Real.log 2 + 2 * Real.log (finrank ℚ F) + log_discriminant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  rw [degree_exponential_bound, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem log_discriminant_nonneg_3 : 0 ≤ log_discriminant F := by
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem logarithmic_field_height_lower_bound : 1 + Real.log (finrank ℚ F) + log_discriminant F ≤ logarithmic_field_height F := le_rfl

theorem degree_exponential_bound_pos_1 : 0 < degree_exponential_bound F := by
  have : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  rw [degree_exponential_bound]
  positivity

theorem exp_small_integer_lower_bounds : (9 : ℝ) < Real.exp 3 ∧ (36 : ℝ) < Real.exp 4 := by
  have he := Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h3, h4]
  constructor <;> nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) he.le 3,
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) he.le 4]

theorem log_nine_mul_degree_sq_le : Real.log (9 * degree_exponential_bound F ^ 2) ≤ 4 * logarithmic_field_height F := by
  have hc := degree_exponential_bound_pos_1 (F := F)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, log_degree_exponential_bound]
  have h_loc_21707 : Real.log 9 + 2 * Real.log 2 < 4 := by
    rw [show Real.log 9 + 2 * Real.log 2 = Real.log 36 by
      rw [show (36 : ℝ) = 9 * 2 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
                                         Real.log_pow]; push_cast; ring]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr exp_small_integer_lower_bounds.2
  have := logarithmic_field_height_lower_bound (F := F)
  push_cast
  linarith [log_discriminant_nonneg_3 (F := F)]

theorem log_add_mul_degree_le (k : ℕ) : Real.log ((9 + k) * degree_exponential_bound F) ≤ (k + 5) * logarithmic_field_height F := by
  have hc := degree_exponential_bound_pos_1 (F := F)
  rw [Real.log_mul (by positivity) hc.ne', log_degree_exponential_bound]
  have hk : Real.log (9 + k) ≤ Real.log 9 + k := by
    calc Real.log (9 + k) ≤ Real.log (9 * (1 + k)) :=
          Real.log_le_log (by positivity) (by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
      _ = Real.log 9 + Real.log (1 + k) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ Real.log 9 + k := by linarith [Real.log_le_sub_one_of_pos
                                 (by positivity : (0 : ℝ) < 1 + k)]
  have h_loc_102 : Real.log 9 < 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr exp_small_integer_lower_bounds.1
  have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hE := logarithmic_field_height_lower_bound (F := F)
  have number_field_polynomial_4 : 1 ≤ logarithmic_field_height F := by
    linarith [Real.log_natCast_nonneg (finrank ℚ F), log_discriminant_nonneg_3 (F := F)]
  have : (k : ℝ) + 3 ≤ (k + 3) * logarithmic_field_height F := by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  linarith [log_discriminant_nonneg_3 (F := F)]

theorem finite_place_sub_le_max_2 (v : InfinitePlace F) (a b : F) : v (a - b) ≤ v a + v b := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

theorem finite_place_sum_le_of_forall_le {φ : Type} [Fintype φ] (v : InfinitePlace F) (z : φ → F) : v (∑ f, z f) ≤ ∑ f,
    v (z f) := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sum]
  exact norm_sum_le _ _

theorem one_le_degree_exponential_bound : 1 ≤ degree_exponential_bound F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have he : 1 ≤ Real.exp (log_discriminant F) := Real.one_le_exp log_discriminant_nonneg_3
  rw [degree_exponential_bound]
  nlinarith [one_le_pow₀ (n := 2) hd]

theorem prod_height_eq_exp_sum {φ : Type} [Fintype φ] (x : φ → F) :
    ∏ f, Height.mulHeight₁ (x f) = Real.exp (finrank ℚ F * ∑ f, ht (x f)) := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [AbcStatement_1.ht, mul_div_cancel₀ _ hd, Height.logHeight₁_eq_log_mulHeight₁,
      Real.exp_log (Height.mulHeight₁_pos _)]

theorem ht_nonneg_of_number_field (x : F) : 0 ≤ ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

end finite_bound_of_ideal_bounds

open finite_bound_of_ideal_bounds in
theorem finite_bound_from_ideal_bounds : finite_bound_of_ideal_bounds := by
  intro hcover h_loc_19390 F _ _ φ _ x
  classical
  obtain ⟨K, hK0, h1K, hxK, hrep, hN1, h_loc_86⟩ := exists_integral_linear_form x
  set analytic_family_at : ℝ := ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) with h_arg_11032
  set H := ∑ f, ht (x f) with h_arg_11003
  set c := degree_exponential_bound F with h_arg_12545
  set m : InfinitePlace F → ℝ := fun v => ⨆ i, v (extended_coordinate x i) with h_arg_5314
  have hc : 0 < c := degree_exponential_bound_pos_1
  have hd : 0 < finrank ℚ F := finrank_pos
  have h_ne_zero_173 : 0 ≤ H := Finset.sum_nonneg fun f _ => ht_nonneg_of_number_field (x f)
  have hm1 : ∀ v, 1 ≤ m v := fun v => Finite.le_ciSup_of_le none (by simp [extended_coordinate])
  have h_le_8669 : ∀ v f, v (x f) ≤ m v := fun v f => Finite.le_ciSup_of_le (some f) le_rfl
  have hP1 : 1 ≤ ∏ v : InfinitePlace F, m v ^ v.mult := by
    exact Finset.one_le_prod₀ fun v _ => one_le_pow₀ (hm1 v)
  have h_loc_6964 : analytic_family_at * ∏ v : InfinitePlace F, m v ^ v.mult ≤ Real.exp (finrank ℚ F * H) := by
    rw [h_loc_86, ← prod_height_eq_exp_sum]
    exact mul_height_extend_le_prod x
  have h_le_4395 : 0 ≤ analytic_family_at := by linarith
  have h_le_2447 : analytic_family_at ≤ Real.exp (finrank ℚ F * H) := le_trans (le_mul_of_one_le_right h_le_4395 hP1) h_loc_6964
  set s : ℝ := analytic_family_at ^ ((finrank ℚ F : ℝ)⁻¹) with h_arg_579
  have hs1 : 1 ≤ s := Real.one_le_rpow hN1 (by positivity)
  have h_le_8393 : s ≤ Real.exp H := by
    calc s ≤ Real.exp (finrank ℚ F * H) ^ ((finrank ℚ F : ℝ)⁻¹) :=
          Real.rpow_le_rpow h_le_4395 h_le_2447 (by positivity)
      _ = Real.exp H := by
        rw [← Real.exp_mul]
        congr 1
        field_simp
  have h_loc_24682 : ∏ _v : InfinitePlace F, s ^ _v.mult = analytic_family_at := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, h_arg_579,
        Real.rpow_inv_natCast_pow h_le_4395 hd.ne']
  have hI0 : K⁻¹ ≠ 0 := inv_ne_zero hK0
  have hI : ∀ z ∈ K⁻¹, ∀ k ∈ K, ∃ t : 𝓞 F, (t : F) = z * k := fun z hz k hk => by
    obtain ⟨t, ht⟩ := (FractionalIdeal.mem_one_iff _).mp
        ((FractionalIdeal.mem_inv_iff hK0).mp hz k hk)
    exact ⟨t, ht⟩
  obtain ⟨u, h_mem_1432, hu⟩ := h_loc_19390 F K⁻¹ (fun _ => s) hI0 (fun _ => by positivity) h_loc_24682.symm.le
  obtain ⟨U, hU⟩ := hI u h_mem_1432 1 h1K
  rw [mul_one] at hU
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have h_loc_10578 : U ≠ 0 := by
    rintro rfl
    have := (hu v₀).1
    simp only [← hU, map_zero] at this
    nlinarith
  have h_loc_18499 : (U : F) ≠ 0 := by exact_mod_cast h_loc_10578
  have h_loc_16021 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (U : F) * K ≠ 0 :=
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr h_loc_18499) hK0
  have h_ne_zero_472 : FractionalIdeal.absNorm K ≠ 0 := by rwa [Ne, FractionalIdeal.absNorm_eq_zero_iff]
  have h_loc_11306 : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (U : F) * K) :
      ℚ) : ℝ) ≤
      ∏ v : InfinitePlace F, (3 * c) ^ v.mult := by
    have h_loc_4275 : analytic_family_at = (((FractionalIdeal.absNorm K : ℚ) : ℝ))⁻¹ := by
      rw [h_arg_11032, map_inv₀]; push_cast; rfl
    have h_loc_13761 : (0 : ℝ) < ((FractionalIdeal.absNorm K : ℚ) : ℝ) := by
      have := FractionalIdeal.absNorm_nonneg K
      exact_mod_cast lt_of_le_of_ne this (Ne.symm h_ne_zero_472)
    rw [map_mul, FractionalIdeal.absNorm_span_singleton (𝓞 F), Rat.cast_mul,
        ← InfinitePlace.prod_eq_abs_norm]
    calc (∏ v : InfinitePlace F, v (U : F) ^ v.mult) * ((FractionalIdeal.absNorm K : ℚ) : ℝ)
        ≤ (∏ v : InfinitePlace F, (3 * c * s) ^ v.mult) *
            ((FractionalIdeal.absNorm K : ℚ) : ℝ) := by
          gcongr with v
          rw [hU]
          exact (hu v).2
      _ = ∏ v : InfinitePlace F, (3 * c) ^ v.mult := by
          simp_rw [mul_pow (3 * c) s]
          rw [Finset.prod_mul_distrib, h_loc_24682, h_loc_4275, mul_assoc, inv_mul_cancel₀ h_loc_13761.ne', mul_one]
  obtain ⟨Mf, h_loc_9014, hM⟩ := h_loc_19390 F _ (fun _ => 3 * c) h_loc_16021 (fun _ => by positivity) h_loc_11306
  obtain ⟨k, h_le_8571, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp h_loc_9014
  obtain ⟨M, hMk⟩ := hI u h_mem_1432 k h_le_8571
  rw [← hU] at hMk
  obtain ⟨a, rfl⟩ := hrep k h_le_8571
  set N : InfinitePlace F → ℝ := fun v => Real.exp H / m v with h_loc_22791
  have h_le_1119 : ∀ v, 0 < N v := fun v => div_pos (Real.exp_pos _) (by linarith [hm1 v])
  have h_le_1618 : analytic_family_at ≤ ∏ v : InfinitePlace F, N v ^ v.mult := by
    have hP0 : 0 < ∏ v : InfinitePlace F, m v ^ v.mult := by linarith
    simp_rw [h_loc_22791, div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
        ← Real.exp_nat_mul,
      le_div_iff₀ hP0]
    exact h_loc_6964
  choose valuation_ideal_data_of_condition h_arg_14441 huf using fun f => hcover F K⁻¹ N hI0 h_le_1119 h_le_1618
      (mixedEmbedding F (a (some f) : F))
  choose t₀ ht₀ using fun f => hI (valuation_ideal_data_of_condition f) (h_arg_14441 f) 1 h1K
  choose t ht using fun f => hI (valuation_ideal_data_of_condition f) (h_arg_14441 f) (x f) (hxK f)
  set g : φ → 𝓞 F := fun f => a (some f) - t₀ f with h_arg_11927
  set μ : 𝓞 F := a none + ∑ f, t f with h_arg_11858
  have hg : ∀ (v : InfinitePlace F) f, v (g f : F) ≤ c * N v := by
    intro v f
    have := huf f v
    rw [← map_sub, mixedEmbedding.normAtPlace_apply] at this
    simpa [h_arg_11927, ht₀] using this
  have hgx : ∀ (v : InfinitePlace F) f, v ((g f : F) * x f) ≤ c * Real.exp H := by
    intro v f
    rw [map_mul]
    calc v (g f : F) * v (x f) ≤ c * N v * m v :=
          mul_le_mul (hg v f) (h_le_8669 v f) (by positivity) (mul_pos hc (h_le_1119 v)).le
      _ = c * Real.exp H := by
          rw [h_loc_22791]
          field_simp [(by linarith [hm1 v] : m v ≠ 0)]
  have heq : (M : F) = U * (∑ f, (g f : F) * x f + μ) := by
    rw [hMk, h_arg_11858, h_arg_11927]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib, ht₀, ht, mul_one]
    ring
  have hu' : ∀ v : InfinitePlace F, c * s ≤ v (U : F) ∧ v (U : F) ≤ 3 * c * s := fun v => hU ▸ hu v
  have hM' : ∀ v : InfinitePlace F, c * (3 * c) ≤ v (M : F) ∧ v (M : F) ≤ 3 * c * (3 * c) :=
      fun v => hMk ▸ hM v
  have hc1 : 1 ≤ c := one_le_degree_exponential_bound
  have heH : 1 ≤ Real.exp H := Real.one_le_exp h_ne_zero_173
  set B : ℝ := (9 + Fintype.card φ) * c * Real.exp H with h_arg_4920
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ 9 + Fintype.card φ := by linarith [(Fintype.card φ).cast_nonneg (α := ℝ)]
    rw [h_arg_4920]
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have h_le_7457 : Real.log B ≤ H + (Fintype.card φ + 5) * logarithmic_field_height F := by
    rw [h_arg_4920, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    linarith [log_add_mul_degree_le (F := F) (Fintype.card φ)]
  have h_loc_13642 : c * Real.exp H ≤ B := by
    rw [h_arg_4920, mul_assoc]
    exact le_mul_of_one_le_left (by positivity)
        (by linarith [(Fintype.card φ).cast_nonneg (α := ℝ)])
  have h_loc_2730 : ∀ v : InfinitePlace F, v (U : F) ≤ B := fun v => by
    rw [h_arg_4920]
    calc v (U : F) ≤ 3 * c * s := (hu' v).2
      _ ≤ 3 * c * Real.exp H := by gcongr
      _ ≤ _ := by gcongr; linarith [(Fintype.card φ).cast_nonneg (α := ℝ)]
  have hgB : ∀ (v : InfinitePlace F) f, v (g f : F) ≤ B := fun v f => by
    refine (hg v f).trans (le_trans ?_ h_loc_13642)
    rw [h_loc_22791]
    exact mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le (hm1 v)) hc.le
  have hμB : ∀ v : InfinitePlace F, v (μ : F) ≤ B := fun v => by
    have hμ : (μ : F) = M / U - ∑ f, (g f : F) * x f := by
      rw [heq]
      field_simp
      ring
    have hvU : 0 < v (U : F) := by nlinarith [(hu' v).1]
    calc v (μ : F) ≤ v ((M : F) / U) + v (∑ f, (g f : F) * x f) := by
          rw [hμ]; exact finite_place_sub_le_max_2 _ _ _
      _ ≤ 9 * c + Fintype.card φ * (c * Real.exp H) := by
        gcongr
        · rw [map_div₀, div_le_iff₀ hvU]
          nlinarith [(hu' v).1, (hM' v).2]
        · calc v (∑ f, (g f : F) * x f) ≤ ∑ f, v ((g f : F) * x f) := finite_place_sum_le_of_forall_le _ _
            _ ≤ ∑ _f : φ, c * Real.exp H := Finset.sum_le_sum fun f _ => hgx v f
            _ = _ := by simp
      _ ≤ B := by
        rw [h_arg_4920]
        nlinarith [(Fintype.card φ).cast_nonneg (α := ℝ)]
  refine ⟨g, U, M, μ, h_loc_10578, ?_, ?_, ?_, heq, ?_⟩
  · rintro rfl
    have := (hM' v₀).1
    simp only [map_zero] at this
    nlinarith
  · refine (log_height_le_log_add_log (B := 9 * c ^ 2) (by nlinarith) fun v => ?_).trans log_nine_mul_degree_sq_le
    nlinarith [(hM' v).2]
  · intro z hz
    simp only [List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hz
    refine le_trans (log_height_le_log_add_log hB1 fun v => ?_) h_le_7457
    rcases hz with rfl | rfl | ⟨f, rfl⟩
    · exact h_loc_2730 v
    · exact hμB v
    · exact hgB v f
  · intro w f
    obtain ⟨r, hr⟩ := hI u h_mem_1432 (x f) (hxK f)
    rw [hU, ← hr]
    exact finite_place_eval_bound w r

end w_arith.AllDegreesForm_1.height_bound_with_error
