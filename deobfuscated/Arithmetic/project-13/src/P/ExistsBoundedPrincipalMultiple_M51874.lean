import P.InfinitePlaceApplyLeHouse_M42504
import P.ExistsSmallPrincipalMultiple_M79669
import P.PadicInvNormLeOfDvd_M01568

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
open NumberField Module w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open Ari_102.Pri_101.PrimeSupport_2 (ex)
open scoped nonZeroDivisors

namespace arithmetic_polynomial_bound_7
variable {F : Type} [Field F] [NumberField F]

theorem log_height_le_log_of_place_bound (x : 𝓞 F) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    lie_hom_of_commutator x ≤ Real.log B := by
  have hh : house (x : F) ≤ B := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (x : F)) φ = φ (x : F) := by simp
    rw [e1]
    have := h (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  exact Real.log_le_log (by positivity) (max_le hB hh)

theorem infinite_place_le_exp_bound (w : InfinitePlace F) (x : 𝓞 F) : w (x : F) ≤ Real.exp (lie_hom_of_commutator x) := by
  rw [lie_hom_of_commutator, Real.exp_log (by positivity), ← InfinitePlace.norm_embedding_eq]
  exact (w_arith.F.NumberFieldIntegers_1.padic_inv_norm_le_of_dvd _ _).trans (le_max_right _ _)

theorem abs_norm_span_singleton_le_pow (x : 𝓞 F) {B : ℝ} (h : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ B ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  have h1 : (((Algebra.norm ℤ x : ℤ) : ℚ)) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← h1, Rat.cast_abs, Rat.cast_intCast]
  rw [h3, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ =>
      pow_le_pow_left₀ (by positivity) (h w) _

theorem exists_bounded_principal_multiple (hB : integral_basis_linear_independence_condition) (hC : shifted_polynomial_field_degree_condition) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = I * m ∧
        (∀ w : InfinitePlace F, 1 ≤ w (u : F)) ∧
      lie_hom_of_commutator u ≤ number_field_height_constant_1 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F ∧ 0 < Ideal.absNorm m ∧
      Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * number_field_height_constant_1 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ degree_exponential_bound F := (hC F).2.1
  have h_le_2447 : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hN : (0 : ℝ) < Ideal.absNorm I := Nat.cast_pos.2 h_le_2447
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm I := Nat.one_le_cast.2 h_le_2447
  set t : ℝ := (Ideal.absNorm I : ℝ) ^ ((1 : ℝ) / finrank ℚ F) with h_arg_6956
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  have htd : t ^ finrank ℚ F = Ideal.absNorm I := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  obtain ⟨v, h_mem_1099, hw⟩ := hB F (I : FractionalIdeal (𝓞 F)⁰ F) (fun _ => t)
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) (fun _ => ht) (by
      rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
          htd]; simp)
  obtain ⟨u, h_mem_1432, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 h_mem_1099
  have hw1 : ∀ w : InfinitePlace F, 1 ≤ w (u : F) := fun w =>
    le_trans (by nlinarith) (hw w).1
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := hw1 (Classical.arbitrary _)
    norm_num at this
  have height_linear_forms_le : ∀ w : InfinitePlace F, w (u : F) ≤ 3 * degree_exponential_bound F * t := fun w => (hw w).2
  have hB1 : 1 ≤ 3 * degree_exponential_bound F * t := by nlinarith
  have h_le_2791 : Real.log (3 * degree_exponential_bound F * t) =
      number_field_height_constant_1 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F := by
    rw [Real.log_mul (by positivity) ht.ne', h_arg_6956, Real.log_rpow hN, number_field_height_constant_1]
    ring
  have commuting_matrix_polynomial_relation : Ideal.span {u} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 h_mem_1432
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 commuting_matrix_polynomial_relation
  have valuation_polynomial_data : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact valuation_polynomial_data (by rw [hm, Ideal.mul_bot])
  have h_loc_4948 : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  refine ⟨u, m, hu0, hm, hw1, h_le_2791 ▸ log_height_le_log_of_place_bound u hB1 height_linear_forms_le, h_loc_4948, ?_⟩
  have hnorm := abs_norm_span_singleton_le_pow u height_linear_forms_le
  rw [hm, map_mul, Nat.cast_mul, mul_pow, htd] at hnorm
  have hm' : (Ideal.absNorm m : ℝ) ≤ (3 * degree_exponential_bound F) ^ finrank ℚ F := by
    rw [mul_comm] at hnorm
    exact le_of_mul_le_mul_right (by linarith) hN
  calc Real.log (Ideal.absNorm m : ℝ) ≤ Real.log ((3 * degree_exponential_bound F) ^ finrank ℚ F) :=
        Real.log_le_log (Nat.cast_pos.2 h_loc_4948) hm'
    _ = finrank ℚ F * number_field_height_constant_1 F := by rw [Real.log_pow, number_field_height_constant_1]

omit [NumberField F] in
theorem one_le_valuation_prod_powers {ι : Type} [Fintype ι] (w : InfinitePlace F) (u : ι → 𝓞 F) (k : ι → ℕ)
    (h : ∀ j, 1 ≤ w (u j : F)) : 1 ≤ w ((∏ j, u j ^ k j : 𝓞 F) : F) := by
  push_cast
  rw [map_prod]
  exact Finset.one_le_prod₀ fun j _ => by rw [map_pow]; exact one_le_pow₀ (h j)

end arithmetic_polynomial_bound_7

open arithmetic_polynomial_bound_7 in
theorem arithmetic_polynomial_bound_of_relation : integral_basis_linear_independence_condition → w_arith.F.place_mv_polynomial_condition → shifted_polynomial_field_degree_condition → shifted_number_field_polynomial_relation →
    arithmetic_polynomial_bound_7 := by
  intro hB hS hC hL F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hℓ : 0 ≤ number_field_height_constant_1 F := Real.log_nonneg (by linarith [(hC F).2.1])
  have hyb : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  obtain ⟨U, hdvd, hineq⟩ := hS F r hr _ hyb
  have hex : ∀ j, 1 ≤ ex r j := fun j => (Ari_102.Pri_101.PrimeSupport_2.exp_div_mem_ball (by omega) j).1
  have hU : ∀ j, U j ≠ ⊥ := by
    intro j hj
    apply hyb
    have h : U j ^ ex r j ∣ Ideal.span {y} :=
      (Finset.dvd_prod_of_mem (fun i => U i ^ ex r i) (Finset.mem_univ j)).trans hdvd
    rw [hj, ← Ideal.zero_eq_bot, zero_pow (by have := hex j; omega), zero_dvd_iff] at h
    rw [h, Ideal.zero_eq_bot]
  have h_loc_7893 : ∀ j, 0 < Ideal.absNorm (U j) := fun j =>
    Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hU j)
  have hle_119 : ∀ j, 0 ≤ Real.log (Ideal.absNorm (U j) : ℝ) := fun j =>
    Real.log_nonneg (Nat.one_le_cast.2 (h_loc_7893 j))
  choose u m hu0 hum hw1 hlh hm0 h_le_3771 using fun j => exists_bounded_principal_multiple hB hC (U j) (hU j)
  have h_loc_11452 : Real.log (Ideal.absNorm (Ideal.span {y}) : ℝ) = finrank ℚ F * log_residue_norm y := by
    rw [← w_arith.F.log_residue_norm_eq]
    exact (hL F y y hy hy).2.2.2.2
  have h_loc_19519 : ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ) ≤ finrank ℚ F * log_residue_norm y := by
    have hpos : 0 < Ideal.absNorm (Ideal.span {y}) :=
      Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
    have hle : Ideal.absNorm (∏ j, U j ^ ex r j) ≤ Ideal.absNorm (Ideal.span {y}) :=
      Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hdvd)
    have hc : (Ideal.absNorm (∏ j, U j ^ ex r j) : ℝ) = ∏ j,
        (Ideal.absNorm (U j) : ℝ) ^ ex r j := by
      rw [map_prod]; simp only [map_pow]; push_cast; rfl
    have hp : (0 : ℝ) < ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j :=
      Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.2 (h_loc_7893 j)) _
    rw [← h_loc_11452]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)
        = Real.log (∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j) := by
          rw [Real.log_prod (fun j _ => (pow_pos (Nat.cast_pos.2 (h_loc_7893 j)) _).ne')]
          simp only [Real.log_pow]
      _ ≤ _ := Real.log_le_log hp (by rw [← hc]; exact_mod_cast hle)
  have hsum : ((∑ j, ex r j : ℕ) : ℝ) ≤ (r : ℝ) ^ 4 := by exact_mod_cast w_arith.F.sum_exponents_le_fourth_power hr
  set m' : Ideal (𝓞 F) := ∏ j, m j ^ ex r j with h_arg_4098
  have h_lt_579 : 0 < Ideal.absNorm m' := by
    rw [h_arg_4098, map_prod]
    exact Finset.prod_pos fun j _ => by rw [map_pow]; exact pow_pos (hm0 j) _
  have h_ne_201 : m' ≠ ⊥ := by rw [ne_eq, ← Ideal.absNorm_eq_zero_iff]; omega
  have h_loc_4527 : Real.log (Ideal.absNorm m' : ℝ) ≤ (r : ℝ) ^ 4 * (finrank ℚ F * number_field_height_constant_1 F) := by
    have exh_100 : Real.log (Ideal.absNorm m' : ℝ) = ∑ j,
        (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ) := by
      rw [h_arg_4098, map_prod]
      push_cast
      rw [Real.log_prod (fun j _ => by rw [map_pow]; exact_mod_cast (pow_pos (hm0 j) _).ne')]
      simp only [map_pow, Nat.cast_pow, Real.log_pow]
    rw [exh_100]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ)
        ≤ ∑ j, (ex r j : ℝ) * (finrank ℚ F * number_field_height_constant_1 F) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h_le_3771 j) (Nat.cast_nonneg _)
      _ = ((∑ j, ex r j : ℕ) : ℝ) * (finrank ℚ F * number_field_height_constant_1 F) := by push_cast; rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (mul_nonneg hd.le hℓ)
  obtain ⟨n₀, mm, form_nonneg_of_mem, h_arg_8046, -, h_arg_348, -, -⟩ := exists_bounded_principal_multiple hB hC m' h_ne_201
  have h_le_6838 : lie_hom_of_commutator n₀ ≤ ((r : ℝ) ^ 4 + 1) * number_field_height_constant_1 F := by
    have : Real.log (Ideal.absNorm m' : ℝ) / finrank ℚ F ≤ (r : ℝ) ^ 4 * number_field_height_constant_1 F := by
      rw [div_le_iff₀ hd]; linarith
    linarith
  have hlo_136 : Ideal.span {∏ j, u j ^ ex r j} = (∏ j, U j ^ ex r j) * m' := by
    rw [← Ideal.prod_span_singleton, h_arg_4098, ← Finset.prod_mul_distrib]
    simp only [← Ideal.span_singleton_pow, hum, mul_pow]
  have h_loc_24136 : (∏ j, u j ^ ex r j) ∣ n₀ * y := by
    rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd, hlo_136,
        ← Ideal.span_singleton_mul_span_singleton,
      mul_comm (Ideal.span {n₀})]
    exact mul_dvd_mul hdvd (by rw [h_arg_8046]; exact dvd_mul_right _ _)
  obtain ⟨y', hy'⟩ := h_loc_24136
  have hwy' : ∀ w : InfinitePlace F, w (y' : F) ≤ Real.exp (lie_hom_of_commutator n₀) * Real.exp (lie_hom_of_commutator y) := by
    intro w
    have hP := one_le_valuation_prod_powers w u (fun j => ex r j) fun j => hw1 j w
    have he : w (n₀ : F) * w (y : F) = w ((∏ j, u j ^ ex r j : 𝓞 F) : F) * w (y' : F) := by
      calc w (n₀ : F) * w (y : F) = w ((n₀ * y : 𝓞 F) : F) := by rw [← map_mul w]; rfl
        _ = w (((∏ j, u j ^ ex r j) * y' : 𝓞 F) : F) := by rw [hy']
        _ = _ := by rw [← map_mul w]; rfl
    have hy0 : 0 ≤ w (y' : F) := apply_nonneg w _
    calc w (y' : F) ≤ w ((∏ j, u j ^ ex r j : 𝓞 F) : F) * w (y' : F) := le_mul_of_one_le_left hy0 hP
      _ = w (n₀ : F) * w (y : F) := he.symm
      _ ≤ _ := mul_le_mul (infinite_place_le_exp_bound w n₀) (infinite_place_le_exp_bound w y) (apply_nonneg w _)
          (Real.exp_pos _).le
  have h_le_5684 : lie_hom_of_commutator y' ≤ lie_hom_of_commutator n₀ + lie_hom_of_commutator y := by
    have h := log_height_le_log_of_place_bound y' (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (w_arith.F.integral_extension_condition_holds_2 F n₀ 0).2.2.2.1)
          (Real.one_le_exp (w_arith.F.integral_extension_condition_holds_2 F y 0).2.2.2.1)) hwy'
    rwa [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h
  have hUy : ∀ j, Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F ≤ log_residue_norm y := by
    intro j
    rw [div_le_iff₀ hd, mul_comm]
    refine le_trans ?_ h_loc_19519
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hle_119 i))
        (Finset.mem_univ j))
    exact le_mul_of_one_le_left (hle_119 j) (Nat.one_le_cast.2 (hex j))
  have h_ne_zero_999 : (∏ j, u j ^ (ex r j - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hu0 j)
  refine ⟨u, n₀, y', form_nonneg_of_mem, hu0, hy', h_le_6838, ?_, fun j => (hlh j).trans (by linarith [hUy j]), ?_, ?_,
      fun w j => hw1 j w⟩
  · linarith [(w_arith.F.integral_extension_condition_holds_2 F y 0).2.2.2.1]
  · refine (w_arith.F.height_prod_pow_le_sum w_arith.F.integral_extension_condition_holds_2 Finset.univ u (fun j => ex r j - 1)).trans ?_
    have hj : ∀ j, ((ex r j - 1 : ℕ) : ℝ) * lie_hom_of_commutator (u j) ≤
        (ex r j : ℝ) * number_field_height_constant_1 F + (ex r j : ℝ) * Real.log
            (Ideal.absNorm (U j) : ℝ) / finrank ℚ F := by
      intro j
      have hb : 0 ≤ number_field_height_constant_1 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F :=
        add_nonneg hℓ (div_nonneg (hle_119 j) hd.le)
      have hk : ((ex r j - 1 : ℕ) : ℝ) ≤ ex r j := by exact_mod_cast Nat.sub_le _ _
      calc ((ex r j - 1 : ℕ) : ℝ) * lie_hom_of_commutator (u j)
          ≤ ((ex r j - 1 : ℕ) : ℝ) * (number_field_height_constant_1 F + Real.log
              (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
            mul_le_mul_of_nonneg_left (hlh j) (Nat.cast_nonneg _)
        _ ≤ (ex r j : ℝ) * (number_field_height_constant_1 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
            mul_le_mul_of_nonneg_right hk hb
        _ = _ := by ring
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    have h1 : (∑ j, (ex r j : ℝ)) * number_field_height_constant_1 F ≤ (r : ℝ) ^ 4 * number_field_height_constant_1 F :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) hℓ
    have h2 : (∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)) / finrank ℚ F ≤
        log_residue_norm y := by
      rw [div_le_iff₀ hd, mul_comm]; exact h_loc_19519
    linarith
  · have hF : w_arith.F.log_residue_norm (∏ j, u j ^ (ex r j - 1)) =
        finrank ℚ F * log_residue_norm (∏ j, u j ^ (ex r j - 1)) :=
      (hL F _ _ h_ne_zero_999 h_ne_zero_999).2.2.2.2
    have hG : ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ) ≤
        w_arith.F.log_residue_norm (∏ j, u j ^ (ex r j - 1)) := by
      rw [w_arith.F.log_residue_norm_prod_pow_1 u (fun j => ex r j - 1) hu0]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Nat.cast_sub (hex j), Nat.cast_one]
      have hm1 : 0 ≤ Real.log (Ideal.absNorm (m j) : ℝ) :=
          Real.log_nonneg (Nat.one_le_cast.2 (hm0 j))
      have he1 : (1 : ℝ) ≤ ex r j := Nat.one_le_cast.2 (hex j)
      have hlu : Real.log (Ideal.absNorm (U j) : ℝ) ≤ w_arith.F.log_residue_norm (u j) := by
        rw [w_arith.F.log_residue_norm_eq, hum j, map_mul, Nat.cast_mul,
          Real.log_mul (Nat.cast_pos.2 (h_loc_7893 j)).ne' (Nat.cast_pos.2 (hm0 j)).ne']
        linarith
      exact mul_le_mul_of_nonneg_left hlu (by linarith)
    have key := hineq.trans (hG.trans hF.le)
    rw [h_loc_11452] at key
    have e : (1 - 2 / (r : ℝ)) * log_residue_norm y - w_arith.F.log_ideal_norm (Ideal.span {y}) / finrank ℚ F =
        ((1 - 2 / (r : ℝ)) * (finrank ℚ F * log_residue_norm y) - w_arith.F.log_ideal_norm (Ideal.span {y})) / finrank
            ℚ F := by
      field_simp
    rw [e, div_le_iff₀ hd]
    linarith

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
