import P.FiniteFamilyBound_M65245
import P.ResidueFinsetCardBound_M91861
import P.AbsCoordinateLe_M64786
import P.ModularMatrixExponentialBound_M69522

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds_1.meromorphic_valuation_condition_2

open Ari_102 Ari_102.number_field_zeta_condition MetricCone

def finite_set_growth_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → residue_measure) (z : σ → ℝ) (π : ℝ) (a : σ × Fin n → ℝ≥0),
    PrimeWindowBounds S b J t → PrimeSumParameters_2 n b C S.combined_degree_bound_4 J t → (∀ α, z α ∈ S.sizes ∧ SiegelFamilyBounds (Z
        α) (z α) π) →
        π ≤ J ^ (-1 / 2 : ℝ) →
    ((Fintype.card σ : ℝ) * n ≤ t ^ 7) → ∑ x, (a x : ℝ) ≤ t ^ 3 →
    ∃ y, A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y ⌊t ^ (b + 16)⌋₊ ∧ S.ArithmeticComplexityBounds y ∧
      d.D y ≤ (1 + 3 / √(t)) * ∑ α,
          paired_integrals_eq_diagonal n S.κ (fun j => a (α, j)) * z α + (S.lam : ℝ) ^ 2 * J / t ^ 13 ∧
      prime_cutoff_bound S Z a y (S.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5)

private lemma inverse_power_bounds {J : ℝ} (blo_104 : 64 ≤ J) :
    J⁻¹ ^ 4 + J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) ∧ 2 * J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by
  have h_loc_16021 : 0 < J := by linarith
  set s := J ^ (-1 / 6 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg h_loc_16021.le _
  have ten_101 (k : ℕ) : s ^ k = J ^ (-1 / 6 * (k : ℝ)) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_16021.le]
  have abv_100 : s ^ 6 = J⁻¹ := by rw [ten_101]; norm_num [Real.rpow_neg_one]
  have h2 : s ^ 2 = J ^ (-1 / 3 : ℝ) := by rw [ten_101]; norm_num
  have h3 : s ^ 3 = J ^ (-1 / 2 : ℝ) := by rw [ten_101]; norm_num
  have h_loc_2946 : s ≤ 1 / 2 := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by norm_num) ?_
    rw [abv_100]
    calc J⁻¹ ≤ 64⁻¹ := inv_anti₀ (by norm_num) blo_104
      _ = (1 / 2) ^ 6 := by norm_num
  rw [← h2, ← h3, ← abv_100]
  have h_loc_5346 : s ^ 22 ≤ 1 / 2 := (pow_le_of_le_one hs0 (by linarith) (by norm_num)).trans h_loc_2946
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h_loc_5346 (pow_nonneg hs0 2),
      mul_le_mul_of_nonneg_left h_loc_2946 (pow_nonneg hs0 2)]
  · nlinarith [mul_le_mul_of_nonneg_left h_loc_2946 hs0]

private lemma sum_paired_integrals_eq_sum_prod {n : ℕ} {σ : Type} [Fintype σ] (κ : ℝ) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    ∑ α, paired_integrals_eq_diagonal n κ (fun j => a (α, j)) * z α =
      ∑ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * κ * z x.1) := by
  simp only [number_field_zeta_condition.paired_integrals_eq_diagonal, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma weighted_sum_eq_scaled_pairing {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ :
    Type}
    [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    prime_cutoff_sum S z a =
      (1 + S.finite_prime_scale) * ∑ α, paired_integrals_eq_diagonal n S.κ
          (fun j => a (α, j)) * z α + S.prime_sum_constant_1 * ∑ x, (a x : ℝ) +
        Fintype.card (σ × Fin n) * (2 * S.combined_degree_bound_4 * (S.unimodular_lift_bound_2 : ℝ) ^ 2) := by
  simp only [prime_cutoff_sum, number_field_zeta_condition.paired_integrals_eq_diagonal, Finset.mul_sum, Finset.sum_mul,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma mul_ceil_add_one_le_pow {t : ℝ} {K ρ b : ℕ} (ht : 20 ≤ t) (hK : (K : ℝ) ≤ t ^ 7)
    (hρ : (ρ : ℝ) ≤ t ^ (b + 5)) : ((K * (⌈t ^ 3 * ρ⌉₊ + 1) : ℕ) : ℝ) ≤ t ^ (b + 16) := by
  have exc_101 : 0 ≤ t := by linarith
  have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ t ^ 3 * (ρ : ℝ))
  have h2 : t ^ 3 * (ρ : ℝ) ≤ t ^ (b + 8) :=
    (mul_le_mul_of_nonneg_left hρ (by positivity)).trans_eq (by ring)
  have h7 : t ^ 7 ≤ t ^ (b + 15) := pow_le_pow_right₀ (by linarith) (by omega)
  push_cast
  calc (K : ℝ) * (⌈t ^ 3 * ρ⌉₊ + 1) ≤ t ^ 7 * (t ^ (b + 8) + 2) :=
        mul_le_mul hK (by linarith) (by positivity) (by positivity)
    _ = t ^ (b + 15) + 2 * t ^ 7 := by ring
    _ ≤ t ^ (b + 16) := by
        nlinarith [show t ^ (b + 16) = t * t ^ (b + 15) by ring, pow_nonneg exc_101 (b + 15)]

private lemma pow_le_quarter_power {t J : ℝ} {b : ℕ} (ht : 1 ≤ t) (blo_104 : t ^ (10 * (b + 30)) ≤ J) :
    t ^ (b + 16) ≤ J ^ (1 / 4 : ℝ) := by
  have h4 : (t ^ (b + 16)) ^ 4 ≤ J := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ ht (by omega)).trans blo_104
  calc t ^ (b + 16) = ((t ^ (b + 16)) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
    _ ≤ J ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by positivity)
    _ = J ^ (1 / 4 : ℝ) := by norm_num

private lemma sq_le_of_le_fourth_root {R : ℕ} {J : ℝ} (blo_104 : 0 ≤ J) (hR : 1 ≤ R)
    (h : (R : ℝ) ≤ J ^ (1 / 4 : ℝ)) : (R : ℝ) ^ 2 ≤ J := by
  have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  calc (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    _ ≤ (J ^ (1 / 4 : ℝ)) ^ 4 := by gcongr
    _ = J := by rw [← Real.rpow_natCast, ← Real.rpow_mul blo_104]; norm_num

private lemma large_parameter_error_bound {t L J galois_integral_label s K c R : ℝ} (ht : 20 ≤ t) (hL : t ^ 20 ≤ L) (blo_104 : 0 ≤ J)
    (h_ne_zero_72 : galois_integral_label ≤ L ^ 2 * J / t ^ 17) (hs0 : 0 ≤ s) (hs : s ≤ t ^ 3) (hK0 : 0 ≤ K)
    (hK : K ≤ t ^ 7) (hc : c ≤ t ^ 2) (hR : R ^ 2 ≤ J) :
    galois_integral_label * s + K * (2 * c * R ^ 2) ≤ L ^ 2 * J / t ^ 13 := by
  have exc_101 : 0 < t := by linarith
  set X := L ^ 2 / t ^ 14 with hX
  have h_le_1295 : t ^ 26 ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    calc t ^ 26 * t ^ 14 = (t ^ 20) ^ 2 := by ring
      _ ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL 2
  have h1 : galois_integral_label * s ≤ X * J :=
    calc galois_integral_label * s ≤ L ^ 2 * J / t ^ 17 * t ^ 3 := mul_le_mul h_ne_zero_72 hs hs0 (by positivity)
      _ = X * J := by rw [hX]; field_simp
  have hcR : c * R ^ 2 ≤ t ^ 2 * J :=
    (mul_le_mul_of_nonneg_right hc (sq_nonneg R)).trans
      (mul_le_mul_of_nonneg_left hR (sq_nonneg t))
  have h2 : K * (2 * c * R ^ 2) ≤ 2 * t ^ 9 * J :=
    calc K * (2 * c * R ^ 2) ≤ K * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_left (by linarith) hK0
      _ ≤ t ^ 7 * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 2 * t ^ 9 * J := by ring
  have h_loc_102 : 2 * t ^ 9 ≤ X * (t - 1) := by
    nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t) (by norm_num : 9 ≤ 26),
      pow_nonneg exc_101.le 9]
  have e : L ^ 2 * J / t ^ 13 = X * J + X * (t - 1) * J := by rw [hX]; field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_right h_loc_102 blo_104]

private lemma power_error_bound {t L J M h : ℝ} {b : ℕ} (ht : 20 ≤ t) (log_height_linear_family : 0 ≤ h) (hh : h ≤ 1)
    (hM : M ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) (h_lt_325 : 0 ≤ L) (hL : L ≤ 2 * t ^ b)
    (blo_104 : (t ^ b) ^ 2 * t ^ 7 ≤ J) (h_le_220 : 400 ≤ J) :
    (1 + h) * M + L ^ 2 * J / t ^ 13 ≤ J ^ 3 / 2 := by
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by linarith
  have h_loc_16021 : 0 ≤ J := by linarith
  have h1 : (1 + h) * M ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
    (mul_le_mul_of_nonneg_left hM (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h2 : L ^ 2 * J / t ^ 13 ≤ L ^ 2 * J := div_le_self (by positivity) (one_le_pow₀ mem_base_of_mem_dvr_localizations)
  have hL2 : L ^ 2 ≤ 4 * (t ^ b) ^ 2 := by nlinarith
  have height_affine_pair_le : 8000 ≤ t ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 3]
  have analytic_estimate_of_local_bounds : 1 ≤ t ^ 4 := one_le_pow₀ mem_base_of_mem_dvr_localizations
  have hB : 0 ≤ (t ^ b) ^ 2 := sq_nonneg _
  have h3 : (8 / 5 * t ^ 4 + 1) * L ^ 2 ≤ (t ^ b) ^ 2 * t ^ 7 := by
    rw [show t ^ 7 = t ^ 4 * t ^ 3 by ring]
    nlinarith [mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ 8 / 5 * t ^ 4 + 1),
      mul_le_mul_of_nonneg_left analytic_estimate_of_local_bounds hB,
      mul_le_mul_of_nonneg_left height_affine_pair_le (mul_nonneg hB (by positivity : (0 : ℝ) ≤ t ^ 4))]
  have h4 := mul_le_mul_of_nonneg_right (h3.trans blo_104) h_loc_16021
  have e : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J =
      (8 / 5 * t ^ 4 + 1) * L ^ 2 * J := by ring
  nlinarith [mul_self_nonneg J]

private lemma exists_discriminant_log_bound {t L s K e f tr : ℝ} (ht : 20 ≤ t) (hL : t ^ 12 ≤ L) (hs : 0 ≤ s)
    (hK0 : 0 ≤ K) (hK : K ≤ t ^ 7) (he : e ≤ L * (4 / t ^ 3 + 1 / t ^ 5)) (hf : f ≤ L / t ^ 6)
    (trace_bound_of_entry_bounds : tr ≤ 3) : s * (e + f) + K * (2 + tr) ≤ L * (4 * (s / t ^ 3) + (1 + s) / t ^ 4) := by
  have exc_101 : 0 < t := by linarith
  have h_lt_325 : 0 ≤ L := (by positivity : (0 : ℝ) ≤ t ^ 12).trans hL
  have hu0 : 0 ≤ 1 / t := by positivity
  have hu : 1 / t ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) ht
  have h1 : 1 / t ^ 5 + 1 / t ^ 6 ≤ 1 / t ^ 4 := by
    simp only [← one_div_pow]
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : 1 / t + (1 / t) ^ 2 ≤ 1)
      (pow_nonneg hu0 4)]
  have h2 : 5 * t ^ 7 ≤ L / t ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show t ^ 12 = t * t ^ 11 by ring, pow_nonneg exc_101.le 11]
  have h_loc_11136 : K * (2 + tr) ≤ 5 * t ^ 7 := by nlinarith
  calc s * (e + f) + K * (2 + tr) ≤ s * (L * (4 / t ^ 3 + 1 / t ^ 5) + L / t ^ 6) + 5 * t ^ 7 :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add he hf) hs) h_loc_11136
    _ = 4 * (s / t ^ 3) * L + s * L * (1 / t ^ 5 + 1 / t ^ 6) + 5 * t ^ 7 := by ring
    _ ≤ 4 * (s / t ^ 3) * L + s * L * (1 / t ^ 4) + L / t ^ 4 :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (mul_nonneg hs h_lt_325))) h2
    _ = L * (4 * (s / t ^ 3) + (1 + s) / t ^ 4) := by ring

theorem finite_index_sum_bound : finite_set_growth_condition := by
  intro A d n S σ _ _ b C J t Z z π a hN hB hz hπ hcard ha
  obtain ⟨-, trace_bound_of_entry_bounds, h_loc_11946⟩ := nonnegative_log_bound S b C J t hN hB
  have height_comparison_of_auxiliary_hypotheses : (n : ℝ) + 1 ≤ t := by linarith [hB.parameter_bounds_1.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h_loc_14708 : 20 ≤ t := by linarith [hB.parameter_bounds_1.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by linarith
  have h_loc_1606 {k l : ℕ} (h : k ≤ l) : t ^ k ≤ t ^ l := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations h
  have h_le_6500 : t ^ (10 * (b + 30)) ≤ J := hB.scale_pow_le_3
  have hb20 : 20 ≤ b := hB.twenty_le_base
  have h_le_220 : 400 ≤ J := by nlinarith [(h_loc_1606 (by omega : 2 ≤ 10 * (b + 30))).trans h_le_6500]
  have h_loc_16021 : 0 < J := by linarith
  have ha0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun x _ => (a x).2
  have hK : (Fintype.card (σ × Fin n) : ℝ) ≤ t ^ 7 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcard
  set L : ℝ := (S.lam : ℝ) with h_loc_21268
  have coefficient_norm_4 : t ^ b ≤ L := by rw [h_loc_21268, hN.lam]; exact Nat.le_ceil _
  have hL2 : L ≤ t ^ b + 1 := by
    rw [h_loc_21268, hN.lam]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hr (x) : ⌈(a x : ℝ) * S.characteristic_vector⌉₊ + 1 ≤ ⌈t ^ 3 * (S.characteristic_vector : ℝ)⌉₊ + 1 := by
    have hax : (a x : ℝ) ≤ t ^ 3 :=
      (Finset.single_le_sum (fun y _ => (a y).2) (Finset.mem_univ x)).trans ha
    gcongr
  have hKr := mul_ceil_add_one_le_pow h_loc_14708 hK hN.characteristic_vector
  have h_le_8075 : Fintype.card (σ × Fin n) * (⌈t ^ 3 * (S.characteristic_vector : ℝ)⌉₊ + 1) ≤ S.unimodular_lift_bound_2 := by
    rw [hN.unimodular_lift_bound_2]; exact Nat.le_floor (hKr.trans (pow_le_quarter_power mem_base_of_mem_dvr_localizations h_le_6500))
  have h_loc_941 : (S.unimodular_lift_bound_2 : ℝ) ^ 2 ≤ J := sq_le_of_le_fourth_root h_loc_16021.le S.le_floor_1
    (by rw [hN.unimodular_lift_bound_2]; exact Nat.floor_le (Real.rpow_nonneg h_loc_16021.le _))
  obtain ⟨h_arg_13640, h_arg_3161⟩ := inverse_power_bounds (J := J) (by linarith)
  have hπ' : max π 0 ≤ J ^ (-1 / 2 : ℝ) := max_le hπ (Real.rpow_nonneg h_loc_16021.le _)
  have tan_101 : 0 ≤ S.weight_eq_inv_scale_pow + max π 0 + J ^ (-1 / 3 : ℝ) := by
    linarith [hN.weight_eq_inv_scale_pow.1, le_max_right π 0, Real.rpow_nonneg h_loc_16021.le (-1 / 3 : ℝ)]
  have tangent_size_one_of_height_axioms : S.weight_eq_inv_scale_pow + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 2 * J ^ (-1 / 3 : ℝ) :=
      by linarith [hN.weight_eq_inv_scale_pow.2]
  obtain ⟨y, filtered_interpolant, h_loc_9177, hD, h_loc_4793⟩ := finite_index_bound_13 S Z z (max π 0)
    (J ^ (-1 / 3 : ℝ)) a _
    (fun α => ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩) hr h_le_8075 (by linarith)
  have hsq : 3 ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  have hbound : prime_cutoff_sum S z a ≤
      (1 + 3 / √t) * ∑ α, paired_integrals_eq_diagonal n S.κ (fun j => a (α, j)) * z α + L ^ 2 * J / t ^ 13 := by
    rw [weighted_sum_eq_scaled_pairing, hN.finite_prime_scale, add_assoc]
    gcongr
    exact large_parameter_error_bound h_loc_14708 ((h_loc_1606 hb20).trans coefficient_norm_4) h_loc_16021.le hN.prime_sum_constant_1.2 ha0 ha
      (Nat.cast_nonneg _) hK hN.combined_degree_bound_4 h_loc_941
  have hM : ∑ α, paired_integrals_eq_diagonal n S.κ (fun j => a (α, j)) * z α ≤
      t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
    rw [sum_paired_integrals_eq_sum_prod]
    calc _ ≤ ∑ x : σ × Fin n, (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (a x).2
          have hj : ((x.2 : ℕ) : ℝ) + 1 ≤ t := by
            have : ((x.2 : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast x.2.isLt
            linarith
          have hzx := hN.sizes _ (hz x.1).1
          exact mul_le_mul (mul_le_mul hj (hN.int_to_lex_product.2.1.trans hN.int_to_lex_product.2.2.2) S.parameter_nonneg_4
            (by linarith)) hzx.2 ((sq_nonneg t).trans hzx.1) (by positivity)
      _ ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hbound' : prime_cutoff_sum S z a ≤ J ^ 3 / 2 := by
    have h_ne_zero_1086 : L ≤ 2 * t ^ b := by linarith [one_le_pow₀ (n := b) mem_base_of_mem_dvr_localizations]
    have h_loc_13515 : (t ^ b) ^ 2 * t ^ 7 ≤ J := by
      rw [← pow_mul, ← pow_add]; exact (h_loc_1606 (by omega)).trans h_le_6500
    exact hbound.trans (power_error_bound h_loc_14708 (by positivity) ((div_le_one (by linarith)).2 hsq) hM
      (by positivity) h_ne_zero_1086 h_loc_13515 h_le_220)
  refine ⟨y, filtered_interpolant, h_loc_9177.mono (Nat.le_floor hKr), ⟨filtered_interpolant, h_loc_9177.mono h_le_8075, ?_⟩,
    hD.trans hbound, finite_residue_criterion S Z _ y _ _ _ _ _ _ h_loc_4793 ?_ le_rfl ?_⟩
  · rw [hN.height_error_term]; linarith [pow_pos h_loc_16021 3]
  · have h_loc_24359 : J ^ (-7 / 8 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    rw [← Finset.sum_div]
    exact exists_discriminant_log_bound h_loc_14708 ((h_loc_1606 (by omega)).trans coefficient_norm_4) ha0 (Nat.cast_nonneg _) hK hN.prime_quadratic_power_scale
      (h_loc_11946 _ tan_101 tangent_size_one_of_height_axioms)
      (trace_bound_of_entry_bounds.trans (by linarith [h_loc_24359]))
  · rw [hN.η, div_eq_mul_inv, inv_pow, inv_inv]
    nlinarith [pow_pos h_loc_16021 2]

end ExplicitBounds_1.meromorphic_valuation_condition_2
