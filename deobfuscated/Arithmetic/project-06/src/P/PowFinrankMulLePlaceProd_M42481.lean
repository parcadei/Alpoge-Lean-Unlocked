module
public import P.PrimePowerFiberScaling_M78551
public import P.SummablePeriodicDoubleSeries_M52993
public import P.TorsionCoordinateFourierExpansion_M29212

@[expose] public section

namespace Corollaries_1.IterateUpperBound

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

section dyadic_multivariate_degree_condition

variable {T : ℂ}

private lemma mul_le_of_residue_equation {p a n k N : ℕ} (hap : a < p) (hn : 1 ≤ n)
    (h : p * n * k = N + k * a) : n * k ≤ N := by
  have h1 : k * (a + 1) ≤ k * p := Nat.mul_le_mul_left k hap
  have h3 : n * k + k * a ≤ p * n * k := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    nlinarith [Nat.zero_le (n' * p' * k)]
  omega

private lemma pow_finrank_mul_le_place_prod (adj_101 : T ≠ 0) (hT : ‖T‖ < 1) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (k : ℝ) * ‖T‖ ^ (n * k) ≤ ‖T‖⁻¹ * (‖T‖ ^ n * ((k : ℝ) * ‖T‖ ^ k)) := by
  have hr : 0 < ‖T‖ := norm_pos_iff.2 adj_101
  have hle : ‖T‖ ^ (n * k + 1) ≤ ‖T‖ ^ (n + k) :=
    pow_le_pow_of_le_one hr.le hT.le (by nlinarith)
  rw [pow_succ, pow_add] at hle
  have : ‖T‖ ^ (n * k) ≤ ‖T‖⁻¹ * (‖T‖ ^ n * ‖T‖ ^ k) := by
    rw [le_inv_mul_iff₀ hr]; linarith
  calc (k : ℝ) * ‖T‖ ^ (n * k) ≤ k * (‖T‖⁻¹ * (‖T‖ ^ n * ‖T‖ ^ k)) := by gcongr
    _ = _ := by ring

private lemma weighted_series_term (adj_101 : T ≠ 0) (hT : ‖T‖ < 1) (c : ℂ) (hc : ‖c‖ = 1)
    (e : ℕ → ℕ → ℕ) (he : ∀ n k, 1 ≤ n → 1 ≤ k → n * k ≤ e n k) :
    Summable (fun local_test_mul_left : ℕ × ℕ => if 1 ≤ local_test_mul_left.1 ∧ 1 ≤ local_test_mul_left.2 then
      (local_test_mul_left.2 : ℂ) * c ^ local_test_mul_left.2 * T ^ e local_test_mul_left.1 local_test_mul_left.2 else 0) := by
  have hr : 0 < ‖T‖ := norm_pos_iff.2 adj_101
  have hg : Summable (fun n : ℕ => ‖T‖ ^ n) := summable_geometric_of_lt_one hr.le hT
  have hk : Summable (fun k : ℕ => (k : ℝ) * ‖T‖ ^ k) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (by rwa [Real.norm_of_nonneg hr.le])).summable
  refine Summable.of_norm_bounded ((hg.mul_of_nonneg hk (fun _ => by positivity)
    (fun _ => by positivity)).mul_left ‖T‖⁻¹) fun ⟨n, k⟩ => ?_
  dsimp only
  split_ifs with h
  · rw [norm_mul, norm_mul, norm_pow, norm_pow, hc, one_pow, mul_one, Complex.norm_natCast]
    calc (k : ℝ) * ‖T‖ ^ e n k ≤ k * ‖T‖ ^ (n * k) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hT.le (he n k h.1 h.2))
            (Nat.cast_nonneg k)
      _ ≤ _ := pow_finrank_mul_le_place_prod adj_101 hT h.1 h.2
  · rw [norm_zero]; positivity

private lemma weighted_geometric_series_property (adj_101 : T ≠ 0) (hT : ‖T‖ < 1) (c : ℂ) (hc : ‖c‖ = 1)
    (e : ℕ → ℕ → ℕ) (he : ∀ n k, 1 ≤ n → 1 ≤ k → n * k ≤ e n k) :
    HasSum (fun x : (ℕ × ℕ) × ℕ => if (1 ≤ x.1.1 ∧ 1 ≤ x.1.2) ∧ e x.1.1 x.1.2 = x.2 then
        (x.1.2 : ℂ) * c ^ x.1.2 * T ^ x.2 else 0)
      (∑' local_test_mul_left : ℕ × ℕ,
        if 1 ≤ local_test_mul_left.1 ∧ 1 ≤ local_test_mul_left.2 then (local_test_mul_left.2 : ℂ) * c ^ local_test_mul_left.2 * T ^ e local_test_mul_left.1 local_test_mul_left.2 else 0) := by
  have hinj : Function.Injective (fun local_test_mul_left : ℕ × ℕ => (local_test_mul_left, e local_test_mul_left.1 local_test_mul_left.2)) :=
    fun x y h => congrArg Prod.fst h
  refine (hinj.hasSum_iff ?_).1 ?_
  · rintro ⟨⟨n, k⟩, N⟩ hx
    dsimp only
    refine ite_eq_right_iff.2 fun h => ?_
    obtain ⟨-, rfl⟩ := h
    exact (hx ⟨(n, k), rfl⟩).elim
  · convert (weighted_series_term adj_101 hT c hc e he).hasSum using 1
    funext ⟨n, k⟩
    simp only [Function.comp_apply, and_true]


private lemma coefficient_product_eq_indicator_mul {p a n k : ℕ} {w : ℂ} (adj_101 : T ≠ 0) (hle : k * a ≤ p * n * k) :
    (k : ℂ) * w ^ k * T ^ (p * n * k + k * a) + (k : ℂ) * w⁻¹ ^ k * T ^ (p * n * k - k * a) -
      2 * ((k : ℂ) * 1 ^ k * T ^ (p * n * k)) =
    (k : ℂ) * ((w * T ^ a) ^ k + (w * T ^ a)⁻¹ ^ k - 2) * (T ^ p) ^ (n * k) := by
  rw [pow_sub₀ T adj_101 hle]
  simp only [mul_pow, inv_pow, mul_inv, one_pow, ← pow_mul, pow_add]
  ring

private lemma modular_coefficient_sum {p a : ℕ} {w : ℂ} (hap : a < p) (hw : ‖w‖ = 1) (adj_101 : T ≠ 0)
    (hT : ‖T‖ < 1) :
    HasSum (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (k : ℂ) *
        ((if p * n * k + k * a = N then w ^ k else 0) +
          (if p * n * k = N + k * a then w⁻¹ ^ k else 0) -
          (if p * n * k = N then 2 else 0))) * T ^ N)
      (∑' local_test_mul_left : ℕ × ℕ, ((local_test_mul_left.2 + 1 : ℕ) : ℂ) *
        ((w * T ^ a) ^ (local_test_mul_left.2 + 1) + (w * T ^ a)⁻¹ ^ (local_test_mul_left.2 + 1) - 2) *
        (T ^ p) ^ ((local_test_mul_left.1 + 1) * (local_test_mul_left.2 + 1))) := by
  have hw' : ‖w⁻¹‖ = 1 := by rw [norm_inv, hw, inv_one]
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hka : ∀ n k, 1 ≤ n → k * a ≤ p * n * k := fun n k hn =>
    calc k * a ≤ k * p := Nat.mul_le_mul_left k hap.le
      _ = p * 1 * k := by ring
      _ ≤ p * n * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left p hn)
  have h_le_5059 : ∀ n k, 1 ≤ n → 1 ≤ k → n * k ≤ p * n * k := fun n k _ _ => by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have he₁ : ∀ n k, 1 ≤ n → 1 ≤ k → n * k ≤ p * n * k + k * a := fun n k hn hk =>
    (h_le_5059 n k hn hk).trans (Nat.le_add_right _ _)
  have he₂ : ∀ n k, 1 ≤ n → 1 ≤ k → n * k ≤ p * n * k - k * a := fun n k hn hk =>
    mul_le_of_residue_equation hap hn (by have := hka n k hn; omega)
  have H₁ := weighted_geometric_series_property adj_101 hT w hw (fun n k => p * n * k + k * a) he₁
  have H₂ := weighted_geometric_series_property adj_101 hT w⁻¹ hw' (fun n k => p * n * k - k * a) he₂
  have H₃ := (weighted_geometric_series_property adj_101 hT 1 h1 (fun n k => p * n * k) h_le_5059).mul_left 2
  have S₁ := weighted_series_term adj_101 hT w hw (fun n k => p * n * k + k * a) he₁
  have S₂ := weighted_series_term adj_101 hT w⁻¹ hw' (fun n k => p * n * k - k * a) he₂
  have S₃ := weighted_series_term adj_101 hT 1 h1 (fun n k => p * n * k) h_le_5059
  set G : (ℕ × ℕ) × ℕ → ℂ := fun x => if 1 ≤ x.1.1 ∧ 1 ≤ x.1.2 then (x.1.2 : ℂ) *
    ((if p * x.1.1 * x.1.2 + x.1.2 * a = x.2 then w ^ x.1.2 else 0) +
      (if p * x.1.1 * x.1.2 = x.2 + x.1.2 * a then w⁻¹ ^ x.1.2 else 0) -
      (if p * x.1.1 * x.1.2 = x.2 then 2 else 0)) * T ^ x.2 else 0 with hG
  have lie_matrix_subgroup := ((H₁.add H₂).sub H₃).congr_fun (g := G) <| by
    rintro ⟨⟨n, k⟩, N⟩
    simp only [hG]
    by_cases h : 1 ≤ n ∧ 1 ≤ k
    · have := hka n k h.1
      simp only [h, true_and, ite_true]
      generalize p * n * k = P at *
      generalize k * a = Q at *
      split_ifs <;> first | (exfalso; omega) | ring
    · simp only [h, false_and, ite_false]
      ring
  have hlo_133 : ∀ N, HasSum (fun local_test_mul_left => G (local_test_mul_left, N)) ((∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
      (k : ℂ) * ((if p * n * k + k * a = N then w ^ k else 0) +
        (if p * n * k = N + k * a then w⁻¹ ^ k else 0) -
        (if p * n * k = N then 2 else 0))) * T ^ N) := by
    intro N
    have hs : HasSum (fun local_test_mul_left => G (local_test_mul_left, N))
        (∑ x ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, G (x, N)) := hasSum_sum_of_ne_finset_zero ?_
    · convert hs using 1
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Icc] at hn hk
      simp only [hG, hn.1, hk.1, and_self, ite_true]
    · rintro ⟨n, k⟩ hnk
      simp only [Finset.mem_product, Finset.mem_Icc] at hnk
      simp only [hG]
      by_cases h : 1 ≤ n ∧ 1 ≤ k
      · have hN : ¬ n * k ≤ N := fun hh => hnk
          ⟨⟨h.1, (Nat.le_mul_of_pos_right n h.2).trans hh⟩,
            ⟨h.2, (Nat.le_mul_of_pos_left k h.1).trans hh⟩⟩
        have c₁ : ¬ p * n * k + k * a = N := fun hc => hN ((he₁ n k h.1 h.2).trans_eq hc)
        have c₂ : ¬ p * n * k = N + k * a := fun hc => hN (mul_le_of_residue_equation hap h.1 hc)
        have c₃ : ¬ p * n * k = N := fun hc => hN ((h_le_5059 n k h.1 h.2).trans_eq hc)
        simp [c₁, c₂, c₃]
      · simp only [h, ite_false]
  have weighted_atlas_transform := ((Equiv.prodComm ℕ (ℕ × ℕ)).hasSum_iff.2 lie_matrix_subgroup).prod_fiberwise fun N => hlo_133 N
  convert weighted_atlas_transform using 1
  rw [← tsum_mul_left, ← S₁.tsum_add S₂, ← (S₁.add S₂).tsum_sub (S₃.mul_left 2)]
  have hinj : Function.Injective (fun local_test_mul_left : ℕ × ℕ => (local_test_mul_left.1 + 1, local_test_mul_left.2 + 1)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    ext <;> omega
  refine Eq.trans ?_ (hinj.tsum_eq ?_)
  · congr 1
    funext ⟨n, k⟩
    simp only [le_add_iff_nonneg_left, zero_le, and_self, ite_true]
    exact (coefficient_product_eq_indicator_mul adj_101 (hka (n + 1) (k + 1) (by omega))).symm
  · rintro ⟨n, k⟩ hx
    by_cases h : 1 ≤ n ∧ 1 ≤ k
    · exact ⟨(n - 1, k - 1), by simp only [Prod.mk.injEq]; omega⟩
    · exact (hx (by simp only [h, ite_false]; ring)).elim

private lemma has_sum_weighted_geometric_multiples {a : ℕ} {w : ℂ} (hw : ‖w‖ = 1) (hT : ‖T‖ < 1) :
    HasSum (fun N : ℕ => (if 0 < a ∧ a ∣ N ∧ 0 < N then ((N / a : ℕ) : ℂ) * w ^ (N / a) else 0) *
      T ^ N) (if a = 0 then 0 else w * T ^ a / (1 - w * T ^ a) ^ 2) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  simp only [ha.ne', ↓reduceIte]
  have hu : ‖w * T ^ a‖ < 1 := by
    rw [norm_mul, norm_pow, hw, one_mul]
    exact pow_lt_one₀ (norm_nonneg _) hT ha.ne'
  have hinj : Function.Injective (fun k : ℕ => a * k) := fun x y h => Nat.eq_of_mul_eq_mul_left ha h
  refine (hinj.hasSum_iff ?_).1 ?_
  · intro N hN
    simp only [Set.mem_range, not_exists] at hN
    split_ifs with h
    · obtain ⟨k, rfl⟩ := h.2.1
      exact (hN k rfl).elim
    · exact zero_mul _
  · convert hasSum_coe_mul_geometric_of_norm_lt_one hu using 1
    funext k
    simp only [Function.comp_apply, Nat.mul_div_cancel_left k ha, dvd_mul_right, ha, true_and]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · simp only [Nat.mul_pos ha hk, ↓reduceIte, mul_pow, ← pow_mul]
      ring

end dyadic_multivariate_degree_condition

theorem modular_torsion_value_expansion (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (wed_100 : v ≠ 0) :
    has_modular_expansion p 0 (modular_torsion_value p v) (PowerSeries.C (-(4 * (π : ℂ) ^ 2)) * residue_pair_series p v) := by
  have hp : PrimePowerFiberScaling p := prime_power_fiber_scaling_of_one_lt p
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_loc_18163 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold has_modular_expansion residue_pair_series
  intro τ
  set a := (v 1).val with h_arg_1638
  set b := (v 0).val with h_arg_11181
  have hap : a < p := ZMod.val_lt _
  have polynomial_estimate_of_embedding_weights : b < p := ZMod.val_lt _
  set w : ℂ := (prime_complex_parameter p ^ b)⁻¹ with h_arg_482
  have hζ : prime_complex_parameter p = cexp (2 * π * Complex.I / p) := by
    rw [prime_complex_parameter, ZMod.stdAddChar_apply, ZMod.toCircle_apply, ZMod.val_one]
    push_cast
    ring_nf
  have hw : w = cexp (-(2 * π * Complex.I * b / p)) := by
    rw [h_arg_482, hζ, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    ring_nf
  have hwn : ‖w‖ = 1 := by
    rw [hw]
    convert Complex.norm_exp_ofReal_mul_I (-(2 * π * b / p)) using 2
    push_cast
    ring_nf
  set T := Function.Periodic.qParam p τ with h_arg_13751
  have adj_101 : T ≠ 0 := Function.Periodic.qParam_ne_zero _
  have pol_110 : ‖T‖ < 1 := UpperHalfPlane.norm_qParam_lt_one p τ
  set z : ℂ := ((a : ℂ) * τ - b) / p with h_arg_4264
  have hX : modular_torsion_value p v τ = (period_pair_of_tau τ).weierstrassP z := by
    have h_loc_13670 : scaled_period_vector p v τ = -z := by
      rw [scaled_period_vector, h_arg_4264]
      ring
    rw [modular_torsion_value, h_loc_13670, PeriodPair.weierstrassP_neg]
  have h_loc_24426 : z.im = a * τ.im / p := by
    rw [h_arg_4264, Complex.div_natCast_im]
    simp
  have h0 : 0 ≤ z.im := by
    rw [h_loc_24426]
    have := τ.im_pos
    positivity
  have h1 : z.im < τ.im := by
    have h_loc_2640 : (a : ℝ) < p := by exact_mod_cast hap
    have := τ.im_pos
    rw [h_loc_24426, div_lt_iff₀ h_loc_18163]
    nlinarith
  have hme_111 : ∀ n : ℤ, z ≠ n := by
    intro n hn
    rcases Nat.eq_zero_or_pos a with ha0 | ha0
    · have hv1 : v 1 = 0 := (ZMod.val_eq_zero _).1 ha0
      have analytic_polynomial_condition_of_special_linear : 0 < b := by
        rcases Nat.eq_zero_or_pos b with hb | hb
        · exact (wed_100 (funext fun i => by
            fin_cases i
            · exact (ZMod.val_eq_zero _).1 hb
            · exact hv1)).elim
        · exact hb
      rw [h_arg_4264, ha0, div_eq_iff hp0] at hn
      have h' : ((b : ℤ) : ℂ) = ((-(n * p) : ℤ) : ℂ) := by
        push_cast
        linear_combination -hn
      have hint : (b : ℤ) = -(n * p) := Int.cast_injective h'
      have hb1 : (b : ℤ) < p := by exact_mod_cast polynomial_estimate_of_embedding_weights
      have hb2 : (0 : ℤ) < b := by exact_mod_cast analytic_polynomial_condition_of_special_linear
      rcases le_or_gt 0 n with form_nonneg_of_mem | form_nonneg_of_mem <;> nlinarith
    · have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im hn
      rw [h_loc_24426, Complex.intCast_im] at has_fderiv_at_im_of_has_deriv_at
      have ha' : (0 : ℝ) < a := by exact_mod_cast ha0
      have : (0 : ℝ) < a * τ.im / p := div_pos (mul_pos ha' τ.im_pos) h_loc_18163
      linarith
  have hu : cexp (2 * π * Complex.I * z) = w * T ^ a := by
    rw [hw, h_arg_13751, Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add, h_arg_4264]
    congr 1
    push_cast
    field_simp
    ring
  have hq : cexp (2 * π * Complex.I * τ) = T ^ p := by
    rw [h_arg_13751, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  obtain ⟨-, hP⟩ := summable_periodic_double_series τ z h0 h1 hme_111
  rw [hu, hq] at hP
  rw [pow_zero, one_mul, hX, hP]
  simp only [PowerSeries.coeff_C_mul, residue_power_series, PowerSeries.coeff_mk]
  refine (HasSum.mul_left (-(4 * (π : ℂ) ^ 2)) ?_).congr_fun fun N => mul_assoc _ _ _
  have hA : HasSum (fun N : ℕ => (if N = 0 then 1 / 12 + (if a = 0 then w / (1 - w) ^ 2 else 0)
      else 0) * T ^ N) (1 / 12 + (if a = 0 then w / (1 - w) ^ 2 else 0)) := by
    convert hasSum_ite_eq 0 (1 / 12 + (if a = 0 then w / (1 - w) ^ 2 else 0)) using 1
    funext N
    split_ifs with h <;> simp [h]
  have hB := has_sum_weighted_geometric_multiples (a := a) hwn pol_110
  have hC := modular_coefficient_sum hap hwn adj_101 pol_110
  convert (hA.add hB).add hC using 1
  · funext N
    rw [add_mul, add_mul]
  · congr 1
    rcases eq_or_ne a 0 with h | h
    · simp [h]
    · simp [h]


end Corollaries_1.IterateUpperBound
