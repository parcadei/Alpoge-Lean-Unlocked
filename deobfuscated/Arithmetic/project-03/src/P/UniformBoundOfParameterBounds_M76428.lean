module
public import P.EncardGeOfShortVector_M38007

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix Height w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound
open Fintype (card)

private theorem four_mul_sq_le_double_exp (n : ℕ) : 4 * n ^ 2 ≤ 2 ^ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h : 2 ^ 2 ^ (n + 1) = (2 ^ 2 ^ n) ^ 2 := by rw [pow_succ, pow_mul]
      have h1 : n + 1 ≤ 2 * n ^ 2 := by nlinarith
      rw [h]
      calc 4 * (n + 1) ^ 2 ≤ 4 * (2 * n ^ 2) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
        _ ≤ (4 * n ^ 2) ^ 2 := by nlinarith
        _ ≤ (2 ^ 2 ^ n) ^ 2 := Nat.pow_le_pow_left ih 2

private theorem genus_bound_of_span_mono {a b k l : ℕ} (hab : a ≤ b) (exists_compatible_local_transform : k ≤ l) : submodule_dimension_bound_of_span a k ≤ submodule_dimension_bound_of_span b l :=
  calc (1000 * (a + 1)) ^ k ≤ (1000 * (b + 1)) ^ k := Nat.pow_le_pow_left (by omega) k
    _ ≤ (1000 * (b + 1)) ^ l := Nat.pow_le_pow_right (by omega) exists_compatible_local_transform

private theorem genus_bound_pos (a k : ℕ) : 0 < submodule_dimension_bound_of_span a k := by
  unfold submodule_dimension_bound_of_span
  exact pow_pos (by omega) k

private theorem le_genus_bound_of_span_1 {a k : ℕ} (hk : 0 < k) : a ≤ submodule_dimension_bound_of_span a k :=
  calc a ≤ 1000 * (a + 1) := by omega
    _ ≤ (1000 * (a + 1)) ^ k := Nat.le_self_pow hk.ne' _

private theorem uni_113 {s t c : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : c ≤ t) :
    (s + 2) ^ 2 * t + 2 * t ≤ (s + 4) ^ 2 * t - c := by
  nlinarith [mul_nonneg hs ht]

private theorem germ_independence_antitone {𝒢 : Germ ℚ} {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β] {r : ℕ}
    {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} {G G' : ℝ} (h : G' ≤ G)
    (hG : 𝒢.linear_independence_bound_5 f v u G) : 𝒢.linear_independence_bound_5 f v u G' := by
  unfold Germ.linear_independence_bound_5 rational_matrix_bound_3 at *
  obtain ⟨o, ho, hle, hb⟩ := hG
  exact ⟨o, ho, h.trans hle, hb⟩

theorem matrix_independence_of_submodule : short_vector_matrix_rank_condition := by
  intro h_loc_24042 h_arg_11292 h_loc_1609 h_arg_14534 h_arg_9267 h_arg_4131 𝒢 s a k X L J ι _ f hs hk hka h_loc_9909 backward_orbit_weight h_loc_10636
  obtain ⟨hM, -⟩ := h_arg_14534
  have hsa : 𝒢.s ≤ a := h_loc_9909.1
  have h_ne_zero_72 : a ≤ L := h_loc_9909.2.1
  have hL : 0 < L := h_loc_9909.2.2.1
  have hX : 2 ≤ X := h_loc_9909.2.2.2.1
  have h_le_4038 : a ≤ up s a := (hM s s a a le_rfl le_rfl).1
  have h_le_5117 : up s a ≤ up s (up s a) := (hM s s (up s a) (up s a) le_rfl le_rfl).1
  have h_le_1917 : up s (up s a) ≤ valuation_exponent_bound s (up s (up s a)) := (hM s s _ _ le_rfl le_rfl).2.2.1
  have h_le_3406 : valuation_exponent_bound s (up s (up s a)) ≤ valuation_exponent_bound s (up s (up s a)) ^ 4 :=
    Nat.le_self_pow (by norm_num) _
  have h_lt_1205 : 0 < encard_ge_of_short_vector s (up s (up s a)) := (hM s s _ _ le_rfl le_rfl).2.2.2.2.1
  have h_le_6146 : encard_ge_of_short_vector s (up s a) ≤ encard_ge_of_short_vector s (up s (up s a)) := (hM s s _ _ le_rfl h_le_5117).2.2.2.2.2
  have h_le_4783 : up 𝒢.s a ≤ up s a := (hM 𝒢.s s a a hs le_rfl).2.1
  have h_loc_3226 : submodule_dimension_bound_of_span (up s a) 10 ≤ submodule_dimension_bound_of_span (valuation_exponent_bound s (up s (up s a)) ^ 4) 13 :=
    genus_bound_of_span_mono (h_le_5117.trans (h_le_1917.trans h_le_3406)) (by norm_num)
  have h_loc_19277 : encard_ge_of_short_vector (s + 1) a =
      (submodule_dimension_bound_of_span (valuation_exponent_bound s (up s (up s a)) ^ 4) 13 * encard_ge_of_short_vector s (up s (up s a))) ^ (2 * s + 6) := by
    rw [encard_ge_of_short_vector]
  have hcpos : 0 < submodule_dimension_bound_of_span (valuation_exponent_bound s (up s (up s a)) ^ 4) 13 := genus_bound_pos _ _
  have h_le_4911 : submodule_dimension_bound_of_span (up s a) 10 ≤ submodule_dimension_bound_of_span (valuation_exponent_bound s (up s (up s a)) ^ 4) 13 * encard_ge_of_short_vector s (up s (up s a)) :=
    calc submodule_dimension_bound_of_span (up s a) 10 ≤ submodule_dimension_bound_of_span (valuation_exponent_bound s (up s (up s a)) ^ 4) 13 := h_loc_3226
      _ ≤ submodule_dimension_bound_of_span (valuation_exponent_bound s (up s (up s a)) ^ 4) 13 * encard_ge_of_short_vector s (up s (up s a)) := Nat.le_mul_of_pos_right _ h_lt_1205
  have h_le_5899 : encard_ge_of_short_vector s (up s a) ≤ submodule_dimension_bound_of_span (valuation_exponent_bound s (up s (up s a)) ^ 4) 13 * encard_ge_of_short_vector s (up s (up s a)) :=
    calc encard_ge_of_short_vector s (up s a) ≤ encard_ge_of_short_vector s (up s (up s a)) := h_le_6146
      _ ≤ submodule_dimension_bound_of_span (valuation_exponent_bound s (up s (up s a)) ^ 4) 13 * encard_ge_of_short_vector s (up s (up s a)) := Nat.le_mul_of_pos_left _ hcpos
  have hA1 : 0 < submodule_dimension_bound_of_span (valuation_exponent_bound s (up s (up s a)) ^ 4) 13 * encard_ge_of_short_vector s (up s (up s a)) := Nat.mul_pos hcpos h_lt_1205
  generalize hA : submodule_dimension_bound_of_span (valuation_exponent_bound s (up s (up s a)) ^ 4) 13 * encard_ge_of_short_vector s (up s (up s a)) = A at h_loc_19277 h_le_4911 h_le_5899 hA1
  have h_le_6884 : up s a ≤ A := (le_genus_bound_of_span_1 (by norm_num)).trans h_le_4911
  have hL₁ : L ≤ A ^ 3 * L := Nat.le_mul_of_pos_left _ (pow_pos hA1 3)
  have h_le_4195 : up s a ≤ A ^ 3 * L :=
    h_le_6884.trans ((Nat.le_self_pow (by norm_num) A).trans (Nat.le_mul_of_pos_right _ hL))
  have h_loc_12250 : 𝒢.Wro_100 a X L (encard_ge_of_short_vector (s + 1) a * L) J := h_loc_9909
  have h_loc_16752 := (h_loc_1609 ℚ 𝒢 a X L).2.2.2.2.2.2 _ J h_loc_12250
  have h_loc_5947 : 𝒢.Wro_100 (up s a) X (A ^ 3 * L) (A ^ (2 * 𝒢.s + 3) * (A ^ 3 * L)) J := by
    refine (h_loc_16752.2 (up s a) (A ^ 3 * L) _ (hsa.trans h_le_4038) h_le_4195 (Nat.mul_pos (pow_pos hA1 3) hL)).1 ?_
    rw [h_loc_19277, ← mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA1 (by omega))
  have hlo_136 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ Submodule.span 𝒢.K (Set.range 𝒢.D) := by
    intro d
    rw [(h_loc_1609 ℚ 𝒢 a X L).2.2.1 d]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_loc_18598 := (h_loc_1609 ℚ 𝒢 a X (A ^ 3 * L)).2.1 hX
  have h_loc_20530 : 𝒢.matrix_independence_condition_6 a X (A ^ 3 * L) J f 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) := by
    refine ⟨⟨⟨backward_orbit_weight.1.1, fun l => ⟨(h_loc_1609 ℚ 𝒢 a X L).1 X _ (f l) (by omega) le_rfl hL₁ (backward_orbit_weight.1.2 l).1,
      (backward_orbit_weight.1.2 l).2⟩⟩, backward_orbit_weight.2⟩, h_loc_10636, ⟨⟨?_, ?_⟩, by simp⟩, fun v _ h _ => hlo_136 _⟩
    · have he : (Sum.elim 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K)) =
          𝒢.D ∘ Equiv.sumEmpty (Fin 𝒢.s) Empty := by
        funext x; rcases x with x | x
        · rfl
        · exact x.elim
      rw [he]
      exact h_loc_18598.1.1.comp _ (Equiv.injective _)
    · rintro (x | x) i
      · exact h_loc_18598.1.2 x i
      · exact x.elim
  have hQ : 𝒢.linear_independence_bound_5 f 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 0 := by
    have hrows : 𝒢.exists_complementary_rank_minor (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) f = empty_row_matrix ι := Matrix.ext fun e _ => e.elim
    unfold Germ.linear_independence_bound_5
    rw [hrows]
    exact (h_loc_24042.2 ι (Fin 𝒢.s) (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor 𝒢.D f) 0).1.mpr le_rfl
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have h_loc_13515 := h_loc_16752.1
  have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast hk
  have h_loc_16021 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hX1)) h_loc_13515
  have ten_101 : 4 * a ^ 2 ≤ 2 ^ size (encard_ge_of_short_vector (s + 1) a * L) := by
    have h_lt_1023 : 0 < encard_ge_of_short_vector (s + 1) a := (hM (s + 1) (s + 1) a a le_rfl le_rfl).2.2.2.2.1
    have h_le_3637 : a ≤ encard_ge_of_short_vector (s + 1) a * L := h_ne_zero_72.trans (Nat.le_mul_of_pos_left _ h_lt_1023)
    have h2 : a ≤ 2 ^ (encard_ge_of_short_vector (s + 1) a * L) := h_le_3637.trans (Nat.lt_two_pow_self).le
    unfold size
    exact (four_mul_sq_le_double_exp a).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h2))
  have h_le_874 : Real.log 12 ≤ 4 * Real.log 2 := by
    calc Real.log 12 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
      _ = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h_le_3053 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have exh_100 : (𝒢.s : ℝ) * Real.log 12 ≤ J / k := by
    rw [le_div_iff₀ h_lt_380]
    calc (𝒢.s : ℝ) * Real.log 12 * k = ((𝒢.s * k : ℕ) : ℝ) * Real.log 12 := by push_cast; ring
      _ ≤ ((a * a : ℕ) : ℝ) * (4 * Real.log 2) :=
          mul_le_mul (by exact_mod_cast Nat.mul_le_mul hsa hka) h_le_874 (Real.log_nonneg (by norm_num))
            (Nat.cast_nonneg _)
      _ = ((4 * a ^ 2 : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
      _ ≤ ((2 ^ size (encard_ge_of_short_vector (s + 1) a * L) : ℕ) : ℝ) * Real.log X :=
          mul_le_mul (by exact_mod_cast ten_101) h_le_3053 (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
      _ ≤ J := h_loc_13515
  set Λ : ℝ := (s + 4) ^ 2 * J / k - 𝒢.s * Real.log 12 with h_arg_9361
  have exc_101 : 0 ≤ J / k := div_nonneg h_loc_16021 h_lt_380.le
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hΛ : ((s : ℝ) + 2) ^ 2 * J / k + 2 * J / k ≤ Λ := by
    rw [h_arg_9361, mul_div_assoc, mul_div_assoc, mul_div_assoc]
    exact uni_113 hs0 exc_101 exh_100
  have h_le_3902 : 0 ≤ Λ := by
    have h1 : 0 ≤ ((s : ℝ) + 2) ^ 2 * J / k := by rw [mul_div_assoc]; exact mul_nonneg (sq_nonneg _) exc_101
    have h2 : 0 ≤ 2 * J / k := by rw [mul_div_assoc]; exact mul_nonneg (by norm_num) exc_101
    linarith only [h1, h2, hΛ]
  have h_le_8059 : -J ≤ Λ := by linarith only [h_le_3902, h_loc_16021]
  rcases h_arg_11292 ι (Fin 𝒢.s) (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor 𝒢.D f) (Real.exp (-Λ)) (fun l => (backward_orbit_weight.1.2 l).2) h_loc_10636
    (Real.exp_pos _) with h_mem_130 | hSB
  · exfalso
    obtain ⟨𝒢', X', L', n, r', b, f', v', u', hr', h_arg_13621, h_loc_25181, h_arg_3714⟩ :=
      h_arg_9267 𝒢 a (up s a) k A X (A ^ 3 * L) 𝒢.s J 0 Λ ι Empty f 𝒢.D _ hk hka h_le_4783 h_le_4911 h_loc_5947 h_loc_20530 le_rfl hQ
        h_le_8059 h_mem_130
    have hr1 : (1 : ℝ) ≤ 𝒢.s := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le r') hr')
    have hs' : 𝒢'.s ≤ up s a := h_arg_13621.1
    have h_le_22 : up s a ≤ L' := h_arg_13621.2.1
    have hL' : 0 < L' := h_arg_13621.2.2.1
    have h_loc_17592 : 𝒢'.Wro_100 (up s a) X' L' (encard_ge_of_short_vector s (up s a) * L') J :=
      (((h_loc_1609 ℚ 𝒢' (up s a) X' L').2.2.2.2.2.2 _ J h_arg_13621).2 (up s a) L' _ hs' h_le_22 hL').1
        (Nat.mul_le_mul_right _ h_le_5899)
    refine h_arg_4131 s 𝒢' (up s a) k X' L' r' J (Fin n) (Fin b) f' v' u' (hr'.trans_le hs) hk (hka.trans h_le_4038) h_loc_17592
      h_loc_25181 (germ_independence_antitone ?_ h_arg_3714)
    rw [min_eq_left (le_mul_of_one_le_left h_le_3902 hr1)]
    linarith only [hΛ]
  · convert hSB using 1
    rw [Fintype.card_fin, Real.exp_neg, div_inv_eq_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 12),
      ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [h_arg_9361]
    ring

end w_arith.V.number_field_polynomial_2
