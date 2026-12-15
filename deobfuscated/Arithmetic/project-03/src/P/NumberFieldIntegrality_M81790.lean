module
public import P.IntegralHeightCondition_M15122
public import P.FiniteVanishingHomSet_M96796
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel Corollaries_1.Curves_1

private lemma large_parameter_polynomial_bound {G : ℕ → ℕ} (hsum : integral_growth_condition_3 G) {n : ℕ} (hn : 3 ≤ n) {φ : ℤ[X]} {H : ℕ}
    {m : ℤ} (hsq : squarefree_degree_or_succ_eq n (φ.map (Int.castRingHom ℚ))) (hH : ∀ i, |φ.coeff i| ≤ H)
    (hm : (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) < |m|) :
    {p : ℤ × ℤ | padic_coordinate_eval n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ G (n + 2 * n) := by
  by_contra hlt
  rw [not_le] at hlt
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [abs_zero] at hm
    exact (hm.trans_le' (by positivity)).false
  obtain ⟨p, hp, h_loc_18716⟩ := hsum n hn (2 * n) φ H m _ hsq hH hm0 (fun p hp => hp) hlt
  obtain ⟨wed_100, -⟩ := hp
  have hbound := abs_homogenized_eval_le n φ H hH p.1 p.2
  rw [wed_100] at hbound
  have hpos : 0 < |m| := abs_pos.mpr hm0
  have h_ne_zero_173 : (0 : ℤ) ≤ H := by positivity
  have first_period_eq : 0 ≤ max |p.1| |p.2| := (abs_nonneg _).trans (le_max_left _ _)
  have h1 : |m| * |m| ≤ ((n + 1) * H * max |p.1| |p.2| ^ n) * ((n + 1) * H * max |p.1| |p.2| ^ n) :=
    mul_le_mul hbound hbound hpos.le (hpos.le.trans hbound)
  have h2 : ((n + 1) * H * max |p.1| |p.2| ^ n) * ((n + 1) * H * max |p.1| |p.2| ^ n) =
      (n + 1) ^ 2 * H ^ 2 * max |p.1| |p.2| ^ (2 * n) := by
    rw [mul_comm 2 n, pow_mul]; ring
  have h3 : (n + 1 : ℤ) ^ 2 * H ^ 2 * max |p.1| |p.2| ^ (2 * n) ≤
      (n + 1) ^ 2 * H ^ 2 * (G (n + 2 * n) * H ^ G (n + 2 * n) * |m|) := by
    gcongr
  have hlo_102 : |m| ≤ (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) := by
    refine le_of_mul_le_mul_right ?_ hpos
    calc |m| * |m| ≤ (n + 1 : ℤ) ^ 2 * H ^ 2 * (G (n + 2 * n) * H ^ G (n + 2 * n) * |m|) := h1.trans (h2 ▸ h3)
      _ = (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) * |m| := by push_cast; ring
  exact absurd hm (not_lt.mpr hlo_102)

private lemma padic_coordinate_fiber_bound {G : ℕ → ℕ} (hsum : integral_growth_condition_3 G) {n : ℕ} (hn : 3 ≤ n) {φ : ℤ[X]} {H : ℕ}
    {m : ℤ} (hsq : squarefree_degree_or_succ_eq n (φ.map (Int.castRingHom ℚ))) (hH : ∀ i, |φ.coeff i| ≤ H) (hm : m ≠ 0)
    (K : ℕ) (hK : |m| ≤ K) :
    {p : ℤ × ℤ | padic_coordinate_eval n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤
      ((G (n + 1) + (2 * (G (n + 1) * H ^ G (n + 1) * K) + 1) ^ 2 : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = G (n + 1) * H ^ G (n + 1) * K := ⟨_, rfl⟩
  rw [← hB]
  set S := {p : ℤ × ℤ | padic_coordinate_eval n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}
  set T := {p : ℤ × ℤ | (B : ℤ) < max |p.1| |p.2|}
  have h_loc_16619 : (S ∩ T).encard ≤ G (n + 1) := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨p, hp, h_loc_18716⟩ := hsum n hn 1 φ H m _ hsq hH hm (fun p hp => hp.1) hlt
    rw [pow_one] at h_loc_18716
    have hle : (G (n + 1) : ℤ) * H ^ G (n + 1) * |m| ≤ B := by
      rw [hB]
      push_cast
      gcongr
    exact absurd hp.2 (not_lt.mpr (h_loc_18716.trans hle))
  have hsub : S \ T ⊆ ((Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rintro ⟨x, y⟩ ⟨-, hb⟩
    simp only [T, Set.mem_ofPred_eq, not_lt, max_le_iff, abs_le] at hb
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
    exact hb
  have hcard : (Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B).card = (2 * B + 1) ^ 2 := by
    have h : (B : ℤ) + 1 - -(B : ℤ) = ((2 * B + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [Finset.card_product, Int.card_Icc, h, Int.toNat_natCast, sq]
  have hdiff : (S \ T).encard ≤ ((2 * B + 1) ^ 2 : ℕ) := by
    refine (Set.encard_le_encard hsub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, hcard]
  rw [← Set.encard_sdiff_add_encard_inter S T, add_comm]
  push_cast at hdiff ⊢
  exact add_le_add h_loc_16619 hdiff

private lemma finite_scale_estimate {G : ℕ → ℕ} (hG : Num_100 G) {n b : ℕ} (hn : n ≤ b) :
    2 * n + 2 ≤ G^[2] b ∧ G (n + 1) ≤ G^[2] b ∧ G (n + 2 * n) ≤ G^[3] b ∧
      (n + 1) ^ 2 * G (n + 2 * n) ≤ G^[4] b ∧ G (n + 2 * n) + 2 ≤ G^[4] b := by
  have h0 : n ≤ G^[0] b := hn
  have h2 : 2 ≤ G^[1] b := (Nat.le_add_left 2 b).trans (hG.add_two_le_majorant_1 b)
  have hn1 : n + 1 ≤ G^[1] b := (Nat.add_le_add_right hn 1).trans (hG.add_le_iterate_succ_of_le_iterate_2 1 b)
  have h2n : 2 * n ≤ G^[1] b := (by omega : 2 * n ≤ n + n).trans (hG.lev_100 h0 h0)
  have h_loc_12458 : n + 2 * n ≤ G^[2] b := hG.lev_100 (hG.up h0 (by norm_num)) h2n
  have hsq : (n + 1) ^ 2 ≤ G^[2] b := hG.pow_le_span_bounded_monomials hn1 h2
  have hN : G (n + 2 * n) ≤ G^[3] b := hG.apply_le_iterate_succ h_loc_12458
  exact ⟨hG.lev_100 h2n h2, hG.apply_le_iterate_succ hn1, hN, hG.mat_101 (hG.up hsq (by norm_num)) hN,
    hG.lev_100 hN (hG.up h2 (by norm_num))⟩

theorem number_field_integrality_24 : integral_extension_condition_18 := by
  intro G G' hGG' hsum n hn φ H m hsq hH
  have hG := hGG'.1
  constructor
  ·
    obtain ⟨h2n, hN1, hN, h_le_6327, hN2⟩ := finite_scale_estimate hG (Nat.le_add_right n H)
    have h_loc_24104 : H ≤ G^[0] (n + H) := Nat.le_add_left H n
    have h2 : 2 ≤ G^[1] (n + H) := (Nat.le_add_left 2 _).trans (hG.add_two_le_majorant_1 _)
    have h_le_8350 : H ^ G (n + 1) ≤ G^[3] (n + H) := hG.pow_le_span_bounded_monomials (hG.up h_loc_24104 (by norm_num)) hN1
    have hHN : H ^ (G (n + 2 * n) + 2) ≤ G^[5] (n + H) := hG.pow_le_span_bounded_monomials (hG.up h_loc_24104 (by norm_num)) hN2
    have hK : (n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) ≤ G^[6] (n + H) :=
      hG.mat_101 (hG.up h_le_6327 (by norm_num)) hHN
    have hA : G (n + 1) * H ^ G (n + 1) ≤ G^[4] (n + H) := hG.mat_101 (hG.up hN1 (by norm_num)) h_le_8350
    have hB : G (n + 1) * H ^ G (n + 1) * ((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2)) ≤
        G^[7] (n + H) := hG.mat_101 (hG.up hA (by norm_num)) hK
    have h2B := hG.mat_101 (hG.up h2 (by norm_num)) hB
    have h_loc_18556 := hG.lev_100 h2B (hG.up ((by norm_num : 1 ≤ 2).trans h2) (by norm_num))
    have h_loc_14590 := hG.pow_le_span_bounded_monomials h_loc_18556 (hG.up h2 (by norm_num))
    have h_le_3987 := hG.lev_100 (hG.up hN1 (by norm_num)) h_loc_14590
    rcases eq_or_ne m 0 with rfl | hm0
    · exact (encard_coprime_zeros_le n φ hsq).trans (by exact_mod_cast hGG'.le h2n (by norm_num))
    by_cases h_loc_15676 : (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) < |m|
    · exact (large_parameter_polynomial_bound hsum hn hsq hH h_loc_15676).trans (by exact_mod_cast hGG'.le hN (by norm_num))
    · rw [not_lt] at h_loc_15676
      exact (padic_coordinate_fiber_bound hsum hn hsq hH hm0 _ h_loc_15676).trans (by exact_mod_cast hGG'.le h_le_3987 (by norm_num))
  ·
    intro h_loc_15676
    obtain ⟨-, -, hN, h_le_6327, hN2⟩ := finite_scale_estimate hG (le_refl n)
    have hle : (n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) ≤ G' n * H ^ G' n := by
      rcases Nat.eq_zero_or_pos H with rfl | h_lt_1015
      · simp
      · exact Nat.mul_le_mul (hGG'.le h_le_6327 (by norm_num)) (Nat.pow_le_pow_right h_lt_1015 (hGG'.le hN2 (by norm_num)))
    have hlt : (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) < |m| :=
      lt_of_le_of_lt (by exact_mod_cast hle) h_loc_15676
    exact (large_parameter_polynomial_bound hsum hn hsq hH hlt).trans (by exact_mod_cast hGG'.le hN (by norm_num))

end Corollaries_1.Integral
