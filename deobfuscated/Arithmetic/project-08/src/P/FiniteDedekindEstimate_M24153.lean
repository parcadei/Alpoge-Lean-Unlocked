module

public import P.SequenceBound_M61491
public import P.HeightMulLe_M31838

@[expose] public section

namespace Corollaries_1.ArithmeticHeights_1

open NumberField Module Real AbcStatement_1 Corollaries_1.is_local_equation_pair Corollaries_1.DedekindExtensions_1

private lemma exists_nonrational_entry {K : Type} [Field K] [NumberField K] {σ : K ≃ₐ[ℚ] K}
    {S : Set K} {B M : ℕ} (hB : B < M) (hS : bounded_galois_orbit σ S B) {e : Fin M → K}
    (he : Function.Injective e) (bra_100 : ∀ i, e i ∈ S) : ∃ i, ∀ q : ℚ, e i ≠ q := by
  by_contra! h
  have hmaps : Set.MapsTo e Set.univ
      {z ∈ S | 0 * z * σ z + 1 * z + (-1) * σ z + 0 = 0} := by
    intro i _
    obtain ⟨q, hq⟩ := h i
    refine ⟨bra_100 i, ?_⟩
    rw [hq, map_ratCast]
    ring
  have hle := (Set.encard_le_encard_of_injOn hmaps he.injOn).trans
    (hS 0 1 (-1) 0 (by simp))
  simp only [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
    Nat.cast_le] at hle
  omega

private lemma scaled_height_le {h J M T r r' D : ℝ} (hh : 0 ≤ h) (blo_104 : 1 ≤ J) (hr : r ≤ M * J)
    (hr' : r' ≤ M * J) (hD : D ≤ 10 * J) (hM : 0 ≤ M) (hT : 136 * (2 * M + 10) ≤ T) :
    1 / T * (h + r + r' + D) ≤ (h + J) / 136 := by
  have adj_101 : 0 < T := by linarith
  rw [one_div_mul_eq_div, div_le_div_iff₀ adj_101 (by norm_num)]
  nlinarith

private lemma quadratic_ratio_le {m h J s : ℝ} (hm : 10200 ≤ m) (hh : 0 ≤ h) (blo_104 : 0 ≤ J)
    (hs : s ≤ 12 * (2 * m) * (h + J) + (4 * (2 * m) + 1) + h) :
    3 * s / m ^ 2 ≤ (h + J) / 136 + 1 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hm) (add_nonneg hh blo_104)]

theorem finite_dedekind_estimate : dedekind_height_condition_3 := by
  intro h_mem_1775 h_loc_14836 h_loc_21451 h_le_849 B m t R C hB hm h_loc_20834 h_loc_17230 K _ _ σ S e J hK hS h_loc_20058 he bra_100
    blo_104 h_loc_991
  obtain ⟨P, hP0, hPdeg, hPe, h_le_7492⟩ :=
    h_mem_1775 (2 * m) (m ^ 2) (by nlinarith) K σ e J hK (by linarith) h_loc_991
  refine ⟨P, hP0, hPdeg, ?_⟩
  by_contra hX
  rw [not_le] at hX
  have lie_bracket_eq_zero_of_ne : admissible_tuple (σ ∘ e) := ⟨σ.injective.comp he.1, fun a => by simpa using he.2 a⟩
  obtain ⟨x, ⟨hxS, hPx, hx⟩, hxe, h_loc_16384⟩ := h_loc_17230 K e (σ ∘ e) _ hK he lie_bracket_eq_zero_of_ne hX
  refine hx ⟨hxe, ?_⟩
  obtain ⟨i, hi⟩ := exists_nonrational_entry hB h_loc_20058 he.1 bra_100
  have scaled_root_bound : finite_tuple_height e ≤ ((m ^ 2 : ℕ) : ℝ) * J := by
    calc finite_tuple_height e ≤ ∑ _a : Fin (m ^ 2), J := Finset.sum_le_sum fun a _ => h_loc_991 a
      _ = ((m ^ 2 : ℕ) : ℝ) * J := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_loc_21052 : finite_tuple_height (σ ∘ e) ≤ ((m ^ 2 : ℕ) : ℝ) * J := by
    simpa [finite_tuple_height, height_alg_equiv] using scaled_root_bound
  have hsq (i : Fin (m ^ 2)) : IsSquare ((x - e i) * σ (x - e i)) := by
    obtain ⟨q, hq⟩ := hS x hxS (e i) (bra_100 i)
    exact ⟨q, by rw [hq, sq]⟩
  obtain ⟨a, b, c, hab, hac, hbc, h_loc_4251⟩ :=
    h_loc_21451 K (m ^ 2) e (σ ∘ e) x (by have := Nat.le_self_pow two_ne_zero m; omega) he hxe
  refine ⟨a, b, c, hab, hac, hbc, ?_⟩
  have hhx := ht_nonneg_of_number_field x
  have hdisc : log |(discr K : ℝ)| ≤ 10 * J := by linarith [h_le_849 K (e i) hK hi, h_loc_991 i]
  have hT : 136 * (2 * ((m ^ 2 : ℕ) : ℝ) + 10) ≤ (t : ℝ) + 1 := by exact_mod_cast h_loc_20834
  have h_loc_17761 := scaled_height_le hhx blo_104 scaled_root_bound h_loc_21052 hdisc (Nat.cast_nonneg _) hT
  have eval2_smul_of_is_homogeneous : basis_comparison_height e (σ ∘ e) x ≤
      12 * (2 * (m : ℝ)) * (ht x + J) + (4 * (2 * m) + 1) + ht x := by
    have hP := h_le_7492 x
    push_cast at hP
    linarith [h_loc_14836 K σ (m ^ 2) e x P hsq hPe hPx]
  have h_loc_11301 := quadratic_ratio_le (by exact_mod_cast hm) hhx (by linarith) eval2_smul_of_is_homogeneous
  push_cast at h_loc_4251 h_loc_17761 ⊢
  linarith [Real.log_two_lt_d9]

end Corollaries_1.ArithmeticHeights_1
