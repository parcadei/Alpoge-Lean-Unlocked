import P.CoreHypotheses_M83913
import P.LaurentMulLeadingCoeff_M84750
import P.LaurentConditionOfNotMem_M11242

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.NatFinsetProduct

variable {R : Type} [CommRing R] {g : ℕ}

private theorem preserves_leading_coefficient {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : has_unit_multiplier 1 Φ) (k : ℤ) (y : R⸨X⸩)
    (hy : ∀ m < k, y.coeff m = 0) : (∀ m < k, (Φ y).coeff m = 0) ∧ (Φ y).coeff k = y.coeff k := by
  obtain ⟨h1, h2⟩ := hΦ k y hy
  exact ⟨h1, by simpa using h2⟩

private theorem coeff_eq_zero_below_neg_index {C : FixedPairDecomposition R g} (hE : C.BlockNormalForm) (j : ℕ) (m : ℤ) (hm : m < -(j : ℤ)) :
    (C.f j).coeff m = 0 := by
  have := hE j (m + j) (by omega)
  simpa [FixedPairDecomposition.c] using this

private theorem is_unit_nat_of_small {k : ℕ} (h_loc_18716 : IsUnit (small g : R)) (hk : 0 < k) (hle : k ≤ (4 * g + 2) ^ 4) :
    IsUnit (k : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hk hle)) h_loc_18716

theorem fixed_pair_coefficient_comparison (hS : BoundedPolynomialPresentation) {D D' : FixedPairDecomposition R g} (hg : 0 < g) (h_loc_18716 : IsUnit (small g : R))
    (hD : D.theta_value_entry_nonvanishing) (hE : D.BlockNormalForm) (h2g : D.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1) (n : ℕ) (hn : 1 ≤ n)
    (β : Fin (2 * g) → R) (hβ : ∀ h : Fin (2 * g), 2 * g - h.1 < n → β h = 0)
    (hD' : D.pair_decomposition_compatibility_1 D.card_mul_error_le β D') (h : Fin (2 * g)) (hh : h.1 ∉ D.card_mul_error_le) :
    (2 * g - h.1 < n → D'.alg_hom_eq_of_separable_pow h.1 = D.alg_hom_eq_of_separable_pow h.1) ∧
      (2 * g - h.1 = n → (2 * g : ℕ) * D'.alg_hom_eq_of_separable_pow h.1 = (2 * g : ℕ) * D.alg_hom_eq_of_separable_pow h.1 - (D.top + n : ℕ) * β h) := by
  obtain ⟨h_loc_1810, h_loc_15962, h_loc_11985, Φ, ⟨hΦ, h_loc_16034⟩, pairing_neg_left⟩ := hD'
  have h_loc_20459 : IsUnit ((2 * g : ℕ) : R) :=
    is_unit_nat_of_small h_loc_18716 (by omega) (le_trans (by omega) (Nat.le_self_pow (by norm_num) _))
  have hlo_102 : ∀ m : ℤ, (Φ (single (-(2 * g : ℕ) : ℤ) 1) - single (-(2 * g : ℕ) : ℤ) 1).coeff m =
      -∑ h' : Fin (2 * g), β h' * (Φ (D.f h')).coeff m := by
    intro m
    have := congrArg (fun y : R⸨X⸩ => y.coeff m) pairing_neg_left
    simp only [FixedPairDecomposition.fif_100, map_add, map_sum, series_equiv_map_smul, h2g, HahnSeries.coeff_add, HahnSeries.coeff_sum,
      HahnSeries.coeff_smul, smul_eq_mul] at this
    rw [HahnSeries.coeff_sub]
    linear_combination this
  have h_mem_816 : ∀ h' : Fin (2 * g), ∀ m < -(h'.1 : ℤ), (Φ (D.f h')).coeff m = 0 :=
    fun h' m hm => (preserves_leading_coefficient hΦ (-(h'.1 : ℤ)) _ (coeff_eq_zero_below_neg_index hE h'.1)).1 m hm
  have hy : ∀ m < -((2 * g : ℕ) : ℤ), (single (-((2 * g : ℕ) : ℤ)) (1 : R)).coeff m = 0 :=
    fun m hm => HahnSeries.coeff_single_of_ne (by omega)

  set s : R⸨X⸩ := single 1 1 with h_arg_4937
  have exists_square_parameter_configuration : ∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ m' : ℤ, m' < (m : ℤ) + 1 → (Φ s - s).coeff m' = 0 := by
    intro m hm1 hmn
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro m' hm'
      obtain ⟨h1, h2⟩ := preserves_leading_coefficient hΦ 1 s (fun m hm => HahnSeries.coeff_single_of_ne (by omega))
      rw [HahnSeries.coeff_sub]
      rcases lt_or_eq_of_le (show m' ≤ 1 by omega) with hlt | rfl
      · rw [h1 m' hlt, HahnSeries.coeff_single_of_ne (by omega), sub_zero]
      · rw [h2, sub_self]
    | succ m hm1 ih =>
      have ih' := ih (by omega)
      intro m' hm'
      rcases lt_or_eq_of_le (show m' ≤ (m : ℤ) + 1 by omega) with hlt | rfl
      · exact ih' m' hlt
      have hc := (IntegerFinset_1.coeff_sub_of_multiplier Φ hΦ m (by exact_mod_cast hm1) ih' _ _ hy).2
      rw [hlo_102, HahnSeries.coeff_single_same, mul_one] at hc
      have hsum : ∑ h' : Fin (2 * g), β h' * (Φ (D.f h')).coeff (-((2 * g : ℕ) : ℤ) + m) = 0 := by
        refine Finset.sum_eq_zero fun h' _ => ?_
        by_cases hb : β h' = 0
        · rw [hb, zero_mul]
        · have : ¬ 2 * g - h'.1 < n := fun hlt => hb (hβ h' hlt)
          rw [h_mem_816 h' _ (by have := h'.2; omega), mul_zero]
      rw [hsum, neg_zero] at hc
      have ha : (Φ s).coeff ((m : ℤ) + 1) = 0 := by
        have h0 : ((2 * g : ℕ) : R) * (Φ s).coeff ((m : ℤ) + 1) = 0 := by
          have := hc.symm
          rw [← h_arg_4937] at this
          push_cast at this ⊢
          linear_combination -this
        exact (h_loc_20459.mul_right_eq_zero).mp h0
      rw [HahnSeries.coeff_sub, ha, HahnSeries.coeff_single_of_ne (by omega), sub_zero]

  have h_mem_1963 := exists_square_parameter_configuration n hn le_rfl
  have htop : D.top ∈ D.card_mul_error_le := by
    have eva_108 : D.card_mul_error_le.Nonempty := Finset.card_pos.mp (by rw [hD.card]; exact hg)
    obtain ⟨i, hi, h_loc_23211⟩ := Finset.exists_mem_eq_sup D.card_mul_error_le eva_108 id
    unfold FixedPairDecomposition.top
    rw [h_loc_23211]
    exact hi
  have hle : ∀ i ∈ D.card_mul_error_le, i ≤ D.top := fun i hi => Finset.le_sup (f := id) hi
  have h_mem_1482 : D'.top = D.top := by unfold FixedPairDecomposition.top; rw [h_loc_11985]
  have h_loc_110 := h.2
  set J := D.top + 2 * g - h.1 with h_arg_1284
  have h_loc_24800 : J ∉ D.card_mul_error_le := fun blo_104 => by have := hle J blo_104; omega
  have hle_121 : D'.BlockNormalForm := UnipotentFactorization.block_normal_form_of_family_iso hS hD hE h_loc_15962 h_loc_11985 ⟨hΦ, h_loc_16034⟩
  have h_mem_1802 : Φ (D.f J) ∈ D'.ring := by
    rw [← h_loc_16034]
    exact Subalgebra.mem_map.mpr ⟨D.f J, Algebra.subset_adjoin ⟨J, rfl⟩, rfl⟩
  have h_ne_zero_517 : (D.f J).coeff (-(J : ℤ)) = 1 := by
    have := hD.exists_optimal_coeff_minor J h_loc_24800 J h_loc_24800
    simpa using this
  obtain ⟨h_arg_8127, h_loc_828⟩ := preserves_leading_coefficient hΦ (-(J : ℤ)) (D.f J) (coeff_eq_zero_below_neg_index hE J)
  rw [h_ne_zero_517] at h_loc_828
  have hδ := IntegerFinset_1.coeff_sub_of_multiplier Φ hΦ n (by exact_mod_cast hn) h_mem_1963 (-(J : ℤ)) (D.f J) (coeff_eq_zero_below_neg_index hE J)
  simp only [← h_arg_4937] at hδ
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 2 * g - h.1 ≤ n → (Φ (D.f J)).coeff (-(D.top : ℤ)) = D'.alg_hom_eq_of_separable_pow h.1 := by
    intro hw
    have hb := ((hS.core_identity_2 R g D' h_loc_15962).1 (Φ (D.f J))).mp h_mem_1802
    have hsupp : Function.support (fun l : ℕ => (Φ (D.f J)).coeff (-(l : ℤ)) • D'.f l) ⊆
        ↑(Finset.range (J + 1)) := by
      intro l hl
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hc
      apply hl
      simp only
      rw [h_arg_8127 _ (by omega), zero_smul]
    rw [finsum_eq_sum_of_support_subset _ hsupp] at hb
    have hc := congrArg (fun y : R⸨X⸩ => y.coeff (-(D.top : ℤ))) hb
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at hc
    rw [hc, Finset.sum_eq_single J]
    · rw [h_loc_828, one_mul]
      simp only [FixedPairDecomposition.alg_hom_eq_of_separable_pow, h_mem_1482]
      rfl
    · intro l hl h_le_2706
      have h_le_4776 : l < J := by simp only [Finset.mem_range] at hl; omega
      by_cases hlg : l ∈ D.card_mul_error_le
      · rw [h_loc_15962.zero l (h_loc_11985 ▸ hlg), HahnSeries.coeff_zero, mul_zero]
      by_cases hlt : l < D.top
      · rw [coeff_eq_zero_below_neg_index hle_121 l _ (by omega), mul_zero]
      have hlt' : D.top < l := by
        rcases lt_or_eq_of_le (not_lt.mp hlt) with h' | h'
        · exact h'
        · exact absurd (h' ▸ htop) hlg
      have h1 : (Φ (D.f J)).coeff (-(l : ℤ)) = (D.f J).coeff (-(l : ℤ)) := by
        have := hδ.1 (-(l : ℤ)) (by omega)
        rw [HahnSeries.coeff_sub] at this
        exact sub_eq_zero.mp this
      rw [h1, hD.exists_optimal_coeff_minor J h_loc_24800 l hlg]
      simp [show l ≠ J by omega]
    · intro h_loc_12550
      simp at h_loc_12550
  have h_loc_3316 : (Φ (D.f J)).coeff (-(D.top : ℤ)) = D.alg_hom_eq_of_separable_pow h.1 + (Φ (D.f J) - D.f J).coeff (-(D.top : ℤ)) := by
    rw [HahnSeries.coeff_sub, FixedPairDecomposition.alg_hom_eq_of_separable_pow]
    ring
  refine ⟨fun hlt => ?_, fun heq => ?_⟩
  · rw [← parabolic_lie_automorphism_exp_of_nilpotent_ad (by omega), h_loc_3316, hδ.1 _ (by omega), add_zero]
  have ha : ((2 * g : ℕ) : R) * (Φ s).coeff ((n : ℤ) + 1) = β h := by
    have hc := (IntegerFinset_1.coeff_sub_of_multiplier Φ hΦ n (by exact_mod_cast hn) h_mem_1963 _ _ hy).2
    rw [hlo_102, HahnSeries.coeff_single_same, mul_one] at hc
    have hsum : ∑ h' : Fin (2 * g), β h' * (Φ (D.f h')).coeff (-((2 * g : ℕ) : ℤ) + n) = β h := by
      rw [Finset.sum_eq_single h]
      · have he : -((2 * g : ℕ) : ℤ) + n = -(h.1 : ℤ) := by omega
        rw [he, (preserves_leading_coefficient hΦ _ _ (coeff_eq_zero_below_neg_index hE h.1)).2,         hD.exists_optimal_coeff_minor h.1 hh h.1 hh]
        simp
      · intro h' _ eva_108
        by_cases hb : β h' = 0
        · rw [hb, zero_mul]
        · have : ¬ 2 * g - h'.1 < n := fun hlt => hb (hβ h' hlt)
          have hne' : h'.1 ≠ h.1 := fun e => eva_108 (Fin.ext e)
          have := h'.2
          rw [h_mem_816 h' _ (by omega), mul_zero]
      · intro habs
        exact absurd (Finset.mem_univ h) habs
    rw [hsum, ← h_arg_4937] at hc
    push_cast at hc ⊢
    linear_combination hc
  have h_exists_25 : J = D.top + n := by omega
  rw [← parabolic_lie_automorphism_exp_of_nilpotent_ad (by omega), h_loc_3316, show -(D.top : ℤ) = -(J : ℤ) + (n : ℤ) by omega, hδ.2, h_ne_zero_517, ← ha, h_exists_25]
  push_cast
  ring

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.NatFinsetProduct
