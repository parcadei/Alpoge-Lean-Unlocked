import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.UnipotentFactorization

variable {R : Type} [CommRing R] {g : ℕ}

theorem coeff_eq_zero_below_order {C : FixedPairDecomposition R g} (hE : C.BlockNormalForm) (j : ℕ) {m : ℤ} (hm : m < -(j : ℤ)) :
    (C.f j).coeff m = 0 := by
  have := hE j (m + j) (by omega)
  simpa [FixedPairDecomposition.c] using this

theorem laurent_condition_of_not_mem {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (hE : C.BlockNormalForm) {j : ℕ} (hj : j ∉ C.card_mul_error_le) :
    laurent_series_condition j (C.f j) :=
  ⟨by simpa using hC.exists_optimal_coeff_minor j hj j hj, fun _ hm => coeff_eq_zero_below_order hE j hm⟩

theorem preserves_leading_coefficient {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : has_unit_multiplier 1 Φ) {n : ℤ} {y : R⸨X⸩}
    (hy : ∀ m < n, y.coeff m = 0) : (∀ m < n, (Φ y).coeff m = 0) ∧ (Φ y).coeff n = y.coeff n := by
  obtain ⟨h1, h2⟩ := hΦ n y hy
  exact ⟨h1, by simpa using h2⟩

private theorem infinite_complement (C : FixedPairDecomposition R g) : (Set.ofPred (· ∉ C.card_mul_error_le)).Infinite := by
  have : Set.ofPred (· ∉ C.card_mul_error_le) = ((C.card_mul_error_le : Set ℕ))ᶜ := rfl
  rw [this]
  exact C.card_mul_error_le.finite_toSet.infinite_compl

theorem is_unit_laurent_functional_1 {C : FixedPairDecomposition R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hC : C.theta_value_entry_nonvanishing) (hE : C.BlockNormalForm) (hΦ : has_unit_multiplier 1 Φ) :
    IsUnit (C.laurent_finite_functional Φ C.card_mul_error_le) := by
  have hinf := infinite_complement C
  have hmono := Nat.nth_strictMono hinf
  have hmem := Nat.nth_mem_of_infinite hinf
  unfold FixedPairDecomposition.laurent_finite_functional
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Finset.prod_eq_one fun a _ => ?_]
    · exact isUnit_one
    simp only [Matrix.of_apply]
    have hm := laurent_condition_of_not_mem hC hE (hmem a)
    rw [(preserves_leading_coefficient hΦ hm.2).2, hm.1]
  · intro a b hab
    have hab' : a < b := OrderDual.toDual_lt_toDual.mp hab
    simp only [Matrix.of_apply]
    have hm := laurent_condition_of_not_mem hC hE (hmem a)
    have := hmono (Fin.lt_def.mp hab')
    exact (preserves_leading_coefficient hΦ hm.2).1 _ (by omega)

theorem exists_normalized_block_extension (hS : BoundedPolynomialPresentation) {C : FixedPairDecomposition R g} (hg : 0 < g) (h_loc_18716 : IsUnit (small g : R))
    (hC : C.theta_value_entry_nonvanishing) (hE : C.BlockNormalForm) (b : Fin (2 * g) → R) (hb : ∀ h : Fin (2 * g), h.1 ∈ C.card_mul_error_le → b h = 0) :
    ∃ C', C.pair_decomposition_compatibility_1 C.card_mul_error_le b C' := by
  have h2g : 2 * g ∉ C.card_mul_error_le := fun h => by have := (hC.range _ h).2; omega
  have hunit : IsUnit ((2 * g : ℕ) : R) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) h_loc_18716
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hsum : ∀ m ≤ -((2 * g : ℕ) : ℤ), (∑ h, b h • C.f h).coeff m = 0 := by
    intro m hm'
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [HahnSeries.coeff_smul, coeff_eq_zero_below_order hE h (by have := h.isLt; omega), smul_zero]
  have hm := laurent_condition_of_not_mem hC hE h2g
  have h_monic_17 : laurent_series_condition (2 * g) (C.fif_100 b) := by
    refine ⟨?_, fun m hm' => ?_⟩
    · simp only [FixedPairDecomposition.fif_100, HahnSeries.coeff_add, hsum _ le_rfl, hm.1, add_zero]
    · simp only [FixedPairDecomposition.fif_100, HahnSeries.coeff_add, hsum _ hm'.le, hm.2 m hm', add_zero]
  obtain ⟨Φ, ⟨hΦ, h_loc_10489⟩, -⟩ := hS.root R (2 * g) (C.fif_100 b) (by omega) hunit h_monic_17
  have hcell : bounded_triple g C.card_mul_error_le := ⟨hC.card, hC.range⟩
  obtain ⟨C', hC', h_loc_11985, hiso⟩ := (hS.move R g C 1 Φ C.card_mul_error_le hC hΦ hcell).mp (is_unit_laurent_functional_1 hC hE hΦ)
  exact ⟨C', hb, hC', h_loc_11985, Φ, hiso, h_loc_10489⟩

private theorem finsum_coeff_eq_zero {F : ℕ → R⸨X⸩} {m : ℤ} (h : ∀ l, (F l).coeff m = 0) :
    (∑ᶠ l, F l).coeff m = 0 := by
  by_cases hf : (Function.support F).Finite
  · rw [finsum_eq_sum F hf, HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun l _ => h l
  · rw [finsum_of_infinite_support hf]
    rfl

theorem block_normal_form_of_family_iso (hS : BoundedPolynomialPresentation) {C C' : FixedPairDecomposition R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hC : C.theta_value_entry_nonvanishing) (hE : C.BlockNormalForm)
    (hC' : C'.theta_value_entry_nonvanishing) (h_loc_11985 : C'.card_mul_error_le = C.card_mul_error_le) (hΦ : C.OrderedFamilyIso C' 1 Φ) : C'.BlockNormalForm := by
  intro j w hw
  by_cases hj : j ∈ C'.card_mul_error_le
  · simp [FixedPairDecomposition.c, hC'.zero j hj]
  have hmem : C'.f j ∈ C'.ring := Algebra.subset_adjoin ⟨j, rfl⟩
  rw [← hΦ.2] at hmem
  obtain ⟨z, hz, hzf⟩ := Subalgebra.mem_map.mp hmem
  have h_loc_2718 : Φ z = C'.f j := hzf
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := ((hS.core_identity_2 R g C hC).1 z).mp hz
  have step : ∀ k : ℕ, j < k → (∀ m < -(k : ℤ), z.coeff m = 0) → z.coeff (-(k : ℤ)) = 0 := by
    intro k hjk hQ
    by_cases hk : k ∈ C.card_mul_error_le
    · rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
      refine finsum_coeff_eq_zero fun l => ?_
      rw [HahnSeries.coeff_smul]
      rcases lt_trichotomy l k with hlk | rfl | hlk
      · rw [coeff_eq_zero_below_order hE l (by omega), smul_zero]
      · rw [hC.zero l hk, HahnSeries.coeff_zero, smul_zero]
      · rw [hQ _ (by omega), zero_smul]
    · have h1 := (preserves_leading_coefficient hΦ.1 hQ).2
      have hkj : k ≠ j := by omega
      rw [h_loc_2718, hC'.exists_optimal_coeff_minor j hj k (by rwa [h_loc_11985])] at h1
      simp only [hkj, ↓reduceIte] at h1
      exact h1.symm
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ m < -(K : ℤ), z.coeff m = 0 :=
    ⟨(-z.order).toNat, fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩
  have down : ∀ d k : ℕ, j ≤ k → K ≤ k + d → ∀ m < -(k : ℤ), z.coeff m = 0 := by
    intro d
    induction d with
    | zero => intro k _ hk m hm; exact hK m (by omega)
    | succ d ih =>
      intro k hjk hk m hm
      have hQ := ih (k + 1) (by omega) (by omega)
      by_cases hm' : m < -((k + 1 : ℕ) : ℤ)
      · exact hQ m hm'
      · have : m = -((k + 1 : ℕ) : ℤ) := by omega
        rw [this]
        exact step (k + 1) (by omega) hQ
  have key := down K j le_rfl (by omega)
  show (C'.f j).coeff (w - j) = 0
  rw [← h_loc_2718]
  exact (preserves_leading_coefficient hΦ.1 key).1 _ (by omega)

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.UnipotentFactorization
