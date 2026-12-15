import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.TendstoOfFlatValuationTransfer_M58045
import P.FiniteHeightOneOfAbsNormLe_M85065
import P.SumExEqIteDvd_M71685
import P.QuotientFrobeniusPow_M21965
import P.FrobeniusScalingOfPowMemSubring_M96595

namespace Deduction_1.IdealSeries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

open IsDedekindDomain

private lemma one_lt_abs_norm_height_one_2 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

private lemma ideal_character_pow {F : Type} [Field F] [NumberField F] (c : IdealCharacterData F) (I : Ideal (𝓞 F))
    (k : ℕ) : c.toFun (I ^ k) = c.toFun I ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, c.map_top]
  | succ k ih => rw [pow_succ, c.map_mul, ih, pow_succ]

private lemma inertia_deg_in_pos (v : HeightOneSpectrum (𝓞 K)) :
    0 < v.asIdeal.inertiaDegIn (𝓞 K') :=
  Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal(K'/K))

private lemma abs_norm_eq_pow_inertia (w : HeightOneSpectrum (𝓞 K')) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 K)).asIdeal ^
      (w.under (𝓞 K)).asIdeal.inertiaDegIn (𝓞 K') := by
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  rw [Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(K'/K), Ideal.absNorm_pow_inertiaDeg]

private lemma rel_norm_eq_under_pow_inertia (w : HeightOneSpectrum (𝓞 K')) :
    Ideal.relNorm (𝓞 K) w.asIdeal = (w.under (𝓞 K)).asIdeal ^
      (w.under (𝓞 K)).asIdeal.inertiaDegIn (𝓞 K') := by
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
  have : (w.under (𝓞 K)).asIdeal.IsMaximal :=
    (w.under (𝓞 K)).isPrime.isMaximal (w.under (𝓞 K)).ne_bot
  rw [Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(K'/K), 
    Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (w.under (𝓞 K)).asIdeal]

private lemma sum_pow_dvd_reindex (a f n : ℕ) (ha : 1 < a) (hf : 0 < f) (x : ℕ → ℂ) :
    (∑ j ∈ Finset.Icc 1 n, if a ^ j = n ∧ f ∣ j then x j else 0) =
      ∑ k ∈ Finset.Icc 1 n, if a ^ (f * k) = n then x (f * k) else 0 := by
  symm
  refine Finset.sum_bij_ne_zero (fun k _ _ => f * k) ?_ ?_ ?_ ?_
  · intro k hk eva_108
    have h1 : a ^ (f * k) = n := by
      by_contra h
      simp [h] at eva_108
    simp only [Finset.mem_Icc] at hk ⊢
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hf.ne' (by omega))
    · rw [← h1]
      exact (Nat.lt_pow_self ha).le
  · intro shifted_commutator_sandwich_eq_zero _ _ mul_106 _ _ h
    exact Nat.eq_of_mul_eq_mul_left hf h
  · intro j hj eva_108
    have h1 : a ^ j = n ∧ f ∣ j := by
      by_contra h
      simp [h] at eva_108
    obtain ⟨k, rfl⟩ := h1.2
    simp only [Finset.mem_Icc] at hj
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h] at hj
      · exact h
    refine ⟨k, ?_, ?_, rfl⟩
    · simp only [Finset.mem_Icc]
      constructor
      · exact hk
      · calc k ≤ f * k := Nat.le_mul_of_pos_left k hf
          _ ≤ n := hj.2
    · simpa [h1.1] using eva_108
  · intro k _ _
    simp [Nat.dvd_mul_right]

private lemma support_sum_prime_powers {F : Type} [Field F] [NumberField F] (n : ℕ)
    (h : {v : HeightOneSpectrum (𝓞 F) | Ideal.absNorm v.asIdeal ≤ n}.Finite)
    (t : HeightOneSpectrum (𝓞 F) → ℕ → ℂ) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then t v k else 0) ⊆ ↑h.toFinset := by
  intro v wed_100
  rw [Function.mem_support] at wed_100
  obtain ⟨k, hk, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero wed_100
  have h1 : Ideal.absNorm v.asIdeal ^ k = n := by
    by_contra h'
    simp [h'] at eva_108
  simp only [Finset.mem_Icc] at hk
  simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  rw [← h1]
  exact Nat.le_self_pow (by omega) _

theorem relative_norm_character_factorization (hr : dirichlet_series_condition_1) (hab : ∀ a b : Gal(K'/K), a * b = b * a)
    (c : IdealCharacterData K) (c' : IdealCharacterData K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    (d : (Gal(K'/K) →* ℂˣ) → IdealCharacterData K)
    (hd : ∀ χ I, (d χ).toFun I = c.toFun I * (is_admissible_shift.ideal_character_of_galois_character hr χ).toFun I)
    (T : Finset ℕ) (hT : ∀ p : Ideal (𝓞 K), p.IsMaximal → two_operator_vanishing_principle.ideal_galois_condition K K' p →
      ∃ ℓ ∈ T, (ℓ : 𝓞 K) ∈ p)
    (n : ℕ) (hn : ∀ ℓ ∈ T, ¬ ℓ ∣ n) :
    c'.ideal_character_coefficient n = ∑ χ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K K', (d χ).ideal_character_coefficient n := by
  classical
  have hK := DedekindSeries.finite_height_one_of_abs_norm_le (K := K) n
  have hL := DedekindSeries.finite_height_one_of_abs_norm_le (K := K') n
  have hR : ∀ χ : Gal(K'/K) →* ℂˣ, (d χ).ideal_character_coefficient n = ∑ v ∈ hK.toFinset,
      ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n then
        (d χ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0 := by
    intro χ
    unfold IdealCharacterData.ideal_character_coefficient
    exact finsum_eq_sum_of_support_subset _ (support_sum_prime_powers n hK
      (fun v k => (d χ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)))
  have h_loc_16840 : ∀ v : HeightOneSpectrum (𝓞 K), (∑ χ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K K', ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then
        (d χ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) =
      ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n ∧
          v.asIdeal.inertiaDegIn (𝓞 K') ∣ k then
        c.toFun v.asIdeal ^ k *
          ((((v.asIdeal.primesOver (𝓞 K')).ncard * v.asIdeal.inertiaDegIn (𝓞 K') : ℕ) : ℂ) *
            (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) else 0 := by
    intro v
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases h : Ideal.absNorm v.asIdeal ^ k = n
    · simp only [h, true_and, ite_true]
      simp_rw [hd, mul_pow]
      rw [← Finset.sum_mul, ← Finset.mul_sum,
        is_admissible_shift.sum_ideal_character_pow hr hab v (Finset.mem_Icc.1 hk).1]
      split_ifs <;> ring
    · simp [h]
  have hA : c'.ideal_character_coefficient n = ∑ v ∈ hK.toFinset, ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n then
        c.toFun v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) *
          ((((v.asIdeal.primesOver (𝓞 K')).ncard * v.asIdeal.inertiaDegIn (𝓞 K') : ℕ) : ℂ) *
            (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) else 0 := by
    unfold IdealCharacterData.ideal_character_coefficient
    rw [finsum_eq_sum_of_support_subset _ (support_sum_prime_powers n hL
      (fun w k => c'.toFun w.asIdeal ^ k * (Real.log (Ideal.absNorm w.asIdeal) : ℂ)))]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => w.under (𝓞 K)) (t := hK.toFinset) ?maps]
    case maps =>
      intro w hw
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw ⊢
      rw [abs_norm_eq_pow_inertia (K := K) w] at hw
      exact le_trans (Nat.le_self_pow (inertia_deg_in_pos (K' := K') _).ne' _) hw
    refine Finset.sum_congr rfl fun v _ => ?_
    have hlo_133 : ∀ w ∈ hL.toFinset.filter (fun w => w.under (𝓞 K) = v),
        (∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm w.asIdeal ^ k = n then
          c'.toFun w.asIdeal ^ k * (Real.log (Ideal.absNorm w.asIdeal) : ℂ) else 0) =
        ∑ k ∈ Finset.Icc 1 n,
          if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n then
            c.toFun v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) *
              ((v.asIdeal.inertiaDegIn (𝓞 K') : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ))
          else 0 := by
      intro w hw
      rw [Finset.mem_filter] at hw
      rw [hc', rel_norm_eq_under_pow_inertia (K := K) w, abs_norm_eq_pow_inertia (K := K) w, hw.2, ideal_character_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pow_mul, ← pow_mul]
      split_ifs
      · push_cast [Real.log_pow]
        ring
      · rfl
    rw [Finset.sum_congr rfl hlo_133, Finset.sum_const, nsmul_eq_mul]
    have hG : (∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n then
          c.toFun v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) *
            ((((v.asIdeal.primesOver (𝓞 K')).ncard * v.asIdeal.inertiaDegIn (𝓞 K') : ℕ) : ℂ) *
              (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) else 0) =
        ((v.asIdeal.primesOver (𝓞 K')).ncard : ℂ) * ∑ k ∈ Finset.Icc 1 n,
          if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n then
            c.toFun v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) *
              ((v.asIdeal.inertiaDegIn (𝓞 K') : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ))
          else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · push_cast
        ring
      · simp
    rw [hG]
    by_cases hc0 : (∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n then
          c.toFun v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) *
            ((v.asIdeal.inertiaDegIn (𝓞 K') : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ))
        else 0) = 0
    · rw [hc0, mul_zero, mul_zero]
    congr 1
    obtain ⟨k, hk, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc0
    have h1 : Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n := by
      by_contra h
      simp [h] at eva_108
    simp only [Finset.mem_Icc] at hk
    have hle : ∀ w : HeightOneSpectrum (𝓞 K'), w.under (𝓞 K) = v →
        Ideal.absNorm w.asIdeal ≤ n := by
      intro w hw
      rw [abs_norm_eq_pow_inertia (K := K) w, hw, ← h1]
      exact Nat.pow_le_pow_right (one_lt_abs_norm_height_one_2 v).le (Nat.le_mul_of_pos_right _ (by omega))
    have h_loc_4613 : v.asIdeal.primesOver (𝓞 K') = (fun w : HeightOneSpectrum (𝓞 K') => w.asIdeal) ''
        ↑(hL.toFinset.filter (fun w => w.under (𝓞 K) = v)) := by
      ext Q
      constructor
      · rintro ⟨hQ, hlo⟩
        have eva_108 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
        let w : HeightOneSpectrum (𝓞 K') := ⟨Q, hQ, eva_108⟩
        have hw : w.under (𝓞 K) = v :=
          HeightOneSpectrum.ext (hlo.over.symm : Q.under (𝓞 K) = v.asIdeal)
        exact ⟨w, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hL.mem_toFinset.mpr (hle w hw), hw⟩),
          rfl⟩
      · rintro ⟨w, hw, rfl⟩
        have exists_norm_reduction : w.under (𝓞 K) = v := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
        exact ⟨w.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal exists_norm_reduction).symm⟩⟩
    rw [h_loc_4613, Set.ncard_image_of_injective _ (fun a b h => HeightOneSpectrum.ext h),
      Set.ncard_coe_finset]
  rw [hA, Finset.sum_congr rfl fun χ _ => hR χ]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [h_loc_16840 v]
  have twisted_real_part_cosine_bound := sum_pow_dvd_reindex (Ideal.absNorm v.asIdeal) (v.asIdeal.inertiaDegIn (𝓞 K')) n
    (one_lt_abs_norm_height_one_2 v) (inertia_deg_in_pos v) (fun j => c.toFun v.asIdeal ^ j *
      ((((v.asIdeal.primesOver (𝓞 K')).ncard * v.asIdeal.inertiaDegIn (𝓞 K') : ℕ) : ℂ) *
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ)))
  beta_reduce at twisted_real_part_cosine_bound
  exact twisted_real_part_cosine_bound.symm

end

end Deduction_1.IdealSeries
