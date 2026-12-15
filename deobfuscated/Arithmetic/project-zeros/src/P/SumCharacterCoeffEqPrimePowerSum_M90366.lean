import Mathlib
import P.CubicSplittingHeightData_M33870
import P.IdealCharacterCondition_M62945
import P.TendstoOfFlatValuationTransfer_M58045

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace valuation_matches_extension

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

open scoped Classical in
theorem sum_character_coeff_eq_prime_power_sum (hm : m ≠ ⊥) [Finite (galois_index_type K M m)] (n : ℕ) :
    ∑ᶠ χ : galois_index_type K M m →* ℂˣ, (ideal_character_of_galois_character_1 hm χ).ideal_character_coefficient n =
      ∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n ∧ IsCoprime v.asIdeal m ∧
            ideal_congruent K M m (v.asIdeal ^ k) ⊤ then
          (Nat.card (galois_index_type K M m) : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0 := by
  have : IsCancelMul (galois_index_type K M m) := galois_index_is_cancel_mul K M m
  have : Finite (galois_index_type K M m →* ℂˣ) := finite_unramified_algebra_homs
  let : Fintype (galois_index_type K M m →* ℂˣ) := Fintype.ofFinite _
  have hfin : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      Ideal.absNorm v.asIdeal ≤ n}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).preimage
      (fun a _ b _ h => IsDedekindDomain.HeightOneSpectrum.ext h)
  set S := hfin.toFinset with hS
  have hsupp : ∀ (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v k, f v k ≠ 0 → Ideal.absNorm v.asIdeal ^ k = n) →
      (Function.support fun v => ∑ k ∈ Finset.Icc 1 n, f v k) ⊆ (S : Set _) := by
    intro f hf v wed_100
    rw [Function.mem_support] at wed_100
    obtain ⟨k, hk, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero wed_100
    have val_151 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have heq := hf v k eva_108
    rw [hS, Set.Finite.coe_toFinset]
    show Ideal.absNorm v.asIdeal ≤ n
    rw [← heq]
    exact Nat.le_self_pow (by omega) _
  have hL : ∀ χ : galois_index_type K M m →* ℂˣ, (ideal_character_of_galois_character_1 hm χ).ideal_character_coefficient n =
      ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n then
        (ideal_character_of_galois_character_1 hm χ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)
          else 0 := by
    intro χ
    unfold IdealCharacterData.ideal_character_coefficient
    exact finsum_eq_sum_of_support_subset _
      (hsupp _ (fun v k h => by by_contra h'; exact h (by simp [h'])))
  rw [finsum_eq_sum_of_support_subset _
    (hsupp _ (fun v k h => by by_contra h'; exact h (by simp [h'])))]
  rw [finsum_eq_sum_of_fintype]
  rw [Finset.sum_congr rfl (fun χ _ => hL χ)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have val_151 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have h_loc_2977 := character_prime_power_eq_ite (M := M) hm v k val_151
  rw [finsum_eq_sum_of_fintype] at h_loc_2977
  by_cases hA : Ideal.absNorm v.asIdeal ^ k = n
  · simp only [hA, ↓reduceIte, true_and]
    rw [← Finset.sum_mul, h_loc_2977]
    split_ifs <;> simp
  · simp [hA]

end valuation_matches_extension

end two_operator_vanishing_principle

end Deduction_1
