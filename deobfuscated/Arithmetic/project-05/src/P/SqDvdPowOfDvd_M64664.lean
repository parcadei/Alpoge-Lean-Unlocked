module
public import P.SieveCountBound_M28414

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial

namespace polynomial_coprime_to_prime

private theorem sq_dvd_pow_of_dvd {e d k : ℕ} (hk : 2 ≤ k) (he : e ∣ d) : (e : ℤ) ^ 2 ∣ (d : ℤ) ^ k :=
  (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr he) 2).trans (pow_dvd_pow _ hk)

private theorem alternative_of_squarefree_power_dvd_eval (hD : smooth_number_divisor_in_interval) (f : ℤ[X]) {k Y X m d : ℕ} (hk : 2 ≤ k) (hY : 1 ≤ Y)
    (h_loc_7353 : m ≤ X) (hf : f.eval ((m : ℕ) : ℤ) ≠ 0) (h_le_8416 : Y < d) (hd : Squarefree d)
    (hdvd : (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)) :
    indexed_integer_polynomial_condition f m ∨ ∃ e ∈ Finset.Ioc Y (Y * Nat.sqrt X), Squarefree e ∧ (e : ℤ) ^ 2 ∣ f.eval ((m : ℕ) : ℤ) := by
  by_cases h_loc_15676 : ∃ p ∈ d.primeFactors, Nat.sqrt X < p
  · obtain ⟨p, hp, hpX⟩ := h_loc_15676
    refine Or.inl ⟨hf, p, Nat.prime_of_mem_primeFactors hp, ?_, ?_⟩
    · exact lt_of_le_of_lt h_loc_7353 (Nat.sqrt_lt'.mp hpX)
    · exact (sq_dvd_pow_of_dvd hk (Nat.dvd_of_mem_primeFactors hp)).trans hdvd
  · push Not at h_loc_15676
    obtain ⟨e, hed, h_diff_28, h_le_967⟩ := hD d Y (Nat.sqrt X) hY h_le_8416 h_loc_15676
    exact Or.inr ⟨e, Finset.mem_Ioc.mpr ⟨h_diff_28, h_le_967⟩, hd.squarefree_of_dvd hed, (sq_dvd_pow_of_dvd hk hed).trans hdvd⟩

end polynomial_coprime_to_prime

open polynomial_coprime_to_prime in
theorem polynomial_coprime_of_prime_condition (hD : smooth_number_divisor_in_interval) : polynomial_coprime_to_prime := by
  classical
  intro f k Y X hk hY
  set T := (Finset.Ioc Y (Y * Nat.sqrt X)).filter Squarefree with hT
  have hsub : {m ∈ Finset.Icc 1 X | f.eval ((m : ℕ) : ℤ) ≠ 0 ∧
        ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)} ⊆
      {m ∈ Finset.Icc 1 X | indexed_integer_polynomial_condition f m} ∪
        T.biUnion fun e => {m ∈ Finset.Icc 1 X | ((e ^ 2 : ℕ) : ℤ) ∣ f.eval ((m : ℕ) : ℤ)} := by
    intro m hm
    obtain ⟨h_ne_zero_553, hf, d, h_le_8416, hd, hdvd⟩ := Finset.mem_filter.mp hm
    rcases alternative_of_squarefree_power_dvd_eval hD f hk hY (Finset.mem_Icc.mp h_ne_zero_553).2 hf h_le_8416 hd hdvd with hb | ⟨e, he, hsq, height_ratio_le⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h_ne_zero_553, hb⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hsq⟩, ?_⟩)
      exact Finset.mem_filter.mpr ⟨h_ne_zero_553, by push_cast; exact height_ratio_le⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine add_le_add le_rfl ((Finset.card_biUnion_le).trans ?_)
  rfl

end w_arith.FinitePolynomialEstimates
