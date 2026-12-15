module
public import P.PrimeSetHeight_M06402
public import P.NumberFieldBoundParameters_M94702

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private theorem valuation_lt_one_of_order_pos {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : 0 < finite_place_order v x) : v.valuation F x < 1 := by
  unfold finite_place_order at h
  by_cases hx : v.valuation F x = 0
  · rw [hx]
    exact zero_lt_one
  · have h' : WithZero.log (v.valuation F x) < 0 := by omega
    simpa using (WithZero.log_lt_iff_lt_exp hx).1 h'

private theorem one_lt_valuation_of_order_neg {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : 0 < -finite_place_order v x) : 1 < v.valuation F x := by
  unfold finite_place_order at h
  have hx : v.valuation F x ≠ 0 := by
    intro hx
    rw [hx, WithZero.log_zero] at h
    simp at h
  have h' : (0 : ℤ) < WithZero.log (v.valuation F x) := by omega
  simpa using (WithZero.lt_log_iff_exp_lt hx).1 h'

private theorem finite_place_order_inv_1 (v : HeightOneSpectrum (𝓞 F)) (x : F) : finite_place_order v x⁻¹ = -finite_place_order v x := by
  unfold finite_place_order
  rw [map_inv₀, WithZero.log_inv]

private theorem finite_place_order_nat_eq_zero {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
    (h : (n : 𝓞 F) ∉ v.asIdeal) : finite_place_order v (n : F) = 0 := by
  have h1 : v.valuation F (algebraMap (𝓞 F) F (n : 𝓞 F)) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := F) v).2 h
  rw [map_natCast] at h1
  unfold finite_place_order
  rw [h1]
  simp

private theorem order_sub_exceptional_eq_of_negative {v : HeightOneSpectrum (𝓞 F)} {j : F}
    (h : 0 < -finite_place_order v j) : finite_place_order v (j - 1728) = finite_place_order v j := by
  have hj := one_lt_valuation_of_order_neg h
  have h1728 : v.valuation F (1728 : F) ≤ 1 := by
    calc v.valuation F (1728 : F) = v.valuation F (algebraMap (𝓞 F) F 1728) := by
          rw [map_ofNat (algebraMap (𝓞 F) F)]
      _ ≤ 1 := HeightOneSpectrum.valuation_le_one (K := F) v (1728 : 𝓞 F)
  unfold finite_place_order
  rw [Valuation.map_sub_eq_of_lt_left _ (h1728.trans_lt hj)]

private theorem finite_exceptional_j_places (j : F) :
    {v : HeightOneSpectrum (𝓞 F) |
      0 < -finite_place_order v j ∨ 0 < finite_place_order v j ∨ 0 < finite_place_order v (j - 1728)}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) j).union
    ((HeightOneSpectrum.Support.finite (𝓞 F) j⁻¹).union
      (HeightOneSpectrum.Support.finite (𝓞 F) (j - 1728)⁻¹))).subset ?_
  rintro v (h | h | h)
  · exact Or.inl (one_lt_valuation_of_order_neg h)
  · refine Or.inr (Or.inl (one_lt_valuation_of_order_neg ?_))
    rw [finite_place_order_inv_1]
    omega
  · refine Or.inr (Or.inr (one_lt_valuation_of_order_neg ?_))
    rw [finite_place_order_inv_1]
    omega

theorem prime_set_height_add_le (j : F) (p M : ℕ) :
    prime_set_height (exceptional_primes_1 (6 * p) j) + prime_set_height (bounded_exceptional_primes (6 * p) M j) ≤
      weierstrass_height_bound_1 M p j := by
  set S : Set (HeightOneSpectrum (𝓞 F)) := {v | finite_place_order v (6 * p : F) = 0 ∧
      ((0 < -finite_place_order v j ∧ -finite_place_order v j < M) ∨ (0 < finite_place_order v j ∧ ¬ (3 : ℤ) ∣ finite_place_order v j) ∨
        (0 < finite_place_order v (j - 1728) ∧ ¬ (2 : ℤ) ∣ finite_place_order v (j - 1728)))} with hS
  have hcast : ((6 * p : ℕ) : F) = 6 * p := by push_cast; ring
  have hfin : S.Finite := (finite_exceptional_j_places j).subset (by
    rintro v ⟨-, (h | h | h)⟩
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1))
  have hA : exceptional_primes_1 (6 * p) j ⊆ S := by
    rintro v ⟨wed_100, h⟩
    refine ⟨by rw [← hcast]; exact finite_place_order_nat_eq_zero wed_100, ?_⟩
    rcases h with h | h | h
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hB : bounded_exceptional_primes (6 * p) M j ⊆ S := by
    rintro v ⟨wed_100, h₁, h₂⟩
    exact ⟨by rw [← hcast]; exact finite_place_order_nat_eq_zero wed_100, Or.inl ⟨h₁, h₂⟩⟩
  have hdisj : Disjoint (exceptional_primes_1 (6 * p) j) (bounded_exceptional_primes (6 * p) M j) := by
    rw [Set.disjoint_left]
    rintro v ⟨-, h⟩ ⟨-, h_loc_23654, -⟩
    have hsub := order_sub_exceptional_eq_of_negative h_loc_23654
    omega
  have hAB : exceptional_primes_1 (6 * p) j ∪ bounded_exceptional_primes (6 * p) M j ⊆ S := Set.union_subset hA hB
  have key : (∑ᶠ v ∈ exceptional_primes_1 (6 * p) j, log (Ideal.absNorm v.asIdeal : ℝ)) +
      ∑ᶠ v ∈ bounded_exceptional_primes (6 * p) M j, log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [← finsum_mem_union hdisj (hfin.subset hA) (hfin.subset hB), ← Set.union_sdiff_cancel hAB,
      finsum_mem_union Set.disjoint_sdiff_right ((hfin.subset hA).union (hfin.subset hB))
        hfin.sdiff]
    exact le_add_of_nonneg_right
      (finsum_nonneg fun v ↦ finsum_nonneg fun _ ↦ Real.log_natCast_nonneg _)
  unfold prime_set_height weierstrass_height_bound_1
  rw [← add_div]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end Corollaries_1
