module
public import P.PrimeSetHeight_M06402
public import P.NumberFieldBoundParameters_M94702

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private theorem exists_valuation_exponent_and_order (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    ∃ a : ℤ, v.valuation F x = WithZero.exp a ∧ finite_place_order v x = -a :=
  ⟨WithZero.log (v.valuation F x), (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm, rfl⟩

private theorem finite_support_place_order (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | finite_place_order v x ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [finite_place_order]
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset fun v wed_100 => ?_
  obtain ⟨a, ha, ho⟩ := exists_valuation_exponent_and_order v hx
  have ha0 : a ≠ 0 := by
    rw [Set.mem_ofPred_eq, ho] at wed_100
    omega
  rcases lt_or_gt_of_ne ha0 with h | h
  · refine Or.inr (show 1 < v.valuation F x⁻¹ from ?_)
    rw [map_inv₀, ha, ← WithZero.exp_neg, WithZero.one_lt_exp_iff]
    omega
  · refine Or.inl (show 1 < v.valuation F x from ?_)
    rw [ha, WithZero.one_lt_exp_iff]
    exact h

private theorem order_nonneg_iff_valuation_le_one_2 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    0 ≤ finite_place_order v x ↔ v.valuation F x ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [finite_place_order]
  obtain ⟨a, ha, ho⟩ := exists_valuation_exponent_and_order v hx
  rw [ho, ha, WithZero.exp_le_one_iff]
  omega

private theorem order_nonneg_of_sub_order_pos (v : HeightOneSpectrum (𝓞 F)) {j : F}
    (h : 0 < finite_place_order v (j - 1728)) : 0 ≤ finite_place_order v j := by
  rw [order_nonneg_iff_valuation_le_one_2]
  have h1 := (order_nonneg_iff_valuation_le_one_2 v (j - 1728)).1 h.le
  have h2 : v.valuation F (algebraMap (𝓞 F) F 1728) ≤ 1 := v.valuation_le_one _
  rw [map_ofNat] at h2
  calc v.valuation F j = v.valuation F ((j - 1728) + 1728) := by rw [sub_add_cancel]
    _ ≤ max (v.valuation F (j - 1728)) (v.valuation F 1728) := Valuation.map_add _ _ _
    _ ≤ 1 := max_le h1 h2

private theorem finite_place_order_nat_eq_zero (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
    (h : (n : 𝓞 F) ∉ v.asIdeal) : finite_place_order v (n : F) = 0 := by
  have h1 : v.valuation F (algebraMap (𝓞 F) F n) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact h
  rw [map_natCast] at h1
  simp [finite_place_order, h1]

private theorem exceptional_invariant_order_ne_zero {v : HeightOneSpectrum (𝓞 F)} {j : F}
    (h : local_invariant_condition_1 v j) : finite_place_order v j ≠ 0 ∨ finite_place_order v (j - 1728) ≠ 0 := by
  rcases h with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h.ne
  · exact Or.inl h.ne'
  · exact Or.inr h.ne'

private theorem finsum_le_of_subset {α : Type*} {s t : Set α} (g : α → ℝ) (hg : ∀ v, 0 ≤ g v)
    (ht : t.Finite) (hst : s ⊆ t) :
    ∑ᶠ v ∈ s, g v ≤ ∑ᶠ v ∈ t, g v := by
  rw [← Set.union_sdiff_cancel hst, finsum_mem_union Set.disjoint_sdiff_right (ht.subset hst)
    (ht.subset Set.sdiff_subset)]
  exact le_add_of_nonneg_right (finsum_nonneg fun v => finsum_nonneg fun _ => hg v)

theorem j_pair_height_add_bad_primes_le (j₁ j₂ : F) (p M : ℕ) (hM : 1 ≤ M) :
    prime_set_height (exceptional_primes_1 (6 * p) j₁) + prime_set_height (bounded_exceptional_primes (6 * p) M j₁) ≤
      j_pair_height_bound M p j₁ j₂ +
        prime_set_height {v : HeightOneSpectrum (𝓞 F) | finite_place_order v j₂ ≤ -(M : ℤ)} := by
  set g : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hg : ∀ v, 0 ≤ g v := fun v => log_natCast_nonneg _
  set A := exceptional_primes_1 (6 * p) j₁
  set B := bounded_exceptional_primes (6 * p) M j₁
  set S₁ : Set (HeightOneSpectrum (𝓞 F)) := {v | finite_place_order v (6 * p : F) = 0 ∧
    -(M : ℤ) < finite_place_order v j₁ ∧ -(M : ℤ) < finite_place_order v j₂ ∧ (local_invariant_condition_1 v j₁ ∨ local_invariant_condition_1 v j₂)}
  set S₂ : Set (HeightOneSpectrum (𝓞 F)) := {v | finite_place_order v j₂ ≤ -(M : ℤ)} with h_arg_11966
  have hS₂ : S₂.Finite := (finite_support_place_order j₂).subset fun v wed_100 => by
    simp only [h_arg_11966, Set.mem_ofPred_eq] at wed_100 ⊢
    omega
  have hS₁ : S₁.Finite := by
    refine (((finite_support_place_order j₁).union (finite_support_place_order (j₁ - 1728))).union
      ((finite_support_place_order j₂).union (finite_support_place_order (j₂ - 1728)))).subset fun v wed_100 => ?_
    rcases wed_100.2.2.2 with h | h
    · exact Or.inl (exceptional_invariant_order_ne_zero h)
    · exact Or.inr (exceptional_invariant_order_ne_zero h)
  have hprime : ∀ v : HeightOneSpectrum (𝓞 F), ((6 * p : ℕ) : 𝓞 F) ∉ v.asIdeal →
      finite_place_order v (6 * p : F) = 0 := fun v h => by
    have h1 := finite_place_order_nat_eq_zero v h
    push_cast at h1
    exact h1
  have hsplit : ∀ v : HeightOneSpectrum (𝓞 F), ((6 * p : ℕ) : 𝓞 F) ∉ v.asIdeal →
      -(M : ℤ) < finite_place_order v j₁ → local_invariant_condition_1 v j₁ → v ∈ S₁ ∪ S₂ := fun v hn hlt commuting_matrix_polynomial_relation => by
    by_cases h₂ : -(M : ℤ) < finite_place_order v j₂
    · exact Or.inl ⟨hprime v hn, hlt, h₂, Or.inl commuting_matrix_polynomial_relation⟩
    · exact Or.inr (show finite_place_order v j₂ ≤ -(M : ℤ) by omega)
  have h_le_255 : ∀ v ∈ A, 0 ≤ finite_place_order v j₁ := fun v wed_100 => by
    rcases wed_100.2 with h | h | h
    · omega
    · omega
    · exact order_nonneg_of_sub_order_pos v (by omega)
  have hsub : A ∪ B ⊆ S₁ ∪ S₂ := by
    rintro v (wed_100 | wed_100)
    · refine hsplit v wed_100.1 (by have := h_le_255 v wed_100; omega) ?_
      rcases wed_100.2 with h | h | h
      · exact Or.inr (Or.inl ⟨by omega, by rw [h]; decide⟩)
      · exact Or.inr (Or.inl ⟨by omega, by rw [h]; decide⟩)
      · exact Or.inr (Or.inr ⟨by omega, by rw [h]; decide⟩)
    · obtain ⟨hn, h0, hlt⟩ := wed_100
      exact hsplit v hn (by omega) (Or.inl (by omega))
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro v h_lt_65 h_loc_21411
    have := h_le_255 v h_lt_65
    have := h_loc_21411.2.1
    omega
  have hfin : (S₁ ∪ S₂).Finite := hS₁.union hS₂
  have hA : A.Finite := hfin.subset (Set.subset_union_left.trans hsub)
  have hB : B.Finite := hfin.subset (Set.subset_union_right.trans hsub)
  unfold prime_set_height j_pair_height_bound
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change (∑ᶠ v ∈ A, g v) + ∑ᶠ v ∈ B, g v ≤ (∑ᶠ v ∈ S₁, g v) + ∑ᶠ v ∈ S₂, g v
  rw [← finsum_mem_union hdisj hA hB, ← finsum_mem_union_inter hS₁ hS₂]
  refine (finsum_le_of_subset g hg hfin hsub).trans (le_add_of_nonneg_right ?_)
  exact finsum_nonneg fun v => finsum_nonneg fun _ => hg v

theorem j_pair_height_bound_comm (M p : ℕ) (j₁ j₂ : F) :
    j_pair_height_bound M p j₁ j₂ = j_pair_height_bound M p j₂ j₁ := by
  unfold j_pair_height_bound
  congr 1
  refine finsum_congr fun v => ?_
  have h : (finite_place_order v (6 * p : F) = 0 ∧ -(M : ℤ) < finite_place_order v j₁ ∧ -(M : ℤ) < finite_place_order v j₂ ∧
      (local_invariant_condition_1 v j₁ ∨ local_invariant_condition_1 v j₂)) ↔ (finite_place_order v (6 * p : F) = 0 ∧
      -(M : ℤ) < finite_place_order v j₂ ∧ -(M : ℤ) < finite_place_order v j₁ ∧ (local_invariant_condition_1 v j₂ ∨ local_invariant_condition_1 v j₁)) := by
    constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨a, c, b, d.symm⟩
  rw [h]

end Corollaries_1
