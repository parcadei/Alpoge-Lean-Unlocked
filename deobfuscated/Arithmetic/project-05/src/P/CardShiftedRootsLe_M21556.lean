module
public import P.IntegralPolynomialSystemCondition_M61311

@[expose] public section

noncomputable section

namespace Corollaries_1

open Polynomial Finset Filter Real

private theorem card_shifted_roots_le (f : ℤ[X]) (hf : f ≠ 0) (r J : ℕ)
    (hr : f.natDegree ≤ r) (E : Finset ℤ)
    (hE : ∀ m ∈ E, ∃ i < J, f.eval (m + (i : ℤ)) = 0) : #E ≤ r * J := by
  classical
  calc #E ≤ #((f.roots.toFinset ×ˢ range J).image (fun q => q.1 - (q.2 : ℤ))) := by
        apply card_le_card
        intro m hm
        obtain ⟨i, hi, h0⟩ := hE m hm
        rw [mem_image]
        refine ⟨(m + i, i), ?_, by ring⟩
        rw [mem_product, Multiset.mem_toFinset, mem_roots hf, mem_range]
        exact ⟨h0, hi⟩
    _ ≤ #(f.roots.toFinset ×ˢ range J) := card_image_le
    _ = #f.roots.toFinset * J := by rw [card_product, card_range]
    _ ≤ r * J := by
        gcongr
        exact (Multiset.toFinset_card_le _).trans ((card_roots' f).trans hr)

theorem dedekind_polynomial_condition_7 : valuation_sum_bound_of_ideal_norm_estimate := by
  classical
  intro h_loc_4049 h_loc_20798 h_loc_693 r A η δ hη hδ
  obtain ⟨j₀, degree_budget⟩ := h_loc_693 r A η hη
  set J : ℕ := ⌈3 * (j₀ : ℝ) / δ⌉₊ + 1 with h_loc_2352
  refine ⟨⌈9 * (r : ℝ) / δ⌉₊ + 1, fun z hz => ?_⟩
  obtain ⟨X₁, hX₁⟩ := degree_budget J
  have coordinate_height_bound_one : 1 ≤ z := le_trans (Nat.le_add_left _ _) hz
  have hzpos : (0 : ℝ) < z := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos coordinate_height_bound_one
  have h_loc_7132 : (0 : ℝ) < J := by rw [h_loc_2352]; positivity
  have hJ1 : (1 : ℝ) ≤ J := by
    rw [h_loc_2352]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈3 * (j₀ : ℝ) / δ⌉₊]
  have h_loc_102 : 9 * (r : ℝ) ≤ z * δ := by
    have hc : ⌈9 * (r : ℝ) / δ⌉₊ ≤ z := by omega
    exact (div_le_iff₀ hδ).1 ((Nat.le_ceil _).trans (by exact_mod_cast hc))
  have h3 : 3 * (j₀ : ℝ) ≤ J * δ := by
    refine (div_le_iff₀ hδ).1 ((Nat.le_ceil _).trans ?_)
    rw [h_loc_2352]; push_cast; linarith
  have exi_115 : ∀ᶠ X in atTop, X₁ ≤ X ∧ (J : ℝ) ≤ X ∧ (z : ℝ) ≤ X ^ (η / 2) ∧
      (j₀ : ℝ) + r * J ≤ δ * X ^ η / 3 := by
    refine (eventually_ge_atTop X₁).and ((eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _).and ?_))
    filter_upwards [(tendsto_rpow_atTop hη).eventually_ge_atTop (3 * ((j₀ : ℝ) + r * J) / δ)]
      with X hX
    rw [div_le_iff₀ hδ] at hX
    linarith
  obtain ⟨X₀, h_le_5730⟩ := eventually_atTop.1 exi_115
  refine ⟨X₀, fun X hX f u v D a H hf exists_weighted_homogeneous_monic_relation h_loc_16179 h_loc_9115 ha h_mem_2390 hH => ?_⟩
  obtain ⟨h_arg_4622, h_le_3757, h_loc_16777, h_loc_15354⟩ := h_le_5730 X hX
  have h_loc_24386 : 0 < X := by linarith
  have h_le_5499 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have h_le_8709 : ∀ p : ℕ, H < p * z → X ^ (η / 2) < p := by
    intro p hp
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← rpow_add h_loc_24386]; ring_nf
    have hpz : (H : ℝ) < p * z := by exact_mod_cast hp
    by_contra hle
    push Not at hle
    have : (p : ℝ) * z ≤ X ^ (η / 2) * X ^ (η / 2) :=
      mul_le_mul hle h_loc_16777 (by positivity) (by positivity)
    linarith
  set S : Finset ℤ := {m ∈ Ioc a (a + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ H < p * z ∧
    ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} with h_loc_17124
  have h1 := h_loc_4049 f u v D h_loc_9115 a H z coordinate_height_bound_one
  have h_le_1352 : #{m ∈ Ioc (a - ((J * 1 : ℕ) : ℤ)) (a + (H : ℤ)) |
      j₀ < #{i ∈ range J | m + ((i * 1 : ℕ) : ℤ) ∈ S}} ≤ r * J := by
    apply card_shifted_roots_le f hf r J exists_weighted_homogeneous_monic_relation
    intro m hm
    rw [mem_filter] at hm
    by_contra hno
    push Not at hno
    obtain ⟨hlo, hhi⟩ := mem_Ioc.1 hm.1
    have h_loc_22453 : (((a - ((J * 1 : ℕ) : ℤ) : ℤ)) : ℝ) < m := by exact_mod_cast hlo
    have h_loc_4268 : (m : ℝ) ≤ ((a + (H : ℤ) : ℤ) : ℝ) := by exact_mod_cast hhi
    push_cast [mul_one] at h_loc_22453 h_loc_4268
    have habs : |(m : ℝ)| ≤ 2 * X := by rw [abs_le]; constructor <;> linarith
    have h_loc_18314 := hX₁ X h_arg_4622 f u v D m hf exists_weighted_homogeneous_monic_relation h_loc_16179 h_loc_9115 habs hno
    refine absurd (lt_of_lt_of_le hm.2
      ((card_le_card_of_injOn (fun i : ℕ => (i : ℤ)) ?_ ?_).trans h_loc_18314)) (lt_irrefl _)
    · intro i hi
      simp only [mem_coe, mem_filter, mem_range, mul_one] at hi
      obtain ⟨h_loc_702, hiS⟩ := hi
      rw [h_loc_17124, mem_filter] at hiS
      obtain ⟨-, p, hp, -, hHp, h_loc_2611, hp2⟩ := hiS
      simp only [mem_coe, mem_filter]
      exact ⟨by simpa using h_loc_702, p, hp, h_le_8709 p hHp, h_loc_2611, hp2⟩
    · intro i _ j _ hij
      exact Nat.cast_injective hij
  have h_loc_11788 := h_loc_20798 S a H 1 J j₀ Nat.one_pos (filter_subset _ _)
  have hS' : J * #S ≤ j₀ * (H + J * 1) + J * (r * J) :=
    h_loc_11788.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h_le_1352) _)
  have hSR : (J : ℝ) * #S ≤ j₀ * (H + J) + J * (r * J) := by
    have := (Nat.cast_le (α := ℝ)).2 hS'
    push_cast [mul_one] at this
    linarith
  have h_le_7875 : (#S : ℝ) ≤ 2 * δ * H / 3 := by
    have hk : (J : ℝ) * #S ≤ J * (2 * δ * H / 3) := by
      nlinarith [mul_le_mul_of_nonneg_right h3 h_le_5499, mul_le_mul_of_nonneg_left h_loc_15354 h_loc_7132.le,
        mul_le_mul_of_nonneg_left hH (mul_nonneg hδ.le h_loc_7132.le)]
    exact le_of_mul_le_mul_left hk h_loc_7132
  have hmid : 3 * (f.natDegree : ℝ) * H / z ≤ δ * H / 3 := by
    rw [div_le_div_iff₀ hzpos (by norm_num)]
    have hd : (f.natDegree : ℝ) ≤ r := by exact_mod_cast exists_weighted_homogeneous_monic_relation
    nlinarith [mul_le_mul_of_nonneg_right hd h_le_5499, mul_le_mul_of_nonneg_right h_loc_102 h_le_5499]
  have hsub : {m ∈ Ioc a (a + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧
      ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} ⊆
      {m ∈ Ioc a (a + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D ∧
        (p : ℤ) ^ 2 ∣ f.eval m} ∪ S := by
    intro m hm
    rw [mem_filter] at hm
    obtain ⟨h_ne_zero_553, p, hp, h_lt_49, h_loc_2611, hp2⟩ := hm
    rw [mem_union]
    by_cases hpz : p * z ≤ H
    · left
      rw [mem_filter]
      exact ⟨h_ne_zero_553, p, hp, h_lt_49, hpz, fun h => h_loc_2611 (dvd_mul_of_dvd_left h _), hp2⟩
    · right
      rw [h_loc_17124, mem_filter]
      exact ⟨h_ne_zero_553, p, hp, h_lt_49, not_le.1 hpz, h_loc_2611, hp2⟩
  have hc := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub).trans (card_union_le _ _))
  push_cast at hc
  exact hc.trans (by linarith)

end Corollaries_1
