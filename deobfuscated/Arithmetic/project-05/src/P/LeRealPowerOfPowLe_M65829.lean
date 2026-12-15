module

public import P.IdealHeightCondition_M76318

@[expose] public section

noncomputable section

namespace Corollaries_1.power_nonresonance

open Polynomial Finset Real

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

private theorem le_real_power_of_pow_le {N X e : ℝ} (hN : 0 ≤ N) (k : ℕ) (hk : k ≠ 0)
    (he : e = 1 / (k : ℝ)) (h : N ^ k ≤ X) : N ≤ X ^ e := by
  calc N = (N ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hN hk).symm
    _ ≤ X ^ e := by
        rw [he, one_div]
        exact Real.rpow_le_rpow (pow_nonneg hN k) h (by positivity)

theorem dedekind_prime_polynomial_bound : number_field_integrality_condition_16 := by
  classical
  intro C h_loc_4049 h_loc_20798 h_loc_693 r A a b z hz X hX f u v D t₀ H hf exists_weighted_homogeneous_monic_relation h_loc_16179 h_loc_9115 ht₀ h_le_1525 hH
  have hT := hX
  simp only [multivariate_growth_bound] at hT
  push_cast at hT
  set j₀ : ℕ := scaled_auxiliary_rank_bound r A a with h_arg_9604
  set J : ℕ := framed_exponent_bound_2 r A a b with h_loc_2352
  set η : ℝ := 1 / ((a : ℝ) + 1) with h_arg_14563
  set B : ℝ := (b : ℝ) + 1 with h_arg_4920
  have hB : 0 < B := by positivity
  have h_loc_7132 : (0 : ℝ) < J := by
    have : 0 < J := by rw [h_loc_2352, framed_exponent_bound_2]; omega
    exact_mod_cast this
  have h_loc_18019 : (0 : ℝ) ≤ (framed_iteration_bound C r a J : ℝ) := Nat.cast_nonneg _
  have h_loc_16968 : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg _
  have h_loc_9626 : (0 : ℝ) ≤ 6 * B * ((j₀ : ℝ) + r * J) := by positivity
  have h_loc_4489 : (0 : ℝ) ≤ (z : ℝ) ^ (2 * (a + 1)) := pow_nonneg h_loc_16968 _
  have h_mem_1583 : (0 : ℝ) ≤ (6 * B * ((j₀ : ℝ) + r * J)) ^ (a + 1) := pow_nonneg h_loc_9626 _
  have qua_113 : (framed_iteration_bound C r a J : ℝ) ≤ X := by linarith
  have hJX : (J : ℝ) ≤ X := by linarith
  have h_loc_4381 : (z : ℝ) ^ (2 * (a + 1)) ≤ X := by linarith
  have h_mem_432 : (6 * B * ((j₀ : ℝ) + r * J)) ^ (a + 1) ≤ X := by linarith
  have h_loc_24386 : 0 < X := by linarith
  have h_le_5499 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have h_loc_16777 : (z : ℝ) ≤ X ^ (η / 2) :=
    le_real_power_of_pow_le h_loc_16968 (2 * (a + 1)) (by omega)
      (by rw [h_arg_14563, div_div]; push_cast; congr 1; ring) h_loc_4381
  have h_loc_15354 : 6 * B * ((j₀ : ℝ) + r * J) ≤ X ^ η :=
    le_real_power_of_pow_le h_loc_9626 (a + 1) (by omega) (by rw [h_arg_14563]; push_cast; ring) h_mem_432
  have h_mem_1236 : 18 * ((r : ℝ) + 1) * B ≤ z := by
    have : ((rank_degree_bound r b : ℕ) : ℝ) ≤ z := by exact_mod_cast hz
    simp only [rank_degree_bound] at this
    push_cast at this
    linarith
  have coordinate_height_bound_one : 1 ≤ z := by
    have : 0 < rank_degree_bound r b := by rw [rank_degree_bound]; positivity
    omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos coordinate_height_bound_one
  have h3 : 6 * B * (j₀ : ℝ) ≤ J := by
    have : ((framed_exponent_bound_2 r A a b : ℕ) : ℝ) = 6 * j₀ * B + 1 := by
      rw [framed_exponent_bound_2, h_arg_4920]; push_cast; ring
    rw [h_loc_2352, this]
    linarith
  have h_le_8709 : ∀ p : ℕ, H < p * z → X ^ (η / 2) < p := by
    intro p hp
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← rpow_add h_loc_24386]; ring_nf
    have hpz : (H : ℝ) < p * z := by exact_mod_cast hp
    by_contra hle
    push Not at hle
    have : (p : ℝ) * z ≤ X ^ (η / 2) * X ^ (η / 2) :=
      mul_le_mul hle h_loc_16777 (by positivity) (by positivity)
    linarith
  set S : Finset ℤ := {m ∈ Ioc t₀ (t₀ + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ H < p * z ∧
    ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} with h_loc_17124
  have h1 := h_loc_4049 f u v D h_loc_9115 t₀ H z coordinate_height_bound_one
  have h_le_1352 : #{m ∈ Ioc (t₀ - ((J * 1 : ℕ) : ℤ)) (t₀ + (H : ℤ)) |
      j₀ < #{i ∈ range J | m + ((i * 1 : ℕ) : ℤ) ∈ S}} ≤ r * J := by
    apply card_shifted_roots_le f hf r J exists_weighted_homogeneous_monic_relation
    intro m hm
    rw [mem_filter] at hm
    by_contra hno
    push Not at hno
    obtain ⟨hlo, hhi⟩ := mem_Ioc.1 hm.1
    have h_loc_22453 : (((t₀ - ((J * 1 : ℕ) : ℤ) : ℤ)) : ℝ) < m := by exact_mod_cast hlo
    have h_loc_4268 : (m : ℝ) ≤ ((t₀ + (H : ℤ) : ℤ) : ℝ) := by exact_mod_cast hhi
    push_cast [mul_one] at h_loc_22453 h_loc_4268
    have habs : |(m : ℝ)| ≤ 2 * X := by rw [abs_le]; constructor <;> linarith
    have h_loc_18314 := h_loc_693 r A a J X qua_113 f u v D m hf exists_weighted_homogeneous_monic_relation h_loc_16179 h_loc_9115 habs hno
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
  have h_loc_11788 := h_loc_20798 S t₀ H 1 J j₀ Nat.one_pos (filter_subset _ _)
  have hS' : J * #S ≤ j₀ * (H + J * 1) + J * (r * J) :=
    h_loc_11788.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h_le_1352) _)
  have hSR : (J : ℝ) * #S ≤ j₀ * (H + J) + J * (r * J) := by
    have := (Nat.cast_le (α := ℝ)).2 hS'
    push_cast [mul_one] at this
    linarith
  have h_le_7875 : (#S : ℝ) * (3 * B) ≤ H := by
    have hk : (J : ℝ) * (#S * (3 * B)) ≤ J * H := by
      linarith [mul_le_mul_of_nonneg_right h3 h_le_5499, mul_le_mul_of_nonneg_left (h_loc_15354.trans hH)
        h_loc_7132.le, mul_le_mul_of_nonneg_left hSR (by positivity : (0 : ℝ) ≤ 6 * B)]
    exact le_of_mul_le_mul_left hk h_loc_7132
  set M : Finset ℤ := {m ∈ Ioc t₀ (t₀ + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧
    ¬ (p : ℤ) ∣ D ∧ (p : ℤ) ^ 2 ∣ f.eval m} with h_arg_5284
  have hmid : (#M : ℝ) * (6 * B) ≤ H := by
    have h_le_8158 : (#M : ℝ) * z ≤ 3 * f.natDegree * H := (le_div_iff₀ hzpos).1 h1
    have hd : (f.natDegree : ℝ) ≤ r + 1 := by
      have : (f.natDegree : ℝ) ≤ r := by exact_mod_cast exists_weighted_homogeneous_monic_relation
      linarith
    have hk : ((r : ℝ) + 1) * (#M * (6 * B)) ≤ ((r : ℝ) + 1) * H := by
      linarith [mul_le_mul_of_nonneg_left h_mem_1236 (Nat.cast_nonneg (α := ℝ) #M),
        mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 3 * H)]
    exact le_of_mul_le_mul_left hk (by positivity)
  have hsub : {m ∈ Ioc t₀ (t₀ + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧
      ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} ⊆ M ∪ S := by
    intro m hm
    rw [mem_filter] at hm
    obtain ⟨h_ne_zero_553, p, hp, h_lt_49, h_loc_2611, hp2⟩ := hm
    rw [mem_union]
    by_cases hpz : p * z ≤ H
    · left
      rw [h_arg_5284, mem_filter]
      exact ⟨h_ne_zero_553, p, hp, h_lt_49, hpz, fun h => h_loc_2611 (dvd_mul_of_dvd_left h _), hp2⟩
    · right
      rw [h_loc_17124, mem_filter]
      exact ⟨h_ne_zero_553, p, hp, h_lt_49, not_le.1 hpz, h_loc_2611, hp2⟩
  have hc := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub).trans (card_union_le _ _))
  push_cast at hc
  rw [le_div_iff₀ hB]
  linarith [mul_le_mul_of_nonneg_right hc hB.le]

end Corollaries_1.power_nonresonance
