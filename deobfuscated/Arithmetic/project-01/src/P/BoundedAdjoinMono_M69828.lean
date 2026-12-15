import P.ExistsChartForParameterFiber_M12966

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

namespace auxiliary_polynomial_reduction

private theorem boa_100 {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
    {w : η → WittVector p S} (hm : Monotone (witt_evaluation_submodule p K n w)) {c c' : ℝ} {a : WittVector p S}
    (h : bounded_adjoin_representation p K n w c a) (hc : c ≤ c') : bounded_adjoin_representation p K n w c' a := by
  intro j hj
  refine hm ?_ (h j hj)
  have : (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by positivity
  calc c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by ring
    _ ≤ c' * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := mul_le_mul_of_nonneg_right hc this
    _ = c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by ring

private theorem sum_tail_eq_head_add_tail_1 {n j : ℕ} (hj : j < n) (f : Fin n → ℕ) :
    ∑ k : Fin n with j ≤ k.val, f k = f ⟨j, hj⟩ + ∑ k : Fin n with j + 1 ≤ k.val, f k := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have h : f ⟨j, hj⟩ = ∑ k : Fin n, if k = ⟨j, hj⟩ then f k else 0 := by simp
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with ⟨k, hk⟩
  by_cases h1 : k = j
  · subst h1; simp
  · have h2 : (⟨k, hk⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h => h1 (Fin.mk.inj h)
    by_cases h3 : j ≤ k
    · have h4 : j + 1 ≤ k := by omega
      simp [h2, h3, h4]
    · have h4 : ¬ j + 1 ≤ k := by omega
      simp [h2, h3, h4]

end auxiliary_polynomial_reduction

open auxiliary_polynomial_reduction in
theorem reduce_auxiliary_polynomial : auxiliary_polynomial_reduction := by
  intro special_linear h_loc_6968 h_mem_2065 hFI p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j hC hΓ hk hj₁ hjs h_loc_5765
  have h_lt_1330 : j < s + r := by omega
  obtain ⟨hmono, -, -, -, hint, log_height_add_le_of_finrank_le, hmul, -⟩ := special_linear p K (m + 1) η S w
  obtain ⟨M, hM1, hM2, hMs⟩ := hFI p m D W T θ B e t g K S η s r φ P ρ Q z w ⟨j + 1, by omega⟩ hC
  set ν := P.indexed_block_matrix z (j + 1) with hν
  change M * ν = 1 at hM1
  change ν * M = 1 at hM2
  set a := M * P.indexed_block_matrix z j with h_arg_1638
  have hcol : ν * a = P.indexed_block_matrix z j := by rw [h_arg_1638, ← Matrix.mul_assoc, hM2, Matrix.one_mul]
  have house_zero_2 : ∀ c : ℕ, bounded_adjoin_representation p K (m + 1) w c (0 : WittVector p S) := fun c => by
    have h0 := hint 0
    rw [Int.cast_zero] at h0
    exact boa_100 hmono h0 (Nat.cast_nonneg _)
  have hsum : ∀ (c : ℕ) (f : Fin s ⊕ Fin r → WittVector p S), (∀ l, bounded_adjoin_representation p K (m + 1) w c (f l)) →
      bounded_adjoin_representation p K (m + 1) w c (∑ l, f l) := fun c f hf =>
    Finset.sum_induction f (bounded_adjoin_representation p K (m + 1) w c) (fun x y hx hy => (log_height_add_le_of_finrank_le c x y hx hy).1) (house_zero_2 c)
      fun l _ => hf l
  have hx := hC.elements.1
  have h_loc_576 : ∀ l i, bounded_adjoin_representation p K (m + 1) w (g + g : ℕ) (P.indexed_block_matrix z j l i) := by
    intro l i
    have hfr : bounded_adjoin_representation p K (m + 1) w g (P.valuation_comparison_of_linear_forms z j l i) := by
      unfold SplitIndexSystem.valuation_comparison_of_linear_forms
      split_ifs
      · exact (hx l).2 _
      · have h1 := hint 1
        rw [Int.cast_one] at h1
        exact boa_100 hmono h1 (Nat.cast_nonneg _)
      · exact house_zero_2 g
    exact hmul g g _ _ (hx l).1 hfr
  have ha : ∀ i k, bounded_adjoin_representation p K (m + 1) w ((g + 2) ^ 3 + (g + g) : ℕ) (a i k) := by
    intro i l
    rw [h_arg_1638, Matrix.mul_apply]
    exact hsum _ _ fun l' => hmul _ _ _ _ (hMs i l') (h_loc_576 l' l)
  set A : Finset (Fin (s + r)) := (Finset.univ.filter fun i : Fin (s + r) => j ≤ i.val)ᶜ with hA
  have hpat : ∀ i k, i ∉ A → k ∈ A → a i k = 0 := by
    intro i k hi hk
    simp only [hA, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi hk
    have h_loc_23194 : ∀ l, P.indexed_block_matrix z j l k = ν l k := by
      intro l
      have c1 : (k : ℕ) < j ∧ (k : ℕ) < s := ⟨hk, by omega⟩
      have c2 : (k : ℕ) < j + 1 ∧ (k : ℕ) < s := ⟨by omega, by omega⟩
      simp only [hν, SplitIndexSystem.indexed_block_matrix, SplitIndexSystem.valuation_comparison_of_linear_forms, c1, c2, and_self, dite_true]
    have h : a i k = (M * ν) i k := by simp only [h_arg_1638, Matrix.mul_apply, h_loc_23194]
    rw [h, hM1, Matrix.one_apply_ne]
    intro hik
    subst hik
    omega
  have h_loc_18204 : ∀ I : Mat_100 fun _ : Fin (s + r) => m + 1,
      ∑ i : Fin (s + r) with j ≤ i.val, exists_ring_maps_with_nilpotent_images p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
      P.indexed_coordinate_family_condition p m T (j + 1) I := by
    intro I hd
    by_cases h_loc_11338 : ∃ k, T * p ^ m ≤ exists_ring_maps_with_nilpotent_images p I k
    · exact Or.inl h_loc_11338
    push Not at h_loc_11338
    by_cases hb : ∑ k : Fin (s + r) with j + 1 ≤ k.val, exists_ring_maps_with_nilpotent_images p I k + P.y (j + 1) * p ^ m <
        (s + r - (j + 1)) * T * p ^ m
    · exact Or.inr (Or.inl hb)
    refine Or.inr (Or.inr ?_)
    push Not at hb
    rw [sum_tail_eq_head_add_tail_1 h_lt_1330] at hd
    have hN : (s + r - j) * T * p ^ m = (s + r - (j + 1)) * T * p ^ m + T * p ^ m := by
      rw [show s + r - j = (s + r - (j + 1)) + 1 by omega]
      ring
    rw [hN] at hd
    have hd' : exists_ring_maps_with_nilpotent_images p I ⟨j, h_lt_1330⟩ + P.y j * p ^ m ≤ T * p ^ m + P.y (j + 1) * p ^ m := by omega
    have hnum := hC.deg_101.2.2.2.2.2.1 ⟨j, h_lt_1330⟩ hj₁ hjs
    simp only at hnum
    set σ := P.σ (j + 1)
    have hmem : (⟨j, h_lt_1330⟩ : Fin (s + r)) ∈ Finset.univ := Finset.mem_univ _
    have hE : ∑ k ∈ Finset.univ.erase ⟨j, h_lt_1330⟩, σ k * exists_ring_maps_with_nilpotent_images p I k ≤
        ∑ k ∈ Finset.univ.erase ⟨j, h_lt_1330⟩, σ k * (T * p ^ m) :=
      Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (h_loc_11338 k).le
    have hS1 := (Finset.add_sum_erase Finset.univ (fun k => σ k * exists_ring_maps_with_nilpotent_images p I k) hmem).symm
    have hS2 : (∑ k, σ k) * (T * p ^ m) = σ ⟨j, h_lt_1330⟩ * (T * p ^ m) +
        ∑ k ∈ Finset.univ.erase ⟨j, h_lt_1330⟩, σ k * (T * p ^ m) := by
      rw [Finset.sum_mul]
      exact (Finset.add_sum_erase _ (fun k => σ k * (T * p ^ m)) hmem).symm
    have h_le_2117 := Nat.mul_le_mul_left (σ ⟨j, h_lt_1330⟩) hd'
    have h_le_6114 := Nat.mul_le_mul_right (p ^ m) hnum
    rw [hS1]
    nlinarith
  have h_loc_16081 : ∀ I : Mat_100 fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
      ∑ i ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p I i < (s + r - j) * T * p ^ m - P.y j * p ^ m → (map_of_equiv_add_smul p m z.x ν Q).coeff I ∈ 𝔅 := by
    intro I hI hd
    rw [hA, compl_compl] at hd
    exact h_loc_5765 ⟨I, hI, h_loc_18204 I (by omega), rfl⟩
  intro I hI eval2_smul_of_is_homogeneous
  have h := h_mem_2065 special_linear h_loc_6968 p m Γ (θ' + 1) ((g + 2) ^ 3 + (g + g)) ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S
    (Fin s ⊕ Fin r) (Fin (s + r)) η Q z.x ν a A w 𝔅 hΓ ha hpat h_loc_16081 I hI (by rw [hA, compl_compl]; omega)
  rw [hcol] at h
  refine mul_le_mul' le_rfl (hmono ?_) h
  have hθ : θ' + 1 ≤ g + k + 2 := by omega
  have hn : 2 ≤ g + k + 2 := by omega
  have h3 : (g + 2) ^ 3 ≤ (g + k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : g + g ≤ (g + k + 2) ^ 3 := by
    have e : (g + k + 2) ^ 3 = (g + k + 2) * (g + k + 2) * (g + k + 2) := by ring
    have h5 : 2 * (g + k + 2) ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul_right _ hn
    have abv_100 : (g + k + 2) * (g + k + 2) ≤ (g + k + 2) * (g + k + 2) * (g + k + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hc : (g + 2) ^ 3 + (g + g) ≤ (g + k + 2) ^ 4 := by
    have : (g + k + 2) ^ 4 = (g + k + 2) * (g + k + 2) ^ 3 := by ring
    nlinarith
  have hb : ((g + 2) ^ 3 + (g + g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
    calc ((g + 2) ^ 3 + (g + g)) * (θ' + 1) ≤ (g + k + 2) ^ 4 * (g + k + 2) := Nat.mul_le_mul hc hθ
      _ = (g + k + 2) ^ 5 := by ring
  exact_mod_cast hb

end w_arith.FixedDegree_1
