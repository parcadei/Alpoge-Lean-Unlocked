import P.ExistsChartForParameterFiber_M12966

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

namespace auxiliary_estimate_of_growth

private lemma submodule_mul_mono_of_le_of_le {K S : Type} [Field K] [CommRing S] [Algebra K S] {M N M' N' : Submodule K S}
    (h₁ : M ≤ M') (h₂ : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

private lemma witt_evaluation_submodule_mul_le (hS : SeparatingFormFamily.polynomial_elimination_condition_70) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (a b : ℝ) :
    witt_evaluation_submodule p K n w a * witt_evaluation_submodule p K n w b ≤ witt_evaluation_submodule p K n w (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hS p K n η S w).2.2.1 a b _ _ hy hz

private lemma mul_witt_evaluation_le (hS : SeparatingFormFamily.polynomial_elimination_condition_70) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (A : Submodule K S) {a b c : ℝ}
    (h : a + b ≤ c) : A * witt_evaluation_submodule p K n w a * witt_evaluation_submodule p K n w b ≤ A * witt_evaluation_submodule p K n w c := by
  rw [mul_assoc]
  exact submodule_mul_mono_of_le_of_le le_rfl ((witt_evaluation_submodule_mul_le hS p K n w a b).trans ((hS p K n η S w).1 h))

private lemma witt_evaluation_submodule_sup_bound (hS : SeparatingFormFamily.polynomial_elimination_condition_70) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (n : ℕ) {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (A R : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : A * witt_evaluation_submodule p K n w a ⊔ R ≤ (A ⊔ R) * witt_evaluation_submodule p K n w a := by
  refine sup_le (submodule_mul_mono_of_le_of_le le_sup_left le_rfl) fun x hx => ?_
  have h := Submodule.mul_mem_mul (le_sup_right (a := A) hx) ((hS p K n η S w).1 ha (hS p K n η S w).2.1)
  rwa [mul_one] at h

private lemma boa_100 (hS : SeparatingFormFamily.polynomial_elimination_condition_70) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} {a : WittVector p S}
    (h : bounded_adjoin_representation p K n w c a) (hc : c ≤ c') : bounded_adjoin_representation p K n w c' a := fun j hj =>
  (hS p K n η S w).1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
    (by positivity)) (h j hj)

private lemma sum_powers_le_next_power {a b : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) : a ^ 10 + b ^ 5 + 2 * b ^ 10 ≤ a ^ 11 := by
  have h₁ : b ^ 5 ≤ a ^ 10 := (Nat.pow_le_pow_left hb 5).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h₂ : b ^ 10 ≤ a ^ 10 := Nat.pow_le_pow_left hb 10
  have h₃ : 4 * a ^ 10 ≤ a * a ^ 10 := Nat.mul_le_mul_right _ ha
  rw [pow_succ]
  linarith

private lemma pow_five_add_triple_mul_le_pow_eleven {a b x y z : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) (hx : x ≤ a) (hy : y ≤ a) (hz : z ≤ a) :
    b ^ 5 + x * (y * z) ≤ a ^ 11 := by
  have h₀ : x * (y * z) ≤ a * (a * a) := Nat.mul_le_mul hx (Nat.mul_le_mul hy hz)
  have h₁ : a * (a * a) ≤ a ^ 10 := by
    rw [← pow_two, ← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have h₂ := sum_powers_le_next_power ha hb
  calc b ^ 5 + x * (y * z) ≤ b ^ 5 + a ^ 10 := Nat.add_le_add_left (h₀.trans h₁) _
    _ ≤ a ^ 10 + b ^ 5 + 2 * b ^ 10 := by rw [Nat.add_comm (b ^ 5)]; exact Nat.le_add_right _ _
    _ ≤ a ^ 11 := h₂

end auxiliary_estimate_of_growth

open auxiliary_estimate_of_growth in
theorem auxiliary_growth_estimate : auxiliary_estimate_of_growth := by
  intro hS hU hW hTop hCS h_finite_24 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔄 j f hc hΓ hk h_le_2504
    hj₁ h_loc_11385
  set R := witt_coordinate_span p m k ρ z
  set J := witt_evaluation_submodule p K (m + 1) w
  have hg : 1 ≤ g := by have := hc.degree_lt; have := hc.size; omega
  have hT : 1 ≤ T := by have := hc.degree_lt; omega
  have ha4 : 4 ≤ 2 * g + k + 2 := by omega
  have hba : g + k + 2 ≤ 2 * g + k + 2 := by omega
  have hmono := (hS p K (m + 1) η S w).1
  have h_loc_21592 : ∀ I' : Mat_100 fun _ : Fin (s + r) => m + 1, index p m Γ I' < (θ' + 1) * p ^ m →
      ∑ i : Fin (s + r) with j.val ≤ i.val, exists_ring_maps_with_nilpotent_images p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
      (map_of_equiv_add_smul p m z.x (P.indexed_block_matrix z j) Q).coeff I' ∈
        (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ) := by
    intro I' hI' hn
    rcases Nat.lt_or_ge (j : ℕ) s with hjs | hjs
    · have h := h_finite_24 p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔄 j hc hΓ hk hj₁ hjs
        (h_loc_11385 (j + 1) (by omega) (by omega)) I' hI' hn
      exact submodule_mul_mono_of_le_of_le le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) h
    · have hlo_147 : (j : ℕ) = s := le_antisymm (Nat.lt_succ_iff.1 j.isLt) hjs
      simp only [hlo_147, Nat.add_sub_cancel_left] at hn
      have h := hTop p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w _ I' hc hΓ hk h_le_2504 hI' hn
      have hcs : P.indexed_block_matrix z (j : ℕ) = P.indexed_block_matrix z s := by rw [hlo_147]
      rw [hcs]
      have h' := submodule_mul_mono_of_le_of_le (witt_evaluation_submodule_sup_bound hS p K (m + 1) w 𝔄 R (by positivity)) le_rfl h
      refine mul_witt_evaluation_le hS p K (m + 1) w _ ?_ h'
      push_cast
      linarith
  intro c hc'
  obtain ⟨I, hI, hK, rfl⟩ := hc'
  by_cases hcol : ∃ i, T * p ^ m ≤ exists_ring_maps_with_nilpotent_images p I i
  ·
    obtain ⟨i, hi⟩ := hcol
    have hQ : Q ∈ weight_filtration_1 p _ K 1 (((s + r) * (D + 1) : ℕ) : ℝ) := hW p m K (Fin s ⊕ Fin r) Q _ fun b hb => by
      calc ∑ l, exists_ring_maps_with_nilpotent_images p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
            Finset.sum_le_sum fun l _ => hc.witt_auxiliary_polynomial_of_char_p.2.1 b hb l
        _ = (s + r) * (D + 1) * p ^ m := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, mul_assoc]
    have hframe : ∀ l a, bounded_adjoin_representation p K (m + 1) w (g : ℝ) (P.valuation_comparison_of_linear_forms z j l a) := by
      intro l a
      unfold SplitIndexSystem.valuation_comparison_of_linear_forms
      split_ifs
      · exact (hc.elements.1 l).2 _
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 1
        rw [Int.cast_one] at h
        exact boa_100 hS h (by positivity)
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 0
        rw [Int.cast_zero] at h
        exact boa_100 hS h (by positivity)
    have hcols : ∀ l a, bounded_adjoin_representation p K (m + 1) w ((g + g : ℕ) : ℝ) (P.indexed_block_matrix z j l a) := fun l a =>
      (hS p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ (hc.elements.1 l).1 (hframe l a)
    have h_lt_654 : 2 * Fintype.card (Fin s ⊕ Fin r) * ((s + r) * (D + 1)) < B := by
      have := hc.eq_zero_of_grid_vanishing
      simp only [Fintype.card_sum, Fintype.card_fin]
      calc 2 * (s + r) * ((s + r) * (D + 1)) = 2 * (s + r) ^ 2 * (D + 1) := by ring
        _ < B := this
    have h := hU p m Γ θ' B (T - 1) ((s + r) * (D + 1)) (g + g) K S (Fin s ⊕ Fin r) (Fin (s + r)) η Q z.x
      (P.indexed_block_matrix z j) w _ I i (by omega) (by have := hc.size; have := hc.g_lt_prime; omega) h_lt_654 hQ hc.directional_derivative_eval
      hcols h_le_2504 hI (by rwa [Nat.sub_add_cancel hT])
    refine Submodule.mem_sup_right ?_
    have h' := submodule_mul_mono_of_le_of_le (submodule_mul_mono_of_le_of_le (le_sup_left : 𝔄 ≤ 𝔄 ⊔ R) le_rfl) le_rfl h
    refine mul_witt_evaluation_le hS p K (m + 1) w _ ?_ h'
    have hsize := hc.size
    have h_loc_10976 := hc.degree_lt
    exact_mod_cast pow_five_add_triple_mul_le_pow_eleven ha4 hba (by omega) (by omega) (by omega)
  · simp only [not_exists, not_le] at hcol
    rcases hK with ⟨i, hi⟩ | hK | hK
    · exact absurd hi (not_le.2 (hcol i))
    ·
      have hb := sum_powers_le_next_power ha4 hba
      refine Submodule.mem_sup_right (submodule_mul_mono_of_le_of_le le_rfl (hmono ?_) (h_loc_21592 I hI hK))
      exact_mod_cast (Nat.le_add_right _ _).trans hb
    ·
      set 𝔅 := (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ)
      have h_lt_1077 : wit_100 p m Γ θ' z.x Q 𝔅 := fun I' hI' =>
        submodule_mul_mono_of_le_of_le le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) (h_le_2504 I' hI')
      have h := hCS p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f I hc hΓ hk h_lt_1077 h_loc_21592 hI
        (fun i => (hcol i).le) hK
      have hE := (hS p K (m + 1) _ S (P.eval2_pderiv_sum_smul_map z (some j) f)).1
      have hb := sum_powers_le_next_power ha4 hba
      refine sup_le_sup (submodule_mul_mono_of_le_of_le le_rfl (hE ?_)) (mul_witt_evaluation_le hS p K (m + 1) w _ ?_) h
      · exact_mod_cast (Nat.le_add_left _ _).trans hb
      · exact_mod_cast hb

end w_arith.FixedDegree_1
