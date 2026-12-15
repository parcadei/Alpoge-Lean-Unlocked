module
public import P.PrimeFactorCondition_M77324

@[expose] public section

noncomputable section

namespace Corollaries_1.power_nonresonance

open Polynomial Finset Real

private lemma integer_degree_two_iff_squarefree {m : ℕ} (hm : m ≠ 0) :
    integer_degree_condition_1 2 (m : ℤ) ↔ Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  refine ⟨fun h p hp hdvd => h.2 p hp ?_, fun h => ⟨by exact_mod_cast hm, fun p hp hdvd => ?_⟩⟩
  · rw [sq]
    exact_mod_cast hdvd
  · refine h p hp ?_
    rw [sq] at hdvd
    exact_mod_cast hdvd

open scoped Classical in
private lemma squarefree_interval_count (N L : ℕ) :
    count_interval_polynomial_values X 2 N L = #{m ∈ Ioc N (N + L) | Squarefree m} := by
  unfold count_interval_polynomial_values
  symm
  refine Finset.card_nbij' (fun m : ℕ => (m : ℤ)) Int.toNat ?_ ?_ ?_ ?_
  · intro m hm
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ioc] at hm ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hm
    refine ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, ?_⟩
    rw [eval_X, integer_degree_two_iff_squarefree (by omega)]
    exact h3
  · intro m hm
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ioc] at hm ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hm
    have h0 : (0 : ℤ) ≤ m := by omega
    have hcast : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg h0
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [eval_X, ← hcast, integer_degree_two_iff_squarefree (by omega)] at h3
    exact h3
  · intro m _
    simp
  · intro m hm
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ioc] at hm
    exact Int.toNat_of_nonneg (by omega)

private lemma abs_coeff_x_le_one (i : ℕ) : |(X : ℤ[X]).coeff i| ≤ ((1 : ℕ) : ℤ) := by
  rw [coeff_X]
  split_ifs <;> simp

theorem polynomial_square_bound : prime_polynomial_property_4 := by
  intro h_loc_24452 com_102 K hK a b N L hN hei_109 h_loc_13721
  have hsep : ((X : ℤ[X]).map (Int.castRingHom ℚ)).Separable := by
    rw [Polynomial.map_X]
    exact separable_X
  have hN' : polynomial_count_bound K (X : ℤ[X]).natDegree 1 2 a b ≤ N := by
    rw [natDegree_X]
    exact hN
  have h := h_loc_24452 K hK X hsep 1 abs_coeff_x_le_one 2 le_rfl a b N L hN' hei_109 h_loc_13721
  rw [squarefree_interval_count, show polynomial_density X 2 = 6 / π ^ 2 from com_102] at h
  convert h using 5

end Corollaries_1.power_nonresonance
