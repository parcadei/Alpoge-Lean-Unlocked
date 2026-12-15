module

public import P.PrimeIdealExtensionStep_M44361

@[expose] public section

open Finset Polynomial

namespace Ari_102.FinitePolynomialFamilies

noncomputable def exists_dual_coordinate_expansion (D : ℕ) (a : ℚ) : ℚ[X] := ∑ i ∈ range (D + 1), C (a ^ i) * X ^ (D - i)

theorem coeff_mul_dual_eq_eval {D : ℕ} (a : ℚ) {R : ℚ[X]} (hR : R.natDegree ≤ D) :
    (R * exists_dual_coordinate_expansion D a).coeff D = R.eval a := by
  rw [exists_dual_coordinate_expansion, mul_sum, finset_sum_coeff, eval_eq_sum_range' (Nat.lt_succ_of_le hR)]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_assoc, coeff_mul_X_pow', if_pos (Nat.sub_le _ _),
    Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hi)), coeff_mul_C]

variable {V : Type} [DecidableEq V] {M : ℕ}

noncomputable def equivariant_prime_family_bound (D : ℕ) (s₀ s : V) (j : Fin M) : ℚ[X] :=
  if s = s₀ then exists_dual_coordinate_expansion D (prime_ideal_extension_step j) else polynomial_growth_and_local_extension j

theorem local_extension_product_identity {S : Finset V} {s₀ : V} (h : s₀ ∈ S) (D : ℕ) (j : V → Fin M) :
    ∏ s ∈ S, equivariant_prime_family_bound D s₀ s (j s) = (∏ s ∈ S.erase s₀, polynomial_growth_and_local_extension (j s)) * exists_dual_coordinate_expansion D (prime_ideal_extension_step (j s₀)) := by
  rw [← prod_erase_mul S _ h]
  congr 1
  · exact prod_congr rfl fun s hs => by rw [equivariant_prime_family_bound, if_neg (ne_of_mem_erase hs)]
  · rw [equivariant_prime_family_bound, if_pos rfl]

omit [DecidableEq V] in
theorem nat_degree_product_le_card_mul (S : Finset V) (j : V → Fin M) :
    (∏ s ∈ S, polynomial_growth_and_local_extension (j s)).natDegree ≤ S.card * M :=
  (natDegree_prod_le _ _).trans <|
    (sum_le_card_nsmul _ _ _ fun s _ => nat_degree_interpolation_sum_le_card (j s)).trans_eq (smul_eq_mul _ _)

theorem nat_degree_prod_aux_le {S : Finset V} {s₀ : V} (h : s₀ ∈ S) (j : V → Fin M) :
    (∏ s ∈ S, equivariant_prime_family_bound ((S.erase s₀).card * M) s₀ s (j s)).natDegree ≤
      2 * ((S.erase s₀).card * M) := by
  rw [local_extension_product_identity h, two_mul, exists_dual_coordinate_expansion]
  refine natDegree_mul_le.trans (add_le_add (nat_degree_product_le_card_mul _ j) ?_)
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

theorem coeff_prod_aux_eq {S : Finset V} {s₀ : V} (h : s₀ ∈ S) (j : V → Fin M) :
    (∏ s ∈ S, equivariant_prime_family_bound ((S.erase s₀).card * M) s₀ s (j s)).coeff ((S.erase s₀).card * M) =
      if ∀ u ∈ S, ∀ v ∈ S, j u = j v then 1 else 0 := by
  rw [local_extension_product_identity h, coeff_mul_dual_eq_eval _ (nat_degree_product_le_card_mul _ j), eval_prod]
  simp_rw [lagrange_eval_eq_kronecker]
  rw [prod_ite_zero, prod_const_one]
  refine if_congr ⟨fun H u hu v wed_100 => ?_, fun H s hs => H s (mem_of_mem_erase hs) s₀ h⟩ rfl rfl
  have key : ∀ w ∈ S, j w = j s₀ := fun w hw =>
    (eq_or_ne w s₀).elim (· ▸ rfl) fun e => H w (mem_erase.mpr ⟨e, hw⟩)
  rw [key u hu, key v wed_100]

theorem period_quadratic_expansion {M D τ h w : ℕ} (hτ : τ ≤ M) (hh : h ≤ M) (hw : h + D = τ + w) :
    (((M - h) ^ 2 + τ * (M + 2 * D + (M - τ)) + 2 * (M - τ) * w : ℕ) : ℤ) =
      (2 * M * D + M ^ 2 : ℕ) + ((h : ℤ) - τ) ^ 2 := by
  zify [hτ, hh] at hw ⊢
  linear_combination (-2 * ((M : ℤ) - τ)) * hw

theorem interpolation_sum_eq_coeff {N τ : ℕ} (k a b m : ℕ) (Q : ℚ[X]) (hQ : τ + Q.natDegree < N) :
    ∑ ρ : Fin N, C ((polynomial_growth_and_local_extension ρ).coeff k) * X ^ a *
        (C (prime_ideal_extension_step ρ ^ τ) * X ^ b * Q.comp (C (prime_ideal_extension_step ρ) * X ^ m)) =
      ∑ w ∈ range (Q.natDegree + 1),
        if k = τ + w then C (Q.coeff w) * X ^ (a + b + m * w) else 0 := by
  simp_rw [comp, eval₂_eq_sum_range, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  trans ∑ ρ : Fin N, C ((polynomial_growth_and_local_extension ρ).coeff k * prime_ideal_extension_step ρ ^ (τ + w)) * (C (Q.coeff w) * X ^ (a + b + m * w))
  · refine sum_congr rfl fun ρ _ => ?_
    simp only [mul_pow, ← C_pow, ← pow_mul, C_mul, pow_add]
    ring
  rw [← sum_mul, ← map_sum, sum_lagrange_coeff_mul_pow (by have := mem_range.mp hw; omega)]
  split_ifs <;> simp

theorem lagrange_weighted_sum_identity {N M D τ h : ℕ} (hτ : τ ≤ M) (hh : h ≤ M) (Q : ℚ[X])
    (hQ : τ + Q.natDegree < N) {i : ℕ} (hi : i ≤ 2 * M * D + M ^ 2) :
    (∑ ρ : Fin N, C ((polynomial_growth_and_local_extension ρ).coeff (h + D)) * X ^ (M - h) ^ 2 *
        (C (prime_ideal_extension_step ρ ^ τ) * X ^ (τ * (M + 2 * D + (M - τ))) *
          Q.comp (C (prime_ideal_extension_step ρ) * X ^ (2 * (M - τ))))).coeff i =
      if i = 2 * M * D + M ^ 2 then if τ = h then Q.coeff D else 0 else 0 := by
  rw [interpolation_sum_eq_coeff _ _ _ _ Q hQ, finset_sum_coeff]
  by_cases h_cont_91 : τ = h
  · subst h
    rw [if_pos rfl, sum_eq_single D]
    · have hE := period_quadratic_expansion hτ hh (w := D) rfl
      rw [sub_self, zero_pow two_ne_zero, add_zero, Nat.cast_inj] at hE
      rw [if_pos rfl, coeff_C_mul_X_pow, hE]
    · intro w _ hw
      rw [if_neg (by omega), coeff_zero]
    · intro hD
      rw [if_pos rfl, coeff_C_mul_X_pow,
        coeff_eq_zero_of_natDegree_lt (by simp at hD; omega), ite_self]
  · rw [if_neg h_cont_91, ite_self]
    refine sum_eq_zero fun w _ => ?_
    split_ifs with hw
    · rw [coeff_C_mul_X_pow, if_neg]
      intro heq
      have h2 := period_quadratic_expansion hτ hh hw
      have hp : 0 < ((h : ℤ) - τ) ^ 2 :=
        sq_pos_iff.mpr (sub_ne_zero.mpr (by exact_mod_cast Ne.symm h_cont_91))
      rw [← heq] at h2
      omega
    · exact coeff_zero i

end Ari_102.FinitePolynomialFamilies
