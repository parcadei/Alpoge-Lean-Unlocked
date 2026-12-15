import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

namespace order_of_effective_reduction

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem value_direct_sum_ge_log_card {p : ℕ} (D : Derivation L K K) (Y : Fin p → K) (P : MvPolynomial (Fin p) L) :
    D (MvPolynomial.aeval Y P) =
      ∑ j, MvPolynomial.aeval Y (MvPolynomial.pderiv j P) * D (Y j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ, Finset.sum_add_distrib, add_mul]
  | mul_X P i h =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, h, smul_eq_mul,
      MvPolynomial.pderiv_X, Finset.mul_sum]
    simp only [map_add, map_mul, MvPolynomial.aeval_X, Pi.single_apply, apply_ite, map_zero,
      add_mul, Finset.sum_add_distrib, ite_mul, mul_one]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun x _ => by ring

theorem two_sided_phase_product_identity {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ a j, M a j ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => by
    rw [Units.smul_def]
    exact zsmul_mem (prod_mem fun a _ => hM _ _) _

theorem bound {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ a j, M a j ∈ O) (i : Fin n) (h x : K) (r : Fin n → K) (hr : ∀ a, r a ∈ O)
    (hh : 1 ≤ O.valuation h) (dif_105 : (M.updateCol i (x • r)).det = h * M.det) :
    O.valuation M.det ≤ O.valuation x := by
  have hd : (M.updateCol i r).det ∈ O := by
    refine two_sided_phase_product_identity O _ fun a j => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    exacts [hr a, hM a j]
  rw [Matrix.det_updateCol_smul] at dif_105
  calc O.valuation M.det ≤ O.valuation h * O.valuation M.det := le_mul_of_one_le_left' hh
    _ = O.valuation x * O.valuation (M.updateCol i r).det := by rw [← map_mul, ← dif_105, map_mul]
    _ ≤ O.valuation x * 1 := mul_le_mul_right ((O.valuation_le_one_iff _).2 hd) _
    _ = O.valuation x := mul_one _

end order_of_effective_reduction

theorem order_of_effective_reduction : arithmetic_descent_hypothesis := by
  intro hlo_138 L K _ _ _ _ E p e O π u D y hE hL hπ hu he hD hy
  set W := O.comap (algebraMap E K) with h_loc_14994
  set Y : Fin p → K := fun i => (y i : K) with h_loc_21456
  have hu0 : (u : K) ≠ 0 := by exact_mod_cast hu.1
  have h_mem_540 : O.valuation (u : K) < 1 := (comap_valuation_lt_one_iff_2 (algebraMap E K) O u).1 hu.valuation_comparison_of_uniformizer
  have hW : W ≠ ⊤ := by
    intro hW
    have h1 : u⁻¹ ∈ W := hW ▸ ValuationSubring.mem_top _
    have h2 := (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 h1)
    rw [map_inv₀, map_inv₀] at h2
    have h3 : 0 < O.valuation (u : K) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu0)
    exact absurd h_mem_540 (not_lt.2 ((inv_le_one₀ h3).1 h2))
  have residue_constant_3 : ∀ a : L, algebraMap L E a ∈ W := fun a => by
    rw [h_loc_14994, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hL a
  have h_loc_1835 : ∀ i, y i ∈ W := fun i => ValuationSubring.mem_comap.2 (hy i)
  obtain ⟨P, i, hP, hPi⟩ := hlo_138 L E p W y hE hW residue_constant_3 h_loc_1835
  have hcoe : ∀ Q : MvPolynomial (Fin p) L, algebraMap E K (MvPolynomial.aeval y Q) =
      MvPolynomial.aeval Y Q := fun Q => by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  have h_lt_962 : 1 ≤ O.valuation (MvPolynomial.aeval Y (MvPolynomial.pderiv i P)) := by
    by_contra h
    rw [not_le, ← hcoe, ← comap_valuation_lt_one_iff_2] at h
    exact absurd hPi (ne_of_lt h)
  set g := MvPolynomial.aeval Y P / (u : K) with h_arg_11927
  have hg : g ∈ O := by
    have h1 := (comap_valuation_le_iff_7 (algebraMap E K) O _ _).1 ((hu.2 _).1 hP)
    rw [hcoe] at h1
    have h3 : 0 < O.valuation (u : K) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu0)
    rw [← O.valuation_le_one_iff, h_arg_11927, map_div₀]
    exact (div_le_one₀ h3).2 h1
  have h_loc_1141 : MvPolynomial.aeval Y P = (u : K) * g := by
    rw [h_arg_11927, mul_div_cancel₀ _ hu0]
  set M : Matrix (Fin p) (Fin p) K := Matrix.of fun a j => D a (Y j) with h_arg_5284
  have hM : ∀ a j, M a j ∈ O := fun a j => hD a _ (hy j)
  have key : (M.updateCol i fun a => D a ((u : K) * g)).det =
      MvPolynomial.aeval Y (MvPolynomial.pderiv i P) * M.det := by
    have := Matrix.det_updateCol_sum M i (fun j => MvPolynomial.aeval Y (MvPolynomial.pderiv j P))
    rw [smul_eq_mul] at this
    rw [← this, ← h_loc_1141]
    congr 2
    funext a
    rw [order_of_effective_reduction.value_direct_sum_ge_log_card]
    simp [h_arg_5284, mul_comm]
  have h_loc_8800 : row_100 D Y = M.det := rfl
  have uniformizer_ne_zero_1 : π ≠ 0 := hπ.1
  have uniformizer_mem_1 : π ∈ O := (O.valuation_le_one_iff _).1 hπ.valuation_comparison_of_uniformizer.le
  have h_mem_319 : M.det ∈ O := order_of_effective_reduction.two_sided_phase_product_identity O M hM
  rcases Nat.eq_zero_or_pos e with rfl | h_lt_18
  · rw [pow_zero] at he
    rw [h_loc_8800, he]
    exact ⟨mul_le_one' ((O.valuation_le_one_iff _).2 h_mem_319) hπ.valuation_comparison_of_uniformizer.le,
      fun _ => (O.valuation_le_one_iff _).2 h_mem_319⟩
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  set ε := (u : K) / π ^ (k + 1) with h_arg_3884
  have h_ne_zero_475 : π ^ (k + 1) ≠ 0 := pow_ne_zero _ uniformizer_ne_zero_1
  have h_loc_7042 : (u : K) = π ^ (k + 1) * ε := by rw [h_arg_3884, mul_div_cancel₀ _ h_ne_zero_475]
  have h_mem_941 : ε ∈ O := by
    rw [← O.valuation_le_one_iff, h_arg_3884, map_div₀, he, map_pow, div_self]
    exact pow_ne_zero _ ((Valuation.ne_zero_iff _).2 uniformizer_ne_zero_1)
  have h_loc_14607 : ∀ a, D a ((u : K) * g) = π ^ k * (π * ε * D a g +
      g * (π * D a ε + ε * ((k : K) + 1) * D a π)) := fun a => by
    rw [Derivation.leibniz, h_loc_7042, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  refine ⟨?_, fun h0 => ?_⟩
  · have hb := order_of_effective_reduction.bound O M hM i _ (π ^ k)
      (fun a => π * ε * D a g + g * (π * D a ε + ε * ((k : K) + 1) * D a π))
      (fun a => add_mem (mul_mem (mul_mem uniformizer_mem_1 h_mem_941) (hD a g hg)) (mul_mem hg (add_mem
        (mul_mem uniformizer_mem_1 (hD a ε h_mem_941))
          (mul_mem (mul_mem h_mem_941 (add_mem (natCast_mem O k) (one_mem O))) (hD a π uniformizer_mem_1)))))
      h_lt_962 (by rw [← key]; congr 2; funext a; rw [h_loc_14607]; rfl)
    rw [h_loc_8800, he, pow_succ]
    rw [map_pow] at hb
    exact mul_le_mul_left hb _
  · have h_loc_23688 : ∀ a, D a ((u : K) * g) = π ^ (k + 1) * (ε * D a g + g * D a ε) := fun a => by
      rw [Derivation.leibniz, h_loc_7042, Derivation.leibniz, Derivation.leibniz_pow, h0]
      simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero]
      ring
    have hb := order_of_effective_reduction.bound O M hM i _ (π ^ (k + 1)) (fun a => ε * D a g + g * D a ε)
      (fun a => add_mem (mul_mem h_mem_941 (hD a g hg)) (mul_mem hg (hD a ε h_mem_941))) h_lt_962
      (by rw [← key]; congr 2; funext a; rw [h_loc_23688]; rfl)
    rw [h_loc_8800, he, ← map_pow]
    exact hb

end w_arith.ValuedFieldExtensions_1
