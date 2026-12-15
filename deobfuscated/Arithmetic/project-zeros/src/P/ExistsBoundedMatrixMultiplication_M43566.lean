import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871

namespace Deduction_1.IdealSeries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem complex_phase_mul_self (x : ℝ) : complex_phase_2 x * complex_phase_2 x = 1 := by
  unfold complex_phase_2
  split_ifs <;> norm_num

private theorem prod_mul_prod_eq_symm_diff {ι : Type*} [DecidableEq ι] (f : ι → ℂ)
    (hf : ∀ i, f i * f i = 1) (A B : Finset ι) :
    (∏ i ∈ A, f i) * (∏ i ∈ B, f i) = ∏ i ∈ (A \ B) ∪ (B \ A), f i := by
  have hA : ∏ i ∈ A, f i = (∏ i ∈ A \ B, f i) * ∏ i ∈ A ∩ B, f i := by
    rw [← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := A) (s₂ := B)),
      Finset.sdiff_inter_self_left]
  have hB : ∏ i ∈ B, f i = (∏ i ∈ B \ A, f i) * ∏ i ∈ A ∩ B, f i := by
    rw [Finset.inter_comm, ← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := B) (s₂ := A)),
      Finset.sdiff_inter_self_left]
  have hC : (∏ i ∈ A ∩ B, f i) * ∏ i ∈ A ∩ B, f i = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hf i
  have hD : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun x hx hx' => (Finset.mem_sdiff.1 hx').2 (Finset.mem_sdiff.1 hx).1
  rw [Finset.prod_union hD, hA, hB]
  calc (∏ i ∈ A \ B, f i) * (∏ i ∈ A ∩ B, f i) * ((∏ i ∈ B \ A, f i) * ∏ i ∈ A ∩ B, f i)
      = (∏ i ∈ A \ B, f i) * (∏ i ∈ B \ A, f i) *
          ((∏ i ∈ A ∩ B, f i) * ∏ i ∈ A ∩ B, f i) := by ring
    _ = (∏ i ∈ A \ B, f i) * ∏ i ∈ B \ A, f i := by rw [hC, mul_one]

theorem exists_bounded_matrix_multiplication (c d : IdealCharacterData K) :
    ∃ e : IdealCharacterData K, e.modulus = c.modulus * d.modulus ∧
      ∀ I : Ideal (𝓞 K), e.toFun I = c.toFun I * d.toFun I := by
  classical
  refine ⟨{
    toFun := fun I => c.toFun I * d.toFun I
    modulus := c.modulus * d.modulus
    real_places := (c.real_places \ d.real_places) ∪ (d.real_places \ c.real_places)
    modulus_ne_bot := fun h => (Ideal.mul_eq_bot.1 h).elim c.modulus_ne_bot d.modulus_ne_bot
    map_top := by simp [c.map_top, d.map_top]
    map_mul := fun I J => by rw [c.map_mul, d.map_mul]; ring
    norm_le_one := fun I => by
      rw [norm_mul]
      calc ‖c.toFun I‖ * ‖d.toFun I‖ ≤ 1 * 1 :=
            mul_le_mul (c.norm_le_one I) (d.norm_le_one I) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    eq_zero_iff := fun I hI => by
      rw [mul_eq_zero, c.eq_zero_iff I hI, d.eq_zero_iff I hI, IsCoprime.mul_right_iff]
      tauto
    map_span := fun a ha h1 => by
      have h_loc_21736 : a - 1 ∈ c.modulus * d.modulus := h1
      have hc : a - 1 ∈ c.modulus := Ideal.mul_le_left (I := c.modulus) (J := d.modulus) h_loc_21736
      have hd : a - 1 ∈ d.modulus := Ideal.mul_le_right (I := c.modulus) (J := d.modulus) h_loc_21736
      show c.toFun _ * d.toFun _ = _
      rw [c.map_span a ha hc, d.map_span a ha hd]
      exact prod_mul_prod_eq_symm_diff _ (fun v => complex_phase_mul_self _) _ _ }, rfl, fun I => rfl⟩

end

end Deduction_1.IdealSeries
