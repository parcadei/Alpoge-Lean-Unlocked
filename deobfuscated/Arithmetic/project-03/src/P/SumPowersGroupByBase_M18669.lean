module
public import P.NumberFieldPolynomialCondition_M67458

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open ComplexConjugate

private def finite_complex_sum {n : ℕ} (c y : Fin n → ℂ) (w : ℂ) : ℂ :=
  ∑ s, if y s = w then c s else 0

private theorem eq_zero_of_all_moments_zero (W : Finset ℂ) :
    ∀ a : ℂ → ℂ, (∀ m : ℕ, ∑ w ∈ W, a w * w ^ m = 0) → ∀ w ∈ W, a w = 0 := by
  classical
  induction W using Finset.induction_on with
  | empty => simp
  | insert w₀ S hw₀ ih =>
    intro a ha
    have hb : ∀ w ∈ S, a w * (w - w₀) = 0 := by
      refine ih (fun w => a w * (w - w₀)) (fun m => ?_)
      have h1 := ha (m + 1)
      have h0 := ha m
      rw [Finset.sum_insert hw₀] at h1 h0
      have hsplit : ∑ w ∈ S, a w * (w - w₀) * w ^ m =
          ∑ w ∈ S, a w * w ^ (m + 1) - w₀ * ∑ w ∈ S, a w * w ^ m := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ => by ring
      rw [hsplit]
      linear_combination h1 - w₀ * h0
    have hS : ∀ w ∈ S, a w = 0 := fun w hw =>
      (mul_eq_zero.mp (hb w hw)).resolve_right (sub_ne_zero.mpr fun h => hw₀ (h ▸ hw))
    have h0 := ha 0
    rw [Finset.sum_insert hw₀, Finset.sum_eq_zero fun w hw => by rw [hS w hw, zero_mul]] at h0
    simp only [pow_zero, mul_one, add_zero] at h0
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact h0
    · exact hS w hw

private theorem sum_powers_group_by_base {n : ℕ} (c y : Fin n → ℂ) (W : Finset ℂ)
    (hW : ∀ s, y s ∈ W) (m : ℕ) :
    ∑ s, c s * y s ^ m = ∑ w ∈ W, finite_complex_sum c y w * w ^ m := by
  classical
  unfold finite_complex_sum
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_ite_eq]
  simp [hW s]

private theorem fiber_sum_indicator {n : ℕ} (P : ℂ → Prop) [DecidablePred P] (c y : Fin n → ℂ)
    (w : ℂ) :
    finite_complex_sum (fun s => if P (y s) then c s else 0) y w = if P w then finite_complex_sum c y w else 0 := by
  unfold finite_complex_sum
  split_ifs with hw
  · exact Finset.sum_congr rfl fun s _ => by by_cases h : y s = w <;> simp [h, hw]
  · exact Finset.sum_eq_zero fun s _ => by by_cases h : y s = w <;> simp [h, hw]

theorem finite_complex_configuration : real_moments_restrict_to_norm_shell := by
  classical
  intro n e z _ h_loc_17422 R m
  set W : Finset ℂ := Finset.univ.image z ∪ Finset.univ.image (fun s => conj (z s))
  have h_mem_2367 : ∀ s, z s ∈ W := fun s =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))
  have h_loc_17032 : ∀ s, conj (z s) ∈ W := fun s =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun s => conj (z s)) (Finset.mem_univ s))
  have hconj : ∀ k : ℕ, ∑ s, conj (e s) * conj (z s) ^ k = exponential_power_sum e z k := by
    intro k
    rw [← Complex.conj_eq_iff_im.mpr (h_loc_17422 k)]
    simp only [exponential_power_sum, map_sum, map_mul, map_pow]
  have hAB : ∀ w ∈ W,
      finite_complex_sum e z w = finite_complex_sum (fun s => conj (e s)) (fun s => conj (z s)) w := by
    have h := eq_zero_of_all_moments_zero W
      (fun w => finite_complex_sum e z w - finite_complex_sum (fun s => conj (e s)) (fun s => conj (z s)) w)
      (fun k => by
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← sum_powers_group_by_base _ _ W h_mem_2367, ← sum_powers_group_by_base _ _ W h_loc_17032, hconj,
          exponential_power_sum, sub_self])
    exact fun w hw => sub_eq_zero.mp (h w hw)
  have hL : scaled_exponential_sum e z R m =
      ∑ w ∈ W, (if ‖w‖ = R then finite_complex_sum e z w else 0) * w ^ m := by
    rw [scaled_exponential_sum, Finset.sum_filter]
    rw [show (∑ s, if ‖z s‖ = R then e s * z s ^ m else 0) =
        ∑ s, (if ‖z s‖ = R then e s else 0) * z s ^ m from
      Finset.sum_congr rfl fun s _ => by split_ifs <;> simp]
    rw [sum_powers_group_by_base _ _ W h_mem_2367]
    exact Finset.sum_congr rfl fun w _ => by rw [fiber_sum_indicator (fun w => ‖w‖ = R)]
  have hR : conj (scaled_exponential_sum e z R m) = ∑ w ∈ W,
      (if ‖w‖ = R then finite_complex_sum (fun s => conj (e s)) (fun s => conj (z s)) w else 0) *
        w ^ m := by
    rw [scaled_exponential_sum, Finset.sum_filter, map_sum]
    rw [show (∑ s, conj (if ‖z s‖ = R then e s * z s ^ m else 0)) =
        ∑ s, (if ‖conj (z s)‖ = R then conj (e s) else 0) * conj (z s) ^ m from
      Finset.sum_congr rfl fun s _ => by split_ifs <;> simp_all]
    rw [sum_powers_group_by_base _ _ W h_loc_17032]
    exact Finset.sum_congr rfl fun w _ => by rw [fiber_sum_indicator (fun w => ‖w‖ = R)]
  rw [← Complex.conj_eq_iff_im, hR, hL]
  exact Finset.sum_congr rfl fun w hw => by rw [hAB w hw]

end w_arith.Roth_1.Subspace_1
