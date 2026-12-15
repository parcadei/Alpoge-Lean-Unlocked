module

public import P.ExistsUniformApproximationExponent_M63189

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.complex_function_condition_2
variable {Ω α β : Type*} [Fintype Ω]

private theorem frame_matrix_congr {p q : Ω → Prop} (h : ∀ ω, p ω ↔ q ω) : thi_100 p = thi_100 q :=
  congrArg thi_100 (funext fun ω => propext (h ω))

private theorem realization_order_pos {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < thi_100 p :=
  div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨ω, by simpa using h⟩))
    (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ω⟩))

private theorem frame_matrix_eq_zero_of_disjoint {p : Ω → Prop} (h : ∀ ω, ¬p ω) : thi_100 p = 0 := by
  simp [thi_100, h]

private theorem average_eq_sum_over_fibers (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, thi_100 (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := s) fun ω _ => hs ω, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g a) fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul, thi_100, div_mul_eq_mul_div]

private theorem sum_fiber_measures_eq_one [Nonempty Ω] (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, thi_100 (fun ω => Y ω = a) = 1 := by
  simpa using (average_eq_sum_over_fibers Y (fun _ => 1) hs).symm

private theorem log_product_le_threshold {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p → 0 < q) :
    p * (Real.log q - Real.log p) ≤ q - p ∧ (p * (Real.log q - Real.log p) = q - p → p = q) := by
  rcases hp.eq_or_lt with rfl | hp
  · exact ⟨by simpa using hq, fun e => by simpa using e⟩
  have ratio := div_pos (h hp) hp
  have e : q - p = p * (q / p - 1) := by field_simp
  rw [← Real.log_div (h hp).ne' hp.ne', e]
  refine ⟨mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ratio) hp.le, fun eq => ?_⟩
  by_contra ne
  have ne' : q / p ≠ 1 := fun one => ne ((div_eq_one_iff_eq hp.ne').1 one).symm
  exact (Real.log_lt_sub_one_of_pos ratio ne').ne (mul_left_cancel₀ hp.ne' eq)

theorem entropy_fiber_bound [Nonempty Ω] (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a = 1)
    (e : H Y = (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω) : ∀ a ∈ s, thi_100 (fun ω => Y ω = a) = q a := by
  have pos : ∀ a, 0 < thi_100 (fun ω => Y ω = a) → 0 < q a := fun a ha => by
    by_contra h
    exact ha.ne' (frame_matrix_eq_zero_of_disjoint fun ω e => h (e ▸ hq ω))
  have term := fun a ha => log_product_le_threshold (frame_weight_nonneg fun ω => Y ω = a) (h0 a ha) (pos a)
  rw [entropy_eq_average_neg_log_1, average_eq_sum_over_fibers Y (fun a => -Real.log (thi_100 fun ω => Y ω = a)) hs,
    average_eq_sum_over_fibers Y (fun a => -Real.log (q a)) hs] at e
  have total : ∑ a ∈ s, thi_100 (fun ω => Y ω = a) * (Real.log (q a) - Real.log (thi_100 fun ω => Y ω = a)) =
      ∑ a ∈ s, (q a - thi_100 fun ω => Y ω = a) := by
    simp only [mul_neg, Finset.sum_neg_distrib, neg_inj] at e
    simp only [mul_sub, Finset.sum_sub_distrib, e, h1, sum_fiber_measures_eq_one Y hs, sub_self]
  exact fun a ha => (term a ha).2 ((Finset.sum_eq_sum_iff_of_le fun a ha => (term a ha).1).1 total a ha)

theorem joint_mass_eq_product {Y : Ω → α} {Z : Ω → β} (h : H (fun ω => (Y ω, Z ω)) = H Y + H Z) (a : α) (b : β) :
    thi_100 (fun ω => Y ω = a ∧ Z ω = b) = thi_100 (fun ω => Y ω = a) * thi_100 fun ω => Z ω = b := by
  classical
  rcases isEmpty_or_nonempty Ω with h_mem_2487 | h_mem_2487
  · simp [thi_100]
  have hY : ∀ ω, Y ω ∈ insert a (Finset.univ.image Y) := fun ω => by simp
  have int_109 : ∀ ω, Z ω ∈ insert b (Finset.univ.image Z) := fun ω => by simp
  have h_lt_550 : ∀ ω, 0 < thi_100 fun ω' => Y ω' = Y ω := fun ω => realization_order_pos (ω := ω) rfl
  have h_lt_1186 : ∀ ω, 0 < thi_100 fun ω' => Z ω' = Z ω := fun ω => realization_order_pos (ω := ω) rfl
  rw [frame_matrix_congr (q := fun ω => (Y ω, Z ω) = (a, b)) fun _ => Prod.mk_inj.symm]
  refine entropy_fiber_bound (fun ω => (Y ω, Z ω)) (fun c => thi_100 (fun ω => Y ω = c.1) * thi_100 fun ω => Z ω = c.2)
    (fun ω => mul_pos (h_lt_550 ω) (h_lt_1186 ω)) _ (fun ω => Finset.mk_mem_product (hY ω) (int_109 ω))
    (fun _ _ => mul_nonneg (frame_weight_nonneg _) (frame_weight_nonneg _)) ?_ ?_ (a, b) (by simp)
  · rw [Finset.sum_product' (f := fun a b => thi_100 (fun ω => Y ω = a) * thi_100 fun ω => Z ω = b), ← Finset.sum_mul_sum,
      sum_fiber_measures_eq_one Y hY, sum_fiber_measures_eq_one Z int_109, one_mul]
  · simp only [fun ω => Real.log_mul (h_lt_550 ω).ne' (h_lt_1186 ω).ne', neg_add, Finset.sum_add_distrib, add_div]
    rw [h, entropy_eq_average_neg_log_1 Y, entropy_eq_average_neg_log_1 Z]

end Ari_102.complex_function_condition_2
