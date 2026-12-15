import P.ModelLiftingPrinciples_M89658

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition

variable {n : ℕ} {σ : Type}

private theorem sum_fin_ite_succ_eq {M : Type} [AddCommMonoid M] {k : ℕ} (hk : k ≤ n) (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = k then f i else 0) = if 0 < k then f (k - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin n)
      (fun i _ hi => ite_eq_right fun e => hi (Fin.ext (by simp; omega))) (by simp),
      ite_eq_left (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

private theorem selector_sum_eq (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (f : ℕ → ℝ) :
    ∑ i : Fin n, (relation_of_nonmembership o (α, i) : ℝ) * f i = if 0 < o α then f (o α - 1) else 0 := by
  rw [← sum_fin_ite_succ_eq ho]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [relation_of_nonmembership]
  split_ifs <;> simp

private theorem threshold_coordinate_eq (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (l : ℕ) :
    norm_kronecker_eq_mul (fun j : Fin n => relation_of_nonmembership o (α, j)) l = if l < o α then 1 else 0 := by
  rw [norm_kronecker_eq_mul, Finset.sum_congr rfl (g := fun i : Fin n =>
      if (i : ℕ) + 1 = o α then (if l ≤ (i : ℕ) then (1 : ℝ≥0) else 0) else 0)
    fun i _ => by simp only [relation_of_nonmembership]; split_ifs <;> rfl,
    sum_fin_ite_succ_eq ho fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega

private theorem diagonal_integral_eq_mul (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (κ : ℝ) :
    number_field_zeta_condition.paired_integrals_eq_diagonal n κ (fun j : Fin n => relation_of_nonmembership o (α, j)) = o α * κ := by
  rw [number_field_zeta_condition.paired_integrals_eq_diagonal, Finset.sum_congr rfl fun i _ => mul_assoc _ _ _,
    selector_sum_eq o ho fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    ring
  · simp [Nat.eq_zero_of_not_pos h]

private theorem threshold_pairing_eq_sum_min [Fintype σ] [DecidableEq σ] {A : MaskedCoefficientBounds} (S : SubobjectIntervalQuotient A n) {o o' : σ → ℕ}
    (ho : ∀ α, o α ≤ n) (ho' : ∀ α, o' α ≤ n) :
    map_111 S (fun q => (relation_of_nonmembership o q : ℝ)) (fun q => (relation_of_nonmembership o' q : ℝ)) =
      (∑ α, min (o α) (o' α) : ℕ) * S.κ := by
  simp only [map_111, Fintype.sum_prod_type]
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  have inner : ∀ i : Fin n, ∑ β, ∑ j : Fin n,
      (relation_of_nonmembership o (α, i) : ℝ) * sum_100 σ n S.κ (α, i) (β, j) * relation_of_nonmembership o' (β, j) =
        (relation_of_nonmembership o (α, i) : ℝ) *
          if 0 < o' α then ((min (i : ℕ) (o' α - 1) : ℕ) + 1) * S.κ else 0 := by
    intro i
    rw [Finset.sum_eq_single α
      (fun β _ hβ => Finset.sum_eq_zero fun j _ => by simp [sum_100, Ne.symm hβ]) (by simp),
      ← selector_sum_eq o' (ho' α) fun j => ((min (i : ℕ) j : ℕ) + 1 : ℝ) * S.κ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [sum_100, ite_true]
    ring
  rw [Finset.sum_congr rfl fun i _ => inner i,
    selector_sum_eq o (ho α) fun i => if 0 < o' α then ((min i (o' α - 1) : ℕ) + 1 : ℝ) * S.κ else 0]
  split_ifs with h h'
  · rw [show min (o α) (o' α) = min (o α - 1) (o' α - 1) + 1 by omega]
    push_cast
    ring
  · simp [Nat.eq_zero_of_not_pos h']
  · simp [Nat.eq_zero_of_not_pos h]

theorem core_compatibility_hypothesis_holds : core_compatibility_hypothesis := by
  intro A n S σ _ _ o ho
  have com_109 := S.parameter_nonneg_4
  refine ⟨?_, ?_, fun α l => threshold_coordinate_eq o (ho α) l, fun o' ho' => threshold_pairing_eq_sum_min S ho ho', ?_⟩
  · simp only [g_of_lefschetz_and_symmetric_operators, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [threshold_pairing_eq_sum_min S ho ho, Real.sq_sqrt (by positivity)]
    simp
  · rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.sum_congr rfl fun i _ => (mul_one (relation_of_nonmembership o (α, i) : ℝ)).symm,
      selector_sum_eq o (ho α) fun _ => 1]
    split_ifs with h
    · exact_mod_cast h
    · positivity
  · intro B _ top bot hP
    have hb : ∀ β, o (bot β) ≤ n := fun β => ho _
    refine ⟨fun β l => ?_, ?_⟩
    · simp only [threshold_coordinate_eq o (ho _), hP.2 β]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp
    · simp only [diagonal_integral_eq_mul o (ho _), total_order, Finset.card_filter]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hP.2 β]
      split_ifs with h
      · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]
        ring
      · simp [not_not.mp h]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
