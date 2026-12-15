import P.ExistsIndependentMinor_M88458
import P.AlgebraicCoordinateBound_M97943

namespace WronskianLattices

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ] {A : σ → Matrix κ κ ℤ} {adj : σ → σ} {t ρ : ℕ}
  {P Q : Matrix κ κ ℝ}

omit [DecidableEq κ] in
private theorem value_linear_combination_2 (a b : ℝ) (x : κ → ℝ) :
    value_1 (a • P + b • Q) x = a * value_1 P x + b * value_1 Q x := by
  simp only [value_1, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

omit [DecidableEq κ] in
private theorem positive_definite_value_nonneg (h : P.PosDef) (x : κ → ℝ) : 0 ≤ value_1 P x := by
  simpa [value_1] using h.posSemidef.dotProduct_mulVec_nonneg x

omit [DecidableEq κ] in
theorem BoundedAdjointLattice.convex_on_reweight (hP : BoundedAdjointLattice A adj t P) (hQ : BoundedAdjointLattice A adj t Q) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1) :
    BoundedAdjointLattice A adj t ((1 - ε) • P + ε • Q) where
  posDef := (hP.posDef.smul (sub_pos.2 h₁)).add (hQ.posDef.smul h₀)
  separated m hm := by
    rw [value_linear_combination_2]
    nlinarith [hP.separated m hm, hQ.separated m hm]
  adjoint a := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      hP.adjoint, hQ.adjoint]
  bounded a x := by
    rw [value_linear_combination_2, value_linear_combination_2]
    nlinarith [hP.bounded a x, hQ.bounded a x]

theorem exists_bounded_matrix_chain (ht : Fintype.card κ ≤ t) (hρ : add_two_pow_twice t ≤ ρ) (hP : BoundedAdjointLattice A adj t P)
    (hQ : BoundedAdjointLattice A adj t Q) (p : WronskianValuationBounds ρ P) (q : WronskianValuationBounds ρ Q) : ∃ (n : ℕ) (F : ℕ → Matrix κ κ ℝ), F 0 = P ∧ F n = Q ∧
      (∀ i ≤ n, BoundedAdjointLattice A adj t (F i) ∧ WronskianValuationBounds ρ (F i)) ∧
        ∀ i < n, rooted_direction_relation (2 + matrix_size_bound_2 t (2 * t * ρ)) (F (i + 1)) (F i) := by
  obtain ⟨y, y₀, hy⟩ := id q
  let Φ : Matrix κ κ ℝ → ℝ := fun F => ∑ i, value_1 F ((↑) ∘ y i)
  have single : ∀ F : Matrix κ κ ℝ, F.PosDef → ∀ i, value_1 F ((↑) ∘ y i) ≤ Φ F := fun F h i =>
    Finset.single_le_sum (f := fun i => value_1 F ((↑) ∘ y i)) (fun _ _ => positive_definite_value_nonneg h _) (Finset.mem_univ i)
  have ρ₁ : 1 ≤ ρ := (Nat.one_le_pow _ _ (by omega)).trans hρ
  have h_le_7659 : Φ Q ≤ t * ρ := (Finset.sum_le_card_nsmul _ _ _ fun i _ => hy i).trans (by
    rw [nsmul_eq_mul, Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ht) (Nat.cast_nonneg _))
  have below : ∀ (c : ℕ) F, BoundedAdjointLattice A adj t F → (∀ i, value_1 Q ((↑) ∘ y i) ≤ c) → Φ F ≤ c →
      rooted_direction_relation (matrix_size_bound_2 t c) Q F := fun c F h k le =>
    matrix_bound_of_det_ne_zero ht hQ.posDef h.posDef h.separated y₀ k fun i => (single F h.posDef i).trans le
  obtain ⟨c, hc⟩ := exists_nat_ge (max (Φ P) (Φ Q))
  rw [max_le_iff] at hc
  obtain ⟨ε, ε₀, ε₁, small⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε * matrix_size_bound_2 t c ≤ 1 := by
    have : (0 : ℝ) ≤ matrix_size_bound_2 t c := Nat.cast_nonneg _
    refine ⟨1 / (matrix_size_bound_2 t c + 2), by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_ge (Φ P / ε)
  rw [div_le_iff₀ ε₀] at hk
  replace hc := hc.symm
  obtain ⟨differential_coefficient_eval, coordinate_field_const⟩ := hc
  induction k generalizing P with
  | zero | succ k ih => ?_
  all_goals
    by_cases mab_100 : Φ P ≤ (2 * t * ρ : ℕ)
    · refine ⟨1, fun i => i.casesOn P fun _ => Q, rfl, rfl, ?_, ?_⟩
      · rintro (_ | i) -
        exacts [⟨hP, p⟩, ⟨hQ, q⟩]
      · rintro (_ | i) hi
        · refine fun x => (below _ P hP (fun i => ((single Q hQ.posDef i).trans h_le_7659).trans ?_) mab_100 x).trans ?_
          · exact_mod_cast (by nlinarith : t * ρ ≤ 2 * t * ρ)
          · exact mul_le_mul_of_nonneg_right (by simp) (positive_definite_value_nonneg hP.posDef x)
        · omega
  · exact absurd (hk.trans (by simp; positivity)) mab_100
  obtain ⟨G, hG, g, le⟩ := (hP.convex_on_reweight hQ ε₀ ε₁).exists_filtered_wronskian_lift ht
  simp only [rooted_direction_relation, one_mul, value_linear_combination_2] at le
  have h_le_4041 : Φ G ≤ (1 - ε) * Φ P + ε * Φ Q := by
    simp only [Φ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => le _
  have one : (1 : ℝ) ≤ t * ρ := by
    rcases Nat.eq_zero_or_pos t with rfl | pos
    · have : IsEmpty κ := Fintype.card_eq_zero_iff.1 (Nat.le_zero.1 ht)
      exact absurd (by simp [Φ]) mab_100
    · exact_mod_cast Nat.mul_pos pos ρ₁
  push_cast at mab_100 hk
  rw [not_le] at mab_100
  have wronskian_bounds_of_group_data : WronskianValuationBounds ρ G := g.imp fun x k => ⟨k.1, fun i => (k.2 i).trans (Nat.cast_le.2 hρ)⟩
  obtain ⟨n, F, rfl, last, all, step⟩ := ih hG wronskian_bounds_of_group_data (by nlinarith) (by nlinarith)
  refine ⟨n + 1, fun i => i.casesOn P F, rfl, last, ?_, ?_⟩
  · rintro (_ | i) hi
    exacts [⟨hP, p⟩, all i (by omega)]
  · rintro (_ | i) hi
    · intro x
      have h₁ := below c P hP (fun i => (single Q hQ.posDef i).trans differential_coefficient_eval) coordinate_field_const x
      have h₂ := positive_definite_value_nonneg hP.posDef x
      have h₃ : (0 : ℝ) ≤ matrix_size_bound_2 t (2 * t * ρ) := Nat.cast_nonneg _
      have h₄ : ε * value_1 Q x ≤ value_1 P x := by nlinarith
      change value_1 (F 0) x ≤ _ * value_1 P x
      nlinarith [le x]
    · exact step i (by omega)

end WronskianLattices
