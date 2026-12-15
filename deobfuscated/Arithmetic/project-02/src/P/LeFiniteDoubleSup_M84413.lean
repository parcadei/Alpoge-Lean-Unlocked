import P.Core_M30414

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Val

namespace LogMatrix

theorem le_finite_double_sup {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]
    (f : ∀ i, κ i → ℝ) (i : ι) (j : κ i) : f i j ≤ ⨆ (i : ι) (j : κ i), f i j :=
  (le_ciSup (Set.finite_range (f i)).bddAbove j).trans
    (le_ciSup (Set.finite_range fun i => ⨆ j, f i j).bddAbove i)

theorem double_sup_le_iff_nonneg {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]
    (f : ∀ i, κ i → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (⨆ (i : ι) (j : κ i), f i j) ≤ a ↔ ∀ i j, f i j ≤ a := by
  constructor
  · intro h i j
    exact (le_finite_double_sup f i j).trans h
  · intro h
    exact Real.iSup_le (fun i => Real.iSup_le (h i) ha) ha

end LogMatrix

open LogMatrix in
theorem matrix_log_absolute_value_bound : vanishing_bound_abs_value_hypothesis := by
  intro k _ v s r b u n wed_100 h1
  set S := ⨆ (q : Fin (n + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)),
    v (Matrix.of fun i j => arithmetic_function_family_of_intertwining b (u (σ.1 i)) (σ.2 j)).det with h_loc_17124
  have h_loc_23654 : coordinate_pow_mem_of_homogeneous_system v b u n = Real.log S := rfl
  have hS1 : 1 ≤ S := by
    have h0 : ∀ σ : (Fin ((0 : Fin (n + 1)) : ℕ) → Fin r) × (Fin ((0 : Fin (n + 1)) : ℕ) → Fin s × Fin s),
        v (Matrix.of fun i j => arithmetic_function_family_of_intertwining b (u (σ.1 i)) (σ.2 j)).det = 1 := by
      intro σ
      have : IsEmpty (Fin ((0 : Fin (n + 1)) : ℕ)) := by simp only [Fin.val_zero]; infer_instance
      rw [Matrix.det_isEmpty, h1]
    have eva_108 : Nonempty ((Fin ((0 : Fin (n + 1)) : ℕ) → Fin r) × (Fin ((0 : Fin (n + 1)) : ℕ) → Fin s × Fin s)) := by
      have : IsEmpty (Fin ((0 : Fin (n + 1)) : ℕ)) := by simp only [Fin.val_zero]; infer_instance
      infer_instance
    obtain ⟨h_loc_2974⟩ := eva_108
    rw [← h0 h_loc_2974]
    exact le_finite_double_sup (fun (q : Fin (n + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)) =>
      v (Matrix.of fun i j => arithmetic_function_family_of_intertwining b (u (σ.1 i)) (σ.2 j)).det) 0 h_loc_2974
  have hS0 : 0 < S := lt_of_lt_of_le one_pos hS1
  refine ⟨h_loc_23654 ▸ Real.log_nonneg hS1, fun y => ?_⟩
  rw [h_loc_23654, Real.log_le_iff_le_exp hS0, h_loc_17124, double_sup_le_iff_nonneg _ (Real.exp_pos y).le]
  constructor
  · intro h q hq σ τ
    exact h ⟨q, Nat.lt_succ_of_le hq⟩ (σ, τ)
  · intro h q σ
    exact h q.1 (Nat.lt_succ_iff.mp q.2) σ.1 σ.2

end w_arith.ValuedFieldExtensions_5.Val
