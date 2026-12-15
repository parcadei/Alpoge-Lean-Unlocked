module
public import P.Value_M26443
public import P.ExistsOfIndependentPowersAndDet_M00413

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open NumberField AbcStatement_1

section linear_system_solution_quot_size_bound

variable {F : Type} [Field F] [NumberField F]

private def place_weight (n : ℕ) : ℝ := Real.log n.factorial + n.factorial * n

private theorem prime_bound_nonneg (n : ℕ) : 0 ≤ place_weight n :=
  add_nonneg (Real.log_nonneg (by exact_mod_cast n.factorial_pos)) (by positivity)

private theorem det_105 {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n F) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ i j, ht (M i j) ≤ B) : ht M.det ≤ place_weight (Fintype.card n) * (B + 1) := by
  have h_loc_5629 : ∀ σ : Equiv.Perm n, ht (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ Fintype.card n * B := by
    intro σ
    have hp : ht (∏ i, M (σ i) i) ≤ Fintype.card n * B :=
      (hei_105 _ _).trans (by simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hM (σ i) i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simpa [h] using hp
  rw [Matrix.det_apply]
  refine (hei_108 _ _).trans ?_
  have hs := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => h_loc_5629 σ
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul] at hs
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ (Fintype.card n).factorial by exact_mod_cast Nat.factorial_pos _)
  rw [Finset.card_univ, Fintype.card_perm]
  unfold place_weight
  nlinarith [mul_nonneg hl hB,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card n).factorial) (Nat.cast_nonneg (α := ℝ) (Fintype.card n))]

private theorem linear_solution_height_bound {r m : Type*} [Fintype r] [Finite m] (A : Matrix m r F) (b : m → F)
    (c : r → F) {B : ℝ} (hB : 0 ≤ B) (hA : LinearIndependent F A.col) (hAB : ∀ i j, ht (A i j) ≤ B)
    (hb : ∀ i, ht (b i) ≤ B) (h : A.mulVec c = b) (j : r) :
    ht (c j) ≤ 2 * place_weight (Fintype.card r) * (B + 1) := by
  classical
  obtain ⟨I, hI⟩ := exists_of_independent_powers_and_det A hA
  set M := A.submatrix I id
  have h_loc_10337 : M.mulVec c = fun i => b (I i) := by
    ext i; rw [← h]; rfl
  have hc : M.det • c = M.cramer (fun i => b (I i)) := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← h_loc_10337, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcj : c j = (M.updateCol j fun i => b (I i)).det / M.det := by
    rw [← Matrix.cramer_apply, ← hc, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hI]
  have h1 := det_105 M hB fun i k => hAB (I i) k
  have h2 := det_105 (M.updateCol j fun i => b (I i)) hB fun i k => by
    rw [Matrix.updateCol_apply]; split_ifs
    exacts [hb _, hAB _ _]
  rw [hcj]
  linarith [height_div_le_2 (M.updateCol j fun i => b (I i)).det M.det]

end linear_system_solution_quot_size_bound

theorem exists_linear_solution_height_bound (r : Type*) [Fintype r] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (m : Type) [Finite m] (A : Matrix m r F) (b : m → F) (c : r → F) (B : ℝ),
      0 ≤ B → LinearIndependent F A.col → (∀ i j, ht (A i j) ≤ B) → (∀ i, ht (b i) ≤ B) → A.mulVec c = b →
      ∀ j, ht (c j) ≤ C * (B + 1) :=
  ⟨2 * place_weight (Fintype.card r), by linarith [prime_bound_nonneg (Fintype.card r)],
    fun _ _ _ _ _ A b c _ hB hA hAB hb h j => linear_solution_height_bound A b c hB hA hAB hb h j⟩

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

theorem compatible_sections_subring.specialize_matrix_column_relation {m r : Type*} [Finite m] [Fintype r] (A : Matrix m r (compatible_sections_subring F H))
    (b : m → compatible_sections_subring F H) (c : r → ∀ o, F o)
    (h : ∀ o, (∀ j, c j o = 0) ∨ (LinearIndependent (F o) (A.map (compatible_sections_subring.value_1 o)).col ∧
      (A.map (compatible_sections_subring.value_1 o)).mulVec (fun j => c j o) = fun i => (b i).1 o)) (j : r) :
    c j ∈ compatible_sections_subring F H := by
  obtain ⟨K, hK, hx⟩ := compatible_sections_subring.exists_lipschitz_remainder (Sum.elim (fun p : m × r => A p.1 p.2) b)
  set C := 2 * place_weight (Fintype.card r)
  have hC : 0 ≤ C := by linarith [prime_bound_nonneg (Fintype.card r)]
  refine compatible_sections_subring.valuation_base_change_of_order_one.2 ⟨C * (K + 1), fun o => ?_⟩
  have hM : 1 ≤ max 1 (H o) := le_max_left _ _
  rcases h o with h0 | ⟨hA, h_loc_13737⟩
  · rw [h0 j, height_zero]; positivity
  · have := linear_solution_height_bound _ _ _ (by positivity) hA (fun i k => hx (Sum.inl (i, k)) o)
      (fun i => hx (Sum.inr i) o) h_loc_13737 j
    refine this.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hM hC]

end w_arith.scalar_extension_condition_1
