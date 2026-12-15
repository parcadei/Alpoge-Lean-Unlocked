module
public import P.NumberFieldCoordinateCondition_M82179

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1

open Matrix

variable {L D : ℕ}

private def minor_linear_combination {α : Type*} [CommRing α] {k : ℕ} (exists_complementary_rank_minor : Fin (k + 1) → Fin L)
    (N : Fin (k + 1) → ℤ) (x : Fin L → α) : α :=
  ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) * x (exists_complementary_rank_minor i) * (N i : α)

private def bordered_minor (C' : Fin L → Fin D → ℤ) {k : ℕ} (exists_complementary_rank_minor : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (w : Fin L → ℤ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  Matrix.of fun i j => vecCons (w (exists_complementary_rank_minor i)) (fun j' => C' (exists_complementary_rank_minor i) (S j')) j

private def signed_minor (C' : Fin L → Fin D → ℤ) {k : ℕ} (exists_complementary_rank_minor : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (i : Fin (k + 1)) : ℤ :=
  (Matrix.of fun a b => C' (exists_complementary_rank_minor (i.succAbove a)) (S b)).det

private def exists_nonzero_minor_2 (C' : Fin L → Fin D → ℤ) (k : ℕ) : Prop :=
  ∃ (R : Fin k → Fin L) (S : Fin k → Fin D), (Matrix.of fun a b => C' (R a) (S b)).det ≠ 0

private theorem complementary_minor_matrix_identity (C' : Fin L → Fin D → ℤ) {k : ℕ} (exists_complementary_rank_minor : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (w : Fin L → ℤ) :
    (bordered_minor C' exists_complementary_rank_minor S w).det = minor_linear_combination exists_complementary_rank_minor (signed_minor C' exists_complementary_rank_minor S) w := by
  rw [det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (bordered_minor C' exists_complementary_rank_minor S w).submatrix i.succAbove Fin.succ =
      Matrix.of fun a b => C' (exists_complementary_rank_minor (i.succAbove a)) (S b) := by
    ext a b
    simp [bordered_minor]
  rw [h]
  simp [bordered_minor, signed_minor]

private theorem bordered_minor_expansion (C' : Fin L → Fin D → ℤ) {k : ℕ} (exists_complementary_rank_minor : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (w : Fin L → ℤ) :
    ∑ r, (bordered_minor C' exists_complementary_rank_minor S (Pi.single r 1)).det * w r =
      minor_linear_combination exists_complementary_rank_minor (signed_minor C' exists_complementary_rank_minor S) w := by
  simp only [complementary_minor_matrix_identity, minor_linear_combination, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.single_apply, mul_ite, ite_mul]
  ring

private theorem single_column_det_abs_le (C' : Fin L → Fin D → ℤ) {H : ℕ}
    (hC : ∀ r d, |C' r d| ≤ H) {k : ℕ} (exists_complementary_rank_minor : Fin (k + 1) → Fin L) (S : Fin k → Fin D)
    (r : Fin L) : |(bordered_minor C' exists_complementary_rank_minor S (Pi.single r 1)).det| ≤ matrix_entry_bound_2 L H := by
  by_cases hinj : Function.Injective exists_complementary_rank_minor
  · have hk : k + 1 ≤ L := by simpa using Fintype.card_le_of_injective exists_complementary_rank_minor hinj
    have h_loc_576 : ∀ i j, AbsoluteValue.abs (bordered_minor C' exists_complementary_rank_minor S (Pi.single r 1) i j) ≤
        ((H : ℤ) + 1) := by
      intro i j
      cases j using Fin.cases with
      | zero =>
        simp only [bordered_minor, of_apply, cons_val_zero, AbsoluteValue.abs_apply,
          Pi.single_apply]
        split_ifs
        · simp
        · simp
          positivity
      | succ j =>
        simp only [bordered_minor, of_apply, cons_val_succ, AbsoluteValue.abs_apply]
        linarith [hC (exists_complementary_rank_minor i) (S j)]
    have dif_105 := det_le h_loc_576
    simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at dif_105
    refine dif_105.trans ?_
    simp only [matrix_entry_bound_2, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have h1 : ((k + 1).factorial : ℤ) ≤ (L.factorial : ℤ) := by
      exact_mod_cast Nat.factorial_le hk
    have h2 : ((H : ℤ) + 1) ^ (k + 1) ≤ ((H : ℤ) + 1) ^ L :=
      pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg H : (0 : ℤ) ≤ H)]) hk
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  · obtain ⟨i, j, hij, eva_108⟩ : ∃ i j, exists_complementary_rank_minor i = exists_complementary_rank_minor j ∧ i ≠ j := by
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hij, eva_108⟩ := hinj
      exact ⟨i, j, hij, eva_108⟩
    rw [det_zero_of_row_eq eva_108 (by funext b; simp [bordered_minor, hij])]
    simp

private theorem injective_of_det_ne_zero {C' : Fin L → Fin D → ℤ} {k : ℕ} {R : Fin k → Fin L}
    {S : Fin k → Fin D} (h : (Matrix.of fun a b => C' (R a) (S b)).det ≠ 0) :
    Function.Injective R := by
  intro a a' h_le_8769
  by_contra eva_108
  exact h (det_zero_of_row_eq eva_108 (by funext b; simp [h_le_8769]))

private theorem exists_maximal_minor_rank (C' : Fin L → Fin D → ℤ) :
    ∃ k, exists_nonzero_minor_2 C' k ∧ ¬ exists_nonzero_minor_2 C' (k + 1) := by
  by_contra hcon
  push Not at hcon
  have szp_100 : ∀ k, exists_nonzero_minor_2 C' k := by
    intro k
    induction k with
    | zero => exact ⟨Fin.elim0, Fin.elim0, by simp⟩
    | succ k ih => exact hcon k ih
  obtain ⟨R, S, h⟩ := szp_100 (L + 1)
  have := Fintype.card_le_of_injective R (injective_of_det_ne_zero h)
  simp at this

private theorem rational_cast_minor {k : ℕ} (exists_complementary_rank_minor : Fin (k + 1) → Fin L) (N : Fin (k + 1) → ℤ)
    (x : Fin L → ℤ) :
    ((minor_linear_combination exists_complementary_rank_minor N x : ℤ) : ℚ) = minor_linear_combination exists_complementary_rank_minor N fun r => (x r : ℚ) := by
  simp [minor_linear_combination]

private theorem row_combination_sub {α : Type*} [CommRing α] {k : ℕ} (exists_complementary_rank_minor : Fin (k + 1) → Fin L)
    (N : Fin (k + 1) → ℤ) (x y : Fin L → α) :
    minor_linear_combination exists_complementary_rank_minor N (fun r => x r - y r) = minor_linear_combination exists_complementary_rank_minor N x - minor_linear_combination exists_complementary_rank_minor N y := by
  simp only [minor_linear_combination, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem row_combination_column {α : Type*} [CommRing α] {k : ℕ} (exists_complementary_rank_minor : Fin (k + 1) → Fin L)
    (N : Fin (k + 1) → ℤ) (A : Fin L → Fin D → α) (t : Fin D → α) :
    minor_linear_combination exists_complementary_rank_minor N (fun r => ∑ d, A r d * t d) =
      ∑ d, t d * minor_linear_combination exists_complementary_rank_minor N (fun r => A r d) := by
  simp only [minor_linear_combination, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem row_combination_cons {α : Type*} [CommRing α] {k : ℕ} (l : Fin L)
    (R : Fin k → Fin L) (N : Fin (k + 1) → ℤ) (x : Fin L → α) (hx : ∀ a, x (R a) = 0) :
    minor_linear_combination (vecCons l R) N x = x l * N 0 := by
  simp [minor_linear_combination, Fin.sum_univ_succ, hx]

theorem finite_dimension_condition_holds : number_field_mv_polynomial_height_condition := by
  intro L D H C' hC
  obtain ⟨k, ⟨R, S, hM⟩, hmax⟩ := exists_maximal_minor_rank C'
  refine ⟨fun l r => (bordered_minor C' (vecCons l R) S (Pi.single r 1)).det,
    fun l r => single_column_det_abs_le C' hC _ S r, fun v => ?_⟩
  simp only [bordered_minor_expansion]
  have hcol : ∀ l d,
      minor_linear_combination (vecCons l R) (signed_minor C' (vecCons l R) S) (fun r => C' r d) = 0 := by
    intro l d
    rw [← complementary_minor_matrix_identity]
    by_contra eva_108
    refine hmax ⟨vecCons l R, vecCons d S, ?_⟩
    convert eva_108 using 2
    ext i j
    cases j using Fin.cases <;> simp [bordered_minor]
  have hlo_136 : ∀ l (t : Fin D → ℚ), minor_linear_combination (vecCons l R) (signed_minor C' (vecCons l R) S)
      (fun r => ∑ d, (C' r d : ℚ) * t d) = 0 := by
    intro l t
    rw [row_combination_column]
    refine Finset.sum_eq_zero fun d _ => ?_
    have h := congrArg (fun x : ℤ => (x : ℚ)) (hcol l d)
    simp only [rational_cast_minor, Int.cast_zero] at h
    rw [h, mul_zero]
  constructor
  · intro wed_100
    set B : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun a b => (C' (R a) (S b) : ℚ) with hB
    have h_le_8079 : B.det ≠ 0 := by
      have h := RingHom.map_det (Int.castRingHom ℚ) (Matrix.of fun a b => C' (R a) (S b))
      have is_unit_of_matrix_base_change : (Int.castRingHom ℚ).mapMatrix (Matrix.of fun a b => C' (R a) (S b)) = B := by
        ext a b
        simp [hB]
      rw [is_unit_of_matrix_base_change] at h
      rw [← h]
      simpa using hM
    set t₀ := B⁻¹ *ᵥ (fun a => (v (R a) : ℚ)) with ht₀
    have hBt : B *ᵥ t₀ = fun a => (v (R a) : ℚ) := by
      rw [ht₀, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h_le_8079), one_mulVec]
    have hsum : ∀ r, ∑ d, (C' r d : ℚ) * (∑ b, if S b = d then t₀ b else 0) =
        ∑ b, (C' r (S b) : ℚ) * t₀ b := by
      intro r
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [mul_ite]
    refine ⟨fun d => ∑ b, if S b = d then t₀ b else 0, fun r => ?_⟩
    rw [hsum]
    have h_mem_55 : ∀ a, (fun r' => (v r' : ℚ) - ∑ b, (C' r' (S b) : ℚ) * t₀ b) (R a) = 0 := by
      intro a
      have h := congrFun hBt a
      simp only [mulVec, dotProduct, hB, of_apply] at h
      simp [← h]
    have hul := row_combination_cons r R (signed_minor C' (vecCons r R) S)
      (fun r' => (v r' : ℚ) - ∑ b, (C' r' (S b) : ℚ) * t₀ b) h_mem_55
    rw [show (fun r' => (v r' : ℚ) - ∑ b, (C' r' (S b) : ℚ) * t₀ b) =
        fun r' => (v r' : ℚ) - ∑ d, (C' r' d : ℚ) * (∑ b, if S b = d then t₀ b else 0) by
      funext r'; rw [hsum], row_combination_sub, hlo_136, ← rational_cast_minor, wed_100 r] at hul
    have hN : (signed_minor C' (vecCons r R) S 0 : ℚ) ≠ 0 := by
      have : signed_minor C' (vecCons r R) S 0 = (Matrix.of fun a b => C' (R a) (S b)).det := by
        simp [signed_minor]
      rw [this]
      exact_mod_cast hM
    have h0 := hul.symm
    simp only [Int.cast_zero, sub_zero] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hN)
  · rintro ⟨t, ht⟩ l
    have h := hlo_136 l t
    have wed_100 : (fun r => (v r : ℚ)) = fun r => ∑ d, (C' r d : ℚ) * t d := funext ht
    rw [← wed_100, ← rational_cast_minor] at h
    exact_mod_cast h

end w_arith.Roth_1.Subspace_1
