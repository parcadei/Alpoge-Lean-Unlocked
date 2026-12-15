import P.ResidueMatrixCondition_M90018

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.GeneralPosition_1
open Matrix Polynomial
open Fintype (card)

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def box (X : ℕ) : Finset (Matrix κ ι ℤ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(X : ℤ)) X

theorem mem_box_of_weight_gap {X : ℕ} {a : Matrix κ ι ℤ} : a ∈ box X ↔ ∀ i j, |a i j| ≤ X := by
  have h : ∀ b : κ → ι → ℤ, b ∈ (Fintype.piFinset fun _ : κ => Fintype.piFinset fun _ : ι =>
      Finset.Icc (-(X : ℤ)) X) ↔ ∀ i j, |b i j| ≤ X := by
    intro b
    simp only [Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  exact h a

theorem integer_box_card (X : ℕ) : (box X : Finset (Matrix κ ι ℤ)).card = (2 * X + 1) ^ (card ι * card κ) := by
  have e : (box X : Finset (Matrix κ ι ℤ)).card =
      (Fintype.piFinset fun _ : κ => Fintype.piFinset fun _ : ι => Finset.Icc (-(X : ℤ)) X).card := rfl
  rw [e, Fintype.card_piFinset]
  simp only [Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ]
  rw [← pow_mul]
  congr 1
  omega

omit [DecidableEq ι] [DecidableEq κ] in
theorem rep (F : Finset (Matrix κ ι ℤ)) {v : Matrix κ ι ℤ}
    (wed_100 : v ∈ AddSubgroup.closure (F : Set (Matrix κ ι ℤ))) : ∃ c : Matrix κ ι ℤ → ℤ, v = ∑ s ∈ F, c s • s := by
  induction wed_100 using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨fun s => if s = x then 1 else 0, by simp [ite_smul, Finset.mem_coe.1 hx]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, by simp [add_smul, Finset.sum_add_distrib]⟩
  | neg x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨-c, by simp [neg_smul, Finset.sum_neg_distrib]⟩

omit [DecidableEq κ] in
theorem exists_bounded_update_det_ne_zero (f : Matrix ι κ ℤ) (F : Finset (Matrix κ ι ℤ)) (t : Matrix κ ι ℤ → ℤ) (s₀ : Matrix κ ι ℤ)
    (ht : (f * ∑ s ∈ F, t s • s).det ≠ 0) :
    ∃ x : ℤ, 0 ≤ x ∧ x ≤ card ι ∧ (f * ∑ s ∈ F, Function.update t s₀ x s • s).det ≠ 0 := by
  obtain ⟨A, B, hg⟩ : ∃ A B : Matrix κ ι ℤ, ∀ x : ℤ, ∑ s ∈ F, Function.update t s₀ x s • s = x • A + B := by
    refine ⟨∑ s ∈ F, (if s = s₀ then (1 : ℤ) else 0) • s, ∑ s ∈ F, (if s = s₀ then (0 : ℤ) else t s) • s, fun x => ?_⟩
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : s = s₀ <;> simp [h]
  have exi_115 : ∀ x : ℤ, (det ((X : ℤ[X]) • (f * A).map C + (f * B).map C)).eval x =
      (f * ∑ s ∈ F, Function.update t s₀ x s • s).det := by
    intro x
    rw [hg, Matrix.mul_add, Matrix.mul_smul, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  have hP : det ((X : ℤ[X]) • (f * A).map C + (f * B).map C) ≠ 0 := by
    intro h0
    apply ht
    have := exi_115 (t s₀)
    rw [h0, Polynomial.eval_zero, Function.update_eq_self] at this
    exact this.symm
  by_contra hno
  apply hP
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : Fin (card ι + 1) => ((i : ℕ) : ℤ))
    (fun i j hij => Fin.ext (by simpa using hij)) (fun i => ?_) ?_
  · rw [exi_115]
    by_contra eva_108
    exact hno ⟨_, by positivity, by have := i.isLt; omega, eva_108⟩
  · exact (Polynomial.natDegree_det_X_add_C_le _ _).trans_lt (by simp)

omit [DecidableEq κ] in
theorem eq_zero_of_grid_vanishing (f : Matrix ι κ ℤ) (F : Finset (Matrix κ ι ℤ)) (c : Matrix κ ι ℤ → ℤ)
    (hc : (f * ∑ s ∈ F, c s • s).det ≠ 0) (G : Finset (Matrix κ ι ℤ)) :
    ∃ t : Matrix κ ι ℤ → ℤ, (f * ∑ s ∈ F, t s • s).det ≠ 0 ∧ ∀ s ∈ G, 0 ≤ t s ∧ t s ≤ card ι := by
  refine Finset.induction_on G ⟨c, hc, by simp⟩ ?_
  intro s G _ ih
  obtain ⟨t, ht, h_le_4013⟩ := ih
  obtain ⟨x, hx0, hx1, hx⟩ := exists_bounded_update_det_ne_zero f F t s ht
  refine ⟨Function.update t s x, hx, fun s' hs' => ?_⟩
  by_cases e : s' = s
  · subst e
    simp [hx0, hx1]
  · rw [Function.update_of_ne e]
    exact h_le_4013 s' ((Finset.mem_insert.1 hs').resolve_left e)

theorem exists_uniform_power_bound {Y : ℤ} (hY : 2 ≤ Y) (k : ℕ) : (k : ℤ) ≤ Y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 : ℤ) ≤ Y ^ k := one_le_pow₀ (by linarith)
    rw [pow_succ]
    push_cast
    nlinarith

theorem int_cast_le_pow {Y : ℤ} (hY : 2 ≤ Y) {k R : ℕ} (h : k ≤ R) : (k : ℤ) ≤ Y ^ R :=
  (exists_uniform_power_bound hY k).trans (pow_le_pow_right₀ (by linarith) h)

theorem finite_span_pow_mul_and_finrank_le {α β γ : Type} [Fintype β] (A : Matrix α β ℤ) (B : Matrix β γ ℤ) {x y : ℤ}
    (hA : ∀ i j, |A i j| ≤ x) (hB : ∀ i j, |B i j| ≤ y) (i : α) (k : γ) :
    |(A * B) i k| ≤ card β * (x * y) := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (x * y) fun j _ => ?_).trans
    (by simp))
  rw [abs_mul]
  exact mul_le_mul (hA i j) (hB j k) (abs_nonneg _) ((abs_nonneg _).trans (hA i j))

theorem abs_det_le_pow_two (M : Matrix ι ι ℤ) {x : ℤ} (hx : ∀ i j, |M i j| ≤ x) :
    |M.det| ≤ (card ι).factorial * x ^ card ι := by
  have := Matrix.det_le (A := M) (abv := AbsoluteValue.abs) (x := x) (fun i j => by simp only [AbsoluteValue.abs_apply]; exact hx i j)
  simpa [nsmul_eq_mul] using this

theorem abs_adjugate_entry_le_6 (M : Matrix ι ι ℤ) {x : ℤ} (h1 : 1 ≤ x) (hx : ∀ i j, |M i j| ≤ x) (i j : ι) :
    |M.adjugate i j| ≤ (card ι).factorial * x ^ card ι := by
  rw [Matrix.adjugate_apply]
  refine abs_det_le_pow_two _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · have : |(Pi.single i (1 : ℤ) : ι → ℤ) l| ≤ 1 := by
      rw [Pi.single_apply]
      split_ifs <;> simp
    exact this.trans h1
  · exact hx k l
end

theorem witt_root_ceiling_bounds (R : ℕ) : R + (R * R + (R + ((2 * R * R + R + 1) + (2 * R * R + R + 1))) * R) + (2 * R * R + R + 1)
    ≤ 6 * (R + 1) ^ 3 := by
  nlinarith [Nat.zero_le (R * R * R), Nat.zero_le (R * R), Nat.zero_le R]

theorem cubic_le_polynomial_matrix_bound {R : ℕ} (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R) : 6 * (R + 1) ^ 3 ≤ PolynomialMatrix_4.E 1 R :=
  PolynomialMatrix_4.valuation_comparison_of_relations hR ((PolynomialMatrix_4.Le.mul (PolynomialMatrix_4.Le.exists_exponential_counting_parameters : PolynomialMatrix_4.Le 3 R 6)
    (PolynomialMatrix_4.Le.pow (PolynomialMatrix_4.Le.add (PolynomialMatrix_4.Le.measure_singleton_eq_zero le_rfl : PolynomialMatrix_4.Le 0 R R) (PolynomialMatrix_4.Le.exists_exponential_counting_parameters : PolynomialMatrix_4.Le 0 R 1))
      (PolynomialMatrix_4.Le.exists_exponential_counting_parameters : PolynomialMatrix_4.Le 1 R 3))).mono)

theorem prime_specialization_of_uniformizer : TorsionPoints_1.product_locus_dimension_bound_1 := by
  classical
  intro ι κ _ _ _ _ R X U hR hcard hS hex
  obtain ⟨a0, h_arg_5330, δ0, h_inj_13⟩ := hex
  have h_exists_145 : 0 < δ0 ∧ ∃ a' : Matrix ι κ ℤ, a' * a0 = δ0 • 1 := h_inj_13
  obtain ⟨prime_bound_le, f, hf⟩ := h_exists_145
  have hn : card ι ≤ R := by omega
  have hm : card κ ≤ R := by omega
  have h_loc_24386 : (0 : ℤ) ≤ X := Nat.cast_nonneg X
  have h_le_6454 : (1 : ℤ) ≤ X + 2 := by linarith
  have h_le_5311 : (2 : ℤ) ≤ X + 2 := by linarith
  obtain ⟨T, hTU, h_le_169, nonvanishing_on_closed_ball_of_frequently, hme_102⟩ : ∃ T : Finset (Matrix κ ι ℤ), (∀ s ∈ T, s ∈ U) ∧ (∀ s ∈ T, ∀ i j, |s i j| ≤ X) ∧
      a0 ∈ AddSubgroup.closure (T : Set (Matrix κ ι ℤ)) ∧ T.card ≤ (2 * X + 1) ^ (card ι * card κ) := by
    refine ⟨(box X).filter (· ∈ U), fun s hs => (Finset.mem_filter.1 hs).2,
      fun s hs => mem_box_of_weight_gap.1 (Finset.mem_filter.1 hs).1, ?_, (Finset.card_filter_le _ _).trans (integer_box_card X).le⟩
    have hS' : a0 ∈ AddSubgroup.closure {a ∈ (U : Set (Matrix κ ι ℤ)) | ∀ i j, |a i j| ≤ X} := hS h_arg_5330
    refine AddSubgroup.closure_mono (fun s hs => ?_) hS'
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_box_of_weight_gap.2 hs.2, hs.1⟩)
  obtain ⟨c, hc⟩ := rep T nonvanishing_on_closed_ball_of_frequently
  have hc0 : (f * ∑ s ∈ T, c s • s).det ≠ 0 := by
    rw [← hc, hf, ← Nat.cast_smul_eq_nsmul ℤ, det_smul, det_one, mul_one]
    exact pow_ne_zero _ (by exact_mod_cast prime_bound_le.ne')
  obtain ⟨a, haU, period_pairing_add_left_1, h_loc_23074⟩ : ∃ a ∈ U, (f * a).det ≠ 0 ∧ ∀ i j, |a i j| ≤ (T.card : ℤ) * (card ι * X) := by
    obtain ⟨t, ht, htT⟩ := eq_zero_of_grid_vanishing f T c hc0 T
    refine ⟨∑ s ∈ T, t s • s, U.sum_mem fun s hs => U.zsmul_mem (hTU s hs) _, ht, fun i j => ?_⟩
    rw [Matrix.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((card ι : ℤ) * X)
      fun s hs => ?_).trans (by simp))
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    have h1 := htT s hs
    exact mul_le_mul (by rw [abs_of_nonneg h1.1]; exact h1.2) (h_le_169 s hs i j) (abs_nonneg _) (by positivity)
  have hinj : ∀ v : ι → ℤ, a *ᵥ v = 0 → v = 0 := by
    intro v wed_100
    by_contra eva_108
    exact period_pairing_add_left_1 (exists_mulVec_eq_zero_iff.1 ⟨v, eva_108, by rw [← mulVec_mulVec, wed_100, mulVec_zero]⟩)
  have hD : (aᵀ * a).det ≠ 0 := by
    intro h0
    obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := exists_mulVec_eq_zero_iff.2 h0
    apply height_cons_one_le_sum
    apply hinj
    have e : v ⬝ᵥ ((aᵀ * a) *ᵥ v) = 0 := by rw [wed_100, dotProduct_zero]
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at e
    exact dotProduct_self_eq_zero.1 e
  obtain ⟨σ, hσ, h_loc_10266⟩ : ∃ σ : ℤ, |σ| = 1 ∧ σ * (aᵀ * a).det = ((aᵀ * a).det.natAbs : ℤ) := by
    rcases lt_or_gt_of_ne hD with h | h
    · exact ⟨-1, by simp, by rw [Int.natCast_natAbs, abs_of_neg h]; ring⟩
    · exact ⟨1, by simp, by rw [Int.natCast_natAbs, abs_of_pos h]; ring⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = 2 * R * R + R + 1 := ⟨_, rfl⟩
  have h_loc_24771 : (card ι : ℤ) ≤ (X + 2 : ℤ) ^ R := int_cast_le_pow h_le_5311 hn
  have h_loc_22842 : (card κ : ℤ) ≤ (X + 2 : ℤ) ^ R := int_cast_le_pow h_le_5311 hm
  have hXY : (X : ℤ) ≤ (X + 2 : ℤ) ^ 1 := by rw [pow_one]; linarith
  have hT' : (T.card : ℤ) ≤ (X + 2 : ℤ) ^ (2 * R * R) := by
    have h1 : (T.card : ℤ) ≤ ((2 * X + 1 : ℕ) : ℤ) ^ (card ι * card κ) := by exact_mod_cast hme_102
    refine h1.trans ?_
    calc ((2 * X + 1 : ℕ) : ℤ) ^ (card ι * card κ) ≤ ((X + 2 : ℤ) ^ 2) ^ (card ι * card κ) := by
          gcongr
          push_cast
          nlinarith
      _ = (X + 2 : ℤ) ^ (2 * (card ι * card κ)) := by rw [← pow_mul]
      _ ≤ (X + 2 : ℤ) ^ (2 * R * R) := pow_le_pow_right₀ h_le_6454
          (by rw [mul_assoc 2 R R]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hn hm))
  have hA : ∀ i j, |a i j| ≤ (X + 2 : ℤ) ^ b := fun i j => by
    refine (h_loc_23074 i j).trans ?_
    calc (T.card : ℤ) * (card ι * X) ≤ (X + 2 : ℤ) ^ (2 * R * R) * ((X + 2 : ℤ) ^ R * (X + 2 : ℤ) ^ 1) := by
          gcongr
      _ = (X + 2 : ℤ) ^ b := by rw [hb]; ring
  have hG : ∀ i j, |(aᵀ * a) i j| ≤ (X + 2 : ℤ) ^ (R + (b + b)) := fun i j => by
    refine (finite_span_pow_mul_and_finrank_le aᵀ a (fun i j => hA j i) hA i j).trans ?_
    calc (card κ : ℤ) * ((X + 2 : ℤ) ^ b * (X + 2 : ℤ) ^ b)
        ≤ (X + 2 : ℤ) ^ R * ((X + 2 : ℤ) ^ b * (X + 2 : ℤ) ^ b) := by gcongr
      _ = (X + 2 : ℤ) ^ (R + (b + b)) := by ring
  have hfac : ((card ι).factorial : ℤ) ≤ (X + 2 : ℤ) ^ (R * R) := by
    calc ((card ι).factorial : ℤ) ≤ (card ι : ℤ) ^ card ι := by exact_mod_cast (card ι).factorial_le_pow
      _ ≤ ((X + 2 : ℤ) ^ R) ^ card ι := by gcongr
      _ ≤ ((X + 2 : ℤ) ^ R) ^ R := pow_le_pow_right₀ (one_le_pow₀ h_le_6454) hn
      _ = (X + 2 : ℤ) ^ (R * R) := by rw [← pow_mul]
  have h_loc_15676 : ((card ι).factorial : ℤ) * ((X + 2 : ℤ) ^ (R + (b + b))) ^ card ι
      ≤ (X + 2 : ℤ) ^ (R * R + (R + (b + b)) * R) := by
    calc ((card ι).factorial : ℤ) * ((X + 2 : ℤ) ^ (R + (b + b))) ^ card ι
        ≤ (X + 2 : ℤ) ^ (R * R) * ((X + 2 : ℤ) ^ (R + (b + b))) ^ R :=
          mul_le_mul hfac (pow_le_pow_right₀ (one_le_pow₀ h_le_6454) hn) (by positivity) (by positivity)
      _ = (X + 2 : ℤ) ^ (R * R + (R + (b + b)) * R) := by ring
  have h_loc_20842 : |(aᵀ * a).det| ≤ (X + 2 : ℤ) ^ (R * R + (R + (b + b)) * R) := (abs_det_le_pow_two _ hG).trans h_loc_15676
  have hadj : ∀ i j, |(aᵀ * a).adjugate i j| ≤ (X + 2 : ℤ) ^ (R * R + (R + (b + b)) * R) :=
    fun i j => (abs_adjugate_entry_le_6 _ (one_le_pow₀ h_le_6454) hG i j).trans h_loc_15676
  have hE : R + (R * R + (R + (b + b)) * R) + b ≤ PolynomialMatrix_4.E 1 R := by
    rw [hb]
    exact (witt_root_ceiling_bounds R).trans (cubic_le_polynomial_matrix_bound hR)
  have hlo_148 : ∀ k, k ≤ R + (R * R + (R + (b + b)) * R) + b → (X + 2 : ℤ) ^ k ≤ ((exists_uniform_valuation_bound_of_is_algebraic 1 R X : ℕ) : ℤ) :=
    fun k hk => by
      rw [exists_uniform_valuation_bound_of_is_algebraic]
      push_cast
      exact pow_le_pow_right₀ h_le_6454 (hk.trans hE)
  refine ⟨a, haU, (aᵀ * a).det.natAbs, ?_, σ • ((aᵀ * a).adjugate * aᵀ), Int.natAbs_pos.2 hD, ?_,
    fun i j => ⟨?_, ?_⟩⟩
  · apply (Nat.cast_le (α := ℤ)).1
    rw [Int.natCast_natAbs]
    exact h_loc_20842.trans (hlo_148 _ (by omega))
  · rw [Matrix.smul_mul, Matrix.mul_assoc, adjugate_mul, smul_smul, h_loc_10266, Nat.cast_smul_eq_nsmul]
  · exact (hA i j).trans (hlo_148 _ (by omega))
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, hσ, one_mul]
    refine (finite_span_pow_mul_and_finrank_le _ aᵀ hadj (fun i j => hA j i) j i).trans ?_
    calc (card ι : ℤ) * ((X + 2 : ℤ) ^ (R * R + (R + (b + b)) * R) * (X + 2 : ℤ) ^ b)
        ≤ (X + 2 : ℤ) ^ R * ((X + 2 : ℤ) ^ (R * R + (R + (b + b)) * R) * (X + 2 : ℤ) ^ b) := by gcongr
      _ = (X + 2 : ℤ) ^ (R + (R * R + (R + (b + b)) * R) + b) := by ring
      _ ≤ _ := hlo_148 _ le_rfl

end TorsionPoints_1.P.GeneralPosition_1

theorem TorsionPoints_1.P.gen : TorsionPoints_1.product_locus_dimension_bound_1 := TorsionPoints_1.P.GeneralPosition_1.prime_specialization_of_uniformizer
