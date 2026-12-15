import P.ValuativeRankOneBounds_M01964

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module NumberField DynamicalSetting_1 MvPolynomial
open scoped Classical


namespace rank_one_absolute_value_normalization

lemma ultrametric_sum_le {K ι : Type*} [Field K] (v : AbsoluteValue K ℝ) (wed_100 : IsNonarchimedean v)
    (s : Finset ι) (f : ι → K) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ => by simpa using hB) ?_
  intro a s ha ih hf
  rw [Finset.sum_insert ha]
  exact (wed_100 _ _).trans (sup_le (hf a (Finset.mem_insert_self a s))
    (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma valuation_det_le_prod_rows {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (wed_100 : IsNonarchimedean v)
    {q : ℕ} (P : Matrix (Fin q) (Fin q) K) (R : Fin q → ℝ) (hR : ∀ i, 0 ≤ R i)
    (hP : ∀ i j, v (P i j) ≤ R i) : v P.det ≤ ∏ i, R i := by
  rw [Matrix.det_apply]
  refine ultrametric_sum_le v wed_100 _ _ (Finset.prod_nonneg fun i _ => hR i) fun σ _ => ?_
  rw [v.map_units_int_smul, v.map_prod]
  calc ∏ i, v (P (σ i) i) ≤ ∏ i, R (σ i) :=
        Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hP _ _)
    _ = ∏ i, R i := Equiv.prod_comp σ R

lemma det_partial_rank_one_update {K : Type*} [Field K] {q : ℕ} (x y : Fin q → K) (S : Finset (Fin q)) :
    ∀ A : Matrix (Fin q) (Fin q) K,
      (Matrix.of fun i j => if i ∈ S then A i j + x i * y j else A i j).det =
        A.det + ∑ i ∈ S, x i * (A.updateRow i y).det := by
  refine Finset.induction_on S ?_ ?_
  · intro A
    simp only [Finset.sum_empty, add_zero]
    congr 1
  · intro k S hk ih A
    set A' := A.updateRow k (A k + x k • y) with hA'
    have h1 : (Matrix.of fun i j => if i ∈ insert k S then A i j + x i * y j else A i j) =
        Matrix.of fun i j => if i ∈ S then A' i j + x i * y j else A' i j := by
      ext i j
      by_cases hik : i = k
      · subst hik; simp [hA', hk]
      · simp [hA', hik]
    have h2 : A'.det = A.det + x k * (A.updateRow k y).det := by
      rw [hA', Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]
    have h3 : ∀ i ∈ S, (A'.updateRow i y).det = (A.updateRow i y).det := by
      intro i hi
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      have : A'.updateRow i y = (A.updateRow i y).updateRow k
          ((A.updateRow i y) k + x k • (A.updateRow i y) i) := by
        rw [Matrix.updateRow_self, Matrix.updateRow_ne (Ne.symm hik), hA',
          Matrix.updateRow_comm _ hik]
      rw [this, Matrix.det_updateRow_add_smul_self _ (Ne.symm hik)]
    rw [h1, ih A', h2, Finset.sum_insert hk, Finset.sum_congr rfl fun i hi => by rw [h3 i hi]]
    ring

lemma abs_det_rank_one_update_le {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (wed_100 : IsNonarchimedean v)
    {q : ℕ} (N : Matrix (Fin q) (Fin q) K) (x y : Fin q → K) {B : ℝ} (hB : 1 ≤ B)
    (hN : ∀ i j, v (N i j) ≤ 1) (hxy : ∀ i j, v (x i * y j) ≤ B) :
    v (Matrix.of fun i j => N i j + x i * y j).det ≤ B := by
  have h := det_partial_rank_one_update x y Finset.univ N
  simp only [Finset.mem_univ, ite_true] at h
  rw [h]
  refine (wed_100 _ _).trans (sup_le ?_ ?_)
  · calc v N.det ≤ ∏ _i : Fin q, (1 : ℝ) :=
          valuation_det_le_prod_rows v wed_100 N _ (fun _ => zero_le_one) (fun i j => hN i j)
      _ = 1 := by simp
      _ ≤ B := hB
  · refine ultrametric_sum_le v wed_100 _ _ (zero_le_one.trans hB) fun i _ => ?_
    rw [← Matrix.det_updateRow_smul]
    calc v (N.updateRow i (x i • y)).det ≤ ∏ a, (if a = i then B else 1) := by
          refine valuation_det_le_prod_rows v wed_100 _ _ (fun a => by split_ifs <;> linarith) fun a j => ?_
          by_cases ha : a = i
          · subst ha; simpa using hxy a j
          · simpa [ha, Matrix.updateRow_ne ha] using hN a j
      _ = B := by simp

lemma factorial_mul_exp_pow_le (q r : ℕ) (hq : q ≤ r) {η : ℝ} (hη : 0 ≤ η) :
    (q.factorial : ℝ) * Real.exp η ^ q ≤ Real.exp (r * (r + η)) := by
  have h1 : (q.factorial : ℝ) ≤ Real.exp (q * q) := by
    calc (q.factorial : ℝ) ≤ (q : ℝ) ^ q := by exact_mod_cast Nat.factorial_le_pow q
      _ ≤ Real.exp q ^ q :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (q : ℝ)]) q
      _ = Real.exp (q * q) := by rw [← Real.exp_nat_mul]
  have h2 : Real.exp η ^ q = Real.exp (q * η) := by rw [← Real.exp_nat_mul]
  have hqr : (q : ℝ) ≤ r := by exact_mod_cast hq
  have tan_101 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  calc (q.factorial : ℝ) * Real.exp η ^ q ≤ Real.exp (q * q) * Real.exp (q * η) := by
        rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (q * q + q * η) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (r * (r + η)) := Real.exp_le_exp.mpr (by nlinarith)

lemma factorial_mul_exp_pow_le_1 (q : ℕ) (hq : q ≤ 1) {η : ℝ} (hη : 0 ≤ η) :
    (q.factorial : ℝ) * Real.exp η ^ q ≤ Real.exp η := by
  interval_cases q
  · simpa using Real.one_le_exp hη
  · simp

variable {k : Type} [Field k] (v : AbsoluteValue k ℝ) {s r : ℕ} (b : Fin s → k)
  (u : Fin r → Fin s → k)

lemma determinant_valuation_bound_1 (n : ℕ) :
    1 ≤ ⨆ (q : Fin (n + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)),
      v (Matrix.of fun i j => arithmetic_function_family_of_intertwining b (u (σ.1 i)) (σ.2 j)).det := by
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)))
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove
    ((fun i => i.elim0, fun i => i.elim0) : (Fin 0 → Fin r) × (Fin 0 → Fin s × Fin s)))
  simp

lemma minor_bound_of_entry_bound (a : Fin r) (π : Fin s × Fin s) :
    v (arithmetic_function_family_of_intertwining b (u a) π) ≤ ⨆ (q : Fin (1 + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)),
      v (Matrix.of fun i j => arithmetic_function_family_of_intertwining b (u (σ.1 i)) (σ.2 j)).det := by
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove (⟨1, by norm_num⟩ : Fin (1 + 1)))
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove
    ((fun _ => a, fun _ => π) : (Fin 1 → Fin r) × (Fin 1 → Fin s × Fin s)))
  simp [Matrix.det_unique]

lemma sup_minors_le (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ q : ℕ, q ≤ n → ∀ σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s),
      v (Matrix.of fun i j => arithmetic_function_family_of_intertwining b (u (σ.1 i)) (σ.2 j)).det ≤ B) :
    (⨆ (q : Fin (n + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)),
      v (Matrix.of fun i j => arithmetic_function_family_of_intertwining b (u (σ.1 i)) (σ.2 j)).det) ≤ B :=
  Real.iSup_le (fun q => Real.iSup_le (fun σ => h q (Nat.lt_succ_iff.mp q.isLt) σ) hB) hB

lemma valuation_le_of_differential_comparison (n : ℕ) {B : ℝ}
    (h : ∀ q : ℕ, q ≤ n → ∀ σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s),
      v (Matrix.of fun i j => arithmetic_function_family_of_intertwining b (u (σ.1 i)) (σ.2 j)).det ≤ Real.exp B) :
    coordinate_pow_mem_of_homogeneous_system v b u n ≤ B := by
  unfold coordinate_pow_mem_of_homogeneous_system
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (determinant_valuation_bound_1 v b u n))]
  exact sup_minors_le v b u n (Real.exp_pos B).le h

end rank_one_absolute_value_normalization

theorem absolute_value_normalization_holds : rank_one_absolute_value_normalization := by
  intro v s r b u
  refine ⟨fun η hη hS => ?_, fun η hη hS => ?_, fun wed_100 p hp h_loc_24376 => ?_⟩
  · refine rank_one_absolute_value_normalization.valuation_le_of_differential_comparison v b u r fun q hq σ => ?_
    calc v (Matrix.of fun i j => arithmetic_function_family_of_intertwining b (u (σ.1 i)) (σ.2 j)).det
        ≤ (Fintype.card (Fin q)).factorial • Real.exp η ^ Fintype.card (Fin q) :=
          Matrix.det_le fun i j => (hS (σ.1 i)).2 (σ.2 j)
      _ = (q.factorial : ℝ) * Real.exp η ^ q := by simp [nsmul_eq_mul]
      _ ≤ Real.exp (r * (r + η)) := rank_one_absolute_value_normalization.factorial_mul_exp_pow_le q r hq hη
  · refine rank_one_absolute_value_normalization.valuation_le_of_differential_comparison v b u 1 fun q hq σ => ?_
    calc v (Matrix.of fun i j => arithmetic_function_family_of_intertwining b (u (σ.1 i)) (σ.2 j)).det
        ≤ (Fintype.card (Fin q)).factorial • Real.exp η ^ Fintype.card (Fin q) :=
          Matrix.det_le fun i j => hS (σ.1 i) (σ.2 j)
      _ = (q.factorial : ℝ) * Real.exp η ^ q := by simp [nsmul_eq_mul]
      _ ≤ Real.exp η := rank_one_absolute_value_normalization.factorial_mul_exp_pow_le_1 q hq hη
  · obtain ⟨ρ, c, hρ, hc, hN⟩ := h_loc_24376.rank
    have hp1 : v (p : base_field) ≤ 1 :=
      IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) wed_100
    refine ⟨?_, fun a π => ?_⟩
    · have h1 := rank_one_absolute_value_normalization.determinant_valuation_bound_1 v b u 1
      refine rank_one_absolute_value_normalization.valuation_le_of_differential_comparison v b u r fun q hq σ => ?_
      rw [coordinate_pow_mem_of_homogeneous_system, Real.exp_log (lt_of_lt_of_le one_pos h1)]
      have hM : (Matrix.of fun i j => arithmetic_function_family_of_intertwining b (u (σ.1 i)) (σ.2 j)) = Matrix.of fun i j =>
          (arithmetic_function_family_of_intertwining b (u (σ.1 i)) (σ.2 j) - c (σ.2 j) * ρ (σ.1 i)) + ρ (σ.1 i) * c (σ.2 j) := by
        ext i j; simp only [Matrix.of_apply]; ring
      rw [hM]
      refine rank_one_absolute_value_normalization.abs_det_rank_one_update_le v wed_100 _ _ _ h1 (fun i j => hN _ _) fun i j => ?_
      have he := rank_one_absolute_value_normalization.minor_bound_of_entry_bound v b u (σ.1 i) (σ.2 j)
      have hd := hN (σ.1 i) (σ.2 j)
      have hsum : ρ (σ.1 i) * c (σ.2 j) = arithmetic_function_family_of_intertwining b (u (σ.1 i)) (σ.2 j) +
          -(arithmetic_function_family_of_intertwining b (u (σ.1 i)) (σ.2 j) - c (σ.2 j) * ρ (σ.1 i)) := by ring
      rw [hsum]
      refine (wed_100 _ _).trans (sup_le he ?_)
      rw [AbsoluteValue.map_neg]
      exact hd.trans h1
    · have hsum : (p : base_field) * arithmetic_function_family_of_intertwining b (u a) π = c π * ((p : base_field) * ρ a) +
          (p : base_field) * (arithmetic_function_family_of_intertwining b (u a) π - c π * ρ a) := by ring
      rw [hsum]
      refine (wed_100 _ _).trans (sup_le ?_ ?_)
      · rw [map_mul]
        exact (mul_le_mul (hc π) (hρ a) (v.nonneg _) zero_le_one).trans_eq (one_mul 1)
      · rw [map_mul]
        exact (mul_le_mul hp1 (hN a π) (v.nonneg _) zero_le_one).trans_eq (one_mul 1)

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
