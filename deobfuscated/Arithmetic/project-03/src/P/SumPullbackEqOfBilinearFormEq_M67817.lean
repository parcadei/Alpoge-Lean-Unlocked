module
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

namespace w_arith.number_field_absolute_value_condition_33.MatrixAbsoluteValue

open Matrix Finset
open scoped Nat

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]

def exists_countable_compatible_extension (S : Finset C) {α : Type} [Zero α] (y : S → α) : C → α :=
  fun c => if h : c ∈ S then y ⟨c, h⟩ else 0

omit [Fintype C] in
theorem extend_apply_coe_1 (S : Finset C) {α : Type} [Zero α] (y : S → α) (c : S) : exists_countable_compatible_extension S y c = y c := by
  simp [exists_countable_compatible_extension]

omit [Fintype C] in
theorem extend_by_zero_of_not_mem (S : Finset C) {α : Type} [Zero α] (y : S → α) {c : C} (hc : c ∉ S) :
    exists_countable_compatible_extension S y c = 0 := by
  simp [exists_countable_compatible_extension, hc]

def restrict_columns {α : Type} (M : Matrix R C α) (S : Finset C) : Matrix R S α := M.submatrix id Subtype.val

omit [Fintype R] in
theorem mul_vec_extend_by_zero_1 {α : Type} [CommRing α] (M : Matrix R C α) (S : Finset C) (y : S → α) :
    M *ᵥ exists_countable_compatible_extension S y = restrict_columns M S *ᵥ y := by
  funext r
  simp only [mulVec, dotProduct, restrict_columns, submatrix_apply, id]
  calc ∑ c, M r c * exists_countable_compatible_extension S y c = ∑ c ∈ S, M r c * exists_countable_compatible_extension S y c :=
        (Finset.sum_subset (Finset.subset_univ S) fun c _ hc => by
          simp [extend_by_zero_of_not_mem S y hc]).symm
    _ = ∑ c : S, M r c * exists_countable_compatible_extension S y c := (Finset.sum_coe_sort S _).symm
    _ = ∑ c : S, M r c * y c := by simp [extend_apply_coe_1]

def Indep (M : Matrix R C ℤ) (S : Finset C) : Prop :=
  ∀ a : C → ℤ, (∀ c ∉ S, a c = 0) → M *ᵥ a = 0 → a = 0

omit [Fintype R] in
theorem exists_infinite_stable_vanishing_ideal (M : Matrix R C ℤ) : ∃ S, Indep M S ∧ ∀ j ∉ S, ¬ Indep M (insert j S) := by
  classical
  have eva_108 : ((Finset.univ : Finset (Finset C)).filter (Indep M)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha _ => funext fun c => ha c
        (Finset.notMem_empty c)⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ Finset.card eva_108
  refine ⟨S, (Finset.mem_filter.mp hS).2, fun j hj hind => ?_⟩
  have := hmax (insert j S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩)
  rw [Finset.card_insert_of_notMem hj] at this
  omega

omit [Fintype R] in
theorem exists_integral_polynomial_relation {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S) {j : C}
    (hj : ¬ Indep M (insert j S)) :
    ∃ e : ℤ, e ≠ 0 ∧ ∃ w : S → ℤ, e • (M *ᵥ Pi.single j 1) = restrict_columns M S *ᵥ w := by
  simp only [Indep, not_forall] at hj
  obtain ⟨a, ha, h_lt_686, eva_108⟩ := hj
  set a' := Function.update a j 0 with h_arg_2625
  have ha' : ∀ c ∉ S, a' c = 0 := by
    intro c hc
    by_cases hcj : c = j
    · subst hcj; simp [a']
    · simp only [a', Function.update_of_ne hcj]
      exact ha c (by simp [hcj, hc])
  have hsplit : a = a j • Pi.single j 1 + a' := by
    funext c
    by_cases hcj : c = j
    · subst hcj; simp [a']
    · simp [a', hcj]
  refine ⟨a j, fun h0 => eva_108 ?_, fun c => -a' c, ?_⟩
  · rw [hsplit, h0, zero_smul, zero_add] at h_lt_686 ⊢
    exact hS a' ha' h_lt_686
  · have ring_hom_ext_of_surjective_mod : exists_countable_compatible_extension S (fun c : S => -a' c) = -a' := by
      funext c
      by_cases hc : c ∈ S
      · simp [exists_countable_compatible_extension, hc]
      · simp [exists_countable_compatible_extension, hc, ha' c hc]
    rw [← mul_vec_extend_by_zero_1, ring_hom_ext_of_surjective_mod, mulVec_neg, eq_neg_iff_add_eq_zero, ← mulVec_smul, ← mulVec_add, ←
        hsplit, h_lt_686]

omit [Fintype R] [Fintype C] in
theorem theta_extension_single (S : Finset C) {j : C} (hj : j ∈ S) :
    exists_countable_compatible_extension S (Pi.single (⟨j, hj⟩ : S) (1 : ℤ)) = Pi.single j 1 := by
  funext c
  by_cases hc : c ∈ S
  · by_cases hcj : c = j
    · subst hcj; simp [exists_countable_compatible_extension, hc]
    · simp [exists_countable_compatible_extension, hc, hcj, Subtype.ext_iff]
  · have hcj : c ≠ j := fun h => hc (h ▸ hj)
    simp [exists_countable_compatible_extension, hc, hcj]

omit [Fintype R] in
theorem exists_column_multiple {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S)
    (hmax : ∀ j ∉ S, ¬ Indep M (insert j S)) (j : C) :
    ∃ e : ℤ, e ≠ 0 ∧ ∃ w : S → ℤ, e • (M *ᵥ Pi.single j 1) = restrict_columns M S *ᵥ w := by
  by_cases hj : j ∈ S
  · refine ⟨1, one_ne_zero, Pi.single ⟨j, hj⟩ 1, ?_⟩
    rw [one_smul, ← mul_vec_extend_by_zero_1, theta_extension_single S hj]
  · exact exists_integral_polynomial_relation hS (hmax j hj)

def sum_100 (M : Matrix R C ℤ) (S : Finset C) : Matrix S S ℤ := (restrict_columns M S)ᵀ * restrict_columns M S

theorem gram_det_ne_zero {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S) : (sum_100 M S).det ≠ 0 :=
    by
  classical
  intro h0
  obtain ⟨y, hy, h_loc_11452⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hy
  have h_loc_15097 : restrict_columns M S *ᵥ y = 0 := by
    have h2 : (restrict_columns M S *ᵥ y) ⬝ᵥ (restrict_columns M S *ᵥ y) = 0 := by
      calc (restrict_columns M S *ᵥ y) ⬝ᵥ (restrict_columns M S *ᵥ y) = y ⬝ᵥ ((restrict_columns M S)ᵀ *ᵥ (restrict_columns M S *ᵥ y)) := by
            rw [dotProduct_mulVec y (restrict_columns M S)ᵀ, vecMul_transpose]
        _ = y ⬝ᵥ (sum_100 M S *ᵥ y) := by rw [sum_100, mulVec_mulVec]
        _ = 0 := by rw [h_loc_11452, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp h2
  have h3 := hS (exists_countable_compatible_extension S y) (fun c hc => extend_by_zero_of_not_mem S y hc)
    (by rw [mul_vec_extend_by_zero_1]; exact h_loc_15097)
  funext c
  simpa [extend_apply_coe_1] using congrFun h3 c

def kernel_embedding_estimate (M : Matrix R C ℤ) (S : Finset C) (j : C) : C → ℤ :=
  (sum_100 M S).det • Pi.single j 1 -
    exists_countable_compatible_extension S ((sum_100 M S).adjugate *ᵥ ((restrict_columns M S)ᵀ *ᵥ (M *ᵥ Pi.single j 1)))

theorem mul_vec_kernel_embedding {M : Matrix R C ℤ} {S : Finset C} {j : C} {e : ℤ} (he : e ≠ 0) {w : S → ℤ}
    (hw : e • (M *ᵥ Pi.single j 1) = restrict_columns M S *ᵥ w) : M *ᵥ kernel_embedding_estimate M S j = 0 := by
  have h : e • (M *ᵥ kernel_embedding_estimate M S j) = 0 := by
    calc e • (M *ᵥ kernel_embedding_estimate M S j)
        = (sum_100 M S).det • (e • (M *ᵥ Pi.single j 1)) - restrict_columns M S *ᵥ ((sum_100 M S).adjugate *ᵥ
            ((restrict_columns M S)ᵀ *ᵥ (e • (M *ᵥ Pi.single j 1)))) := by
          simp only [kernel_embedding_estimate, mulVec_sub, mulVec_smul, mul_vec_extend_by_zero_1, smul_sub]
          rw [smul_comm]
      _ = (sum_100 M S).det • (restrict_columns M S *ᵥ w) - restrict_columns M S *ᵥ (((sum_100 M S).adjugate * sum_100 M S) *ᵥ
          w) := by
          rw [hw, sum_100, mulVec_mulVec w (restrict_columns M S)ᵀ (restrict_columns M S),
            mulVec_mulVec w ((restrict_columns M S)ᵀ * restrict_columns M S).adjugate ((restrict_columns M S)ᵀ * restrict_columns M S)]
      _ = 0 := by rw [adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, sub_self]
  exact (smul_eq_zero.mp h).resolve_left he

theorem exists_kernel_relation {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S)
    (hmax : ∀ j ∉ S, ¬ Indep M (insert j S)) (Λ : Type) [CommRing Λ]
    (hd : IsUnit (((sum_100 M S).det : ℤ) : Λ)) (x : C → Λ) (hx : M.map (Int.castRingHom Λ) *ᵥ x = 0) :
    ∃ a : C → Λ, x = ∑ j, a j • fun c => (kernel_embedding_estimate M S j c : Λ) := by
  classical
  set f := Int.castRingHom Λ
  set d := (sum_100 M S).det
  set b : C → Λ := fun j => if j ∈ S then 0 else x j
  set y : C → Λ := (d : Λ) • x - ∑ j, b j • fun c => (kernel_embedding_estimate M S j c : Λ) with h_arg_2900
  have hoff : ∀ c ∉ S, y c = 0 := by
    intro c hc
    have h_loc_16502 : ∀ j, (kernel_embedding_estimate M S j c : Λ) = if j = c then (d : Λ) else 0 := by
      intro j
      simp only [kernel_embedding_estimate, Pi.sub_apply, Pi.smul_apply, extend_by_zero_of_not_mem _ _ hc, sub_zero,
          smul_eq_mul,
        Pi.single_apply]
      by_cases hjc : j = c
      · subst hjc; simp [d]
      · simp [hjc, Ne.symm hjc]
    simp only [h_arg_2900, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, h_loc_16502, mul_ite,
        mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, b, hc, ite_false]
    ring
  have h_loc_24416 : M.map f *ᵥ y = 0 := by
    have wed_100 : ∀ j, M.map f *ᵥ (fun c => (kernel_embedding_estimate M S j c : Λ)) = 0 := by
      intro j
      funext r
      have := RingHom.map_mulVec f M (kernel_embedding_estimate M S j) r
      obtain ⟨e, he, w, hw⟩ := exists_column_multiple hS hmax j
      rw [mul_vec_kernel_embedding he hw] at this
      simpa [f, Function.comp_def] using this.symm
    rw [h_arg_2900, mulVec_sub, mulVec_smul, hx, smul_zero, mulVec_sum]
    simp [mulVec_smul, wed_100]
  have hyS : y = exists_countable_compatible_extension S (fun c : S => y c) := by
    funext c
    by_cases hc : c ∈ S
    · simp [exists_countable_compatible_extension, hc]
    · rw [hoff c hc, extend_by_zero_of_not_mem _ _ hc]
  have hP : restrict_columns (M.map f) S *ᵥ (fun c : S => y c) = 0 := by rw [← mul_vec_extend_by_zero_1, ← hyS, h_loc_24416]
  have hG : (sum_100 M S).map f = (restrict_columns (M.map f) S)ᵀ * restrict_columns (M.map f) S := by
    rw [sum_100, Matrix.map_mul, transpose_map]; rfl
  have dif_105 : ((sum_100 M S).map f).det = f d := by rw [RingHom.map_det]; rfl
  have hy0 : (fun c : S => y c) = 0 := by
    have h1 : ((sum_100 M S).map f).adjugate *ᵥ (((sum_100 M S).map f) *ᵥ (fun c : S => y c)) = 0 := by
      rw [hG, ← mulVec_mulVec, hP, mulVec_zero, mulVec_zero]
    rw [mulVec_mulVec, adjugate_mul, dif_105, smul_mulVec, one_mulVec] at h1
    have hfd : IsUnit (f d) := by simpa [f] using hd
    exact hfd.smul_eq_zero.mp h1
  have hy : y = 0 := by
    rw [hyS, hy0]
    funext c
    simp [exists_countable_compatible_extension]
  obtain ⟨u, hu⟩ := hd
  refine ⟨fun j => (↑u⁻¹ : Λ) * b j, ?_⟩
  have hxd : (d : Λ) • x = ∑ j, b j • fun c => (kernel_embedding_estimate M S j c : Λ) := by
    rw [← sub_eq_zero, ← h_arg_2900]; exact hy
  calc x = (↑u⁻¹ : Λ) • ((d : Λ) • x) := by rw [smul_smul, ← hu, Units.inv_mul, one_smul]
    _ = _ := by rw [hxd, Finset.smul_sum]; simp [smul_smul]

def bound (R C : Type) [Fintype R] [Fintype C] (H : ℤ) : ℤ :=
  ((Fintype.card C + 1)! : ℤ) * ((Fintype.card R : ℤ) * (H * H) + 1) ^ (Fintype.card C + 1)

omit [DecidableEq C] in
theorem absolute_weighted_sum_le {T : Type} [Fintype T] (f g : T → ℤ) {a b : ℤ} (hf : ∀ t, |f t| ≤ a)
    (hg : ∀ t, |g t| ≤ b) : |∑ t, f t * g t| ≤ Fintype.card T * (a * b) := by
  calc |∑ t, f t * g t| ≤ ∑ t, |f t * g t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : T, a * b := Finset.sum_le_sum fun t _ => by
        rw [abs_mul]; exact mul_le_mul (hf t) (hg t) (abs_nonneg _) ((abs_nonneg _).trans (hf t))
    _ = _ := by simp

theorem det_and_kernel_entry_bounds {M : Matrix R C ℤ} {H : ℤ} (hM : ∀ r c, |M r c| ≤ H) (S : Finset C) :
    |(sum_100 M S).det| ≤ bound R C H ∧ ∀ j c, |kernel_embedding_estimate M S j c| ≤ bound R C H := by
  classical
  set Y : ℤ := (Fintype.card R : ℤ) * (H * H) + 1 with hY
  have h_le_6454 : 1 ≤ Y := by
    have h1 := mul_self_nonneg H
    have h2 : (0 : ℤ) ≤ Fintype.card R := by positivity
    nlinarith
  have h_loc_3952 : ∀ i j, |sum_100 M S i j| ≤ Y := by
    intro i j
    have := absolute_weighted_sum_le (fun r => M r i) (fun r => M r j) (fun r => hM r i) (fun r => hM r j)
    simp only [sum_100, mul_apply, transpose_apply, restrict_columns, submatrix_apply, id]
    linarith
  set s := S.card with hs
  set A : ℤ := (s ! : ℤ) * Y ^ s with hA
  have h_ne_zero_861 : 0 ≤ A := by positivity
  have dif_105 : |(sum_100 M S).det| ≤ A := by
    have := det_le (abv := AbsoluteValue.abs) h_loc_3952
    simpa [A, nsmul_eq_mul] using this
  have hadj : ∀ i k, |(sum_100 M S).adjugate i k| ≤ A := by
    intro i k
    have he : ∀ a b, |(sum_100 M S).updateRow k (Pi.single i 1) a b| ≤ Y := by
      intro a b
      rw [updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs <;> simp <;> linarith
      · exact h_loc_3952 a b
    have := det_le (abv := AbsoluteValue.abs) he
    rw [adjugate_apply]
    simpa [A, nsmul_eq_mul] using this
  have hq : ∀ j (c : S), |((restrict_columns M S)ᵀ *ᵥ (M *ᵥ Pi.single j 1)) c| ≤ Y := by
    intro j c
    have := absolute_weighted_sum_le (fun r => M r c) (fun r => M r j) (fun r => hM r c) (fun r => hM r j)
    rw [mulVec_single_one]
    simp only [mulVec, dotProduct, transpose_apply, restrict_columns, submatrix_apply, id, Matrix.col_apply]
    linarith
  have hu : ∀ j (c : S),
      |((sum_100 M S).adjugate *ᵥ ((restrict_columns M S)ᵀ *ᵥ (M *ᵥ Pi.single j 1))) c| ≤ s * (A * Y) := by
    intro j c
    simpa [mulVec, dotProduct] using absolute_weighted_sum_le _ _ (fun k => hadj c k) (fun k => hq j k)
  have ring_hom_ext_of_surjective_mod : ∀ (y : S → ℤ) (c : C), (∀ k, |y k| ≤ s * (A * Y)) → |exists_countable_compatible_extension S y c| ≤ s * (A * Y) := by
    intro y c hy
    by_cases hc : c ∈ S
    · simpa [exists_countable_compatible_extension, hc] using hy ⟨c, hc⟩
    · rw [extend_by_zero_of_not_mem _ _ hc, abs_zero]; positivity
  have h_loc_16502 : ∀ j c, |kernel_embedding_estimate M S j c| ≤ A + s * (A * Y) := by
    intro j c
    simp only [kernel_embedding_estimate, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : |(sum_100 M S).det * (Pi.single j (1 : ℤ) : C → ℤ) c| ≤ A := by
      have h0 : |((Pi.single j (1 : ℤ) : C → ℤ) c)| ≤ 1 := by
        rw [Pi.single_apply]; split_ifs <;> simp
      rw [abs_mul]
      nlinarith [abs_nonneg ((sum_100 M S).det), abs_nonneg ((Pi.single j (1 : ℤ) : C → ℤ) c)]
    exact (abs_sub _ _).trans (add_le_add h1 (ring_hom_ext_of_surjective_mod _ c (hu j)))
  have hsn : s ≤ Fintype.card C := by
    rw [hs]; exact Finset.card_le_univ S
  have hlo_102 : A + s * (A * Y) ≤ bound R C H := by
    have h1 : A + s * (A * Y) ≤ ((s + 1)! : ℤ) * Y ^ (s + 1) := by
      have : ((s + 1)! : ℤ) * Y ^ (s + 1) = (s + 1) * (A * Y) := by
        rw [hA, Nat.factorial_succ, pow_succ]; push_cast; ring
      rw [this]
      nlinarith [mul_nonneg h_ne_zero_861 (sub_nonneg.mpr h_le_6454)]
    have h2 : ((s + 1)! : ℤ) * Y ^ (s + 1) ≤ bound R C H := by
      unfold bound
      rw [← hY]
      apply mul_le_mul
      · exact_mod_cast Nat.factorial_le (by omega)
      · exact pow_le_pow_right₀ h_le_6454 (by omega)
      · positivity
      · positivity
    linarith
  have hsA : 0 ≤ (s : ℤ) * (A * Y) := by positivity
  exact ⟨dif_105.trans (by linarith), fun j c => (h_loc_16502 j c).trans hlo_102⟩

omit [DecidableEq C] in
theorem exists_integral_kernel_generators (M : Matrix R C ℤ) {H : ℤ} (hM : ∀ r c, |M r c| ≤ H) :
    ∃ (d : ℤ) (v : C → C → ℤ), d ≠ 0 ∧ |d| ≤ bound R C H ∧ (∀ j c, |v j c| ≤ bound R C H) ∧
      (∀ j, M *ᵥ v j = 0) ∧ ∀ (Λ : Type) [CommRing Λ], IsUnit ((d : ℤ) : Λ) → ∀ x : C → Λ,
        M.map (Int.castRingHom Λ) *ᵥ x = 0 → ∃ a : C → Λ, x = ∑ j, a j • fun c => (v j c : Λ) := by
  classical
  obtain ⟨S, hS, hmax⟩ := exists_infinite_stable_vanishing_ideal M
  obtain ⟨hd, wed_100⟩ := det_and_kernel_entry_bounds hM S
  refine ⟨(sum_100 M S).det, kernel_embedding_estimate M S, gram_det_ne_zero hS, hd, wed_100, fun j => ?_,
    fun Λ _ hu x hx => exists_kernel_relation hS hmax Λ hu x hx⟩
  obtain ⟨e, he, w, hw⟩ := exists_column_multiple hS hmax j
  exact mul_vec_kernel_embedding he hw


end w_arith.number_field_absolute_value_condition_33.MatrixAbsoluteValue
