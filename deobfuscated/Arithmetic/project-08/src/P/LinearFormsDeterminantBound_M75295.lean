module

public import P.SpecializedRootHeightBound_M59607

@[expose] public section

namespace Corollaries_1

open Matrix

private def cofactor_relation_vector {α : Type} [CommRing α] {R : ℕ} {ι : Type} [DecidableEq ι]
    (A : Matrix (Fin R) ι α) {m : ℕ} (f : Fin m → Fin R) (g : Fin (m + 1) → ι) : ι → α :=
  fun x => ∑ t : Fin (m + 1),
    if g t = x then (-1) ^ (t : ℕ) * (A.submatrix f (g ∘ t.succAbove)).det else 0

private theorem mul_vec_cofactor_eq_minor {α : Type} [CommRing α] {R : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (A : Matrix (Fin R) ι α) {m : ℕ} (f : Fin m → Fin R)
    (g : Fin (m + 1) → ι) (i : Fin R) :
    (A *ᵥ cofactor_relation_vector A f g) i = (A.submatrix (Fin.cons i f : Fin (m + 1) → Fin R) g).det := by
  rw [Matrix.det_succ_row_zero]
  simp only [mulVec, dotProduct, cofactor_relation_vector, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hc : (Fin.cons i f : Fin (m + 1) → Fin R) ∘ Fin.succ = f :=
    funext fun u => Fin.cons_succ _ _ _
  rw [Matrix.submatrix_submatrix, hc]
  simp only [Matrix.submatrix_apply, Fin.cons_zero]
  ring

private theorem matrix_coefficient_cons {α : Type} [CommRing α] {R : ℕ} {ι : Type} [DecidableEq ι]
    (A : Matrix (Fin R) ι α) {m : ℕ} (f : Fin m → Fin R) (g : Fin m → ι) (k x : ι)
    (hx : x ∉ Set.range g) :
    cofactor_relation_vector A f (Fin.cons k g : Fin (m + 1) → ι) x =
      if k = x then (A.submatrix f g).det else 0 := by
  have eva_108 : ∀ u : Fin m, ¬ g u = x := fun u h => hx ⟨u, h⟩
  have hc : (Fin.cons k g : Fin (m + 1) → ι) ∘ Fin.succ = g :=
    funext fun u => Fin.cons_succ _ _ _
  simp only [cofactor_relation_vector, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, eva_108, ite_false,
    Finset.sum_const_zero, add_zero, Fin.succAbove_zero, hc, Fin.val_zero, pow_zero, one_mul]

private theorem cast_submatrix_det {R : ℕ} {ι : Type} (A : Matrix (Fin R) ι ℤ) {m : ℕ}
    (f : Fin m → Fin R) (g : Fin m → ι) :
    ((A.submatrix f g).det : ℚ) = ((A.map (Int.cast : ℤ → ℚ)).submatrix f g).det := by
  rw [Int.cast_det, Matrix.submatrix_map]

private theorem matrix_coefficient_cast_rat {R : ℕ} {ι : Type} [DecidableEq ι] (A : Matrix (Fin R) ι ℤ)
    {m : ℕ} (f : Fin m → Fin R) (g : Fin (m + 1) → ι) :
    (fun x => ((cofactor_relation_vector A f g x : ℤ) : ℚ)) = cofactor_relation_vector (A.map (Int.cast : ℤ → ℚ)) f g := by
  funext x
  simp only [cofactor_relation_vector, Int.cast_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, cast_submatrix_det]
  · exact Int.cast_zero

private theorem factorial_succ_le_pow (n : ℕ) : (n + 1).factorial ≤ (n + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (by omega) _))

private theorem linear_forms_determinant_bound {m : ℕ} (N : Matrix (Fin m) (Fin m) ℤ) (H : ℝ)
    (hN : ∀ i j, |(N i j : ℝ)| ≤ H) : |(N.det : ℝ)| ≤ m.factorial * H ^ m := by
  have h := Matrix.det_le (A := N.map (Int.cast : ℤ → ℝ)) (abv := AbsoluteValue.abs) (x := H)
    (fun i j => by simpa using hN i j)
  rw [Fintype.card_fin, nsmul_eq_mul] at h
  rw [Int.cast_det]
  simpa using h

private theorem matrix_coefficient_abs_bound {R : ℕ} {ι : Type} [DecidableEq ι] (A : Matrix (Fin R) ι ℤ)
    (H : ℝ) (hH : 1 ≤ H) (hA : ∀ i k, |(A i k : ℝ)| ≤ H) {m : ℕ} (hm : m ≤ R)
    (f : Fin m → Fin R) (g : Fin (m + 1) → ι) (x : ι) :
    |((cofactor_relation_vector A f g x : ℤ) : ℝ)| ≤ ((R + 1) * H) ^ R := by
  have h_loc_5629 : ∀ t : Fin (m + 1), |(((if g t = x then
      (-1) ^ (t : ℕ) * (A.submatrix f (g ∘ t.succAbove)).det else 0 : ℤ)) : ℝ)| ≤
        m.factorial * H ^ m := by
    intro t
    split_ifs
    · rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul]
      exact linear_forms_determinant_bound _ H fun i j => hA _ _
    · rw [Int.cast_zero, abs_zero]
      positivity
  have hfac : ((m + 1).factorial : ℝ) ≤ ((R : ℝ) + 1) ^ R := by
    have h2 : (m + 1) ^ m ≤ (R + 1) ^ R :=
      (Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right (by omega) hm)
    exact_mod_cast (factorial_succ_le_pow m).trans h2
  simp only [cofactor_relation_vector, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun t _ => h_loc_5629 t).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, ← mul_assoc]
  have h_loc_2017 : ((m + 1 : ℕ) : ℝ) * m.factorial = ((m + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [h_loc_2017]
  exact mul_le_mul hfac (pow_le_pow_right₀ hH hm) (by positivity) (by positivity)

theorem matrix_submodule_property : number_field_local_condition_2 := by
  intro R ι _ _ A H hH hA
  classical
  set local_transform_compatibility := A.map (Int.cast : ℤ → ℚ) with h_le_5948
  refine ⟨(Finset.univ.image fun p : Σ m : Fin (R + 1), (Fin m → Fin R) × (Fin (m + 1) → ι) =>
      cofactor_relation_vector A p.2.1 p.2.2).filter (fun v => A *ᵥ v = 0), ?_, ?_⟩
  · intro v wed_100
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at wed_100
    obtain ⟨⟨⟨⟨m, hm⟩, f, g⟩, rfl⟩, height_cons_one_le_sum⟩ := wed_100
    exact ⟨height_cons_one_le_sum, fun k => matrix_coefficient_abs_bound A H hH hA (by omega) f g k⟩
  · intro b hb
    have hle_118 : ∀ m, (∃ (f : Fin m → Fin R) (g : Fin m → ι), (local_transform_compatibility.submatrix f g).det ≠ 0) →
        m ≤ R := by
      rintro m ⟨f, g, h⟩
      have hf : Function.Injective f := by
        intro a c hac
        by_contra eva_108
        exact h (Matrix.det_zero_of_row_eq eva_108 (by funext j; simp [hac]))
      simpa using Fintype.card_le_of_injective f hf
    obtain ⟨r, ⟨f, g, hδ⟩, hmax⟩ : ∃ r, (∃ (f : Fin r → Fin R) (g : Fin r → ι),
        (local_transform_compatibility.submatrix f g).det ≠ 0) ∧
        ∀ (f : Fin (r + 1) → Fin R) (g : Fin (r + 1) → ι), (local_transform_compatibility.submatrix f g).det = 0 := by
      by_contra hcon
      push Not at hcon
      have szp_100 : ∀ m, ∃ (f : Fin m → Fin R) (g : Fin m → ι), (local_transform_compatibility.submatrix f g).det ≠ 0 := by
        intro m
        induction m with
        | zero => exact ⟨Fin.elim0, Fin.elim0, by simp⟩
        | succ n ih => exact hcon n ih
      have := hle_118 (R + 1) (szp_100 (R + 1))
      omega
    have hr : r ≤ R := hle_118 r ⟨f, g, hδ⟩
    have hg : Function.Injective g := by
      intro a c hac
      by_contra eva_108
      exact hδ (Matrix.det_zero_of_column_eq eva_108 fun i => by simp [hac])
    set δ := (local_transform_compatibility.submatrix f g).det with h_arg_13908
    set w : ι → ι → ℚ := fun k => cofactor_relation_vector local_transform_compatibility f (Fin.cons k g : Fin (r + 1) → ι) with hw
    have h_loc_13160 : ∀ k, local_transform_compatibility *ᵥ w k = 0 := by
      intro k
      funext i
      rw [hw, mul_vec_cofactor_eq_minor, Pi.zero_apply]
      exact hmax _ _
    have hws : ∀ k, w k ∈ (fun v : ι → ℤ => fun k => (v k : ℚ)) ''
        ((((Finset.univ.image fun p : Σ m : Fin (R + 1), (Fin m → Fin R) × (Fin (m + 1) → ι) =>
          cofactor_relation_vector A p.2.1 p.2.2).filter (fun v => A *ᵥ v = 0)) : Finset (ι → ℤ)) :
            Set (ι → ℤ)) := by
      intro k
      refine ⟨cofactor_relation_vector A f (Fin.cons k g : Fin (r + 1) → ι), ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_image.mpr ⟨⟨⟨r, by omega⟩, f, Fin.cons k g⟩, Finset.mem_univ _, rfl⟩,
          ?_⟩
        funext i
        rw [mul_vec_cofactor_eq_minor, Pi.zero_apply]
        exact Int.cast_eq_zero.mp ((cast_submatrix_det A _ _).trans (hmax _ _))
      · exact matrix_coefficient_cast_rat A f _
    set d : ι → ℚ := δ • b - ∑ k, b k • w k with hd
    have h_loc_17632 : local_transform_compatibility *ᵥ d = 0 := by
      rw [hd, Matrix.mulVec_sub, Matrix.mulVec_smul, hb, smul_zero, Matrix.mulVec_sum, zero_sub,
        neg_eq_zero]
      exact Finset.sum_eq_zero fun k _ => by rw [Matrix.mulVec_smul, h_loc_13160, smul_zero]
    have h_loc_1483 : ∀ x, x ∉ Set.range g → d x = 0 := by
      intro x hx
      simp only [hd, hw, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        matrix_coefficient_cons _ _ _ _ _ hx, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      ring
    have con_105 : d ∘ g = 0 := by
      apply Matrix.eq_zero_of_mulVec_eq_zero hδ
      funext i
      have h1 := congrFun h_loc_17632 (f i)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1 ⊢
      rw [← h1]
      have is_unit_of_matrix_base_change := Finset.sum_map Finset.univ ⟨g, hg⟩ (fun x => local_transform_compatibility (f i) x * d x)
      simp only [Function.Embedding.coeFn_mk] at is_unit_of_matrix_base_change
      simp only [Matrix.submatrix_apply, Function.comp_apply]
      rw [← is_unit_of_matrix_base_change]
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      rw [h_loc_1483 x ?_, mul_zero]
      rintro ⟨u, rfl⟩
      exact hx (Finset.mem_map_of_mem _ (Finset.mem_univ u))
    have has_matrix_derivative_at_ratio : d = 0 := by
      funext x
      by_cases hx : x ∈ Set.range g
      · obtain ⟨u, rfl⟩ := hx
        exact congrFun con_105 u
      · exact h_loc_1483 x hx
    have hsum : δ • b = ∑ k, b k • w k := by
      rw [hd] at has_matrix_derivative_at_ratio
      exact sub_eq_zero.mp has_matrix_derivative_at_ratio
    have hb' : b = δ⁻¹ • ∑ k, b k • w k := by
      rw [← hsum, smul_smul, inv_mul_cancel₀ hδ, one_smul]
    rw [hb']
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (hws k)))

end Corollaries_1
