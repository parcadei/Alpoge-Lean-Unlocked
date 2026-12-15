module
public import P.PolynomialCutoff_M19553

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix RealPolynomialCoordinates

private def principal_submatrix_2 {g : ℕ} (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) :
    Matrix (Fin g) (Fin g) ℝ :=
  Matrix.of fun j k ↦ Y j.succ k.succ - Y 0 j.succ * Y 0 k.succ / Y 0 0

private theorem schur_complement_quadratic_form {g : ℕ}
    (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) (x : Fin g → ℝ) :
    x ⬝ᵥ principal_submatrix_2 Y *ᵥ x = ∑ i, x i * ∑ j, Y i.succ j.succ * x j -
      (∑ j, Y 0 j.succ * x j) ^ 2 / Y 0 0 := by
  simp only [dotProduct, mulVec, principal_submatrix_2, of_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
  congr 1
  rw [sq, Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem quadratic_form_cons_complete_square_1 {g : ℕ} {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}
    (hY : Yᵀ = Y) (h0 : Y 0 0 ≠ 0) (t : ℝ) (x : Fin g → ℝ) :
    (Fin.cons t x : Fin (g + 1) → ℝ) ⬝ᵥ Y *ᵥ (Fin.cons t x : Fin (g + 1) → ℝ) =
      Y 0 0 * (t + (∑ j, Y 0 j.succ * x j) / Y 0 0) ^ 2 + x ⬝ᵥ principal_submatrix_2 Y *ᵥ x := by
  have hs : ∀ j : Fin g, Y j.succ 0 = Y 0 j.succ := fun j ↦ by
    simpa [transpose_apply] using congrFun (congrFun hY 0) j.succ
  rw [schur_complement_quadratic_form]
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hs, mul_add,
    Finset.sum_add_distrib]
  have e : ∑ i, x i * (Y 0 i.succ * t) = t * ∑ j, Y 0 j.succ * x j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e]
  field_simp
  ring

private theorem det_eq_pivot_mul_det_schur {g : ℕ}
    {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (hY : Yᵀ = Y) (h0 : Y 0 0 ≠ 0) :
    Y.det = Y 0 0 * (principal_submatrix_2 Y).det := by
  have hs : ∀ j : Fin g, Y j.succ 0 = Y 0 j.succ := fun j ↦ by
    simpa [transpose_apply] using congrFun (congrFun hY 0) j.succ
  set L : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ :=
    1 - Matrix.of fun i j ↦ if j = 0 ∧ i ≠ 0 then Y i 0 / Y 0 0 else 0 with hL
  have h_le_7039 : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hji : i < j := hij
    have hj : j ≠ 0 := fun h ↦ by simp [h] at hji
    simp [hL, hj, one_apply, hji.ne]
  have h_loc_13903 : L.det = 1 := by
    rw [det_of_isLowerTriangular L h_le_7039]
    exact Finset.prod_eq_one fun i _ ↦ by simp [hL]
  have h_loc_10063 : ∀ i k, (L * Y) i k = Y i k - if i ≠ 0 then Y i 0 / Y 0 0 * Y 0 k else 0 := by
    intro i k
    rw [hL, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, mul_apply]
    congr 1
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi]
  have h1 : (L * Y).det = Y.det := by rw [det_mul, h_loc_13903, one_mul]
  rw [← h1, det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin g, (L * Y) i.succ 0 = 0 := fun i ↦ by
    rw [h_loc_10063]; simp [hs]; field_simp; ring
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, Fin.succAbove_zero]
  congr 1
  · simp [h_loc_10063]
  · congr 1
    ext j k
    simp [h_loc_10063, principal_submatrix_2, hs]
    ring

private theorem pos_def_schur_complement {g : ℕ} {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}
    (hY : Y.PosDef) : (principal_submatrix_2 Y).PosDef := by
  have hT : Yᵀ = Y := by
    have := hY.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hs : ∀ j : Fin g, Y j.succ 0 = Y 0 j.succ := fun j ↦ by
    simpa [transpose_apply] using congrFun (congrFun hT 0) j.succ
  have h0 : 0 < Y 0 0 := hY.diag_pos
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext j k
    simp only [transpose_apply, principal_submatrix_2, of_apply]
    rw [show Y k.succ j.succ = Y j.succ k.succ by
      simpa [transpose_apply] using congrFun (congrFun hT j.succ) k.succ]
    ring
  · have wed_100 : (Fin.cons (-(∑ j, Y 0 j.succ * x j) / Y 0 0) x : Fin (g + 1) → ℝ) ≠ 0 := by
      intro h
      apply hx
      funext j
      simpa using congrFun h j.succ
    have hp := hY.dotProduct_mulVec_pos wed_100
    rw [star_trivial, quadratic_form_cons_complete_square_1 hT h0.ne'] at hp
    rw [star_trivial]
    have : -(∑ j, Y 0 j.succ * x j) / Y 0 0 + (∑ j, Y 0 j.succ * x j) / Y 0 0 = 0 := by ring
    simpa [this] using hp

private def bordered_integer_matrix {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ :=
  Matrix.of (Fin.cons (Fin.cons 1 r) fun i ↦ Fin.cons 0 (W i))

private theorem det_upper_border {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    (bordered_integer_matrix r W).det = W.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp only [bordered_integer_matrix, of_apply, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  congr 1

private theorem upper_border_first_column {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    (fun i ↦ (bordered_integer_matrix r W i 0 : ℝ)) = Fin.cons 1 0 := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [bordered_integer_matrix]

private theorem upper_border_succ_column {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ)
    (j : Fin g) :
    (fun i ↦ (bordered_integer_matrix r W i j.succ : ℝ)) = Fin.cons (r j : ℝ) (fun i ↦ (W i j : ℝ)) := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [bordered_integer_matrix]

private theorem exists_minimal_integral_transform {g : ℕ} {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}
    (hY : Y.PosDef) : ∃ U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit U.det ∧
      ∀ V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit V.det → ∀ k,
        integral_matrix_transform_1 Y U 0 0 ≤ integral_matrix_transform_1 Y V k k := by
  classical
  obtain ⟨K, hK⟩ := integer_coordinates_bounded_of_quadratic_bound hY (Y 0 0)
  let f : (Fin (g + 1) → ℤ) → ℝ := fun v ↦ (fun i ↦ (v i : ℝ)) ⬝ᵥ Y *ᵥ (fun i ↦ (v i : ℝ))
  have hcol : ∀ (V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) k,
      integral_matrix_transform_1 Y V k k = f (fun i ↦ V i k) := fun V k ↦ integral_matrix_transform_apply Y V k k
  let T : Set (Fin (g + 1) → ℤ) :=
    {v | (∃ V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit V.det ∧ ∃ k, (fun i ↦ V i k) = v) ∧
      f v ≤ Y 0 0}
  have hT : T.Finite := (Set.finite_Icc (fun _ ↦ -K) (fun _ ↦ K)).subset fun v wed_100 ↦
    ⟨fun i ↦ neg_le_of_abs_le (hK v wed_100.2 i), fun i ↦ le_of_abs_le (hK v wed_100.2 i)⟩
  have h1 : integral_matrix_transform_1 Y 1 0 0 = Y 0 0 := by simp [integral_matrix_transform_1]
  have eva_108 : hT.toFinset.Nonempty := ⟨fun i ↦ (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) i 0, by
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨1, by simp, 0, rfl⟩, by rw [← hcol, h1]⟩⟩
  obtain ⟨v₀, hv₀, stable_subspace_of_commuting_span⟩ := hT.toFinset.exists_min_image f eva_108
  rw [Set.Finite.mem_toFinset] at hv₀
  obtain ⟨⟨V₀, h_ne_zero_1096, k₀, rfl⟩, hle⟩ := hv₀
  refine ⟨V₀.submatrix id (Equiv.swap 0 k₀), ?_, fun V hV k ↦ ?_⟩
  · rw [det_permute']
    refine IsUnit.mul ?_ h_ne_zero_1096
    simp
  · have h0 : integral_matrix_transform_1 Y (V₀.submatrix id (Equiv.swap 0 k₀)) 0 0 = f (fun i ↦ V₀ i k₀) := by
      rw [integral_transform_submatrix, submatrix_apply, Equiv.swap_apply_left, hcol]
    rw [h0, hcol]
    by_cases wed_100 : f (fun i ↦ V i k) ≤ Y 0 0
    · exact stable_subspace_of_commuting_span _ ((Set.Finite.mem_toFinset hT).2 ⟨⟨V, hV, k, rfl⟩, wed_100⟩)
    · exact hle.trans (le_of_not_ge wed_100)

private theorem exists_bounded_integral_transform_1 {g : ℕ} {C : ℝ}
    (hA : ∀ S : Matrix (Fin g) (Fin g) ℝ, S.PosDef →
      ∃ W : Matrix (Fin g) (Fin g) ℤ, IsUnit W.det ∧ ∏ i, integral_matrix_transform_1 S W i i ≤ C * S.det)
    {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit U.det ∧
      ∏ i, integral_matrix_transform_1 Y U i i ≤ (4 / 3) ^ g * C * Y.det := by
  classical
  obtain ⟨U₁, hU₁, stable_subspace_of_commuting_span⟩ := exists_minimal_integral_transform hY
  set Y₁ := integral_matrix_transform_1 Y U₁ with h_arg_13702
  have h_loc_480 : Y₁.PosDef := pos_def_integral_transform hY hU₁
  have hsymm : Y₁ᵀ = Y₁ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact h_loc_480.isHermitian.eq
  set a := Y₁ 0 0 with h_arg_1638
  have ha : 0 < a := h_loc_480.diag_pos
  set S := principal_submatrix_2 Y₁ with h_loc_17124
  have hS : S.PosDef := pos_def_schur_complement h_loc_480
  obtain ⟨W, hW, height_bound_prod⟩ := hA S hS
  set β : Fin g → ℝ := fun j ↦ (∑ k, Y₁ 0 k.succ * (W k j : ℝ)) / a with hβ
  set r : Fin g → ℤ := fun j ↦ -round (β j) with hr
  set V := bordered_integer_matrix r W with h_arg_13208
  have hV : IsUnit V.det := by rw [h_arg_13208, det_upper_border]; exact hW
  have hUV : IsUnit (U₁ * V).det := by rw [det_mul]; exact hU₁.mul hV
  have h_loc_3952 : integral_matrix_transform_1 Y (U₁ * V) = integral_matrix_transform_1 Y₁ V := integral_transform_mul Y U₁ V
  have h0 : integral_matrix_transform_1 Y₁ V 0 0 = a := by
    rw [integral_matrix_transform_apply, upper_border_first_column, quadratic_form_cons_complete_square_1 hsymm ha.ne']
    simp [h_arg_1638]
  have hsucc : ∀ j, integral_matrix_transform_1 Y₁ V j.succ j.succ = a * ((r j : ℝ) + β j) ^ 2 + integral_matrix_transform_1 S W j j := by
    intro j
    rw [integral_matrix_transform_apply, upper_border_succ_column, quadratic_form_cons_complete_square_1 hsymm ha.ne',
      integral_matrix_transform_apply]
  have hq : ∀ j, ((r j : ℝ) + β j) ^ 2 ≤ 1 / 4 := by
    intro j
    have h := abs_sub_round (β j)
    have h' : |(r j : ℝ) + β j| ≤ 1 / 2 := by
      rw [hr]; push_cast; rw [neg_add_eq_sub]; exact h
    nlinarith [abs_nonneg ((r j : ℝ) + β j), sq_abs ((r j : ℝ) + β j)]
  have hs : ∀ j, 0 < integral_matrix_transform_1 S W j j := fun j ↦ (pos_def_integral_transform hS hW).diag_pos
  have hdiag : ∀ j, integral_matrix_transform_1 Y₁ V j.succ j.succ ≤ 4 / 3 * integral_matrix_transform_1 S W j j := by
    intro j
    have hm := stable_subspace_of_commuting_span (U₁ * V) hUV j.succ
    rw [h_loc_3952, hsucc] at hm
    rw [hsucc]
    nlinarith [hq j, hs j]
  have h_loc_23080 : ∀ j : Fin g, 0 ≤ integral_matrix_transform_1 Y₁ V j.succ j.succ := by
    intro j; rw [hsucc]; nlinarith [hs j, sq_nonneg ((r j : ℝ) + β j)]
  refine ⟨U₁ * V, hUV, ?_⟩
  rw [h_loc_3952, Fin.prod_univ_succ, h0]
  have h_loc_8953 : Y.det = a * S.det := by
    rw [← det_integral_transform_of_unit_1 Y hU₁, ← h_arg_13702, det_eq_pivot_mul_det_schur hsymm ha.ne']
  have hle : ∏ j : Fin g, integral_matrix_transform_1 Y₁ V j.succ j.succ ≤ (4 / 3) ^ g * (C * S.det) := by
    calc ∏ j : Fin g, integral_matrix_transform_1 Y₁ V j.succ j.succ
        ≤ ∏ j : Fin g, (4 / 3 * integral_matrix_transform_1 S W j j) :=
          Finset.prod_le_prod₀ (fun j _ ↦ h_loc_23080 j) (fun j _ ↦ hdiag j)
      _ = (4 / 3) ^ g * ∏ j : Fin g, integral_matrix_transform_1 S W j j := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (4 / 3) ^ g * (C * S.det) := by gcongr
  rw [h_loc_8953]
  calc a * ∏ j : Fin g, integral_matrix_transform_1 Y₁ V j.succ j.succ ≤ a * ((4 / 3) ^ g * (C * S.det)) := by
        gcongr
    _ = (4 / 3) ^ g * C * (a * S.det) := by ring


private theorem triangular_number_succ (g : ℕ) :
    (g + 1) * (g + 1 - 1) / 2 = g + g * (g - 1) / 2 := by
  rw [Nat.add_sub_cancel]
  cases g with
  | zero => rfl
  | succ k =>
    rw [Nat.add_sub_cancel, show (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
      Nat.add_mul_div_left _ _ two_pos]
    omega

private theorem siegel_bound_succ (g : ℕ) :
    genus_bound_constant (g + 1) = (4 / 3) ^ g * genus_bound_constant g := by
  rw [genus_bound_constant, genus_bound_constant, triangular_number_succ, pow_add]

theorem matrix_polynomial_criterion_2 : genus_bound_constant_polynomial_bound := by
  intro g
  refine ⟨by unfold genus_bound_constant; positivity, ?_⟩
  induction g with
  | zero => exact fun Y _ ↦ ⟨1, by simp, by simp [genus_bound_constant]⟩
  | succ g ih =>
    intro Y hY
    rw [siegel_bound_succ]
    exact exists_bounded_integral_transform_1 ih hY

end w_arith.AbelianHeights_1

