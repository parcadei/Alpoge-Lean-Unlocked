module
public import P.BoundedAdjointLattice_M95141

@[expose] public section

namespace Corollaries_1

open Matrix Finset

private noncomputable def ternary_quadratic_eval {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ) : ℝ :=
  x ⬝ᵥ B *ᵥ x

private def int_vector_to_real {k : ℕ} (v : Fin k → ℤ) : Fin k → ℝ := fun i => (v i : ℝ)

private def real_square_matrix_norm_bound {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ) : Prop :=
  ∀ v : Fin k → ℤ, v ≠ 0 → μ ≤ ternary_quadratic_eval B (int_vector_to_real v)

private lemma sum_eq_quadratic_eval {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℤ) :
    ∑ i, ∑ j, B i j * (v i : ℝ) * (v j : ℝ) = ternary_quadratic_eval B (int_vector_to_real v) := by
  simp only [ternary_quadratic_eval, dotProduct, mulVec, int_vector_to_real, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma quadratic_eval_congruence {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (U : Matrix (Fin k) (Fin k) ℤ) (w : Fin k → ℤ) :
    ternary_quadratic_eval (U.map (Int.castRingHom ℝ) * B * (U.map (Int.castRingHom ℝ))ᵀ) (int_vector_to_real w) =
      ternary_quadratic_eval B (int_vector_to_real (Uᵀ *ᵥ w)) := by
  have hw : int_vector_to_real (Uᵀ *ᵥ w) = (U.map (Int.castRingHom ℝ))ᵀ *ᵥ int_vector_to_real w := by
    funext i
    rw [show int_vector_to_real w = ⇑(Int.castRingHom ℝ) ∘ w from rfl]
    simpa [int_vector_to_real, transpose_map] using RingHom.map_mulVec (Int.castRingHom ℝ) Uᵀ w i
  rw [hw, ternary_quadratic_eval, ternary_quadratic_eval, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]

private lemma matrix_mul_smul_sum_1 {k : ℕ} (V U : Matrix (Fin k) (Fin k) ℤ) (l : Fin k) :
    (V * U) l = Uᵀ *ᵥ V l := by
  funext m
  simp only [mul_apply, mulVec, dotProduct, transpose_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private lemma unimodular_transpose_mul_vec_ne_zero {k : ℕ} (U : GL (Fin k) ℤ) {w : Fin k → ℤ} (hw : w ≠ 0) :
    (U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ w ≠ 0 := by
  intro h
  apply hw
  have h1 : ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ
      ((U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ w) = w := by
    rw [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      transpose_one, one_mulVec]
  rw [← h1, h, mulVec_zero]

private lemma transpose_mul_vec_inv_transpose {k : ℕ} (U : GL (Fin k) ℤ) (v : Fin k → ℤ) :
    (U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ
      (((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ v) = v := by
  rw [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    transpose_one, one_mulVec]

private lemma unimodular_det_mul_self {k : ℕ} (U : GL (Fin k) ℤ) :
    ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) * ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) = 1 := by
  have h : IsUnit (U : Matrix (Fin k) (Fin k) ℤ).det :=
    (isUnit_iff_isUnit_det _).mp U.isUnit
  rcases Int.isUnit_iff.mp h with h | h <;> simp [h]

private noncomputable def unimodular_transform_1 {k : ℕ} (U : GL (Fin k) ℤ) (B : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℝ) * B *
    ((U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℝ))ᵀ

private lemma quadratic_eval_change_basis {k : ℕ} (U : GL (Fin k) ℤ) (B : Matrix (Fin k) (Fin k) ℝ)
    (w : Fin k → ℤ) :
    ternary_quadratic_eval (unimodular_transform_1 U B) (int_vector_to_real w) =
      ternary_quadratic_eval B (int_vector_to_real ((U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ w)) :=
  quadratic_eval_congruence B U w

private lemma unimodular_transform_invariants {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} {μ : ℝ} (U : GL (Fin k) ℤ)
    (hB : B.IsSymm) (hμ : real_square_matrix_norm_bound B μ) :
    (unimodular_transform_1 U B).IsSymm ∧ (unimodular_transform_1 U B).det = B.det ∧ real_square_matrix_norm_bound (unimodular_transform_1 U B) μ := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [unimodular_transform_1, IsSymm, transpose_mul, transpose_transpose, hB.eq, Matrix.mul_assoc]
  · have hd : ((U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℝ)).det =
        ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) := (RingHom.map_det _ _).symm
    simp only [unimodular_transform_1, det_mul, det_transpose, hd]
    linear_combination B.det * unimodular_det_mul_self U
  · intro w hw
    rw [quadratic_eval_change_basis]
    exact hμ _ (unimodular_transpose_mul_vec_ne_zero U hw)

private def truncated_column {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin n → ℝ :=
  fun j => B 0 j.succ

private noncomputable def principal_submatrix_1 {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => B i.succ j.succ - B 0 i.succ * B 0 j.succ / B 0 0

private lemma int_vector_to_real_cons {n : ℕ} (x : ℤ) (y : Fin n → ℤ) :
    int_vector_to_real (Fin.cons x y : Fin (n + 1) → ℤ) = Fin.cons (x : ℝ) (int_vector_to_real y) := by
  funext i
  cases i using Fin.cases <;> rfl

private lemma quadratic_form_complete_square_2 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hB : B.IsSymm)
    (h0 : B 0 0 ≠ 0) (x : ℝ) (y : Fin n → ℝ) :
    ternary_quadratic_eval B (Fin.cons x y) =
      B 0 0 * (x + truncated_column B ⬝ᵥ y / B 0 0) ^ 2 + ternary_quadratic_eval (principal_submatrix_1 B) y := by
  have hsym : ∀ i : Fin n, B i.succ 0 = B 0 i.succ := fun i => hB.apply 0 i.succ
  have key : ternary_quadratic_eval (principal_submatrix_1 B) y =
      ∑ i, y i * ∑ j, B i.succ j.succ * y j - (truncated_column B ⬝ᵥ y) ^ 2 / B 0 0 := by
    have hsq : (truncated_column B ⬝ᵥ y) ^ 2 / B 0 0 =
        ∑ i, y i * ∑ j, B 0 i.succ * B 0 j.succ / B 0 0 * y j := by
      rw [sq, dotProduct, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [truncated_column]; ring
    rw [hsq, ← Finset.sum_sub_distrib, ternary_quadratic_eval, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    simp only [mulVec, dotProduct, principal_submatrix_1, of_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e1 : ternary_quadratic_eval B (Fin.cons x y) = B 0 0 * x ^ 2 + 2 * x * (truncated_column B ⬝ᵥ y) +
      ∑ i, y i * ∑ j, B i.succ j.succ * y j := by
    simp only [ternary_quadratic_eval, dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      hsym, mul_add, Finset.sum_add_distrib, truncated_column]
    have h3 : ∑ i, y i * (B 0 i.succ * x) = x * ∑ i, B 0 i.succ * y i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3]
    ring
  rw [e1, key]
  field_simp
  ring

private lemma det_eq_pivot_mul_schur_det_1 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hB : B.IsSymm) (h0 : B 0 0 ≠ 0) : B.det = B 0 0 * (principal_submatrix_1 B).det := by
  let c : Fin (n + 1) → ℝ := Fin.cons 0 fun i => -(B i.succ 0 / B 0 0)
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => B i j + c i * B 0 j
  have hA : A.det = B.det := det_eq_of_forall_row_eq_smul_add_const c 0 rfl fun i j => rfl
  rw [← hA, det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin n, A i.succ 0 = 0 := fun i => by
    simp only [A, c, of_apply, Fin.cons_succ]
    field_simp
    ring
  have hs : A.submatrix Fin.succ Fin.succ = principal_submatrix_1 B := by
    ext i j
    simp only [A, c, principal_submatrix_1, submatrix_apply, of_apply, Fin.cons_succ, hB.apply 0 i.succ]
    ring
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero, hs,
    Fin.val_zero, pow_zero, one_mul, A, c, of_apply, Fin.cons_zero]

private lemma is_symm_reduced_matrix {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hB : B.IsSymm) : (principal_submatrix_1 B).IsSymm := by
  ext i j
  simp only [principal_submatrix_1, transpose_apply, of_apply, hB.apply i.succ j.succ]
  ring

private lemma round_neg_add_sq_le (t : ℝ) : ((round (-t) : ℝ) + t) ^ 2 ≤ 1 / 4 := by
  have h2 := abs_sub_round (-t)
  rw [← abs_neg] at h2
  have h4 : |(round (-t) : ℝ) + t| ≤ 1 / 2 := by
    convert h2 using 2
    ring
  rw [← sq_abs]
  nlinarith [abs_nonneg ((round (-t) : ℝ) + t)]

private lemma reduced_matrix_lower_bound {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : ℝ}
    (hB : B.IsSymm) (h0 : 0 < B 0 0) (hμ : real_square_matrix_norm_bound B μ) :
    real_square_matrix_norm_bound (principal_submatrix_1 B) (μ - B 0 0 / 4) := by
  intro y hy
  have wed_100 : (Fin.cons (round (-(truncated_column B ⬝ᵥ int_vector_to_real y / B 0 0))) y : Fin (n + 1) → ℤ) ≠ 0 := by
    intro h
    apply hy
    funext i
    simpa using congrFun h i.succ
  have h1 := hμ _ wed_100
  rw [int_vector_to_real_cons, quadratic_form_complete_square_2 hB h0.ne'] at h1
  have h2 := round_neg_add_sq_le (truncated_column B ⬝ᵥ int_vector_to_real y / B 0 0)
  nlinarith

private lemma quadratic_eval_first_basis {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ternary_quadratic_eval B (int_vector_to_real (Fin.cons 1 0 : Fin (n + 1) → ℤ)) = B 0 0 := by
  simp [ternary_quadratic_eval, dotProduct, mulVec, Fin.sum_univ_succ, int_vector_to_real]

private lemma exists_smul_unimodular_first_row {n : ℕ} (v : Fin (n + 1) → ℤ) (wed_100 : v ≠ 0) :
    ∃ (U : GL (Fin (n + 1)) ℤ) (g : ℤ), v = g • (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0 := by
  classical
  obtain ⟨r, bM, bN, f, a, snf⟩ :=
    (Submodule.span ℤ {v}).smithNormalForm (Pi.basisFun ℤ (Fin (n + 1)))
  have hr : r ≤ 1 := by
    have h1 := Module.finrank_eq_card_basis bN
    have h2 := finrank_span_le_card (R := ℤ) ({v} : Set (Fin (n + 1) → ℤ))
    simp only [Fintype.card_fin, Set.toFinset_singleton, Finset.card_singleton] at h1 h2
    omega
  have h_le_8635 : v ∈ Submodule.span ℤ {v} := Submodule.subset_span rfl
  have hsum := congrArg Subtype.val (bN.sum_repr ⟨v, h_le_8635⟩)
  obtain _ | _ | r := r
  · simp at hsum
    exact absurd hsum.symm wed_100
  · rw [Fin.sum_univ_one, Submodule.coe_smul, snf, smul_smul] at hsum
    let bM' := bM.reindex (Equiv.swap 0 (f 0))
    let T := (Pi.basisFun ℤ (Fin (n + 1))).toMatrix bM'
    have hT : IsUnit T := by
      let _ := (Pi.basisFun ℤ (Fin (n + 1))).invertibleToMatrix bM'
      exact isUnit_of_invertible T
    have h_loc_10696 : IsUnit Tᵀ := by
      rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
      exact hT
    refine ⟨h_loc_10696.unit, bN.repr ⟨v, h_le_8635⟩ 0 * a 0, hsum.symm.trans ?_⟩
    congr 1
    funext j
    simp [IsUnit.unit_spec, T, bM', Module.Basis.toMatrix_apply]
  · omega

private lemma transpose_mul_vec_first_basis {n : ℕ} (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    Uᵀ *ᵥ (Fin.cons 1 0 : Fin (n + 1) → ℤ) = U 0 := by
  funext j
  simp [mulVec, dotProduct, Fin.sum_univ_succ]

private lemma first_basis_vector_ne_zero {n : ℕ} : (Fin.cons 1 0 : Fin (n + 1) → ℤ) ≠ 0 := fun h => by
  simpa using congrFun h 0

private lemma quadratic_eval_smul {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (g : ℤ) (w : Fin k → ℤ) :
    ternary_quadratic_eval B (int_vector_to_real (g • w)) = (g : ℝ) ^ 2 * ternary_quadratic_eval B (int_vector_to_real w) := by
  have : int_vector_to_real (g • w) = (g : ℝ) • int_vector_to_real w := by
    funext i
    simp [int_vector_to_real]
  rw [this, ternary_quadratic_eval, mulVec_smul, smul_dotProduct, dotProduct_smul, ternary_quadratic_eval]
  simp only [smul_eq_mul]
  ring

private lemma exists_unimodular_reduction_2 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : ℝ}
    (hB : B.IsSymm) (hμ0 : 0 < μ) (hμ : real_square_matrix_norm_bound B μ) (v : Fin (n + 1) → ℤ) (wed_100 : v ≠ 0) :
    ∃ U : GL (Fin (n + 1)) ℤ, (unimodular_transform_1 U B).IsSymm ∧ (unimodular_transform_1 U B).det = B.det ∧
      real_square_matrix_norm_bound (unimodular_transform_1 U B) μ ∧ unimodular_transform_1 U B 0 0 ≤ ternary_quadratic_eval B (int_vector_to_real v) := by
  obtain ⟨U, g, hg⟩ := exists_smul_unimodular_first_row v wed_100
  obtain ⟨h1, h2, h3⟩ := unimodular_transform_invariants U hB hμ
  refine ⟨U, h1, h2, h3, ?_⟩
  have h_loc_10578 : (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0 ≠ 0 := by
    intro h
    apply wed_100
    rw [hg, h, smul_zero]
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply wed_100
    rw [hg, zero_smul]
  have h_loc_15793 : unimodular_transform_1 U B 0 0 =
      ternary_quadratic_eval B (int_vector_to_real ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0)) := by
    rw [← quadratic_eval_first_basis (unimodular_transform_1 U B), quadratic_eval_change_basis, transpose_mul_vec_first_basis]
  have hpos := hμ _ h_loc_10578
  have hg1 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := by
    have h : (1 : ℝ) ≤ |(g : ℝ)| := by exact_mod_cast Int.one_le_abs hg0
    nlinarith [sq_abs (g : ℝ)]
  rw [h_loc_15793, hg, quadratic_eval_smul]
  nlinarith

private lemma finite_quadratic_sublevel : ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ), B.IsSymm →
    0 < μ → real_square_matrix_norm_bound B μ → ∀ c : ℝ, {v : Fin k → ℤ | ternary_quadratic_eval B (int_vector_to_real v) ≤ c}.Finite
  | 0, _, _, _, _, _, _ => Set.toFinite _
  | n + 1, B, μ, hB, hμ0, hμ, c => by
    let S := {q : ℝ | ∃ v : Fin (n + 1) → ℤ, v ≠ 0 ∧ ternary_quadratic_eval B (int_vector_to_real v) = q}
    have h_loc_22759 : S.Nonempty := ⟨_, Fin.cons 1 0, first_basis_vector_ne_zero, rfl⟩
    have h_loc_3799 : BddBelow S := ⟨μ, by rintro q ⟨v, wed_100, rfl⟩; exact hμ v wed_100⟩
    have hinf : μ ≤ sInf S := le_csInf h_loc_22759 (by rintro q ⟨v, wed_100, rfl⟩; exact hμ v wed_100)
    have stable_subspace_of_commuting_span : real_square_matrix_norm_bound B (sInf S) := fun v wed_100 => csInf_le h_loc_3799 ⟨v, wed_100, rfl⟩
    obtain ⟨q, ⟨v, wed_100, rfl⟩, hq⟩ :=
      exists_lt_of_csInf_lt h_loc_22759 (show sInf S < 4 / 3 * sInf S by linarith)
    obtain ⟨U, h1, h2, h3, h4⟩ := exists_unimodular_reduction_2 hB (by linarith) stable_subspace_of_commuting_span v wed_100
    have hm1 : sInf S ≤ unimodular_transform_1 U B 0 0 := by
      have := h3 _ first_basis_vector_ne_zero
      rwa [quadratic_eval_first_basis] at this
    have hm0 : 0 < unimodular_transform_1 U B 0 0 := by linarith
    have hS := reduced_matrix_lower_bound h1 hm0 h3
    have hY := finite_quadratic_sublevel n _ _ (is_symm_reduced_matrix h1) (by linarith) hS c
    have hfin : {w : Fin (n + 1) → ℤ | ternary_quadratic_eval (unimodular_transform_1 U B) (int_vector_to_real w) ≤ c}.Finite := by
      refine (hY.biUnion fun y _ => (Set.finite_Icc
        (-⌈|truncated_column (unimodular_transform_1 U B) ⬝ᵥ int_vector_to_real y / unimodular_transform_1 U B 0 0| + |c| / unimodular_transform_1 U B 0 0 + 1⌉)
        ⌈|truncated_column (unimodular_transform_1 U B) ⬝ᵥ int_vector_to_real y / unimodular_transform_1 U B 0 0| + |c| / unimodular_transform_1 U B 0 0 + 1⌉).image
          fun x : ℤ => (Fin.cons x y : Fin (n + 1) → ℤ)).subset ?_
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw
      rw [← Fin.cons_self_tail w, int_vector_to_real_cons, quadratic_form_complete_square_2 h1 hm0.ne'] at hw
      generalize ht : truncated_column (unimodular_transform_1 U B) ⬝ᵥ int_vector_to_real (Fin.tail w) / unimodular_transform_1 U B 0 0 = t at hw
      have tan_101 : 0 ≤ ternary_quadratic_eval (principal_submatrix_1 (unimodular_transform_1 U B)) (int_vector_to_real (Fin.tail w)) := by
        by_cases h0 : Fin.tail w = 0
        · have : int_vector_to_real (Fin.tail w) = 0 := by funext i; simp [int_vector_to_real, h0]
          simp [this, ternary_quadratic_eval]
        · linarith [hS _ h0]
      have hsq : 0 ≤ unimodular_transform_1 U B 0 0 * ((w 0 : ℝ) + t) ^ 2 := by positivity
      refine Set.mem_biUnion (x := Fin.tail w) (by simp only [Set.mem_ofPred_eq]; linarith)
        ⟨w 0, ?_, Fin.cons_self_tail w⟩
      rw [ht]
      have hc : 0 ≤ |c| / unimodular_transform_1 U B 0 0 := div_nonneg (abs_nonneg c) hm0.le
      have hx : ((w 0 : ℝ) + t) ^ 2 ≤ |c| / unimodular_transform_1 U B 0 0 := by
        rw [le_div_iff₀ hm0]
        nlinarith [le_abs_self c]
      have hx2 : |(w 0 : ℝ) + t| ≤ |c| / unimodular_transform_1 U B 0 0 + 1 := by
        rcases le_or_gt (|(w 0 : ℝ) + t|) 1 with h | h
        · linarith
        · nlinarith [sq_abs ((w 0 : ℝ) + t)]
      have hx3 : |(w 0 : ℝ)| ≤ |t| + |c| / unimodular_transform_1 U B 0 0 + 1 := by
        have := abs_sub ((w 0 : ℝ) + t) t
        rw [add_sub_cancel_right] at this
        linarith
      have h_le_4468 : ((|w 0| : ℤ) : ℝ) ≤ ((⌈|t| + |c| / unimodular_transform_1 U B 0 0 + 1⌉ : ℤ) : ℝ) := by
        rw [Int.cast_abs]
        exact hx3.trans (Int.le_ceil _)
      exact abs_le.mp (by exact_mod_cast h_le_4468)
    refine (hfin.image fun w => (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ᵀ *ᵥ w).subset ?_
    intro v wed_100
    refine ⟨((U⁻¹ : GL (Fin (n + 1)) ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ᵀ *ᵥ v, ?_,
      transpose_mul_vec_inv_transpose U v⟩
    simp only [Set.mem_ofPred_eq, quadratic_eval_change_basis, transpose_mul_vec_inv_transpose]
    exact wed_100

private lemma exists_integral_quadratic_vector {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : ℝ}
    (hB : B.IsSymm) (hμ0 : 0 < μ) (hμ : real_square_matrix_norm_bound B μ) :
    ∃ v : Fin (n + 1) → ℤ, v ≠ 0 ∧ real_square_matrix_norm_bound B (ternary_quadratic_eval B (int_vector_to_real v)) := by
  let e : Fin (n + 1) → ℤ := Fin.cons 1 0
  let s := {v : Fin (n + 1) → ℤ | v ≠ 0 ∧ ternary_quadratic_eval B (int_vector_to_real v) ≤ ternary_quadratic_eval B (int_vector_to_real e)}
  have hs : s.Finite := (finite_quadratic_sublevel _ B μ hB hμ0 hμ (ternary_quadratic_eval B (int_vector_to_real e))).subset
    fun v wed_100 => wed_100.2
  obtain ⟨v, wed_100, stable_subspace_of_commuting_span⟩ := Set.exists_min_image s (fun v => ternary_quadratic_eval B (int_vector_to_real v)) hs
    ⟨e, first_basis_vector_ne_zero, le_rfl⟩
  refine ⟨v, wed_100.1, fun w hw => ?_⟩
  by_cases h : ternary_quadratic_eval B (int_vector_to_real w) ≤ ternary_quadratic_eval B (int_vector_to_real e)
  · exact stable_subspace_of_commuting_span w ⟨hw, h⟩
  · linarith [wed_100.2]

private lemma triangular_succ (n : ℕ) : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
  rw [Nat.add_sub_cancel]
  rcases n with _ | p
  · rfl
  · rw [show (p + 1 + 1) * (p + 1) = (p + 1) * (p + 1 - 1) + 2 * (p + 1) by
      rw [Nat.add_sub_cancel]; ring, Nat.add_mul_div_left _ _ two_pos]

private lemma exists_basis_product_le_det : ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ), B.IsSymm →
    0 < μ → real_square_matrix_norm_bound B μ → ∃ U : GL (Fin k) ℤ,
      ∏ l, ternary_quadratic_eval B (int_vector_to_real ((U : Matrix (Fin k) (Fin k) ℤ) l)) ≤
        (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * B.det
  | 0, B, _, _, _, _ => ⟨1, by simp⟩
  | n + 1, B, μ, hB, hμ0, hμ => by
    obtain ⟨v, wed_100, h_arg_8611⟩ := exists_integral_quadratic_vector hB hμ0 hμ
    have h_lt_791 : 0 < ternary_quadratic_eval B (int_vector_to_real v) := lt_of_lt_of_le hμ0 (hμ v wed_100)
    obtain ⟨U, h1, h2, h3, h4⟩ := exists_unimodular_reduction_2 hB h_lt_791 h_arg_8611 v wed_100
    have hm : real_square_matrix_norm_bound (unimodular_transform_1 U B) (unimodular_transform_1 U B 0 0) := fun w hw => le_trans h4 (h3 w hw)
    have hm0 : 0 < unimodular_transform_1 U B 0 0 := by
      have := h3 _ first_basis_vector_ne_zero
      rw [quadratic_eval_first_basis] at this
      linarith
    have hS := reduced_matrix_lower_bound h1 hm0 hm
    obtain ⟨V, hV⟩ := exists_basis_product_le_det n (principal_submatrix_1 (unimodular_transform_1 U B)) _ (is_symm_reduced_matrix h1)
      (by linarith) hS
    let x : Fin n → ℤ := fun l =>
      round (-(truncated_column (unimodular_transform_1 U B) ⬝ᵥ int_vector_to_real ((V : Matrix (Fin n) (Fin n) ℤ) l) /
        unimodular_transform_1 U B 0 0))
    let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of
      (Fin.cons (Fin.cons 1 0) fun l => Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l))
    have h_loc_10340 : IsUnit (V : Matrix (Fin n) (Fin n) ℤ).det := (isUnit_iff_isUnit_det _).mp V.isUnit
    have hVl : ∀ l, (V : Matrix (Fin n) (Fin n) ℤ) l ≠ 0 := fun l h => by
      rw [det_eq_zero_of_row_eq_zero l fun j => congrFun h j] at h_loc_10340
      exact not_isUnit_zero h_loc_10340
    have h_loc_11904 : W.det = (V : Matrix (Fin n) (Fin n) ℤ).det := by
      rw [det_succ_row_zero, Fin.sum_univ_succ]
      simp [W, submatrix]
      rfl
    have hW : IsUnit W := by
      rw [isUnit_iff_isUnit_det, h_loc_11904]
      exact h_loc_10340
    refine ⟨hW.unit * U, ?_⟩
    have height_bihomogeneous_le : ∀ l, ternary_quadratic_eval B (int_vector_to_real (((hW.unit * U : GL (Fin (n + 1)) ℤ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) l)) = ternary_quadratic_eval (unimodular_transform_1 U B) (int_vector_to_real (W l)) := by
      intro l
      rw [Units.val_mul, IsUnit.unit_spec, matrix_mul_smul_sum_1, quadratic_eval_change_basis]
    simp only [height_bihomogeneous_le]
    rw [Fin.prod_univ_succ]
    have h_ne_zero_699 : W 0 = Fin.cons 1 0 := rfl
    have hWs : ∀ l, W l.succ = Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l) := fun l => rfl
    simp only [h_ne_zero_699, hWs, quadratic_eval_first_basis]
    have hfac : ∀ l ∈ Finset.univ, ternary_quadratic_eval (unimodular_transform_1 U B)
        (int_vector_to_real (Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l))) ≤
        4 / 3 * ternary_quadratic_eval (principal_submatrix_1 (unimodular_transform_1 U B))
          (int_vector_to_real ((V : Matrix (Fin n) (Fin n) ℤ) l)) := by
      intro l _
      have hq := hS _ (hVl l)
      rw [int_vector_to_real_cons, quadratic_form_complete_square_2 h1 hm0.ne']
      have hr := round_neg_add_sq_le
        (truncated_column (unimodular_transform_1 U B) ⬝ᵥ int_vector_to_real ((V : Matrix (Fin n) (Fin n) ℤ) l) / unimodular_transform_1 U B 0 0)
      nlinarith
    have hnn : ∀ l ∈ Finset.univ, 0 ≤ ternary_quadratic_eval (unimodular_transform_1 U B)
        (int_vector_to_real (Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l))) := by
      intro l _
      refine hm0.le.trans (hm _ fun h => hVl l ?_)
      funext j
      simpa using congrFun h j.succ
    have height_bound_prod := Finset.prod_le_prod₀ hnn hfac
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at height_bound_prod
    rw [triangular_succ, pow_add, ← h2, det_eq_pivot_mul_schur_det_1 h1 hm0.ne']
    calc unimodular_transform_1 U B 0 0 * ∏ l, ternary_quadratic_eval (unimodular_transform_1 U B)
          (int_vector_to_real (Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l)))
        ≤ unimodular_transform_1 U B 0 0 * ((4 / 3) ^ n * ∏ l, ternary_quadratic_eval (principal_submatrix_1 (unimodular_transform_1 U B))
          (int_vector_to_real ((V : Matrix (Fin n) (Fin n) ℤ) l))) :=
          mul_le_mul_of_nonneg_left height_bound_prod hm0.le
      _ ≤ unimodular_transform_1 U B 0 0 * ((4 / 3) ^ n * ((4 / 3 : ℝ) ^ (n * (n - 1) / 2) *
          (principal_submatrix_1 (unimodular_transform_1 U B)).det)) := by gcongr
      _ = (4 / 3 : ℝ) ^ (n * (n - 1) / 2) * (4 / 3) ^ n *
          (unimodular_transform_1 U B 0 0 * (principal_submatrix_1 (unimodular_transform_1 U B)).det) := by ring

theorem finite_matrix_norm_bound : elliptic_l_series_condition_1 := by
  intro k B μ hB hμ0 hμ
  have stable_subspace_of_commuting_span : real_square_matrix_norm_bound B μ := fun v wed_100 => by
    rw [← sum_eq_quadratic_eval]
    exact hμ v wed_100
  obtain ⟨U, hU⟩ := exists_basis_product_le_det k B μ hB hμ0 stable_subspace_of_commuting_span
  refine ⟨U, ?_⟩
  simpa only [sum_eq_quadratic_eval] using hU

end Corollaries_1
