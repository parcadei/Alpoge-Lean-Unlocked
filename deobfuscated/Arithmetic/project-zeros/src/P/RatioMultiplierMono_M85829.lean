module
public import P.DifferentiableAtJacobianDet_M89238
public import P.PowUnit_M60539
public import P.BoundedFiltration_M26432

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.SubspaceMeasure
open int_102.Sub Fin_101
universe u

variable {K : Type} [Field K] {M : Fin_101.{u} K} {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

theorem subspace_measure_nonneg_1 (A : M.Sub ρ) : 0 ≤ eta_100 A := ENNReal.toReal_nonneg
theorem ratio_multiplier_mono {A B : M.Sub ρ} (h : A ≤ B) : eta_100 A ≤ eta_100 B := Con_101.val_mono h

theorem rel_map_le (t : Matrix ρ' ρ K) (A B : M.Sub ρ) :
    Con_101.rel (L := M.Sub ρ') (A.map t) (B.map t) ≤ Con_101.rel A B := by
  rw [← Fin_101.rel_to_real_eq_sub, ← Fin_101.rel_to_real_eq_sub]
  exact ENNReal.toReal_mono (Fin_101.rel_ne_top_of_generic_fiberwise _ _) (M.rel_map_le t A B)

theorem rank_map_le_difference (t : Matrix ρ' ρ K) {A B : M.Sub ρ} (h : B ≤ A) :
    eta_100 (M := M) (A.map t) - eta_100 (M := M) (B.map t) ≤ eta_100 A - eta_100 B := by
  have e := rel_map_le (M := M) t A B
  simp only [Con_101.rel, Fin_101.val_eq_ratio_multiplier, inf_eq_right.2 h, inf_eq_right.2 (int_102.Sub.map_monomial_1 t h)] at e
  exact e

theorem map_size_le (t : Matrix ρ' ρ K) (A : M.Sub ρ) : eta_100 (M := M) (A.map t) ≤ eta_100 A := Fin_101.map_size_le t A

theorem bounded_ratio_of_right_inverse [DecidableEq ρ] {t : Matrix ρ' ρ K} {s : Matrix ρ ρ' K} (h : s * t = 1) (A : M.Sub ρ) :
    eta_100 (M := M) (A.map t) = eta_100 A := by
  rw [Fin_101.weight_eq_map_add_inf_ker t A, int_102.Sub.map_bot_of_left_inverse h, inf_bot_eq, Fin_101.bottom_weight_eq_zero, add_zero]

section
omit [Fintype κ] [Fintype κ']
theorem column_subspace_le_matrix_subspace (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) (i : κ) :
    homogeneous_gradient_estimate (fun j => (v j i : K)) (U i) ≤ matrix_subspace v U :=
  le_iSup (fun i => int_102.Sub.homogeneous_gradient_estimate (fun j => (v j i : K)) (U i)) i

theorem matrix_subspace_le {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit} {S : M.Sub ρ}
    (h : ∀ i, homogeneous_gradient_estimate (fun j => (v j i : K)) (U i) ≤ S) : matrix_subspace v U ≤ S := iSup_le h

theorem monotone_matrix_subspace (v : Matrix ρ κ ℤ) : Monotone (matrix_subspace (M := M) v) := fun _ _ h =>
  matrix_subspace_le fun i => (int_102.Sub.gradient_estimate_mono _ (h i)).trans (column_subspace_le_matrix_subspace v _ i)

theorem integer_matrix_subspace (v : Matrix ρ κ ℤ) : matrix_subspace (M := M) v ⊥ = ⊥ :=
  le_bot_iff.1 (matrix_subspace_le fun _ => (int_102.Sub.map_bot_1 _).le)

theorem matrix_subspace_top_of_basis_columns [DecidableEq ρ] {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit}
    (h : ∀ j, ∃ i, U i = ⊤ ∧ ∀ j', v j' i = if j' = j then 1 else 0) : matrix_subspace v U = ⊤ := by
  choose f hf using h
  refine top_unique (le_trans (int_102.Sub.subobject_le_iff.2 fun x _ => ?_) (iSup_le fun j => column_subspace_le_matrix_subspace v U (f j)))
  rw [Fin_101.coe_finite_isup]
  have e : x = ∑ j, fun j' => ((v j' (f j) : ℤ) : K) • x j := by
    funext j'
    simp [Finset.sum_apply, hf]
  rw [e]
  exact Submodule.sum_mem_iSup fun j => int_102.Sub.mem_scalar_family_iff.2 ⟨x j, by rw [(hf j).1]; exact int_102.Sub.subfield_condition_top _, rfl⟩

theorem matrix_subspace_of_integer_condition [DecidableEq ρ] {v : Matrix ρ κ ℤ} (wed_100 : integer_matrix_condition_4 v) : matrix_subspace (M := M) v ⊤ = ⊤ :=
  matrix_subspace_top_of_basis_columns fun j => (wed_100 j).imp fun _ hi => ⟨rfl, hi⟩

theorem matrix_subspace_map_int (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    (matrix_subspace v U).map (cast_int_matrix K p) = matrix_subspace (p * v) U := by
  simp only [matrix_subspace, Fin_101.map_isup, int_102.Sub.gradient_map_eq_gradient_mul_vec]
  congr 1
  funext i
  congr 1
  funext j
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem matrix_subspace_sum_eq_sup (v : Matrix ρ κ ℤ) (v' : Matrix ρ κ' ℤ) (U : κ ⊕ κ' → M.Sub Unit) :
    matrix_subspace (Matrix.fromCols v v') U = matrix_subspace v (fun i => U (.inl i)) ⊔ matrix_subspace v' fun i => U (.inr i) := by
  simp only [matrix_subspace, iSup_sum, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]

theorem matrix_subspace_zero (U : κ → M.Sub Unit) : matrix_subspace (0 : Matrix ρ κ ℤ) U = ⊥ :=
  le_bot_iff.1 <| matrix_subspace_le fun i => by
    show (U i).map _ ≤ ⊥
    convert (int_102.Sub.map_zero_matrix (U i)).le using 2
    ext
    simp

theorem transpose_lift_intertwines_kronecker {q : K} (hq : q ≠ 0) (w : ρ → K) (U : M.Sub Unit) : homogeneous_gradient_estimate (fun j => q * w j) U = homogeneous_gradient_estimate w U := by
  have e : (Matrix.of fun j (_ : Unit) => q * w j) = q • Matrix.of fun j (_ : Unit) => w j := by ext; simp
  simp only [int_102.Sub.homogeneous_gradient_estimate]
  rw [e, int_102.Sub.map_unit_smul (IsUnit.mk0 q hq)]
end

private theorem matrix_subspace_eq_map (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    matrix_subspace v U = (int_102.Sub.wei_100 U).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 : K)) :=
  Fin_101.isup_column_images_eq_product_map (cast_int_matrix K v) U

theorem matrix_subspace_rel_le_sum_1 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    Con_101.rel (matrix_subspace v U) (matrix_subspace v V) ≤ ∑ i, Con_101.rel (U i) (V i) := by
  rw [matrix_subspace_eq_map, matrix_subspace_eq_map]
  refine (rel_map_le _ _ _).trans ?_
  rw [← Fin_101.rel_to_real_eq_sub, M.rel_product_eq_sum, ENNReal.toReal_sum fun _ _ => Fin_101.rel_ne_top_of_generic_fiberwise _ _]
  exact (Finset.sum_congr rfl fun i _ => Fin_101.rel_to_real_eq_sub _ _).le

theorem matrix_subspace_rel_le_sum (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    eta_100 (matrix_subspace v U) - eta_100 (matrix_subspace v V) ≤ ∑ i, Con_101.rel (U i) (V i) := by
  have e := matrix_subspace_rel_le_sum_1 v U V
  simp only [Con_101.rel, Fin_101.val_eq_ratio_multiplier] at e ⊢
  linarith [ratio_multiplier_mono (M := M) (inf_le_right : matrix_subspace v U ⊓ matrix_subspace v V ≤ matrix_subspace v V)]

theorem relative_measure_difference_bound (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) (h : V ≤ U) :
    eta_100 (matrix_subspace v U) - eta_100 (matrix_subspace v V) ≤ ∑ i, (eta_100 (U i) - eta_100 (V i)) :=
  (matrix_subspace_rel_le_sum v U V).trans_eq <| Finset.sum_congr rfl fun i _ => by
    rw [Con_101.rel, inf_eq_right.2 (h i)]; rfl

theorem identity_matrix_bound_eq_sum [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    eta_100 (matrix_subspace (1 : Matrix ρ ρ ℤ) U) = ∑ j, eta_100 (U j) := by
  rw [matrix_subspace_eq_map, bounded_ratio_of_right_inverse (s := Matrix.of fun (p : Unit × ρ) k => ((1 : Matrix ρ ρ ℤ) k p.2 : K)),
    Fin_101.product_dimension_eq_sum]
  ext ⟨⟨⟩, j⟩ ⟨⟨⟩, j'⟩
  simp [Matrix.mul_apply, Matrix.one_apply, @eq_comm _ j']

omit [Fintype κ'] in
theorem matrix_weight_mul_le (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ) {U : κ → M.Sub Unit} {U' : κ' → M.Sub Unit}
    (h : ∀ i i', q i i' ≠ 0 → U' i' ≤ U i) : matrix_subspace (v * q) U' ≤ matrix_subspace v U :=
  matrix_subspace_le fun i' => int_102.Sub.subobject_le_iff.2 fun x hx => by
    obtain ⟨y, hy, hxy⟩ := int_102.Sub.mem_scalar_family_iff.1 hx
    have e : x = ∑ i, fun j => (v j i : K) • ((q i i' : K) • y) := by
      rw [hxy]
      funext j
      simp [Matrix.mul_apply, Finset.sum_apply, Finset.sum_smul, mul_smul]
    rw [e]
    refine (matrix_subspace v U).1.sum_mem fun i _ => ?_
    by_cases hq : q i i' = 0
    · convert (matrix_subspace v U).1.zero_mem using 1; funext j; simp [hq]
    · exact int_102.Sub.subobject_le_iff.1 (column_subspace_le_matrix_subspace v U i) _ (int_102.Sub.mem_scalar_family_iff.2
        ⟨_, int_102.Sub.subobject_le_iff.1 (h i i' hq) _ ((U' i').1.smul_mem (q i i' : K) hy), rfl⟩)

section Blocks
omit [Fintype κ] [Fintype κ']
variable [DecidableEq ρ] [DecidableEq ρ'] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
  (U : κ ⊕ κ' → M.Sub Unit)

omit [DecidableEq ρ'] in
private theorem matrix_subspace_append_zero_invariant (V : κ → M.Sub Unit) :
    eta_100 (matrix_subspace (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) V) = eta_100 (matrix_subspace v V) := by
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    rw [Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  rw [e, ← matrix_subspace_map_int, bounded_ratio_of_right_inverse (s := cast_int_matrix K (Matrix.fromCols (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ ρ' ℤ)))]
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem matrix_subspace_block_bound : eta_100 (matrix_subspace v fun i => U (.inl i)) + eta_100 (matrix_subspace v' fun i => U (.inr i)) ≤
    eta_100 (matrix_subspace (Matrix.fromBlocks v w 0 v') U) := by
  set X := matrix_subspace (Matrix.fromBlocks v w 0 v') U
  let P : Matrix ρ' (ρ ⊕ ρ') ℤ := Matrix.fromCols 0 1
  have hP : P * Matrix.fromBlocks v w 0 v' = Matrix.fromCols 0 v' := by
    ext i (j | j) <;> simp [P, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hP0 : P * Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = 0 := by
    ext i j
    simp [P, Matrix.mul_apply, Fintype.sum_sum_type]
  have is_unit_of_matrix_base_change : X.map (cast_int_matrix K P) = matrix_subspace v' fun i => U (.inr i) := by
    rw [matrix_subspace_map_int, hP, matrix_subspace_sum_eq_sup, matrix_subspace_zero, bot_sup_eq]
  have exists_det_difference_representation : matrix_subspace (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) (fun i => U (.inl i)) ≤
      X ⊓ int_102.Sub.exi_108 (cast_int_matrix K P) ⊥ := by
    refine le_inf (matrix_subspace_le fun i => ?_) (int_102.Sub.map_le_iff_le_comap_2.1 (by rw [matrix_subspace_map_int, hP0, matrix_subspace_zero]))
    have e : (fun j => ((Matrix.fromRows v (0 : Matrix ρ' κ ℤ) j i : ℤ) : K)) =
        fun j => ((Matrix.fromBlocks v w 0 v' j (.inl i) : ℤ) : K) := by
      funext j; cases j <;> simp
    rw [e]; exact column_subspace_le_matrix_subspace _ U (.inl i)
  have := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix K P) X
  rw [is_unit_of_matrix_base_change] at this
  linarith [ratio_multiplier_mono exists_det_difference_representation, matrix_subspace_append_zero_invariant (ρ' := ρ') v fun i => U (.inl i)]

theorem matrix_weight_sum : eta_100 (matrix_subspace (Matrix.fromBlocks v 0 0 v') U) =
    eta_100 (matrix_subspace v fun i => U (.inl i)) + eta_100 (matrix_subspace v' fun i => U (.inr i)) := by
  refine le_antisymm ((ratio_multiplier_mono (matrix_subspace_le ?_)).trans (Fin_101.measure_sum_index_submodule _ _).le) (matrix_subspace_block_bound v 0 v' U)
  intro i
  refine int_102.Sub.subobject_le_iff.2 fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := int_102.Sub.mem_scalar_family_iff.1 hx
  subst hxy
  refine int_102.Sub.mem_sum_index_submodule_iff.2 ⟨?_, ?_⟩ <;> rcases i with i | i
  · exact int_102.Sub.subobject_le_iff.1 (column_subspace_le_matrix_subspace v _ i) _ (int_102.Sub.mem_scalar_family_iff.2 ⟨y, hy, by funext j; simp⟩)
  · convert (matrix_subspace v fun i => U (.inl i)).1.zero_mem using 1; funext j; simp
  · convert (matrix_subspace v' fun i => U (.inr i)).1.zero_mem using 1; funext j; simp
  · exact int_102.Sub.subobject_le_iff.1 (column_subspace_le_matrix_subspace v' _ i) _ (int_102.Sub.mem_scalar_family_iff.2 ⟨y, hy, by funext j; simp⟩)
end Blocks

end Ari_102.SubspaceMeasure
