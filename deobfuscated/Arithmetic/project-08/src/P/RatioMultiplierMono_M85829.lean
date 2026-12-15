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

theorem subspace_measure_nonneg_1 (A : M.Sub ρ) : 0 ≤ eta_100 A := CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one A
theorem ratio_multiplier_mono {A B : M.Sub ρ} (h : A ≤ B) : eta_100 A ≤ eta_100 B := subspace_measure_strict_mono.monotone h

theorem rank_map_le_difference (t : Matrix ρ' ρ K) {A B : M.Sub ρ} (h : B ≤ A) :
    eta_100 (M := M) (A.map t) - eta_100 (M := M) (B.map t) ≤ eta_100 A - eta_100 B := by
  have := ratio_multiplier_mono (inf_le_inf_right (exi_108 t ⊥) h)
  linarith [weight_eq_map_add_inf_ker t A, weight_eq_map_add_inf_ker t B]

theorem map_size_le (t : Matrix ρ' ρ K) (A : M.Sub ρ) : eta_100 (M := M) (A.map t) ≤ eta_100 A := by
  simpa only [int_102.Sub.map_bot_1, bottom_weight_eq_zero, sub_zero] using rank_map_le_difference t (bot_le : ⊥ ≤ A)

theorem bounded_ratio_of_right_inverse [DecidableEq ρ] {t : Matrix ρ' ρ K} {s : Matrix ρ ρ' K} (h : s * t = 1) (A : M.Sub ρ) :
    eta_100 (M := M) (A.map t) = eta_100 A := by
  rw [weight_eq_map_add_inf_ker t A, map_bot_of_left_inverse h, inf_bot_eq, bottom_weight_eq_zero, add_zero]

theorem rel_map_le (t : Matrix ρ' ρ K) (A B : M.Sub ρ) :
    Con_101.rel (L := M.Sub ρ') (A.map t) (B.map t) ≤ Con_101.rel A B :=
  (sub_le_sub_left (ratio_multiplier_mono (map_inf_le_1 t A B)) _).trans (rank_map_le_difference t inf_le_left)

section
omit [Fintype κ] [Fintype κ']
theorem column_subspace_le_matrix_subspace (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) (i : κ) :
    homogeneous_gradient_estimate (fun j => (v j i : K)) (U i) ≤ matrix_subspace v U := le_iSup (fun i => homogeneous_gradient_estimate (fun j => (v j i : K)) (U i)) i

theorem matrix_subspace_le {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit} {S : M.Sub ρ}
    (h : ∀ i, homogeneous_gradient_estimate (fun j => (v j i : K)) (U i) ≤ S) : matrix_subspace v U ≤ S := iSup_le h

theorem monotone_matrix_subspace (v : Matrix ρ κ ℤ) : Monotone (matrix_subspace (M := M) v) :=
  fun _ _ h => iSup_mono fun i => gradient_estimate_mono _ (h i)

theorem integer_matrix_subspace (v : Matrix ρ κ ℤ) : matrix_subspace (M := M) v ⊥ = ⊥ :=
  le_bot_iff.1 (matrix_subspace_le fun _ => (int_102.Sub.map_bot_1 _).le)

theorem matrix_subspace_top_of_basis_columns [DecidableEq ρ] {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit}
    (h : ∀ j, ∃ i, U i = ⊤ ∧ ∀ j', v j' i = if j' = j then 1 else 0) : matrix_subspace v U = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  rw [← Finset.univ_sum_single x]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨i, hU, wed_100⟩ := h j
  refine column_subspace_le_matrix_subspace v U i (mem_scalar_family_iff.2 ⟨x j, hU ▸ subfield_condition_top _, funext fun j' => ?_⟩)
  by_cases e : j' = j <;> simp [wed_100, e]

theorem matrix_subspace_of_integer_condition [DecidableEq ρ] {v : Matrix ρ κ ℤ} (wed_100 : integer_matrix_condition_4 v) : matrix_subspace (M := M) v ⊤ = ⊤ :=
  matrix_subspace_top_of_basis_columns fun j => (wed_100 j).imp fun _ h => ⟨rfl, h⟩

theorem matrix_subspace_map_int (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    (matrix_subspace v U).map (cast_int_matrix K p) = matrix_subspace (p * v) U := by
  refine ((map_comap_galois_connection (cast_int_matrix K p)).l_iSup (f := fun i => homogeneous_gradient_estimate (fun j => (v j i : K)) (U i))).trans
    (iSup_congr fun i => ?_)
  rw [gradient_map_eq_gradient_mul_vec]
  congr 1
  funext j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem matrix_subspace_sum_eq_sup (v : Matrix ρ κ ℤ) (v' : Matrix ρ κ' ℤ) (U : κ ⊕ κ' → M.Sub Unit) :
    matrix_subspace (Matrix.fromCols v v') U = matrix_subspace v (fun i => U (.inl i)) ⊔ matrix_subspace v' fun i => U (.inr i) :=
  iSup_sum

theorem matrix_subspace_zero (U : κ → M.Sub Unit) : matrix_subspace (0 : Matrix ρ κ ℤ) U = ⊥ :=
  le_bot_iff.1 (matrix_subspace_le fun i => by
    rintro x hx
    obtain ⟨w, -, rfl⟩ := mem_scalar_family_iff.1 hx
    exact mem_bot_of_empty_variables.2 (by funext j; simp))

theorem transpose_lift_intertwines_kronecker {q : K} (hq : q ≠ 0) (w : ρ → K) (U : M.Sub Unit) : homogeneous_gradient_estimate (fun j => q * w j) U = homogeneous_gradient_estimate w U :=
  map_unit_smul hq.isUnit (Matrix.of fun j (_ : Unit) => w j) U
end

theorem matrix_subspace_rel_le_sum_1 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    Con_101.rel (matrix_subspace v U) (matrix_subspace v V) ≤ ∑ i, Con_101.rel (U i) (V i) := by
  rw [matrix_subspace, ← Finset.sup_univ_eq_iSup]
  exact (Con_101.rel_sup_le_sum_1 _ _ _).trans (Finset.sum_le_sum fun i _ =>
    (Con_101.rel_antitone_right_1 _ (column_subspace_le_matrix_subspace v V i)).trans (rel_map_le _ _ _))

theorem matrix_subspace_rel_le_sum (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    eta_100 (matrix_subspace v U) - eta_100 (matrix_subspace v V) ≤ ∑ i, Con_101.rel (U i) (V i) :=
  (sub_le_sub_left (ratio_multiplier_mono inf_le_right) _).trans (matrix_subspace_rel_le_sum_1 v U V)

theorem relative_measure_difference_bound (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) (h : V ≤ U) :
    eta_100 (matrix_subspace v U) - eta_100 (matrix_subspace v V) ≤ ∑ i, (eta_100 (U i) - eta_100 (V i)) := by
  refine (matrix_subspace_rel_le_sum v U V).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [Con_101.rel, inf_eq_right.2 (h i)]
  rfl

theorem identity_matrix_bound_eq_sum [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    eta_100 (matrix_subspace (1 : Matrix ρ ρ ℤ) U) = ∑ j, eta_100 (U j) := by
  have up := relative_measure_difference_bound (1 : Matrix ρ ρ ℤ) U ⊥ bot_le
  have low := relative_measure_difference_bound (1 : Matrix ρ ρ ℤ) ⊤ U le_top
  rw [matrix_subspace_of_integer_condition fun j => ⟨j, fun j' => Matrix.one_apply⟩, rank_top_eq_card] at low
  simp only [integer_matrix_subspace, Pi.bot_apply, bottom_weight_eq_zero, sub_zero] at up
  simp only [Pi.top_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  rw [Fin_101.paired_integrals_eq_diagonal] at low
  linarith

omit [Fintype κ'] in
theorem matrix_weight_mul_le (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ) {U : κ → M.Sub Unit} {U' : κ' → M.Sub Unit}
    (h : ∀ i i', q i i' ≠ 0 → U' i' ≤ U i) : matrix_subspace (v * q) U' ≤ matrix_subspace v U := by
  refine matrix_subspace_le fun i' x hx => ?_
  obtain ⟨w, hw, rfl⟩ := mem_scalar_family_iff.1 hx
  have e : (fun j => (((v * q) j i' : ℤ) : K) • w) = ∑ i, (q i i' : K) • fun j => (v j i : K) • w := by
    funext j
    simp [Matrix.mul_apply, Finset.sum_smul, smul_smul, mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases eq_or_ne (q i i') 0 with h₀ | h₀
  · simp [h₀]
  · exact Submodule.smul_mem _ _ (column_subspace_le_matrix_subspace v U i (mem_scalar_family_iff.2 ⟨w, h i i' h₀ hw, rfl⟩))

section Blocks
omit [Fintype κ] [Fintype κ']
variable [DecidableEq ρ] [DecidableEq ρ'] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
  (U : κ ⊕ κ' → M.Sub Unit)

omit [DecidableEq ρ'] in
private theorem matrix_subspace_append_zero_invariant (V : κ → M.Sub Unit) :
    eta_100 (matrix_subspace (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) V) = eta_100 (matrix_subspace v V) := by
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    simp [Matrix.fromRows_mul]
  rw [e, ← matrix_subspace_map_int]
  refine bounded_ratio_of_right_inverse (s := Matrix.fromCols 1 0) ?_ _
  ext j j'
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem matrix_subspace_block_bound : eta_100 (matrix_subspace v fun i => U (.inl i)) + eta_100 (matrix_subspace v' fun i => U (.inr i)) ≤
    eta_100 (matrix_subspace (Matrix.fromBlocks v w 0 v') U) := by
  let p : Matrix ρ' (ρ ⊕ ρ') ℤ := Matrix.fromCols 0 1
  have image : (matrix_subspace (Matrix.fromBlocks v w 0 v') U).map (cast_int_matrix K p) = matrix_subspace v' fun i => U (.inr i) := by
    rw [matrix_subspace_map_int, Matrix.fromCols_mul_fromBlocks, matrix_subspace_sum_eq_sup]
    simp [matrix_subspace_zero]
  have ker : matrix_subspace (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) (fun i => U (.inl i)) ≤
      matrix_subspace (Matrix.fromBlocks v w 0 v') U ⊓ exi_108 (cast_int_matrix K p) ⊥ := by
    refine le_inf ?_ (map_le_iff_le_comap_2.1 ?_)
    · rw [← Matrix.fromCols_fromRows_eq_fromBlocks, matrix_subspace_sum_eq_sup]
      exact le_sup_left
    · rw [matrix_subspace_map_int, Matrix.fromCols_mul_fromRows]
      simp [matrix_subspace_zero]
  rw [weight_eq_map_add_inf_ker (cast_int_matrix K p) (matrix_subspace (Matrix.fromBlocks v w 0 v') U), image, add_comm,
    ← matrix_subspace_append_zero_invariant (ρ' := ρ') v]
  exact add_le_add le_rfl (ratio_multiplier_mono ker)

theorem matrix_weight_sum : eta_100 (matrix_subspace (Matrix.fromBlocks v 0 0 v') U) =
    eta_100 (matrix_subspace v fun i => U (.inl i)) + eta_100 (matrix_subspace v' fun i => U (.inr i)) := by
  refine le_antisymm ?_ (matrix_subspace_block_bound v 0 v' U)
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    simp [Matrix.fromRows_mul]
  have e' : Matrix.fromRows (0 : Matrix ρ κ' ℤ) v' =
      Matrix.fromRows (0 : Matrix ρ ρ' ℤ) (1 : Matrix ρ' ρ' ℤ) * v' := by simp [Matrix.fromRows_mul]
  rw [← Matrix.fromCols_fromRows_eq_fromBlocks, matrix_subspace_sum_eq_sup, e, e', ← matrix_subspace_map_int, ← matrix_subspace_map_int]
  refine le_trans (le_add_of_nonneg_right (subspace_measure_nonneg_1 _)) ((weight_sup_add_weight_inf _ _).trans_le ?_)
  exact add_le_add (map_size_le _ _) (map_size_le _ _)
end Blocks

end Ari_102.SubspaceMeasure
