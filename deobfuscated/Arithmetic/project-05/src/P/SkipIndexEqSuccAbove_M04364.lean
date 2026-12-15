module
public import P.Kappa3_M07010

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open Matrix Module

theorem skip_index_eq_succ_above {m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    skip_index (N := m + 1) j i = j.succAbove i := by
  ext
  simp only [skip_index, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc]
  split_ifs <;> simp_all

theorem sum_auxiliary_family {R : Type} [CommRing R] {m : ℕ} (y : Fin m → Fin (m + 1) → R)
    (v : Fin (m + 1) → R) :
    ∑ j, eval_auxiliary_family (N := m + 1) y j * v j =
      (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → R)).det := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → R)).submatrix Fin.succ j.succAbove
      = Matrix.of fun b i => y b (skip_index (N := m + 1) j i) := by
    ext b i
    simp [skip_index_eq_succ_above]
  rw [h]
  simp only [eval_auxiliary_family, Matrix.of_apply, Fin.cons_zero]
  exact mul_right_comm _ _ _

theorem auxiliary_family_eval_row {R : Type} [CommRing R] {m : ℕ} (y : Fin m → Fin (m + 1) → R)
    (b : Fin m) : eval_auxiliary_family (N := m + 1) y ⬝ᵥ y b = 0 := by
  rw [dotProduct, sum_auxiliary_family]
  refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero b).symm ?_
  funext k
  simp

theorem auxiliary_family_of_independent {F : Type} [Field F] {m : ℕ} (y : Fin m → Fin (m + 1) → F)
    (hy : LinearIndependent F y) : eval_auxiliary_family (N := m + 1) y ≠ 0 := by
  have hlt : finrank F (Submodule.span F (Set.range y)) < finrank F (Fin (m + 1) → F) := by
    rw [finrank_span_eq_card hy, Module.finrank_fin_fun]
    simp
  obtain ⟨v, wed_100⟩ : ∃ v, v ∉ Submodule.span F (Set.range y) := by
    by_contra h
    push_neg at h
    have htop : Submodule.span F (Set.range y) = ⊤ := eq_top_iff.2 fun v _ => h v
    rw [htop, finrank_top] at hlt
    exact lt_irrefl _ hlt
  have hli : LinearIndependent F (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F) :=
    linearIndependent_finCons.2 ⟨hy, wed_100⟩
  have hunit : IsUnit (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F)) :=
    Matrix.linearIndependent_rows_iff_isUnit.1 hli
  have dif_105 : (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
  intro h0
  apply dif_105
  rw [← sum_auxiliary_family, h0]
  simp

theorem matrix_independence_1 : packing_polynomial_condition_3 := by
  intro N F _ hN y hy ξ hξ h_arg_11728
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let L := (Matrix.of y : Matrix (Fin m) (Fin (m + 1)) F).mulVecLin
  have hrank : finrank F (LinearMap.range L) = m := by
    have h := Matrix.rank_eq_finrank_span_row (Matrix.of y : Matrix (Fin m) (Fin (m + 1)) F)
    unfold Matrix.rank at h
    rw [h]
    exact (finrank_span_eq_card hy).trans (Fintype.card_fin m)
  have exists_det_difference_representation : finrank F (LinearMap.ker L) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [hrank, Module.finrank_fin_fun] at h
    omega
  have hmem : ∀ v : Fin (m + 1) → F, (∀ b, v ⬝ᵥ y b = 0) → v ∈ LinearMap.ker L := by
    intro v wed_100
    rw [LinearMap.mem_ker]
    funext b
    change y b ⬝ᵥ v = 0
    rw [dotProduct_comm]
    exact wed_100 b
  have h_loc_21414 := hmem ξ h_arg_11728
  have hxk := hmem (eval_auxiliary_family (N := m + 1) y) (auxiliary_family_eval_row y)
  have eva_108 : (⟨ξ, h_loc_21414⟩ : LinearMap.ker L) ≠ 0 := fun h => hξ (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ eva_108).1 exists_det_difference_representation ⟨_, hxk⟩
  have hc' : c • ξ = eval_auxiliary_family (N := m + 1) y := congrArg Subtype.val hc
  refine ⟨c, ?_, fun j => ?_⟩
  · rintro rfl
    apply auxiliary_family_of_independent y hy
    rw [← hc', zero_smul]
  · rw [← hc']
    simp

end w_arith.Roth_1.Subspace_1
