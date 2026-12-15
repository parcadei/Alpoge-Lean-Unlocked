module
public import P.LinearSystemSolutionQuotSizeBound_M48323

@[expose] public section

noncomputable section

namespace w_arith.AmpleCotangent_1.PolynomialHeights

open Function Matrix

namespace linear_system_solution_quot_size_bound

variable {F : Type} [Field F] {κ : Type} {n : ℕ}

def augmented_evaluation_matrix (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun j i => (Fin.cons z y : Fin (n + 1) → κ → F) j (I i)

theorem det_augmented_evaluation_matrix (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) :
    (augmented_evaluation_matrix z y I).det = augmented_minor z y I :=
  rfl

omit [Field F] in
theorem update_augmented_evaluation_matrix [CommRing F] [DecidableEq κ] (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) (i : Fin (n + 1)) (l : κ) :
    (augmented_evaluation_matrix z y I).updateCol i (fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k l) =
      augmented_evaluation_matrix z y (update I i l) := by
  ext j i'
  rw [Matrix.updateCol_apply]
  by_cases h : i' = i
  · subst h
    simp [augmented_evaluation_matrix]
  · simp [augmented_evaluation_matrix, h]

theorem coordinate_eq_minor_ratio [DecidableEq κ] (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ)
    (l : κ) (i : Fin (n + 1)) :
    ((augmented_evaluation_matrix z y I)⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k l) i =
      augmented_minor z y (update I i l) / augmented_minor z y I := by
  rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply,
    Matrix.cramer_apply, update_augmented_evaluation_matrix, det_augmented_evaluation_matrix, det_augmented_evaluation_matrix, Ring.inverse_eq_inv',
    smul_eq_mul, div_eq_inv_mul]

theorem augmented_minor_comp_perm (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) (σ : Equiv.Perm (Fin (n + 1))) :
    augmented_minor z y (I ∘ σ) = Equiv.Perm.sign σ * augmented_minor z y I :=
  Matrix.det_permute' σ (augmented_evaluation_matrix z y I)

theorem exists_augmented_minor_ne_zero [DecidableEq κ] (z : κ → F) (y : Fin n → κ → F) (b : κ) (hp : augmented_minor z y ≠ 0)
    (hb : z b ≠ 0) : ∃ I : Fin (n + 1) → κ, I 0 = b ∧ augmented_minor z y I ≠ 0 := by
  obtain ⟨I, hI⟩ := Function.ne_iff.mp hp
  replace hI : augmented_minor z y I ≠ 0 := hI
  set M := augmented_evaluation_matrix z y I
  set u := M⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k b
  have dif_105 : IsUnit M.det := (isUnit_iff_ne_zero).mpr hI
  have hu : u ≠ 0 := by
    intro h0
    have h_loc_8730 : M *ᵥ u = fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M dif_105, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at h_loc_8730
    exact hb (by simpa using (congrFun h_loc_8730 0).symm)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  have hj' : augmented_minor z y (update I j b) ≠ 0 := by
    intro h0
    apply hj
    simp only [u, M, coordinate_eq_minor_ratio z y I, h0, zero_div, Pi.zero_apply]
  refine ⟨update I j b ∘ Equiv.swap 0 j, by simp, ?_⟩
  rw [augmented_minor_comp_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap 0 j)) with h | h <;> simp [h, hj']

theorem det_inverse_minor_mul_det (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hM : M.det ≠ 0) :
    (Matrix.of fun j k : Fin n => M⁻¹ j.succ k.succ).det * M.det = M 0 0 := by
  set A := M⁻¹.updateRow 0 (Pi.single 0 1)
  have h_mem_1466 : A * M = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F).updateRow 0 (M 0) := by
    ext j i
    cases j using Fin.cases with
    | zero => simp [A, Matrix.mul_apply, Pi.single_apply]
    | succ j =>
      rw [Matrix.updateRow_ne (Fin.succ_ne_zero j), Matrix.mul_apply]
      simp only [A, Matrix.updateRow_ne (Fin.succ_ne_zero j)]
      rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul M ((isUnit_iff_ne_zero).mpr hM)]
  have hA : A.det = (Matrix.of fun j k : Fin n => M⁻¹ j.succ k.succ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp [A, Fin.succ_ne_zero, Matrix.submatrix]
  have hB : ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F).updateRow 0 (M 0)).det = M 0 0 := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have h1 : (Matrix.of fun i j : Fin n => if i = j then (1 : F) else 0) = 1 := by
      ext i j
      simp [Matrix.one_apply]
    simp [Matrix.one_apply, Fin.succ_ne_zero, Matrix.submatrix, h1]
  rw [← hA, ← Matrix.det_mul, h_mem_1466, hB]

end linear_system_solution_quot_size_bound

open linear_system_solution_quot_size_bound

theorem kernel_embedding_estimate : linear_system_solution_quot_size_bound := by
  intro F _ v r n z y b hp hb
  obtain ⟨I₁, h_arg_6531, hI₁⟩ := exists_augmented_minor_ne_zero z y b hp hb
  have : Nonempty {J : Fin (n + 1) → Fin (r + 1) // J 0 = b} := ⟨⟨I₁, h_arg_6531⟩⟩
  obtain ⟨⟨I, h_le_1237⟩, hmax⟩ :=
    Finite.exists_max fun J : {J : Fin (n + 1) → Fin (r + 1) // J 0 = b} => v (augmented_minor z y J)
  have hpos : 0 < v (augmented_minor z y I) :=
    (v.pos hI₁).trans_le (hmax ⟨I₁, h_arg_6531⟩)
  have hI : augmented_minor z y I ≠ 0 := v.pos_iff.mp hpos
  refine ⟨Matrix.of fun j k => (augmented_evaluation_matrix z y I)⁻¹ j.succ k.succ, fun j => (augmented_evaluation_matrix z y I)⁻¹ j.succ 0, fun j l => ?_, ?_⟩
  · have height_bihomogeneous_le : ∑ k, (Matrix.of fun j k : Fin n => (augmented_evaluation_matrix z y I)⁻¹ j.succ k.succ) j k * y k l +
        (augmented_evaluation_matrix z y I)⁻¹ j.succ 0 * z l =
        ((augmented_evaluation_matrix z y I)⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (n + 1) → Fin (r + 1) → F) k l) j.succ := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_comm]
      simp
    rw [height_bihomogeneous_le, coordinate_eq_minor_ratio z y I, map_div₀, div_le_one hpos]
    exact hmax ⟨update I j.succ l, by rw [update_of_ne (Fin.succ_ne_zero j).symm, h_le_1237]⟩
  · have dif_105 := det_inverse_minor_mul_det (augmented_evaluation_matrix z y I) (by rwa [det_augmented_evaluation_matrix])
    have h_loc_2140 : augmented_evaluation_matrix z y I 0 0 = z b := by simp [augmented_evaluation_matrix, h_le_1237]
    rw [det_augmented_evaluation_matrix, h_loc_2140] at dif_105
    rw [← dif_105, map_mul]
    exact mul_le_mul_of_nonneg_left 
      (le_ciSup (Set.finite_range fun J => v (augmented_minor z y J)).bddAbove I) (v.nonneg _)

end w_arith.AmpleCotangent_1.PolynomialHeights
