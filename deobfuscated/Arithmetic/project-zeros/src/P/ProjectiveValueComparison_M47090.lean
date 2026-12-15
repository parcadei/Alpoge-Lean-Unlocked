module

public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.FinitePointModificationCongr_M12300

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition

open Ari_102 Ari_102.PrimeLocalAnalysis Classical

variable (p : ℕ) [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)}

theorem real_place_factor_equivariant (γ : GL (Fin 2) (ZMod p)) (a b : Fin 3 → OnePoint (ZMod p)) (s s' : OnePoint (ZMod p))
    (hab : ∀ i, γ • a i = b i) (hs : γ • s = s') (z z' : OnePoint (ZMod p) → M.F)
    (hz : ∀ u, z' (γ • u) = z u) :
    real_place_factor p (Finset.univ.image b) z' s' = real_place_factor p (Finset.univ.image a) z s := by
  have log_height_rat_cast_le_1 : ∀ u : OnePoint (ZMod p), Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (γ • u) =
      (γ.map (algebraMap (ZMod p) (padic_matrix_set_transform p))) • Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p u :=
    fun u => OnePoint.map_smul (algebraMap (ZMod p) (padic_matrix_set_transform p)) γ u
  have hinv : ∀ u : OnePoint (ZMod p), Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p u) = u :=
    fun u => Function.leftInverse_invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective u
  have hN : (Finset.univ.image b).map (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) =
      ((Finset.univ.image a).map (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)).image
        ((γ.map (algebraMap (ZMod p) (padic_matrix_set_transform p))) • ·) := by
    ext v
    simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, by rw [← hab i, log_height_rat_cast_le_1]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, by rw [← hab i, log_height_rat_cast_le_1]⟩
  unfold real_place_factor
  rw [hN, ← hs, log_height_rat_cast_le_1, ← finite_point_modification_smul p ((Finset.univ.image a).map (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p))
    (fun v => z (Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s)
    (γ.map (algebraMap (ZMod p) (padic_matrix_set_transform p)))]
  refine finite_point_modification_congr p _ _ _ _ fun v wed_100 => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 wed_100
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hx
  simp only [inv_smul_smul]
  rw [← log_height_rat_cast_le_1, hinv, hinv, hz]

theorem projective_value_comparison (hp : p ≠ 2) (z z' : OnePoint (ZMod p) → M.F)
    (h2 : z' ((2 : ZMod p) : OnePoint (ZMod p)) = z ((-1 : ZMod p) : OnePoint (ZMod p)))
    (h1 : z' ((1 : ZMod p) : OnePoint (ZMod p)) = z ((-2 : ZMod p) : OnePoint (ZMod p)))
    (h0 : z' ((0 : ZMod p) : OnePoint (ZMod p)) = z OnePoint.infty) :
    real_place_factor p {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)),
        ((2 : ZMod p) : OnePoint (ZMod p))} z' OnePoint.infty =
      real_place_factor p {((-1 : ZMod p) : OnePoint (ZMod p)), ((-2 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} z
        ((0 : ZMod p) : OnePoint (ZMod p)) := by
  have h_loc_9568 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 h')
  have h_ne_zero_93 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have par_101 : (-2 : ZMod p) ≠ 0 := neg_ne_zero.2 h_loc_9568
  have dif_105 : (!![0, -2; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; simpa using h_loc_9568
  set γ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ dif_105 with h_arg_3359
  have hγ : (γ : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![0, -2; 1, 0] := rfl
  have h_le_6446 : γ • ((-1 : ZMod p) : OnePoint (ZMod p)) = ((2 : ZMod p) : OnePoint (ZMod p)) := by
    rw [OnePoint.smul_some_eq_ite, hγ]
    simp [h_ne_zero_93]
  have h_le_3021 : γ • ((-2 : ZMod p) : OnePoint (ZMod p)) = ((1 : ZMod p) : OnePoint (ZMod p)) := by
    rw [OnePoint.smul_some_eq_ite, hγ]
    simp [par_101, h_loc_9568]
  have h_loc_1431 : γ • (OnePoint.infty : OnePoint (ZMod p)) = ((0 : ZMod p) : OnePoint (ZMod p)) := by
    rw [OnePoint.smul_infty_eq_ite, hγ]
    simp
  have hγs : γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := by
    rw [OnePoint.smul_some_eq_ite, hγ]
    simp
  let a : Fin 3 → OnePoint (ZMod p) :=
    ![((-1 : ZMod p) : OnePoint (ZMod p)), ((-2 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty]
  let b : Fin 3 → OnePoint (ZMod p) :=
    ![((2 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), ((0 : ZMod p) : OnePoint (ZMod p))]
  have hab : ∀ i, γ • a i = b i := by
    intro i
    fin_cases i
    · exact h_le_6446
    · exact h_le_3021
    · exact h_loc_1431
  have hz : ∀ u, (fun v => z (γ⁻¹ • v)) (γ • u) = z u := fun u => by simp only [inv_smul_smul]
  have h_loc_3471 := real_place_factor_equivariant p γ a b _ _ hab hγs z (fun v => z (γ⁻¹ • v)) hz
  have hA : Finset.univ.image a = {((-1 : ZMod p) : OnePoint (ZMod p)), ((-2 : ZMod p) : OnePoint (ZMod p)),
      OnePoint.infty} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, a, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    constructor
    · rintro (h | h | h) <;> simp [← h]
    · rintro (h | h | h) <;> simp [h]
  have hB : Finset.univ.image b = {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)),
      ((2 : ZMod p) : OnePoint (ZMod p))} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, b, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    constructor
    · rintro (h | h | h) <;> simp [← h]
    · rintro (h | h | h) <;> simp [h]
  rw [hA, hB] at h_loc_3471
  rw [← h_loc_3471]
  have norm_inv_two_mul_i_le_one : γ⁻¹ • ((2 : ZMod p) : OnePoint (ZMod p)) = ((-1 : ZMod p) : OnePoint (ZMod p)) :=
    inv_smul_eq_iff.2 h_le_6446.symm
  have hi1 : γ⁻¹ • ((1 : ZMod p) : OnePoint (ZMod p)) = ((-2 : ZMod p) : OnePoint (ZMod p)) :=
    inv_smul_eq_iff.2 h_le_3021.symm
  have mul_vec_mem_kernel : γ⁻¹ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := inv_smul_eq_iff.2 h_loc_1431.symm
  unfold real_place_factor
  refine finite_point_modification_congr p _ _ _ _ fun v wed_100 => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 wed_100
  have hinv : Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p u) = u :=
    Function.leftInverse_invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective u
  simp only [hinv]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · rw [h0, mul_vec_mem_kernel]
  · rw [h1, hi1]
  · rw [h2, norm_inv_two_mul_i_le_one]

end ExtendedRiemannHypothesis_1.complex_period_condition
