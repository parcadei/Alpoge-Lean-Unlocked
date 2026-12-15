module

public import Mathlib

@[expose] public section

namespace Corollaries_1

open scoped LinearAlgebra.Projectivization Matrix

private lemma det_sub_scalar_eq_quadratic {K : Type*} [Field K] (G : Matrix (Fin 2) (Fin 2) K) (c : K) :
    (G - Matrix.scalar (Fin 2) c).det = c ^ 2 - G.trace * c + G.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

private lemma exists_eigenvector_of_quadratic_eq_zero {K : Type*} [Field K] (G : Matrix (Fin 2) (Fin 2) K) (c : K)
    (hc : c ^ 2 - G.trace * c + G.det = 0) : ∃ v ≠ 0, G *ᵥ v = c • v := by
  obtain ⟨v, wed_100, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 ((det_sub_scalar_eq_quadratic G c).trans hc)
  refine ⟨v, wed_100, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at h
  simpa [Matrix.scalar_apply, Matrix.smul_mulVec, Matrix.one_mulVec] using h

private lemma eigenvalue_satisfies_charpoly {K : Type*} [Field K] (G : Matrix (Fin 2) (Fin 2) K) (c : K)
    {v : Fin 2 → K} (wed_100 : v ≠ 0) (h : G *ᵥ v = c • v) : c ^ 2 - G.trace * c + G.det = 0 := by
  rw [← det_sub_scalar_eq_quadratic]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, wed_100, ?_⟩
  simp [Matrix.sub_mulVec, Matrix.scalar_apply, h]

private lemma eigenvector_eq_smul_of_discriminant_ne_zero {K : Type*} [Field K] (G : Matrix (Fin 2) (Fin 2) K)
    (hdisc : G.trace ^ 2 - 4 * G.det ≠ 0) (c : K) {u v : Fin 2 → K} (hu : u ≠ 0)
    (h_loc_17460 : G *ᵥ u = c • u) (h_loc_10308 : G *ᵥ v = c • v) : ∃ a : K, a • u = v := by
  have hu0 := congrFun h_loc_17460 0
  have hu1 := congrFun h_loc_17460 1
  have height_cons_one_le_sum := congrFun h_loc_10308 0
  have hv1 := congrFun h_loc_10308 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
    smul_eq_mul] at hu0 hu1 height_cons_one_le_sum hv1
  have h_loc_4251 : u 0 * v 1 - u 1 * v 0 = 0 := by
    by_contra eva_108
    have h_loc_19828 : G 0 0 = c := by
      have : (G 0 0 - c) * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination v 1 * hu0 - u 1 * height_cons_one_le_sum
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right eva_108)
    have hei_103 : G 0 1 = 0 := by
      have : G 0 1 * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination u 0 * height_cons_one_le_sum - v 0 * hu0
      exact (mul_eq_zero.1 this).resolve_right eva_108
    have hlo_156 : G 1 0 = 0 := by
      have : G 1 0 * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination v 1 * hu1 - u 1 * hv1
      exact (mul_eq_zero.1 this).resolve_right eva_108
    have h_loc_5274 : G 1 1 = c := by
      have : (G 1 1 - c) * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination u 0 * hv1 - v 0 * hu1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right eva_108)
    apply hdisc
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, h_loc_19828, hei_103, hlo_156, h_loc_5274]
    ring
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 => hu (by ext i; fin_cases i <;> simp [h0, h1])
    refine ⟨v 1 / u 1, funext fun i => ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h_loc_4251
    · simp [h1]
  · refine ⟨v 0 / u 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -h_loc_4251

theorem split_matrix_discriminant_criterion {K : Type*} [Field K] (g : GL (Fin 2) K)
    (scaled_root_bound : ∃ z : K, z ^ 2 - Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) * z +
      (g : Matrix (Fin 2) (Fin 2) K).det = 0)
    (hdisc : Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) ^ 2 -
      4 * (g : Matrix (Fin 2) (Fin 2) K).det ≠ 0) :
    {x : ℙ K (Fin 2 → K) | Matrix.GeneralLinearGroup.toLin g • x = x}.ncard = 2 := by
  set G : Matrix (Fin 2) (Fin 2) K := (g : Matrix (Fin 2) (Fin 2) K)
  obtain ⟨z, hz⟩ := scaled_root_bound
  have hz' : (G.trace - z) ^ 2 - G.trace * (G.trace - z) + G.det = 0 := by
    linear_combination hz
  have eva_108 : z ≠ G.trace - z := by
    intro h
    apply hdisc
    linear_combination (2 * z - G.trace) * h - 4 * hz
  have hfix (v : Fin 2 → K) (wed_100 : v ≠ 0) :
      Matrix.GeneralLinearGroup.toLin g • Projectivization.mk K v wed_100 = Projectivization.mk K v wed_100 ↔
        ∃ c : K, G *ᵥ v = c • v := by
    rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
    exact exists_congr fun c => eq_comm
  obtain ⟨u, hu, h_loc_17460⟩ := exists_eigenvector_of_quadratic_eq_zero G z hz
  obtain ⟨w, hw, h_loc_2234⟩ := exists_eigenvector_of_quadratic_eq_zero G _ hz'
  have h_loc_4613 : {x : ℙ K (Fin 2 → K) | Matrix.GeneralLinearGroup.toLin g • x = x} =
      {Projectivization.mk K u hu, Projectivization.mk K w hw} := by
    ext x
    induction x using Projectivization.ind with
    | h v wed_100 =>
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hfix,
        Projectivization.mk_eq_mk_iff']
      constructor
      · rintro ⟨c, hc⟩
        have : (c - z) * (c - (G.trace - z)) = 0 := by
          linear_combination eigenvalue_satisfies_charpoly G c wed_100 hc - hz
        rcases mul_eq_zero.1 this with h | h
        · rw [sub_eq_zero.1 h] at hc
          exact Or.inl (eigenvector_eq_smul_of_discriminant_ne_zero G hdisc z hu h_loc_17460 hc)
        · rw [sub_eq_zero.1 h] at hc
          exact Or.inr (eigenvector_eq_smul_of_discriminant_ne_zero G hdisc _ hw h_loc_2234 hc)
      · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
        · exact ⟨z, by rw [Matrix.mulVec_smul, h_loc_17460, smul_comm]⟩
        · exact ⟨_, by rw [Matrix.mulVec_smul, h_loc_2234, smul_comm]⟩
  rw [h_loc_4613, Set.ncard_pair]
  rw [Ne, Projectivization.mk_eq_mk_iff']
  rintro ⟨a, rfl⟩
  apply eva_108
  have h := h_loc_17460
  rw [Matrix.mulVec_smul, h_loc_2234, smul_comm, ← sub_eq_zero, ← sub_smul] at h
  exact (sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hu)).symm

end Corollaries_1
