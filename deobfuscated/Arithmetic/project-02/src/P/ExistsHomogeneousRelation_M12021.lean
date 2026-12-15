module
public import P.CutOutInWeight_M70309

@[expose] public section

namespace w_arith.V.EffectiveForm_1.polynomial_relation_condition_1
open MvPolynomial

variable {σ F : Type} [Field F]

private theorem exists_homogeneous_relation [CharZero F] {P : MvPolynomial σ F} (hP : 0 < P.totalDegree) :
    ∃ j, pderiv j P ≠ 0 := by
  classical
  obtain ⟨m, hm, exists_weighted_homogeneous_monic_relation⟩ : ∃ m ∈ P.support, 0 < m.sum fun _ e => e := by
    by_contra! h
    exact hP.ne' (Nat.le_zero.mp (Finset.sup_le h))
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra! h
    simp [Finsupp.sum, h] at exists_weighted_homogeneous_monic_relation
  refine ⟨j, fun h => ?_⟩
  have hc := congrArg (fun Q : MvPolynomial σ F => Q.coeff (m - Finsupp.single j 1)) h
  have hle : Finsupp.single j 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj)
  simp only [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
  exact mul_ne_zero (mem_support_iff.mp hm) (Nat.cast_add_one_ne_zero _) (hc.trans (by simp))

private theorem total_degree_pderiv_add_one_le_2 {P : MvPolynomial σ F} {j : σ} (h : pderiv j P ≠ 0) :
    (pderiv j P).totalDegree < P.totalDegree := by
  classical
  obtain ⟨m, hm, exists_weighted_homogeneous_monic_relation⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h)
    fun m : σ →₀ ℕ => m.sum fun _ e => e
  have hm' : m + Finsupp.single j 1 ∈ P.support := by
    rw [mem_support_iff, coeff_pderiv] at hm
    exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
  calc (pderiv j P).totalDegree = m.sum fun _ e => e := exists_weighted_homogeneous_monic_relation
    _ < (m + Finsupp.single j 1).sum fun _ e => e := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    _ ≤ P.totalDegree := le_totalDegree hm'

private theorem exists_simple_iterated_partial [CharZero F] (x : σ → F) (P : MvPolynomial σ F)
    (hP : P ≠ 0) (hx : eval x P = 0) : ∃ (ℓ : List σ) (j : σ), ℓ.length < P.totalDegree ∧
      eval x (ℓ.foldr (fun i Q => pderiv i Q) P) = 0 ∧
        eval x (pderiv j (ℓ.foldr (fun i Q => pderiv i Q) P)) ≠ 0 := by
  have exists_weighted_homogeneous_monic_relation : 0 < P.totalDegree := by
    by_contra! h
    rw [Nat.le_zero, totalDegree_eq_zero_iff_eq_C] at h
    rw [h, eval_C] at hx
    exact hP (by rw [h, hx, C_0])
  obtain ⟨j, hj⟩ := exists_homogeneous_relation exists_weighted_homogeneous_monic_relation
  by_cases h_loc_13677 : eval x (pderiv j P) = 0
  · obtain ⟨ℓ, k, hlen, h0, h1⟩ := exists_simple_iterated_partial x (pderiv j P) hj h_loc_13677
    have := total_degree_pderiv_add_one_le_2 hj
    refine ⟨ℓ ++ [j], k, ?_, ?_, ?_⟩ <;>
      simp only [List.foldr_append, List.foldr_cons, List.foldr_nil, List.length_append,
        List.length_singleton]
    exacts [by omega, h0, h1]
  · exact ⟨[], j, exists_weighted_homogeneous_monic_relation, hx, h_loc_13677⟩
termination_by P.totalDegree
decreasing_by exact total_degree_pderiv_add_one_le_2 hj

private theorem map_iterated_pderiv {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (ℓ : List σ) (P : MvPolynomial σ R) :
    map φ (ℓ.foldr (fun i Q => pderiv i Q) P) = ℓ.foldr (fun i Q => pderiv i Q) (map φ P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, ← ih, pderiv_map]

theorem mat_100 : CutOutInWeight_1 := by
  intro ι R F _ _ _ _ _ _ T ρ x μ ⟨house_zero_2, hinj⟩ hμ h_ne_zero_379
  have is_unit_of_matrix_base_change (Q : MvPolynomial T R) : aeval (fun t : T => x t) Q =
      eval (fun t : T => x t) (map (algebraMap R F) Q) := by
    rw [aeval_def, eval_map]
  rw [is_unit_of_matrix_base_change] at h_ne_zero_379
  obtain ⟨ℓ, j, hlen, h0, h1⟩ := exists_simple_iterated_partial _ _ hμ h_ne_zero_379
  set P := ℓ.foldr (fun i Q => pderiv i Q) μ
  rw [← map_iterated_pderiv] at h0 h1
  rw [pderiv_map, ← is_unit_of_matrix_base_change] at h1
  rw [← is_unit_of_matrix_base_change] at h0
  refine ⟨ℓ, j, (hlen.trans_le (Finset.sup_mono (support_map_subset _ _))).le, ?_, ?_⟩
  · intro i hi
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, aeval_rename]
      exact h0
    · rw [Function.update_of_ne hij]
      exact house_zero_2 i fun h => hi (Finset.mem_erase.mpr ⟨hij, h⟩)
  · intro v wed_100 heq
    have hoff (l : ι) (hl : l ∉ T) : pderiv l (rename Subtype.val P) = 0 := by
      refine pderiv_eq_zero_of_notMem_vars fun h => hl ?_
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ h)
      exact t.2
    have hj : v j = 0 := by
      have height_bihomogeneous_le := heq j (Finset.notMem_erase _ _)
      rw [Function.update_self, Finset.sum_eq_single (j : ι),
        pderiv_rename Subtype.val_injective, aeval_rename] at height_bihomogeneous_le
      · exact (mul_eq_zero.mp height_bihomogeneous_le).resolve_right h1
      · intro l _ hlj
        by_cases hl : l ∈ T
        · rw [wed_100 l (Finset.mem_erase.mpr ⟨hlj, hl⟩), zero_mul]
        · rw [hoff l hl, map_zero, mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    refine hinj v (fun l hl => ?_) fun i hi => ?_
    · by_cases hlj : l = j
      · exact hlj ▸ hj
      · exact wed_100 l (Finset.mem_erase.mpr ⟨hlj, hl⟩)
    · have height_bihomogeneous_le := heq i fun h => hi (Finset.mem_of_mem_erase h)
      rwa [Function.update_of_ne fun h : i = j => hi (h ▸ j.2)] at height_bihomogeneous_le

end w_arith.V.EffectiveForm_1.polynomial_relation_condition_1
