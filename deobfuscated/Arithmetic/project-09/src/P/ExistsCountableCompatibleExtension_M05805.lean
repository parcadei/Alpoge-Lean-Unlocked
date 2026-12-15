import P.FinsumOverFiberEqBaseAddIte_M06603

namespace w_arith.witt_homogeneous_certificate

open MvPolynomial NumberFieldPolynomials_2

namespace dual_extension_by_pderiv

variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]

def exists_countable_compatible_extension (D : Finset τ) (u : D → F) (l : τ) : F := if h : l ∈ D then u ⟨l, h⟩ else 0

theorem derivation_eval_relation (x : τ → F) (D : Finset τ) (P : τ → MvPolynomial τ ℤ) (u : D → F) (i : D) :
    (Matrix.mulVec (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))) u) i =
      ∑ l, aeval x (pderiv l (P i.1)) * exists_countable_compatible_extension D u l := by
  rw [← Finset.sum_subset (Finset.subset_univ D) (fun l _ hl => by simp [exists_countable_compatible_extension, hl]),
    ← Finset.sum_coe_sort D]
  simp [Matrix.mulVec, dotProduct, exists_countable_compatible_extension]

theorem jacobian_det_ne_zero_of_trivial_kernel (x : τ → F) (D : Finset τ) (P : τ → MvPolynomial τ ℤ)
    (h : ∀ w : τ → F, (∀ l ∉ D, w l = 0) → (∀ i ∈ D, ∑ l, aeval x (pderiv l (P i)) * w l = 0) → w = 0) :
    (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))).det ≠ 0 := by
  intro dif_105
  obtain ⟨u, hu, h_loc_8730⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr dif_105
  apply hu
  have hw := h (exists_countable_compatible_extension D u) (fun l hl => by simp [exists_countable_compatible_extension, hl]) (fun i hi => by
    rw [← derivation_eval_relation x D P u ⟨i, hi⟩, h_loc_8730]; rfl)
  funext j
  simpa [exists_countable_compatible_extension] using congrFun hw j.1

theorem jacobian_kernel_constraint (x : τ → F) (D : Finset τ) (P : τ → MvPolynomial τ ℤ)
    (dif_105 : (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))).det ≠ 0) (w : τ → F)
    (hw0 : ∀ l ∉ D, w l = 0) (height_bihomogeneous_le : ∀ i ∈ D, ∑ l, aeval x (pderiv l (P i)) * w l = 0) : w = 0 := by
  have ring_hom_ext_of_surjective_mod : exists_countable_compatible_extension D (fun j => w j.1) = w := by
    funext l
    by_cases hl : l ∈ D <;> simp [exists_countable_compatible_extension, hl, hw0]
  have hM : Matrix.mulVec (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))) (fun j : D => w j.1) = 0 := by
    funext i
    rw [derivation_eval_relation, ring_hom_ext_of_surjective_mod]
    exact height_bihomogeneous_le i.1 i.2
  by_contra eva_108
  apply dif_105
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun j => w j.1, fun h0 => eva_108 ?_, hM⟩
  rw [← ring_hom_ext_of_surjective_mod, h0]
  funext l
  simp [exists_countable_compatible_extension]

omit [Fintype τ] [DecidableEq τ] in
theorem projective_point_field_condition_mono_1 {β : τ → Bool} {n n' : ℕ} {G : MvPolynomial τ ℤ} (h : projective_point_field_condition β n G) (hn : n ≤ n') :
    projective_point_field_condition β n' G :=
  ⟨h.1, h.2.1.trans hn, fun α => (h.2.2 α).trans hn⟩

end dual_extension_by_pderiv

open dual_extension_by_pderiv in
theorem dual_extension_by_pderiv_1 : dual_extension_by_pderiv := by
  intro τ F _ _ _ β x n n' S v H s wed_100 hn hH hx hs hderiv hbase
  have hvs := wed_100 s hs
  have eva_108 : ∀ l ∈ S.D, l ≠ s := fun l hl h => hs (h ▸ hl)
  refine ⟨⟨insert s S.D, Function.update S.R s H, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simpa using hH
    · rw [Function.update_of_ne (eva_108 l hl)]
      exact projective_point_field_condition_mono_1 (S.small l hl) hn
  · intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simpa using hx
    · rw [Function.update_of_ne (eva_108 l hl)]
      exact S.zero l hl
  · apply jacobian_det_ne_zero_of_trivial_kernel
    intro w hw0 height_bihomogeneous_le
    have hw' : (fun l => w l - w s * v s l) = 0 := by
      refine jacobian_kernel_constraint x S.D S.R S.jacobian _ (fun l hl => ?_) (fun i hi => ?_)
      · by_cases hls : l = s
        · subst hls
          simp [hvs.1 l hs]
        · have hl' : l ∉ insert s S.D := by simp [hls, hl]
          simp [hw0 l hl', hvs.1 l hl, Ne.symm hls]
      · have h1 := height_bihomogeneous_le i (Finset.mem_insert_of_mem hi)
        rw [Function.update_of_ne (eva_108 i hi)] at h1
        have h2 := hvs.2 i hi
        simp only [mul_sub, Finset.sum_sub_distrib, h1, zero_sub, neg_eq_zero]
        rw [show ∑ l, aeval x (pderiv l (S.R i)) * (w s * v s l) =
            w s * ∑ l, v s l * aeval x (pderiv l (S.R i)) by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring, h2, mul_zero]
    have hw : ∀ l, w l = w s * v s l := fun l => sub_eq_zero.mp (congrFun hw' l)
    have hs0 : w s = 0 := by
      have h1 := height_bihomogeneous_le s (Finset.mem_insert_self s S.D)
      simp only [Function.update_self] at h1
      have h2 : w s * ∑ l, v s l * aeval x (pderiv l H) = 0 := by
        rw [← h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [hw l]; ring
      exact (mul_eq_zero.mp h2).resolve_right hderiv
    funext l
    rw [hw l, hs0, zero_mul]
    rfl
  · intro l hl hβ l' hl'
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simp only [Function.update_self] at hl'
      exact hbase hβ l' hl'
    · rw [Function.update_of_ne (eva_108 l hl)] at hl'
      exact S.base l hl hβ l' hl'

end w_arith.witt_homogeneous_certificate
