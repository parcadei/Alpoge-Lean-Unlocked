import P.FinsumOverFiberEqBaseAddIte_M06603

noncomputable section
namespace w_arith.witt_homogeneous_certificate
open Height

namespace mixed_polynomial_evaluation

variable {κ τ F : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]

theorem exists_fin_equiv_zero_eq {α : Type} [Fintype α] (a : α) : ∃ (q : ℕ) (s : Fin (q + 1) ≃ α), s 0 = a := by
  have hc : Fintype.card α = Fintype.card α - 1 + 1 := by
    have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
    omega
  let e : Fin (Fintype.card α - 1 + 1) ≃ α := (finCongr hc.symm).trans (Fintype.equivFin α).symm
  exact ⟨Fintype.card α - 1, (Equiv.swap 0 (e.symm a)).trans e, by simp⟩

theorem sum_right_complement_eq_subtype_sum (D : Finset (κ ⊕ τ)) (f : κ ⊕ τ → F) :
    ∑ s ∈ Finset.univ.filter (fun s => s ∉ D ∧ Sum.isLeft s = false), f s =
      ∑ t : {t : τ // Sum.inr t ∉ D}, f (Sum.inr t.1) := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp only [Sum.isLeft_inl, Sum.isLeft_inr, Bool.true_eq_false, and_false, and_true, ite_false,
    Finset.sum_const_zero, zero_add]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

variable {c : κ → F} {z : τ → F} {n : ℕ} {v : κ ⊕ τ → κ ⊕ τ → F}

theorem dual_coordinate_expansion (h_loc_9241 : coordinate_reconstruction_2) (S : RationalShadowApproximation Sum.isLeft (Sum.elim c z) n) (wed_100 : S.Dual v) (t : τ) :
    z t = ∑ a : {t : τ // Sum.inr t ∉ S.D}, z a * v (Sum.inr a) (Sum.inr t) := by
  have h := (h_loc_9241 (κ ⊕ τ) F Sum.isLeft (Sum.elim c z) n S v wed_100).2 (Sum.inr t) rfl
  rw [sum_right_complement_eq_subtype_sum] at h
  simpa using h

theorem dual_right_left_eq_zero (h_loc_9241 : coordinate_reconstruction_2) (S : RationalShadowApproximation Sum.isLeft (Sum.elim c z) n) (wed_100 : S.Dual v)
    (a : {t : τ // Sum.inr t ∉ S.D}) (k : κ) : v (Sum.inr a) (Sum.inl k) = 0 :=
  (h_loc_9241 (κ ⊕ τ) F Sum.isLeft (Sum.elim c z) n S v wed_100).1 _ a.2 rfl _ rfl

theorem exists_nonzero_right_coordinate (h_loc_9241 : coordinate_reconstruction_2) (S : RationalShadowApproximation Sum.isLeft (Sum.elim c z) n) (wed_100 : S.Dual v)
    (hz : z ≠ 0) : ∃ a : {t : τ // Sum.inr t ∉ S.D}, z a ≠ 0 := by
  by_contra h
  push Not at h
  apply hz
  funext t
  rw [dual_coordinate_expansion h_loc_9241 S wed_100 t]
  simp [h]

theorem dual_right_block_eq_identity (S : RationalShadowApproximation Sum.isLeft (Sum.elim c z) n) (wed_100 : S.Dual v) {q : ℕ}
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (a b : Fin (q + 1)) :
    v (Sum.inr (s a)) (Sum.inr (s b)) = if a = b then 1 else 0 := by
  rw [(wed_100 _ (s a).2).1 _ (s b).2]
  simp [Subtype.ext_iff.symm, s.injective.eq_iff]

theorem linear_independent_cons_dual_rows (S : RationalShadowApproximation Sum.isLeft (Sum.elim c z) n) (wed_100 : S.Dual v) {q : ℕ}
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (h0 : z (s 0) ≠ 0) :
    LinearIndependent F (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr : Fin (q + 1) → τ → F) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have exi_115 : ∀ b, g 0 * z (s b) + ∑ j : Fin q, g j.succ * (if j.succ = b then 1 else 0) = 0 := by
    intro b
    have h := congrFun hg (s b)
    simpa [Fin.sum_univ_succ, dual_right_block_eq_identity S wed_100 s] using h
  have hg0 : g 0 = 0 := by
    have h := exi_115 0
    simp only [Fin.succ_ne_zero, ite_false, mul_zero, Finset.sum_const_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right h0
  intro i
  refine Fin.cases hg0 (fun k => ?_) i
  have h := exi_115 k.succ
  simpa [hg0, Fin.succ_inj] using h

variable {D : Finset (κ ⊕ τ)} {q : ℕ}

def sum_complement_equiv (D : Finset (κ ⊕ τ)) (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) :
    {l // l ∉ D} ≃ {k : κ // Sum.inl k ∉ D} ⊕ Fin (q + 1) :=
  Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.refl _) s.symm)

def exists_countable_compatible_extension (D : Finset (κ ⊕ τ)) (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ)
    (l : {l // l ∉ D}) : κ ⊕ τ :=
  Sum.elim (fun k => Sum.inl k.1) (fun a => Sum.inr (I a)) (sum_complement_equiv D s l)

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem sum_complement_symm_inl (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (k : {k : κ // Sum.inl k ∉ D}) :
    ((sum_complement_equiv D s).symm (Sum.inl k)).1 = Sum.inl k.1 := rfl

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem complement_equiv_symm_inr (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (a : Fin (q + 1)) :
    ((sum_complement_equiv D s).symm (Sum.inr a)).1 = Sum.inr (s a).1 := rfl

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem compatible_extension_apply_left (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ)
    (k : {k : κ // Sum.inl k ∉ D}) : exists_countable_compatible_extension D s I ((sum_complement_equiv D s).symm (Sum.inl k)) = Sum.inl k.1 := by
  simp [exists_countable_compatible_extension]

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem extension_complement_symm_inr (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ) (a : Fin (q + 1)) :
    exists_countable_compatible_extension D s I ((sum_complement_equiv D s).symm (Sum.inr a)) = Sum.inr (I a) := by
  simp [exists_countable_compatible_extension]

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem extension_preserves_left (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ) :
    Sum.isLeft ∘ exists_countable_compatible_extension D s I = Sum.isLeft ∘ Subtype.val := by
  funext l
  obtain ⟨l | l, h⟩ := l <;> rfl

theorem dual_coordinate_reconstruction (h_loc_9241 : coordinate_reconstruction_2) (S : RationalShadowApproximation Sum.isLeft (Sum.elim c z) n) (wed_100 : S.Dual v)
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (I : Fin (q + 1) → τ) :
    (Matrix.of fun a b : {l // l ∉ S.D} => v a.1 (exists_countable_compatible_extension S.D s I b)).det =
      (Matrix.of fun a b : Fin (q + 1) => v (Sum.inr (s a)) (Sum.inr (I b))).det := by
  rw [← Matrix.det_submatrix_equiv_self (sum_complement_equiv S.D s).symm]
  set M := (Matrix.of fun a b : {l // l ∉ S.D} => v a.1 (exists_countable_compatible_extension S.D s I b)).submatrix
    (sum_complement_equiv S.D s).symm (sum_complement_equiv S.D s).symm with hM
  have h_loc_781 : M = Matrix.fromBlocks 1 M.toBlocks₁₂ 0
      (Matrix.of fun a b : Fin (q + 1) => v (Sum.inr (s a)) (Sum.inr (I b))) := by
    ext (i | i) (j | j)
    · simp only [hM, Matrix.submatrix_apply, Matrix.of_apply, sum_complement_symm_inl, compatible_extension_apply_left,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      rw [(wed_100 _ i.2).1 _ j.2]
      simp [Subtype.ext_iff]
    · rfl
    · simp only [hM, Matrix.submatrix_apply, Matrix.of_apply, complement_equiv_symm_inr, compatible_extension_apply_left,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact dual_right_left_eq_zero h_loc_9241 S wed_100 (s i) j
    · simp only [hM, Matrix.submatrix_apply, Matrix.of_apply, complement_equiv_symm_inr, extension_complement_symm_inr,
        Matrix.fromBlocks_apply₂₂]
  rw [h_loc_781, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

open Classical in
theorem product_coordinate_ratio (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I J : Fin (q + 1) → τ) (Λ : Set τ) :
    (∏ b : {l // l ∉ D}, if exists_countable_compatible_extension D s I b ∈ Sum.inr '' Λ then
        Sum.elim c z (exists_countable_compatible_extension D s J b) / Sum.elim c z (exists_countable_compatible_extension D s I b) else 1) =
      ∏ b : Fin (q + 1), if I b ∈ Λ then z (J b) / z (I b) else 1 := by
  rw [← (sum_complement_equiv D s).symm.prod_comp, Fintype.prod_sum_type]
  simp [compatible_extension_apply_left, extension_complement_symm_inr]

theorem cons_dual_row_matrix_eq (h_loc_9241 : coordinate_reconstruction_2) (S : RationalShadowApproximation Sum.isLeft (Sum.elim c z) n) (wed_100 : S.Dual v)
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (I : Fin (q + 1) → τ) :
    (Matrix.of fun a b => (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr : Fin (q + 1) → τ → F) a
        (I b)).det = z (s 0) * (Matrix.of fun a b : Fin (q + 1) => v (Sum.inr (s a)) (Sum.inr (I b))).det := by
  set A : Matrix (Fin (q + 1)) (Fin (q + 1)) F :=
    Matrix.of (Fin.cons (fun b => z (s b)) fun j b => if j.succ = b then 1 else 0) with hA
  have hmul : (Matrix.of fun a b => (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr :
      Fin (q + 1) → τ → F) a (I b)) = A * Matrix.of fun a b => v (Sum.inr (s a)) (Sum.inr (I b)) := by
    ext a b
    rw [Matrix.mul_apply]
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [hA, Matrix.of_apply, Fin.cons_zero]
      rw [dual_coordinate_expansion h_loc_9241 S wed_100 (I b)]
      exact (s.sum_comp fun a => z a * v (Sum.inr a) (Sum.inr (I b))).symm
    · simp [hA]
  have dif_105 : A.det = z (s 0) := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [Fin.prod_univ_succ, hA]
    · intro i j hij
      induction i using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ k => simp [hA, (show j < k.succ from hij).ne']
  rw [hmul, Matrix.det_mul, dif_105]

theorem jacobian_minor_cons_dual_rows (h_loc_9241 : coordinate_reconstruction_2) (S : RationalShadowApproximation Sum.isLeft (Sum.elim c z) n) (wed_100 : S.Dual v)
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (Λ : Set τ) (I J : Fin (q + 1) → τ) :
    jacobian_minor Λ z (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr) I J =
      z (s 0) * jacobian_minor (Sum.inr '' Λ) (Sum.elim c z) (fun l : {l // l ∉ S.D} => v l.1)
        (exists_countable_compatible_extension S.D s I) (exists_countable_compatible_extension S.D s J) := by
  unfold jacobian_minor
  rw [dual_coordinate_reconstruction h_loc_9241 S wed_100 s I, product_coordinate_ratio s I J Λ, cons_dual_row_matrix_eq h_loc_9241 S wed_100 s I, mul_assoc]

end mixed_polynomial_evaluation

theorem mixed_polynomial_evaluation_1 : mixed_polynomial_evaluation := by
  intro h_loc_9241 κ τ F _ _ _ _ _ _ c z n S v Λ wed_100 hz
  obtain ⟨t0, exc_101⟩ := mixed_polynomial_evaluation.exists_nonzero_right_coordinate h_loc_9241 S wed_100 hz
  obtain ⟨q, s, hs0⟩ := mixed_polynomial_evaluation.exists_fin_equiv_zero_eq t0
  have h0 : z (s 0) ≠ 0 := hs0 ▸ exc_101
  refine ⟨q, s, h0, mixed_polynomial_evaluation.linear_independent_cons_dual_rows S wed_100 s h0, ?_⟩
  refine le_trans (le_of_eq ?_) (logHeight_comp_le (fun p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ) =>
    (⟨(mixed_polynomial_evaluation.exists_countable_compatible_extension S.D s p.1, mixed_polynomial_evaluation.exists_countable_compatible_extension S.D s p.2), mixed_polynomial_evaluation.extension_preserves_left s p.1,
      mixed_polynomial_evaluation.extension_preserves_left s p.2⟩ : {p : ({l // l ∉ S.D} → κ ⊕ τ) × ({l // l ∉ S.D} → κ ⊕ τ) //
        Sum.isLeft ∘ p.1 = Sum.isLeft ∘ Subtype.val ∧ Sum.isLeft ∘ p.2 = Sum.isLeft ∘ Subtype.val})) _)
  refine Eq.trans ?_ (logHeight_smul_eq_logHeight _ h0)
  unfold number_field_family_height_1
  congr 1
  funext p
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
  exact mixed_polynomial_evaluation.jacobian_minor_cons_dual_rows h_loc_9241 S wed_100 s Λ p.1 p.2

end w_arith.witt_homogeneous_certificate
