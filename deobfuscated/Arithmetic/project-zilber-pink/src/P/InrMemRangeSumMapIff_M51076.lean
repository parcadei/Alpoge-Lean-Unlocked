import P.LogHeightLeOfRangeSubset_M45629

namespace NumberFieldPolynomials_6

open NumberFieldPolynomials_2 MvPolynomial NumberField Height Module Function Set

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι} {R : ι → MvPolynomial (Z ⊕ ι) ℤ}
  {z : Z → F}

section System
variable {α : Type} {a : α → Z} {G : Z → MvPolynomial Z ℤ} {x : Fin r → ι → F}

noncomputable def presentation_relation (r : ℕ) (G : Z → MvPolynomial Z ℤ) (R : ι → MvPolynomial (Z ⊕ ι) ℤ) :
    Z ⊕ Fin r × ι → MvPolynomial (Z ⊕ Fin r × ι) ℤ :=
  Sum.elim (fun i => rename .inl (G i)) fun v => rename (Sum.map id (Prod.mk v.1)) (R v.2)

omit [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] in
private theorem inl_mem_range_sum_map_iff {i : Z} :
    Sum.inl i ∈ range (Sum.map a (Prod.map (id : Fin r → Fin r) f)) ↔ i ∈ range a := by simp

omit [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] in
private theorem inr_mem_range_sum_map_iff {j : Fin r} {b : ι} : Sum.inr (j, b) ∈ range (Sum.map a (Prod.map id f)) ↔ b ∈ range f := by
  simp

omit [NumberField F] [Fintype σ] [DecidableEq σ] in
private theorem presentation_relations_force_vanishing (hz : Isn_100 a G z) {w : Z ⊕ Fin r × ι → F} (h0 : ∀ s, w (.inl (a s)) = 0)
    (hw : ∀ l ∉ range (Sum.map a (Prod.map id f)), finsum_over_fiber_eq_base_add_ite (Sum.elim z fun v => x v.1 v.2) w (presentation_relation r G R l) = 0) :
    w ∘ .inl = 0 ∧ ∀ j, ∀ b ∉ range f, finsum_over_fiber_eq_base_add_ite (x j) (fun l => w (.inr (j, l))) (exists_nearby_value_with_bounded_finset z (R b)) = 0 := by
  have h1 : w ∘ .inl = 0 := hz.unique _ h0 fun i hi => by
    have := hw (.inl i) (mt inl_mem_range_sum_map_iff.1 hi)
    rwa [presentation_relation, Sum.elim_inl, fiber_eval_rename, Sum.elim_comp_inl] at this
  refine ⟨h1, fun j b hb => ?_⟩
  have h2 : Sum.elim z (x j) = (Sum.elim z fun v => x v.1 v.2) ∘ Sum.map id (Prod.mk j) := by ext (i | l) <;> rfl
  have h3 : (Sum.elim (0 : Z → F) fun l => w (.inr (j, l))) = w ∘ Sum.map id (Prod.mk j) := by
    ext (i | l)
    exacts [(congrFun h1 i).symm, rfl]
  rw [fiber_evaluation_identity, h2, h3, ← fiber_eval_rename, ← hw (.inr (j, b)) (mt inr_mem_range_sum_map_iff.1 hb), presentation_relation, Sum.elim_inr]

omit [NumberField F] [Fintype σ] [DecidableEq σ] in
private theorem presentation_tangent_zero (hz : Isn_100 a G z) (hx : ∀ j, Isn_100 f (fun b => exists_nearby_value_with_bounded_finset z (R b)) (x j)) :
    Isn_100 (Sum.map a (Prod.map id f)) (presentation_relation r G R) (Sum.elim z fun v => x v.1 v.2) where
  zero := by
    rintro (i | ⟨j, b⟩) hl
    · exact (aeval_rename _ _ _).trans (hz.zero i (mt inl_mem_range_sum_map_iff.2 hl))
    · rw [← (hx j).zero b (mt inr_mem_range_sum_map_iff.2 hl), aeval_partial_specialization, presentation_relation, Sum.elim_inr, aeval_rename]
      congr 2
      ext (i | l) <;> rfl
  unique w h0 hw := by
    obtain ⟨h1, h2⟩ := presentation_relations_force_vanishing hz (fun s => h0 (.inl s)) hw
    ext (i | ⟨j, l⟩)
    · exact congrFun h1 i
    · exact congrFun ((hx j).unique _ (fun s => h0 (.inr (j, s))) (h2 j)) l

omit [NumberField F] in
private theorem presentation_tangent_smul [Fintype α] [DecidableEq α] (hz : Isn_100 a G z)
    (hx : ∀ j, Isn_100 f (fun b => exists_nearby_value_with_bounded_finset z (R b)) (x j)) {v : α ⊕ Fin r × σ → Z ⊕ Fin r × ι → F}
    (wed_100 : Dua_100 (Sum.map a (Prod.map id f)) (presentation_relation r G R) (Sum.elim z fun v => x v.1 v.2) v) :
    (∀ j, Dua_100 f (fun b => exists_nearby_value_with_bounded_finset z (R b)) (x j) fun s l => v (.inr (j, s)) (.inr (j, l))) ∧
      ∀ I : Fin r → σ → ι, ∏ j, min_115 (fun s l => v (.inr (j, s)) (.inr (j, l))) (I j) =
        min_115 v (Sum.map a fun t => (t.1, I t.1 t.2)) := by
  have h0 : ∀ q s, v (.inr q) (.inl (a s)) = 0 := fun q s => (wed_100.dual _ (.inl s)).trans (by simp)
  have h1 := fun q => (presentation_relations_force_vanishing hz (h0 q) (wed_100.tangent _)).2
  refine ⟨fun j => ⟨fun s t => (wed_100.dual _ (.inr (j, t))).trans (by simp), fun s => h1 _ j⟩, fun I => ?_⟩
  have h2 : (Matrix.of fun s t => v s (Sum.map a (fun t => (t.1, I t.1 t.2)) t)) = Matrix.fromBlocks 1
      (.of fun s t => v (.inl s) (.inr (t.1, I t.1 t.2))) 0
      ((Matrix.blockDiagonal fun j => .of fun s t => v (.inr (j, s)) (.inr (j, I j t))).submatrix
        (Equiv.prodComm _ _) (Equiv.prodComm _ _)) := by
    ext (s | ⟨j, s⟩) (t | ⟨j', t⟩)
    · exact (wed_100.dual _ (.inl t)).trans (by simp [Matrix.one_apply])
    · rfl
    · exact h0 _ t
    · change v (.inr (j, s)) (.inr (j', I j' t)) = if j = j' then v (.inr (j, s)) (.inr (j, I j t)) else 0
      split_ifs with hj
      · rw [hj]
      · exact congrFun ((hx j').unique _ (fun t => (wed_100.dual _ (.inr (j', t))).trans (by simp [hj])) (h1 _ j')) _
  rw [min_115, h2, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_submatrix_equiv_self,
    Matrix.det_blockDiagonal]
  rfl

end System

theorem projective_coordinate_bound_3 (h : degree_coefficient_bounds e C) (hf : Injective f) {α : Type} [Fintype α] {a : α → Z} (ha : Injective a)
    {G : Z → MvPolynomial Z ℤ} (hn : Fintype.card Z + r * Fintype.card ι ≤ n)
    (hG : ∀ i ∉ range a, projective_point_field_condition (fun _ => ()) n (G i)) (hR : ∀ b ∉ range f, projective_point_field_condition Sum.isLeft n (R b))
    (hz : Isn_100 a G z) {x : Fin r → ι → F} (hx : ∀ j, Isn_100 f (fun b => exists_nearby_value_with_bounded_finset z (R b)) (x j)) :
    (∃ H : MvPolynomial (α ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ projective_point_field_condition bal_100 (e n) H ∧
      eval (fun v => x v.1 (f v.2)) (exists_nearby_value_with_bounded_finset (z ∘ a) H) = 0) ∨
    ∃ v : Fin r → σ → ι → F, (∀ j, Dua_100 f (fun b => exists_nearby_value_with_bounded_finset z (R b)) (x j) (v j)) ∧
      ∑ j, logHeight (min_115 (v j)) ≤ Fintype.card α * logHeight z + Fintype.card σ * ∑ j, logHeight (x j) +
        (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) +
          C n (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hβ : (bal_100 : Z ⊕ Fin r × ι → _) ∘ Sum.map a (Prod.map id f) = bal_100 := by ext1 (s | s) <;> rfl
  refine (degree_coefficient_bounds_of_rename (n := n) h bal_100 (ha.sumMap (injective_id.prodMap hf)) (by simpa using hn) ?_
    (presentation_tangent_zero hz hx)).imp ?_ ?_
  · rintro (i | ⟨j, b⟩) hl
    · exact mul_108 (fun _ => none) (fun _ => rfl) Sum.inl_injective (hG i (mt inl_mem_range_sum_map_iff.2 hl))
    · exact mul_108 (fun c => if c then none else some j) (by rintro (_ | _) <;> rfl)
        (injective_id.sumMap (Prod.mk_right_injective j)) (hR b (mt inr_mem_range_sum_map_iff.2 hl))
  · rintro ⟨H, h0, hs, hH⟩
    refine ⟨H, h0, hβ ▸ hs, ?_⟩
    rw [← coe_aeval_eq_eval, RingHom.coe_coe, aeval_partial_specialization, ← hH]
    congr 2
    ext (s | s) <;> rfl
  · rintro ⟨v, wed_100, hI⟩
    obtain ⟨h1, h2⟩ := presentation_tangent_smul hz hx wed_100
    refine ⟨_, h1, le_trans ?_ (hI.trans ?_)⟩
    · rw [← logHeight_fun_prod_eq fun j h0 => ?_]
      · exact log_108 fun I => ⟨⟨_, by ext1 (s | s) <;> rfl⟩, h2 I⟩
      · have := congrFun h0 f
        rw [min_115, show (Matrix.of fun s t => v (.inr (j, s)) (.inr (j, f t))) = 1 from
          Matrix.ext fun s t => (h1 j).dual s t, Matrix.det_one] at this
        exact one_ne_zero this
    · have exi_122 : fib_104 bal_100 (Sum.elim z fun v => x v.1 v.2) none ≤ logHeight z :=
        log_108 (by rintro ⟨i | l, hl⟩; exacts [⟨i, rfl⟩, nomatch hl])
      have evr_100 : ∀ j, fib_104 bal_100 (Sum.elim z fun v => x v.1 v.2) (some j) ≤ logHeight (x j) := fun j =>
        log_108 (by
          rintro ⟨i | ⟨j', l⟩, hl⟩
          · exact nomatch hl
          · obtain rfl : j' = j := Option.some_injective _ hl
            exact ⟨l, rfl⟩)
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, Finset.mul_sum]
      gcongr with j _ j
      · exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => exi_122).trans_eq (by simp)
      · exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => evr_100 j).trans_eq (by simp)
      · exact evr_100 j

end NumberFieldPolynomials_6
