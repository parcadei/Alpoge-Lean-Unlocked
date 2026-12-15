import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

open Matrix

namespace X

variable {L : Type} [Field L]

noncomputable def exists_fixed_tripotent_of_idempotent {ι κ : Type} [Fintype κ] (v : AbsoluteValue L ℝ) (M : Matrix ι κ L)
    (i : ι) : ℝ :=
  ⨆ l, v (M i l)

noncomputable def matrix_abs_value {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) : ℝ :=
  ∑ i, Real.log (exists_fixed_tripotent_of_idempotent v M i) - Real.log (v M.det)

noncomputable def mem_level_three_of_related (v : AbsoluteValue L ℝ) (r : ℕ) : ℝ := by
  classical
  exact if IsNonarchimedean ⇑v then 1 else (r.factorial : ℝ) * (r : ℝ) ^ r

noncomputable def algebraic_relation_of_cofinite_specializations (v : AbsoluteValue L ℝ) (n : ℕ) : ℝ := by
  classical
  exact if IsNonarchimedean ⇑v then 1 else (n : ℝ)

lemma nonarchimedean_factor_eq_one {v : AbsoluteValue L ℝ} (wed_100 : IsNonarchimedean ⇑v) (n : ℕ) :
    algebraic_relation_of_cofinite_specializations v n = 1 := by
  simp [algebraic_relation_of_cofinite_specializations, wed_100]

lemma archimedean_factor_eq_nat {v : AbsoluteValue L ℝ} (wed_100 : ¬ IsNonarchimedean ⇑v) (n : ℕ) :
    algebraic_relation_of_cofinite_specializations v n = n := by
  simp [algebraic_relation_of_cofinite_specializations, wed_100]

lemma one_le_specialization_bound (v : AbsoluteValue L ℝ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ algebraic_relation_of_cofinite_specializations v n := by
  by_cases wed_100 : IsNonarchimedean ⇑v
  · rw [nonarchimedean_factor_eq_one wed_100]
  · rw [archimedean_factor_eq_nat wed_100]
    exact_mod_cast hn

lemma factorial_power_bound (v : AbsoluteValue L ℝ) (r : ℕ) : mem_level_three_of_related v r = algebraic_relation_of_cofinite_specializations v r.factorial * algebraic_relation_of_cofinite_specializations v r ^ r := by
  by_cases wed_100 : IsNonarchimedean ⇑v
  · simp [mem_level_three_of_related, algebraic_relation_of_cofinite_specializations, wed_100]
  · simp [mem_level_three_of_related, algebraic_relation_of_cofinite_specializations, wed_100]

lemma level_scale_pos (v : AbsoluteValue L ℝ) {r : ℕ} (hr : 1 ≤ r) : 0 < mem_level_three_of_related v r := by
  rw [factorial_power_bound]
  have h1 := one_le_specialization_bound v (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero r))
  have h2 := one_le_specialization_bound v hr
  exact mul_pos (by linarith) (pow_pos (by linarith) _)

lemma nonneg_of_subadditive_homogeneous {ι κ : Type} [Fintype κ] (v : AbsoluteValue L ℝ) (M : Matrix ι κ L) (i : ι) :
    0 ≤ exists_fixed_tripotent_of_idempotent v M i :=
  Real.iSup_nonneg_of_nonnegHomClass v (M i)

lemma abs_entry_le_row_bound {ι κ : Type} [Fintype κ] (v : AbsoluteValue L ℝ) (M : Matrix ι κ L) (i : ι)
    (l : κ) : v (M i l) ≤ exists_fixed_tripotent_of_idempotent v M i :=
  Finite.le_ciSup_of_le l le_rfl

lemma matrix_row_bound_pos_of_det_ne_zero {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) (hM : M.det ≠ 0) (i : ι) : 0 < exists_fixed_tripotent_of_idempotent v M i := by
  by_contra h
  apply hM
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro l
  by_contra hl
  exact h (lt_of_lt_of_le (v.pos hl) (abs_entry_le_row_bound v M i l))

lemma nonarchimedean_finset_sum_le_of_forall_le {β : Type} (v : AbsoluteValue L ℝ) (s : Finset β) (f : β → L) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ x ∈ s, v (f x) ≤ B) :
    v (∑ x ∈ s, f x) ≤ algebraic_relation_of_cofinite_specializations v s.card * B := by
  by_cases wed_100 : IsNonarchimedean ⇑v
  · rw [nonarchimedean_factor_eq_one wed_100, one_mul]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hB
    · exact (IsNonarchimedean.apply_sum_le_sup wed_100 hs).trans (Finset.sup'_le hs _ h)
  · rw [archimedean_factor_eq_nat wed_100]
    calc v (∑ x ∈ s, f x) ≤ ∑ x ∈ s, v (f x) := v.sum_le s f
      _ ≤ ∑ _x ∈ s, B := Finset.sum_le_sum h
      _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

lemma absolute_value_det_le_factorial_mul {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (N : Matrix ι ι L) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ σ : Equiv.Perm ι, ∏ i, v (N i (σ i)) ≤ B) :
    v N.det ≤ algebraic_relation_of_cofinite_specializations v (Fintype.card ι).factorial * B := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have key := nonarchimedean_finset_sum_le_of_forall_le v Finset.univ
    (fun σ : Equiv.Perm ι => Equiv.Perm.sign σ • ∏ i, Nᵀ (σ i) i) B hB (by
      intro σ _
      have hs : v (Equiv.Perm.sign σ • ∏ i, Nᵀ (σ i) i) = v (∏ i, Nᵀ (σ i) i) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      rw [hs, map_prod]
      simpa [Matrix.transpose_apply] using h σ)
  simpa [Finset.card_univ, Fintype.card_perm] using key

lemma exists_of_independent_powers_and_det {α κ : Type} [Fintype κ] [DecidableEq κ] (u : α → κ → L)
    (hu : ∀ c : κ → L, (∀ x, ∑ b, u x b * c b = 0) → c = 0) :
    ∃ g : κ → α, Function.Injective g ∧ (Matrix.of fun a b => u (g a) b).det ≠ 0 := by
  classical
  have hlo_136 : Submodule.span L (Set.range u) = ⊤ := by
    by_contra eva_108
    obtain ⟨φ, hφ, is_unit_of_matrix_base_change⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr eva_108) inferInstance
    apply hφ
    have hc : (fun b : κ => φ (fun j => if b = j then 1 else 0)) = 0 := by
      apply hu
      intro x
      have hx : φ (u x) = 0 := by
        have hmem : φ (u x) ∈ (Submodule.span L (Set.range u)).map φ :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, rfl⟩)
        rw [is_unit_of_matrix_base_change] at hmem
        exact (Submodule.mem_bot L).mp hmem
      rw [LinearMap.pi_apply_eq_sum_univ φ (u x)] at hx
      simpa [smul_eq_mul] using hx
    apply LinearMap.ext
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ φ y]
    simp [fun b => congrFun hc b]
  obtain ⟨κ', a, ha, commuting_matrix_polynomial_relation, hli⟩ := exists_linearIndependent' L u
  have : Finite κ' := hli.finite
  have : Fintype κ' := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' = Fintype.card κ := by
    rw [← finrank_span_eq_card hli, commuting_matrix_polynomial_relation, hlo_136, finrank_top, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ κ' := Fintype.equivOfCardEq hcard.symm
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have h_linIndep_29 : LinearIndependent L (Matrix.of fun i b => u ((a ∘ e) i) b).row :=
    hli.comp e e.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at h_linIndep_29
  exact h_linIndep_29.ne_zero

end X

variable {L : Type} [Field L]

theorem exists_minor_with_bounded_coordinates_1 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue L ℝ) (S : Matrix ι κ L)
    (hS : LinearIndependent L (fun a : κ => fun l : ι => S l a)) :
    ∃ g : κ → ι, Function.Injective g ∧ (S.submatrix g id).det ≠ 0 ∧
      ∀ l a, v ((S * (S.submatrix g id)⁻¹) l a) ≤ 1 := by
  classical
  obtain ⟨symmetric_shear_conjugation, hg0, h_loc_2247⟩ := X.exists_of_independent_powers_and_det (fun l : ι => S l) (by
    intro c hc
    have h0 := (Fintype.linearIndependent_iff.mp hS) c (by
      funext l
      simpa [Finset.sum_apply, mul_comm] using hc l)
    funext b
    exact h0 b)
  let F : (κ ↪ ι) → ℝ := fun e => v (S.submatrix e id).det
  have : Nonempty (κ ↪ ι) := ⟨⟨symmetric_shear_conjugation, hg0⟩⟩
  obtain ⟨e0, he0⟩ := Finite.exists_max F
  have hpos : 0 < F e0 := lt_of_lt_of_le (v.pos h_loc_2247) (he0 ⟨symmetric_shear_conjugation, hg0⟩)
  have hA : (S.submatrix e0 id).det ≠ 0 := fun h => by simp [F, h] at hpos
  refine ⟨e0, e0.injective, hA, ?_⟩
  intro l a
  set A := S.submatrix e0 id with h_arg_14139
  set X := S * A⁻¹ with h_loc_21112
  have h_loc_12507 : X * A = S := by
    rw [h_loc_21112, Matrix.mul_assoc, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),
      Matrix.mul_one]
  have height_bihomogeneous_le : S l = ∑ b, X l b • A b := by
    funext k
    rw [← h_loc_12507]
    simp [Matrix.mul_apply, Finset.sum_apply]
  have h_loc_12675 : (A.updateRow a (S l)).det = X l a * A.det := by
    rw [height_bihomogeneous_le, Matrix.det_updateRow_sum, smul_eq_mul]
  have hsub : A.updateRow a (S l) = S.submatrix (Function.update (⇑e0) a l) id := by
    ext i k
    by_cases h : i = a
    · subst h
      simp
    · simp [h_arg_14139, Matrix.updateRow_apply, h]
  have hle : v (A.updateRow a (S l)).det ≤ v A.det := by
    rw [hsub]
    by_cases hinj : Function.Injective (Function.update (⇑e0) a l)
    · exact he0 ⟨_, hinj⟩
    · obtain ⟨i, i', hii, eva_108⟩ := Function.not_injective_iff.mp hinj
      rw [Matrix.det_zero_of_row_eq eva_108 (by funext k; simp [hii])]
      simp
  rw [h_loc_12675, map_mul] at hle
  have h_lt_65 : 0 < v A.det := v.pos hA
  by_contra hgt
  have h_lt_797 := lt_of_not_ge hgt
  nlinarith

namespace X

lemma mat_110 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue L ℝ) (M' : Matrix ι ι L) (S T T1 : Matrix ι κ L) (A' : Matrix κ κ L)
    (la' : ι → L) (a' : ℝ) (g : κ → ι) (hg : Function.Injective g) (hι : 1 ≤ Fintype.card ι)
    (pol_110 : ∀ l b, v (T1 l b) ≤ 1) (hT : T = T1 * A')
    (h_loc_15859 : M' * S = diagonal la' * M' * T)
    (h_exists_168 : ∀ I : Finset ι, I.card = Fintype.card κ → ∏ i ∈ I, v (la' i) ≤ a') :
    v M'.det * v (S.submatrix g id).det ≤
      mem_level_three_of_related v (Fintype.card ι) * a' * (∏ i, exists_fixed_tripotent_of_idempotent v M' i) * v A'.det := by
  classical
  subst hT
  let C := {j : ι // j ∉ Set.range g}
  have hinj : Function.Injective (Sum.elim g (Subtype.val : C → ι)) :=
    Function.Injective.sumElim hg Subtype.val_injective (fun a j h => j.2 ⟨a, h⟩)
  have hsurj : Function.Surjective (Sum.elim g (Subtype.val : C → ι)) := by
    intro i
    by_cases h : i ∈ Set.range g
    · obtain ⟨a, rfl⟩ := h
      exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr ⟨i, h⟩, rfl⟩
  let e : κ ⊕ C ≃ ι := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have h_loc_6311 : ∀ b, e (Sum.inl b) = g b := fun b => rfl
  have h_loc_3661 : ∀ j : C, e (Sum.inr j) = j.1 := fun j => rfl
  have h_loc_5834 : ∀ b, e.symm (g b) = Sum.inl b := fun b => by
    rw [Equiv.symm_apply_eq]; rfl
  have h_loc_5033 : ∀ j : C, e.symm j.1 = Sum.inr j := fun j => by
    rw [Equiv.symm_apply_eq]; rfl
  let E : Matrix ι C L := Matrix.of fun l j => if l = j.1 then 1 else 0
  let P : Matrix ι (κ ⊕ C) L := fromCols S E
  have hP : (P.submatrix id e.symm).det = (S.submatrix g id).det := by
    rw [← Matrix.det_submatrix_equiv_self e]
    have h_loc_11788 : (P.submatrix id e.symm).submatrix e e =
        fromBlocks (S.submatrix g id) 0 (S.submatrix Subtype.val id) (1 : Matrix C C L) := by
      ext (b | j) (b' | k)
      · simp [P, h_loc_6311, h_loc_5834]
      · have eva_108 : g b ≠ k.1 := fun h => k.2 ⟨b, h⟩
        simp [P, E, h_loc_6311, eva_108]
      · simp [P, h_loc_3661]
      · simp [P, E, h_loc_3661, h_loc_5033, Matrix.one_apply]
        exact if_congr Subtype.ext_iff.symm rfl rfl
    rw [h_loc_11788, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  let is_compatible_lie_extension : Matrix ι (κ ⊕ C) L := fromCols (diagonal la' * M' * T1) (M' * E)
  let B : Matrix (κ ⊕ C) (κ ⊕ C) L := fromBlocks A' 0 0 1
  have h_le_3861 : M' * P = is_compatible_lie_extension * B := by
    simp only [P, is_compatible_lie_extension, B, Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks, h_loc_15859]
    simp [Matrix.mul_assoc]
  have dif_105 : M'.det * (S.submatrix g id).det = (is_compatible_lie_extension.submatrix id e.symm).det * A'.det := by
    have h1 : M' * P.submatrix id e.symm = (M' * P).submatrix id e.symm := by
      ext i c
      simp [Matrix.mul_apply]
    have h2 : (is_compatible_lie_extension * B).submatrix id e.symm =
        is_compatible_lie_extension.submatrix id e.symm * B.submatrix e.symm e.symm :=
      Matrix.submatrix_mul is_compatible_lie_extension B id e.symm e.symm e.symm.bijective
    have h3 : (B.submatrix e.symm e.symm).det = A'.det := by
      rw [Matrix.det_submatrix_equiv_self e.symm B, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
        mul_one]
    rw [← hP, ← Matrix.det_mul, h1, h_le_3861, h2, Matrix.det_mul, h3]
  have hentry : ∀ i c, v (is_compatible_lie_extension.submatrix id e.symm i c) ≤
      (if c ∈ Set.range g then v (la' i) * algebraic_relation_of_cofinite_specializations v (Fintype.card ι) else 1) * exists_fixed_tripotent_of_idempotent v M' i := by
    intro i c
    by_cases hc : c ∈ Set.range g
    · rw [if_pos hc]
      obtain ⟨b, rfl⟩ := hc
      have com_102 : is_compatible_lie_extension.submatrix id e.symm i (g b) = la' i * (M' * T1) i b := by
        simp [is_compatible_lie_extension, h_loc_5834, Matrix.mul_assoc, Matrix.diagonal_mul]
      rw [com_102, map_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (v.nonneg _)
      have hs := nonarchimedean_finset_sum_le_of_forall_le v Finset.univ (fun l => M' i l * T1 l b) (exists_fixed_tripotent_of_idempotent v M' i)
        (nonneg_of_subadditive_homogeneous v M' i) (by
          intro l _
          rw [map_mul]
          calc v (M' i l) * v (T1 l b) ≤ exists_fixed_tripotent_of_idempotent v M' i * 1 :=
                mul_le_mul (abs_entry_le_row_bound v M' i l) (pol_110 l b) (v.nonneg _) (nonneg_of_subadditive_homogeneous v M' i)
            _ = exists_fixed_tripotent_of_idempotent v M' i := mul_one _)
      simpa [Matrix.mul_apply, Finset.card_univ] using hs
    · rw [if_neg hc, one_mul]
      have com_102 : is_compatible_lie_extension.submatrix id e.symm i c = M' i c := by
        have h' := h_loc_5033 ⟨c, hc⟩
        simp [is_compatible_lie_extension, E, h', Matrix.mul_apply]
      rw [com_102]
      exact abs_entry_le_row_bound v M' i c
  have h_loc_8007 : ∀ σ : Equiv.Perm ι,
      (Finset.univ.filter (fun i => σ i ∈ Set.range g)).card = Fintype.card κ := by
    intro σ
    have is_unit_of_matrix_base_change : Finset.univ.filter (fun i => σ i ∈ Set.range g) =
        (Finset.univ.map ⟨g, hg⟩).map σ.symm.toEmbedding := by
      ext i
      simp
    rw [is_unit_of_matrix_base_change, Finset.card_map, Finset.card_map, Finset.card_univ]
  have h_lt_1251 : 0 ≤ a' :=
    le_trans (Finset.prod_nonneg fun i _ => v.nonneg _) (h_exists_168 _ (h_loc_8007 1))
  have hc1 := one_le_specialization_bound v hι
  have h_le_522 : 0 ≤ ∏ i, exists_fixed_tripotent_of_idempotent v M' i := Finset.prod_nonneg fun i _ => nonneg_of_subadditive_homogeneous v M' i
  have h_le_3698 : 0 ≤ algebraic_relation_of_cofinite_specializations v (Fintype.card ι) ^ Fintype.card κ := pow_nonneg (by linarith) _
  have height_bound_prod : ∀ σ : Equiv.Perm ι, ∏ i, v (is_compatible_lie_extension.submatrix id e.symm i (σ i)) ≤
      a' * algebraic_relation_of_cofinite_specializations v (Fintype.card ι) ^ Fintype.card κ * ∏ i, exists_fixed_tripotent_of_idempotent v M' i := by
    intro σ
    calc ∏ i, v (is_compatible_lie_extension.submatrix id e.symm i (σ i))
        ≤ ∏ i, (if σ i ∈ Set.range g then v (la' i) * algebraic_relation_of_cofinite_specializations v (Fintype.card ι) else 1) *
            exists_fixed_tripotent_of_idempotent v M' i :=
          Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hentry i (σ i))
      _ = (∏ i ∈ Finset.univ.filter (fun i => σ i ∈ Set.range g), v (la' i)) *
            algebraic_relation_of_cofinite_specializations v (Fintype.card ι) ^ Fintype.card κ * ∏ i, exists_fixed_tripotent_of_idempotent v M' i := by
          rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_mul_distrib,
            Finset.prod_const, h_loc_8007 σ]
      _ ≤ a' * algebraic_relation_of_cofinite_specializations v (Fintype.card ι) ^ Fintype.card κ * ∏ i, exists_fixed_tripotent_of_idempotent v M' i :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (h_exists_168 _ (h_loc_8007 σ)) h_le_3698) h_le_522
  have hB0 : 0 ≤ a' * algebraic_relation_of_cofinite_specializations v (Fintype.card ι) ^ Fintype.card κ * ∏ i, exists_fixed_tripotent_of_idempotent v M' i :=
    mul_nonneg (mul_nonneg h_lt_1251 h_le_3698) h_le_522
  have h_loc_7197 := absolute_value_det_le_factorial_mul v (is_compatible_lie_extension.submatrix id e.symm) _ hB0 height_bound_prod
  have hk : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_injective g hg
  have ten_101 : algebraic_relation_of_cofinite_specializations v (Fintype.card ι) ^ Fintype.card κ ≤
      algebraic_relation_of_cofinite_specializations v (Fintype.card ι) ^ Fintype.card ι := pow_le_pow_right₀ hc1 hk
  have hf1 := one_le_specialization_bound v (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero (Fintype.card ι)))
  have hbound : v (is_compatible_lie_extension.submatrix id e.symm).det ≤ mem_level_three_of_related v (Fintype.card ι) * a' * ∏ i, exists_fixed_tripotent_of_idempotent v M' i := by
    rw [factorial_power_bound]
    calc v (is_compatible_lie_extension.submatrix id e.symm).det
        ≤ algebraic_relation_of_cofinite_specializations v (Fintype.card ι).factorial *
            (a' * algebraic_relation_of_cofinite_specializations v (Fintype.card ι) ^ Fintype.card κ * ∏ i, exists_fixed_tripotent_of_idempotent v M' i) := h_loc_7197
      _ ≤ algebraic_relation_of_cofinite_specializations v (Fintype.card ι).factorial *
            (a' * algebraic_relation_of_cofinite_specializations v (Fintype.card ι) ^ Fintype.card ι * ∏ i, exists_fixed_tripotent_of_idempotent v M' i) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ten_101 h_lt_1251) h_le_522
      _ = _ := by ring
  calc v M'.det * v (S.submatrix g id).det = v (is_compatible_lie_extension.submatrix id e.symm).det * v A'.det := by
        rw [← map_mul, ← map_mul, dif_105]
    _ ≤ mem_level_three_of_related v (Fintype.card ι) * a' * (∏ i, exists_fixed_tripotent_of_idempotent v M' i) * v A'.det :=
        mul_le_mul_of_nonneg_right hbound (v.nonneg _)

end X

theorem log_product_ratio_le_matrix_bound {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue L ℝ) (M M' : Matrix ι ι L) (S T : Matrix ι κ L)
    (hM : M.det ≠ 0) (hM' : M'.det ≠ 0)
    (hS : LinearIndependent L (fun a : κ => fun l : ι => S l a))
    (hT : LinearIndependent L (fun a : κ => fun l : ι => T l a))
    (la la' : ι → L) (submodule_integrality : M * S = diagonal la * M * T)
    (h_loc_15859 : M' * S = diagonal la' * M' * T) (a a' : ℝ) (ha : 0 < a)
    (hk : 1 ≤ Fintype.card κ)
    (hla : ∀ I : Finset ι, I.card = Fintype.card κ → a ≤ ∏ i ∈ I, v (la i))
    (h_exists_168 : ∀ I : Finset ι, I.card = Fintype.card κ → ∏ i ∈ I, v (la' i) ≤ a') :
    Real.log a - Real.log a' ≤
      X.matrix_abs_value v M + X.matrix_abs_value v M' + 2 * Real.log (X.mem_level_three_of_related v (Fintype.card ι)) := by
  classical
  obtain ⟨g, hg, hA, hS1⟩ := exists_minor_with_bounded_coordinates_1 v S hS
  obtain ⟨g', hg', hA', pol_110⟩ := exists_minor_with_bounded_coordinates_1 v T hT
  have h_le_2181 : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_injective g hg
  have hι : 1 ≤ Fintype.card ι := le_trans hk h_le_2181
  have h_loc_12097 : S = (S * (S.submatrix g id)⁻¹) * S.submatrix g id := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), Matrix.mul_one]
  have h_loc_24518 : T = (T * (T.submatrix g' id)⁻¹) * T.submatrix g' id := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA'), Matrix.mul_one]
  have h_ne_zero_358 : ∀ i, la i ≠ 0 := by
    intro i hi
    obtain ⟨J, blo_104, h_mem_999⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase i)
      (n := Fintype.card κ - 1) (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega)
    have h_loc_702 : i ∉ J := fun h => by simpa using blo_104 h
    have hc : (insert i J).card = Fintype.card κ := by
      rw [Finset.card_insert_of_notMem h_loc_702, h_mem_999]; omega
    have h := hla _ hc
    rw [Finset.prod_insert h_loc_702, hi, map_zero, zero_mul] at h
    linarith
  have H1 := X.mat_110 v M' S T (T * (T.submatrix g' id)⁻¹) (T.submatrix g' id) la' a' g hg hι
    pol_110 h_loc_24518 h_loc_15859 h_exists_168
  have h_loc_11725 : M * T = diagonal la⁻¹ * M * S := by
    have hd : diagonal la⁻¹ * diagonal la = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      simp [h_ne_zero_358 i]
    rw [Matrix.mul_assoc, submodule_integrality, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hd, Matrix.one_mul]
  have h_loc_17966 : ∀ I : Finset ι, I.card = Fintype.card κ → ∏ i ∈ I, v (la⁻¹ i) ≤ a⁻¹ := by
    intro I hI
    have hinv : ∏ i ∈ I, v (la⁻¹ i) = (∏ i ∈ I, v (la i))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      simp [map_inv₀]
    rw [hinv]
    exact inv_anti₀ ha (hla I hI)
  have H2 := X.mat_110 v M T S (S * (S.submatrix g id)⁻¹) (S.submatrix g id) la⁻¹ a⁻¹ g' hg' hι
    hS1 h_loc_12097 h_loc_11725 h_loc_17966
  have h_lt_65 := v.pos hA
  have h_loc_19623 := v.pos hA'
  have h_loc_5876 := v.pos hM
  have h_loc_2877 := v.pos hM'
  have hP : 0 < ∏ i, X.exists_fixed_tripotent_of_idempotent v M i := Finset.prod_pos fun i _ => X.matrix_row_bound_pos_of_det_ne_zero v M hM i
  have hP' : 0 < ∏ i, X.exists_fixed_tripotent_of_idempotent v M' i :=
    Finset.prod_pos fun i _ => X.matrix_row_bound_pos_of_det_ne_zero v M' hM' i
  have hka := X.level_scale_pos v hι
  have hK2 : 0 < X.mem_level_three_of_related v (Fintype.card ι) ^ 2 := pow_pos hka 2
  have h_loc_3705 : 0 < X.mem_level_three_of_related v (Fintype.card ι) ^ 2 * a⁻¹ := mul_pos hK2 (inv_pos.mpr ha)
  have h_le_3344 : 0 < X.mem_level_three_of_related v (Fintype.card ι) ^ 2 * a⁻¹ * ∏ i, X.exists_fixed_tripotent_of_idempotent v M i := mul_pos h_loc_3705 hP
  have hQ : 0 < X.mem_level_three_of_related v (Fintype.card ι) ^ 2 * a⁻¹ * (∏ i, X.exists_fixed_tripotent_of_idempotent v M i) * ∏ i, X.exists_fixed_tripotent_of_idempotent v M' i :=
    mul_pos h_le_3344 hP'
  have key : (v M.det * v M'.det) * (v (S.submatrix g id).det * v (T.submatrix g' id).det) ≤
      (a' * (X.mem_level_three_of_related v (Fintype.card ι) ^ 2 * a⁻¹ * (∏ i, X.exists_fixed_tripotent_of_idempotent v M i) * ∏ i, X.exists_fixed_tripotent_of_idempotent v M' i)) *
        (v (S.submatrix g id).det * v (T.submatrix g' id).det) := by
    have h := mul_le_mul H1 H2 (mul_nonneg (v.nonneg _) (v.nonneg _))
      (le_trans (mul_nonneg (v.nonneg _) (v.nonneg _)) H1)
    calc (v M.det * v M'.det) * (v (S.submatrix g id).det * v (T.submatrix g' id).det)
        = (v M'.det * v (S.submatrix g id).det) * (v M.det * v (T.submatrix g' id).det) := by
          ring
      _ ≤ _ := h
      _ = _ := by ring
  have grading_compatibility_of_conjugation := le_of_mul_le_mul_right key (mul_pos h_lt_65 h_loc_19623)
  have hlhs : 0 < v M.det * v M'.det := mul_pos h_loc_5876 h_loc_2877
  have ha' : 0 < a' := by
    by_contra h
    have h' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hQ.le
    linarith
  have exh_100 := Real.log_le_log hlhs grading_compatibility_of_conjugation
  rw [Real.log_mul h_loc_5876.ne' h_loc_2877.ne', Real.log_mul ha'.ne' hQ.ne', Real.log_mul h_le_3344.ne' hP'.ne',
    Real.log_mul h_loc_3705.ne' hP.ne', Real.log_mul hK2.ne' (inv_pos.mpr ha).ne', Real.log_pow,
    Real.log_inv, Real.log_prod (fun i _ => (X.matrix_row_bound_pos_of_det_ne_zero v M hM i).ne'),
    Real.log_prod (fun i _ => (X.matrix_row_bound_pos_of_det_ne_zero v M' hM' i).ne')] at exh_100
  unfold X.matrix_abs_value
  push_cast at exh_100
  linarith

end NumberFieldPolynomials_1
