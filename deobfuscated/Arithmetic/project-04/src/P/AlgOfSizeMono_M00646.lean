module
public import P.MvPolynomialReductionCondition_M00728
public import P.Jump_M35996
public import P.SumSmulDerivationApply_M64585

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
open w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound w_arith.V.bombieri_lang_height_hypothesis w_arith.V.weighted_order_bound.chart_gluing_field_extension_condition.FieldPolynomialExtensions Matrix

section CommonModulusApproximation_1
variable {τ K : Type} [Field K]

private theorem alg_111 (y : τ → K) {a a' : ℕ} {x : K} (h : Alg_102 a y x)
    (ha : a ≤ a') : Alg_102 a' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans ha, hs.trans (Nat.pow_le_pow_right (by norm_num) ha)⟩, he⟩

private theorem zero_alg_of_size (y : τ → K) : Alg_102 1 y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨by simp, ?_⟩, by simp⟩
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  norm_num

end CommonModulusApproximation_1

variable {G : ℕ → ℕ}

private theorem zero_and_one_algebraic_of_size (hL : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) (E : FinitelyIndexedField) {a : ℕ} (ha : G 1 ≤ a) :
    Alg_102 a E.y 0 ∧ Alg_102 a E.y 1 := by
  have h0 := zero_alg_of_size E.y
  have h1 := (hL.1 E 1 0 0 h0 h0).2.2.2.2.2 1 (by norm_num)
  rw [Int.cast_one] at h1
  exact ⟨alg_111 E.y h0 ((hG.weight_lt_of_boundary_bound 1).trans_le ha).le, alg_111 E.y h1 ha⟩

private theorem algebraic_size_matrix_entry (hL : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) (E : FinitelyIndexedField) {n a : ℕ}
    (M : Matrix (Fin n) (Fin n) E.K) (hn : n ≤ a) (hei_103 : Alg_102 a E.y 0 ∧ Alg_102 a E.y 1)
    (hM : ∀ i j, Alg_102 a E.y (M i j)) (i j : Fin n) :
    Alg_102 (G (G (G a))) E.y (M⁻¹ i j) := by
  have hn' : Fintype.card (Fin n) ≤ a := by simpa using hn
  have hadj : Alg_102 (G a) E.y (M.adjugate i j) := by
    rw [adjugate_apply]
    refine (hL.2.1 E a (Fin n)).2 _ hn' fun k l => ?_
    rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      exacts [hei_103.2, hei_103.1]
    · exact hM k l
  have dif_105 : Alg_102 (G a) E.y M.det := (hL.2.1 E a (Fin n)).2 M hn' hM
  have hinv := (hL.1 E (G a) _ _ dif_105 dif_105).2.2.2.1
  have h_loc_8137 := alg_111 E.y hadj (hG.weight_lt_of_boundary_bound (G a)).le
  rw [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (hL.1 E (G (G a)) _ _ hinv h_loc_8137).2.1

private theorem card_sum_le_of_size_bounds (X : AnalyticLocalSection) {g : ℕ} (hS : X.Pol_100 g) :
    Fintype.card (Fin X.m ⊕ Fin X.s) ≤ g := by
  have := hS.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢
  omega

private theorem derivation_alg_size_bound (hL : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) (X : AnalyticLocalSection) {g : ℕ}
    (hS : X.Pol_100 g) (a : Fin X.s) {x : X.K} (hx : Alg_102 g X.y x) :
    Alg_102 (G (G g)) X.y (X.D a x) := by
  let E : FinitelyIndexedField := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hS.indep⟩
  have hcard := card_sum_le_of_size_bounds X hS
  have h_loc_11165 : Fintype.card E.τ ≤ G g := hcard.trans (hG.weight_lt_of_boundary_bound g).le
  refine (hL.2.2.2.2.2.2.2.1 E (G g) (X.D a) x ⟨h_loc_11165, h_loc_11165, fun l => ?_⟩
    (alg_111 X.y hx (hG.weight_lt_of_boundary_bound g).le))
  have hg : 1 ≤ g := le_trans (Fintype.card_pos_iff.mpr ⟨l⟩) hcard
  have hei_103 := zero_and_one_algebraic_of_size hL hG E (hG.1 hg)
  change Alg_102 (G g) X.y (X.D a (X.y l))
  rcases l with k | i
  · have hk : X.y (.inl k) ∈ X.κ := by
      rw [hS.base]
      exact IntermediateField.subset_adjoin _ _ ⟨X.j k, rfl⟩
    rw [X.vertical a _ hk]
    exact hei_103.1
  · change Alg_102 (G g) X.y (X.D a (X.T i))
    rw [X.dual]
    split_ifs
    exacts [hei_103.2, hei_103.1]

private theorem linear_independent_of_diagonal_derivations {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (D : ι → Derivation ℚ K K) (u w : ι → K) (hw : ∀ l, w l ≠ 0)
    (h : ∀ k l, D k (u l) = if k = l then w l else 0) : LinearIndependent K D := by
  refine Fintype.linearIndependent_iff.mpr fun c hc l => ?_
  have h1 := congrArg (fun d : Derivation ℚ K K => d (u l)) hc
  simp only [sum_smul_derivation_apply_3, h, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Derivation.zero_apply] at h1
  exact (mul_eq_zero.mp h1).resolve_right (hw l)

private theorem independent_evaluation_criterion {K : Type} [Field K] {m n : ℕ} (N : Matrix (Fin n) (Fin m) K)
    (P : Matrix (Fin m) (Fin n) K) (h : N * P = 1) :
    ∃ R : Fin n → Fin m, (P.submatrix R id).det ≠ 0 := by
  have height_bihomogeneous_le : N * P = fun i => ∑ j, N i j • P j := by
    ext i l
    simp [mul_apply, Finset.sum_apply]
  have key :
      (N * P).det = ∑ f : Fin n → Fin m, (∏ i, N i (f i)) * (P.submatrix f id).det := by
    rw [height_bihomogeneous_le]
    change (detRowAlternating : (Fin n → K) [⋀^Fin n]→ₗ[K] K).toMultilinearMap
      (fun i => ∑ j, N i j • P j) = _
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  have h1 : ∑ f : Fin n → Fin m, (∏ i, N i (f i)) * (P.submatrix f id).det ≠ 0 := by
    rw [← key, h, det_one]
    exact one_ne_zero
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  exact ⟨f, right_ne_zero_of_mul hf⟩

theorem polynomial_evaluation_condition_holds_5 : polynomial_expansion_of_lift := by
  intro dual h_loc_15241 G G' h_le_8207 hL X g hS
  have hG := h_le_8207.1
  let E : FinitelyIndexedField := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hS.indep⟩
  have hcard := card_sum_le_of_size_bounds X hS
  have hsg : X.s ≤ g := le_trans (by simp) hcard
  have height_linear_forms_le : ∀ {x : X.K} (i : ℕ), i ≤ 99 → Alg_102 (G^[i] g) X.y x →
      Alg_102 (G' g) X.y x :=
    fun i hi hx => alg_111 X.y hx (h_le_8207.le le_rfl hi)
  refine ⟨fun ξ hξ dif_105 => ?_, fun b t ht hind => ?_⟩
  · set M : Matrix (Fin X.s) (Fin X.s) X.K := Matrix.of fun a i => X.D a (ξ i) / ξ i with hM
    have hdet' : M.det ≠ 0 := dif_105
    let D : Fin X.s → Derivation ℚ X.K X.K := fun c => ∑ a, M⁻¹ c a • X.D a
    have hD : derivation_coordinates_over_intermediate_field X.κ D ξ := by
      refine ⟨fun c x hx => ?_, fun c j => ?_⟩
      · change (∑ a, M⁻¹ c a • X.D a) x = 0
        rw [sum_smul_derivation_apply_3]
        exact Finset.sum_eq_zero fun a _ => by rw [X.vertical a x hx, mul_zero]
      · change (∑ a, M⁻¹ c a • X.D a) (ξ j) / ξ j = _
        have h2 := congrFun (congrFun (nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet')) c) j
        rw [mul_apply, one_apply] at h2
        rw [sum_smul_derivation_apply_3, Finset.sum_div]
        simp_rw [mul_div_assoc]
        exact h2
    have h_ne_zero_246 : ∀ j, ξ j ≠ 0 := fun j hj => by
      have h1 := hD.2 j j
      rw [hj, div_zero] at h1
      simp at h1
    have h_ne_zero_305 : ∀ c j, D c (ξ j) = if c = j then ξ j else 0 := fun c j => by
      have h1 := hD.2 c j
      rw [div_eq_iff (h_ne_zero_246 j)] at h1
      rw [h1]
      split_ifs <;> simp
    refine ⟨D, hD, hD.1, linear_independent_of_diagonal_derivations D ξ ξ h_ne_zero_246 h_ne_zero_305, fun c i => ?_⟩
    have com_102 : D c (X.T i) = M⁻¹ c i := by
      change (∑ a, M⁻¹ c a • X.D a) (X.T i) = _
      simp [X.dual]
    rw [com_102]
    have hg1 : 1 ≤ g := le_trans (Nat.one_le_iff_ne_zero.mpr (Fin.pos c).ne') hsg
    have h_loc_576 : ∀ a i, Alg_102 (G (G (G (G g)))) X.y (M a i) := fun a i => by
      have h_loc_21159 := derivation_alg_size_bound hL hG X hS a (hξ i)
      have h_loc_11991 := alg_111 X.y (hξ i) (hG.le_iterate_of_growth 2 g)
      have hinv := (hL.1 E (G (G g)) _ _ h_loc_11991 h_loc_11991).2.2.2.1
      have h_loc_3282 := alg_111 X.y h_loc_21159 (hG.weight_lt_of_boundary_bound _).le
      have := (hL.1 E (G (G (G g))) _ _ h_loc_3282 hinv).2.1
      rw [hM, of_apply, div_eq_mul_inv]
      exact this
    have hei_103 := zero_and_one_algebraic_of_size hL hG E (a := G (G (G (G g))))
      ((hG.1 hg1).trans (hG.le_iterate_of_growth 3 (G g)))
    exact height_linear_forms_le 7 (by norm_num) (algebraic_size_matrix_entry hL hG E M (hsg.trans (hG.le_iterate_of_growth 4 g)) hei_103 h_loc_576 c i)
  · classical
    obtain ⟨B, hsub, hB⟩ :=
      exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) hind.to_subtype_range
    obtain ⟨D', hD'⟩ := dual X.K X.κ B Subtype.val hB
    let F : Fin b → Derivation ℚ X.K X.K := fun k => D' ⟨t k, hsub ⟨k, rfl⟩⟩
    have hF : ∀ k l, F k (t l) = if k = l then 1 else 0 := fun k l => by
      have h := hD'.2 ⟨t k, hsub ⟨k, rfl⟩⟩ ⟨t l, hsub ⟨l, rfl⟩⟩
      by_cases exists_compatible_local_transform : k = l
      · subst exists_compatible_local_transform
        simpa using h
      · have eva_108 : (⟨t k, hsub ⟨k, rfl⟩⟩ : B) ≠ ⟨t l, hsub ⟨l, rfl⟩⟩ :=
          fun e => exists_compatible_local_transform (hind.injective (congrArg Subtype.val e))
        simpa [exists_compatible_local_transform, eva_108] using h
    have parabolic_lie_automorphism_exp_of_nilpotent_ad := h_loc_15241 X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩
    let P : Matrix (Fin X.s) (Fin b) X.K := Matrix.of fun j l => X.D j (t l)
    let N : Matrix (Fin b) (Fin X.s) X.K := Matrix.of fun k j => F k (X.T j)
    have h_loc_86 : N * P = 1 := by
      ext k l
      have h := congrArg (fun d : Derivation ℚ X.K X.K => d (t l)) (parabolic_lie_automorphism_exp_of_nilpotent_ad (F k) (hD'.1 _))
      simp only [sum_smul_derivation_apply_3] at h
      rw [mul_apply, one_apply, ← hF, h]
      rfl
    obtain ⟨R, hR⟩ := independent_evaluation_criterion N P h_loc_86
    have h_inj_105 : Function.Injective R := by
      intro r₁ r₂ h
      by_contra eva_108
      exact hR (det_zero_of_row_eq eva_108 (by ext l; simp [h]))
    have hbs : b ≤ X.s := by simpa using Fintype.card_le_of_injective R h_inj_105
    set Q := P.submatrix R id with hQ
    let D : Fin b → Derivation ℚ X.K X.K := fun k => ∑ r, Q⁻¹ k r • X.D (R r)
    have h_loc_9617 : ∀ k l, D k (t l) = if k = l then 1 else 0 := fun k l => by
      have h2 := congrFun (congrFun (nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hR)) k) l
      rw [mul_apply, one_apply] at h2
      change (∑ r, Q⁻¹ k r • X.D (R r)) (t l) = _
      rw [sum_smul_derivation_apply_3]
      exact h2
    refine ⟨D, ⟨fun k x hx => ?_, h_loc_9617⟩, fun k x hx => ?_,
      linear_independent_of_diagonal_derivations D t 1 (fun _ => one_ne_zero) (by simpa using h_loc_9617), fun k i => ?_⟩
    · change (∑ r, Q⁻¹ k r • X.D (R r)) x = 0
      rw [sum_smul_derivation_apply_3]
      exact Finset.sum_eq_zero fun r _ => by rw [X.vertical _ x hx, mul_zero]
    · change (∑ r, Q⁻¹ k r • X.D (R r)) x = 0
      rw [sum_smul_derivation_apply_3]
      exact Finset.sum_eq_zero fun r _ => by rw [X.vertical _ x hx, mul_zero]
    · have hg1 : 1 ≤ g := le_trans (Nat.one_le_iff_ne_zero.mpr (Fin.pos i).ne') hsg
      by_cases h : ∃ r, R r = i
      · obtain ⟨r₀, rfl⟩ := h
        have com_102 : D k (X.T (R r₀)) = Q⁻¹ k r₀ := by
          change (∑ r, Q⁻¹ k r • X.D (R r)) (X.T (R r₀)) = _
          simp [X.dual, h_inj_105.eq_iff]
        rw [com_102]
        have h_loc_576 : ∀ r l, Alg_102 (G (G g)) X.y (Q r l) := fun r l =>
          derivation_alg_size_bound hL hG X hS (R r) (ht l)
        have hei_103 := zero_and_one_algebraic_of_size hL hG E (a := G (G g)) ((hG.1 hg1).trans (hG.weight_lt_of_boundary_bound _).le)
        exact height_linear_forms_le 5 (by norm_num)
          (algebraic_size_matrix_entry hL hG E Q ((hbs.trans hsg).trans (hG.le_iterate_of_growth 2 g)) hei_103 h_loc_576 k r₀)
      · simp only [not_exists] at h
        have com_102 : D k (X.T i) = 0 := by
          change (∑ r, Q⁻¹ k r • X.D (R r)) (X.T i) = _
          rw [sum_smul_derivation_apply_3]
          exact Finset.sum_eq_zero fun r _ => by simp [X.dual, h r]
        rw [com_102]
        exact alg_111 X.y (zero_alg_of_size X.y)
          (h_le_8207.le (i := 0) hg1 (by norm_num))

end w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
