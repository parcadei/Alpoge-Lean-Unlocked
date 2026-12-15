import P.FinrankAdjoinLeCardOfGaloisLabels_M55669

namespace ind_102

open Matrix

theorem polynomial_expression_complexity_filtration : ∃ F, Computable F ∧ Monotone F ∧ ∀ (K : Type) [Field K] [CharZero K],
    X.Mri_100 (fun n => {z : K | PolynomialExpressionBound n z}) F := by
  obtain ⟨Φ, c, h⟩ := exists_expression_bound_family
  obtain ⟨F, a, b, d⟩ := X.exists_computable_monotone_filtration_bound c.1
  exact ⟨F, a, b, fun K _ _ => d K _ (fun k z a => PolynomialExpressionBound.mono a k) (fun a k l => expression_bound_int_cast k l)
    fun n a b p q => ⟨(h K n a b p q).1, (h K n a b p q).2.2.1⟩⟩

theorem polynomial_expression_bound_eval : ∃ Φ, valuation_two_family_condition Φ ∧ ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (P : Polynomial K) (z : K),
    P.natDegree ≤ n → (∀ i, PolynomialExpressionBound n (P.coeff i)) → PolynomialExpressionBound n z → PolynomialExpressionBound (Φ n) (P.eval z) := by
  obtain ⟨F, cF, -, hF⟩ := polynomial_expression_complexity_filtration
  obtain ⟨Φ, c, h⟩ := exists_majorant_of_computable (Φ := fun n => F (F (F n))) (by fun_prop)
  exact ⟨Φ, c, fun K _ _ n P z d s k => PolynomialExpressionBound.mono ((hF K).eval ⟨d, s⟩ k) (h n n le_rfl)⟩

theorem expression_bound_matrix_product {K : Type} [Field K] {F : ℕ → ℕ} (h : X.Mri_100 (fun n => {z : K | PolynomialExpressionBound n z}) F) {n : ℕ} {ι κ μ : Type} [Fintype κ]
    {A : Matrix ι κ K} {B : Matrix κ μ K} (c : Fintype.card κ ≤ n) (a : ∀ i j, PolynomialExpressionBound n (A i j))
    (b : ∀ i j, PolynomialExpressionBound n (B i j)) (i j) : PolynomialExpressionBound (F (F n)) ((A * B) i j) :=
  h.sum Finset.univ (c.trans (by have := h.le n; omega)) fun k _ => h.mul (a i k) (b k j)

theorem expression_bound_indicator {K : Type} [Field K] [CharZero K] {n : ℕ} {p : Prop} [Decidable p] :
    PolynomialExpressionBound (n + 1) (if p then 1 else 0 : K) := by
  split_ifs
  · simpa using expression_bound_rat_cast (K := K) (n := n + 1) (q := 1) (by simp) (by simp)
  · simpa using expression_bound_rat_cast (K := K) (n := n + 1) (q := 0) (by simp) (by simp)

theorem expression_bounds_det_and_inverse : ∃ Φ, valuation_two_family_condition Φ ∧ ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K),
    Fintype.card ι ≤ n → (∀ i j, PolynomialExpressionBound n (A i j)) → PolynomialExpressionBound (Φ n) A.det ∧ (∀ i j, PolynomialExpressionBound (Φ n) (A⁻¹ i j)) ∧
      ∀ (x : K) (y : ι → K), y ≠ 0 → A *ᵥ y = x • y → PolynomialExpressionBound (Φ n) x := by
  obtain ⟨F, cF, mF, hF⟩ := polynomial_expression_complexity_filtration
  obtain ⟨F', h_loc_20758, -, hF'⟩ := X.exists_computable_generated_filtration cF
  obtain ⟨G, h_loc_16674⟩ : ∃ G : ℕ → ℕ, G = fun n => F (F (F n) + n.factorial) := ⟨_, rfl⟩
  obtain ⟨G', h_loc_19778⟩ : ∃ G : ℕ → ℕ, G = fun n => F' (F' (F' n) + n.factorial) := ⟨_, rfl⟩
  have cG : Computable G := by rw [h_loc_16674]; fun_prop
  have h_loc_16877 : Computable G' := by rw [h_loc_19778]; fun_prop
  obtain ⟨R, nat_matrix_to_real, hR⟩ := expression_bound_of_polynomial_root
  have h_loc_2775 := nat_matrix_to_real.1
  obtain ⟨Φ, c, h⟩ := exists_majorant_of_computable (Φ := fun n => F (G (n + 1)) + R (G' (F' (F' (F' (n + 1))))))
    (by fun_prop)
  refine ⟨Φ, c, fun K _ _ n ι _ _ A k a => ?_⟩
  replace hF := hF K
  replace hF' := hF' K _ hF
  have hG (n : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (M : Matrix κ κ K) (hc : Fintype.card κ ≤ n)
      (hM : ∀ i j, PolynomialExpressionBound n (M i j)) : PolynomialExpressionBound (G n) M.det := by
    rw [h_loc_16674]; exact hF.det n κ M hc hM
  have hG' (n : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (M : Matrix κ κ (Polynomial K))
      (hc : Fintype.card κ ≤ n) (hM : ∀ i j, M i j ∈ X.GeneratedDegreeBound (fun n => {z : K | PolynomialExpressionBound n z}) n) :
      M.det ∈ X.GeneratedDegreeBound (fun n => {z : K | PolynomialExpressionBound n z}) (G' n) := by
    rw [h_loc_19778]; exact hF'.det n κ M hc hM
  have l := h n n le_rfl
  have a' : ∀ i j, PolynomialExpressionBound (n + 1) (A i j) := fun i j => (a i j).mono (by omega)
  have d : PolynomialExpressionBound (G (n + 1)) A.det := hG _ ι A (by omega) a'
  refine ⟨PolynomialExpressionBound.mono (hF.up d) (by omega), fun i j => ?_, fun x y frame_residual e => ?_⟩
  · rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
    refine PolynomialExpressionBound.mono (hF.mul d.exi_104.1 (hG _ ι _ (by omega) fun s t => ?_)) (by omega)
    rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; exact expression_bound_indicator
    · exact a' s t
  · have m := hG' (F' (F' (F' (n + 1)))) ι (charmatrix A) (by
      have := hF'.le (n + 1)
      have := hF'.le (F' (n + 1))
      have := hF'.le (F' (F' (n + 1)))
      omega) fun i j => by
        obtain ⟨p, q⟩ := hF.C (n := n + 1) (by omega) (a' i j)
        rw [charmatrix_apply]
        refine hF'.fg_adjoin_and_is_transcendence_basis ?_ p
        rw [diagonal_apply]
        split_ifs
        · exact q
        · simpa using hF'.int (n := n + 1) 0 (by omega) (by simp)
    refine PolynomialExpressionBound.mono (hR K _ A.charpoly x A.charpoly_monic.ne_zero m.1 m.2 ?_) (by omega)
    rw [Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
    exact ⟨y, frame_residual, by simp [sub_mulVec, e]⟩

theorem exists_bounded_linear_solution_family : ∃ Φ, valuation_two_family_condition Φ ∧ ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (ι κ : Type) [Fintype ι]
    (A : κ → ι → K),
    Fintype.card ι ≤ n → (∀ k i, PolynomialExpressionBound n (A k i)) → ∃ y : Fin n → ι → K, (∀ j i, PolynomialExpressionBound (Φ n) (y j i)) ∧
      ∀ x, (∀ k, A k ⬝ᵥ x = 0) ↔ x ∈ Submodule.span K (Set.range y) := by
  classical
  obtain ⟨F, cF, mF, hF⟩ := polynomial_expression_complexity_filtration
  obtain ⟨D, continuous_dbar_norm_sq_sum, hD⟩ := expression_bounds_det_and_inverse
  have h_loc_2346 := continuous_dbar_norm_sq_sum.1
  obtain ⟨Φ, c, h⟩ := exists_majorant_of_computable (Φ := fun n => F (F (F (F (F (F (F (D (F (F n)))))))))) (by fun_prop)
  refine ⟨Φ, c, fun K _ _ n ι κ _ A k a => ?_⟩
  replace hF := hF K
  rcases isEmpty_or_nonempty ι with z | z
  · exact ⟨0, fun _ i => z.elim i, fun x => iff_of_true (fun _ => by simp [dotProduct])
      (Subsingleton.elim 0 x ▸ zero_mem _)⟩
  obtain ⟨μ, s, -, sp, li⟩ := exists_linearIndependent' K A
  have := li.finite
  have := Fintype.ofFinite μ
  have m : Fintype.card μ ≤ n := by simpa using li.fintype_card_le_finrank.trans (by simpa using k)
  let B : Matrix μ ι K := Matrix.of (A ∘ s)
  have b : ∀ i j, PolynomialExpressionBound n (B i j) := fun i j => a _ _
  obtain ⟨S, b', u⟩ : ∃ S : Matrix ι μ K, (∀ i j, PolynomialExpressionBound n (S i j)) ∧ IsUnit (B * S).det := by
    obtain ⟨ν, t, -, sum_vanishes_iff_on_uniqueness_sets, inu_100⟩ := exists_linearIndependent' K B.col
    have := inu_100.finite
    have := Fintype.ofFinite ν
    have e : Fintype.card μ = Fintype.card ν := by
      rw [← finrank_span_eq_card inu_100, sum_vanishes_iff_on_uniqueness_sets, ← rank_eq_finrank_span_cols]
      exact (LinearIndependent.rank_matrix (M := B) li).symm
    let g := Fintype.equivOfCardEq e
    obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by have := Fintype.card_pos (α := ι); omega⟩
    refine ⟨Matrix.of fun i j => if i = t (g j) then 1 else 0, fun _ _ => expression_bound_indicator, ?_⟩
    rw [← isUnit_iff_isUnit_det, ← linearIndependent_cols_iff_isUnit]
    convert inu_100.comp g g.injective using 1
    ext j i
    simp [mul_apply]
  have ker : ∀ x, (∀ k, A k ⬝ᵥ x = 0) ↔ B *ᵥ x = 0 := fun x =>
    ⟨fun e => funext fun i => e _, fun e k => by
      have : A k ∈ Submodule.span K (Set.range (A ∘ s)) := sp ▸ Submodule.subset_span ⟨k, rfl⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 this
      rw [← hc, sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by
        rw [smul_dotProduct, show (A ∘ s) i ⬝ᵥ x = 0 from congrFun e i, smul_zero]⟩
  obtain ⟨f⟩ : Nonempty (ι ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using k)
  have sj := Function.invFun_surjective f.injective
  have l1 := hF.le n
  have exists_square_decomposition_of_quartic := hF.le (F n)
  have exi_119 := continuous_dbar_norm_sq_sum.2.2 (F (F n))
  have exists_affine_fourth_power_repr := hF.le (D (F (F n)))
  have count_le_succ_height_mul_pi := hF.le (F (D (F (F n))))
  have height_succ_le_pow_two := hF.le (F (F (D (F (F n)))))
  have base_le_threshold := hF.le (F (F (F (D (F (F n))))))
  have ist_101 := (hD K _ μ (B * S) (by omega) (expression_bound_matrix_product hF k b b')).2.1
  have ite_101 := expression_bound_matrix_product hF (n := D (F (F n))) (by omega) ist_101 fun i j => (b i j).mono (by omega)
  have ite_102 := expression_bound_matrix_product hF (by omega) (fun i j => (b' i j).mono (by omega)) ite_101
  refine ⟨(1 - S * ((B * S)⁻¹ * B)).col ∘ Function.invFun f, fun j i => ?_,
    fun x => ?_⟩
  · refine PolynomialExpressionBound.mono (hF.fg_adjoin_and_is_transcendence_basis (PolynomialExpressionBound.mono (m := 0 + 1) ?_ (by omega)) (ite_102 _ _)) (h n n le_rfl)
    rw [one_apply]
    exact expression_bound_indicator
  · rw [ker, sj.range_comp, ← range_mulVecLin]
    constructor
    · intro e
      exact ⟨x, by rw [mulVecLin_apply, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e,
        mulVec_zero, mulVec_zero, sub_zero]⟩
    · rintro ⟨w, rfl⟩
      rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        mul_nonsing_inv_cancel_left _ _ u, sub_self, zero_mulVec]

theorem exists_bounded_linear_solution : ∃ Φ, valuation_two_family_condition Φ ∧ ∀ (𝕜 : Type) [Field 𝕜] [CharZero 𝕜] (n : ℕ) (ι κ : Type) [Fintype ι]
    (A : κ → ι → 𝕜) (b : κ → 𝕜),
    Fintype.card ι ≤ n → (∀ k i, PolynomialExpressionBound n (A k i)) → (∀ k, PolynomialExpressionBound n (b k)) → (∃ x, ∀ k, A k ⬝ᵥ x = b k) →
      ∃ x, (∀ i, PolynomialExpressionBound (Φ n) (x i)) ∧ ∀ k, A k ⬝ᵥ x = b k := by
  obtain ⟨K, submodule_size_bound, hK⟩ := exists_bounded_linear_solution_family
  obtain ⟨R, nat_matrix_to_real, hR⟩ := exists_expression_bound_family
  have h_loc_5842 := submodule_size_bound.1
  have h_loc_2775 := nat_matrix_to_real.1
  obtain ⟨Φ, c, h⟩ := exists_majorant_of_computable (Φ := fun n => R (K (n + 1))) (by fun_prop)
  refine ⟨Φ, c, fun 𝕜 _ _ n ι κ _ A b k a a' ⟨x, hx⟩ => ?_⟩
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := hK 𝕜 (n + 1) (Option ι) κ (fun k o => o.elim (-b k) (A k)) (by simpa using k)
    fun k o => by
      cases o
      exacts [(a' k).exi_104.2.mono (by omega), (a k _).mono (by omega)]
  have m := (y2 fun o => o.elim 1 x).1 fun k => by
    simp [dotProduct, Fintype.sum_option, ← hx k]
  obtain ⟨j, hj⟩ : ∃ j, y j none ≠ 0 := by
    by_contra! z
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1 m
    simpa [z] using congrFun ht none
  refine ⟨fun i => y j (some i) / y j none,
    fun i => (hR 𝕜 _ _ _ (mixed_anticommutator_eq_scaled_delta j _) (mixed_anticommutator_eq_scaled_delta j _)).2.2.2.1.mono (h n n le_rfl), fun k => ?_⟩
  have := (y2 (y j)).2 (Submodule.subset_span ⟨j, rfl⟩) k
  simp only [dotProduct, Fintype.sum_option, Option.elim] at this
  simp only [dotProduct, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_eq_iff hj]
  linear_combination this

end ind_102
