import P.ModelLiftingPrinciples_M30599
import P.BombieriLangHeightConjectureHolds_M88644

noncomputable section

open MvPolynomial w_arith.V.EffectiveForm_1

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance

private theorem genus_bound_monotone : Monotone Genus_1.ex := fun a b h => by
  simp only [Genus_1.ex]
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem iterate_dominates_quadratic (d y : ℕ) : y ≤ Genus_1.ex^[d] y := by
  induction d generalizing y with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans ?_ (ih _)
    simp only [Genus_1.ex]
    calc y ≤ y + 2 := by omega
      _ = (y + 2) ^ 1 := (pow_one _).symm
      _ ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem genus_growth_iterate_monotone {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : Genus_1.ex^[i] b ≤ Genus_1.ex^[j] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm i d, Function.iterate_add_apply]
  exact (genus_bound_monotone.iterate i hb).trans (iterate_dominates_quadratic d _)

private theorem number_field_height_bound_lower_bounds (g n : ℕ) (hg : 0 < g) :
    (n + 1) * Genus_1.geometric_bound_le_ack g ≤ number_field_height_bound_1 g n ∧ 2 * Genus_1.geometric_bound_le_ack g ≤ number_field_height_bound_1 g n := by
  have hH : Genus_1.geometric_bound_le_ack g ≤ Genus_1.geometric_bound_le_ack (g + n) := by
    simp only [Genus_1.geometric_bound_le_ack]
    exact genus_growth_iterate_monotone (genus_growth_iterate_monotone le_rfl (by omega)) (by omega)
  have hgn : g + n ≤ Genus_1.geometric_bound_le_ack (g + n) := by
    simp only [Genus_1.geometric_bound_le_ack]
    exact iterate_dominates_quadratic _ _
  have hex : Genus_1.ex (Genus_1.geometric_bound_le_ack (g + n)) ≤ number_field_height_bound_1 g n := by
    simpa [number_field_height_bound_1] using genus_growth_iterate_monotone (i := 1) (j := 3) (by norm_num) (le_refl (Genus_1.geometric_bound_le_ack (g + n)))
  have hsq : (Genus_1.geometric_bound_le_ack (g + n) + 2) * (Genus_1.geometric_bound_le_ack (g + n) + 2) ≤ Genus_1.ex (Genus_1.geometric_bound_le_ack (g + n)) := by
    simp only [Genus_1.ex]
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  constructor
  · exact (Nat.mul_le_mul (by omega) (by omega)).trans (hsq.trans hex)
  · exact (Nat.mul_le_mul (by omega) (by omega)).trans (hsq.trans hex)

theorem multivariate_polynomial_criterion_19 : genus_bound_condition_1 := by
  intro finite_condition_of_radial_contraction values g n N S co hg hS co_mul_vec_eq_map_of_real_mul_vec hrange
  classical
  let B := Genus_1.bounded_standard_monomials g
  let h_loc_10780 : Fin B.card → ℕ × ℤ := fun k => (B.equivFin.symm k).1
  have h_inj_119 : Function.Injective h_loc_10780 := fun k k' h => B.equivFin.symm.injective (Subtype.ext h)
  have h_loc_2181 : Set.range h_loc_10780 = B := by
    ext q
    constructor
    · rintro ⟨k, rfl⟩
      exact (B.equivFin.symm k).2
    · intro hq
      exact ⟨B.equivFin ⟨q, hq⟩, by simp [h_loc_10780]⟩
  have combine_arithmetic_bounds : ∀ q, q ∈ bounded_standard_monomials g n → ∃ k, co k = q := fun q hq => by
    have : q ∈ Set.range co := by rw [hrange]; exact hq
    exact this
  have height_bound_scaled_monomial : ∀ k, co k ∈ bounded_standard_monomials g n := fun k => by
    have : co k ∈ Set.range co := ⟨k, rfl⟩
    rw [hrange] at this
    exact this
  have hinl : ∀ k : Fin B.card, ∃ k', co k' = Sum.inl (h_loc_10780 k) := fun k =>
    combine_arithmetic_bounds _ (by simp only [bounded_standard_monomials, Finset.inl_mem_disjSum]; exact (B.equivFin.symm k).2)
  have hinr : ∀ (i : Fin n) (j : Fin (4 * g + 2)), (j : ℕ) ≠ 0 → ∃ k, co k = Sum.inr (i, (j : ℕ)) :=
    fun i j hj => combine_arithmetic_bounds _ (by simp [bounded_standard_monomials]; omega)
  choose a ha using hinl
  let b : Fin n → Fin (4 * g + 2) → Option (Fin N) := fun i j =>
    if h : (j : ℕ) = 0 then none else some (Classical.choose (hinr i j h))
  have analytic_polynomial_condition_of_special_linear : ∀ i (j : Fin (4 * g + 2)), (j : ℕ) = 0 → b i j = none := fun i j h => by simp only [b, h, ↓reduceDIte]
  have hb1 : ∀ i (j : Fin (4 * g + 2)) (h : (j : ℕ) ≠ 0), ∃ k, b i j = some k ∧ co k = Sum.inr (i, (j : ℕ)) :=
    fun i j h => ⟨_, by simp only [b, h, ↓reduceDIte], Classical.choose_spec (hinr i j h)⟩
  obtain ⟨E₀, h_arg_11983, h_loc_16118⟩ := finite_condition_of_radial_contraction.point g B.card S h_loc_10780 hg hS h_inj_119 h_loc_2181
  obtain ⟨E₁, h_arg_3474, h_loc_9427⟩ := values g B.card S h_loc_10780 hg hS h_inj_119 h_loc_2181
  let σ : Fin n → Fin B.card ⊕ Fin (4 * g + 2) → MvPolynomial (Fin N) ℤ := fun i =>
    Sum.elim (fun k => X (a k)) fun j => (b i j).elim (C 1) X
  let G : Option (Fin n) × Fin (Genus_1.geometric_bound_le_ack g) → MvPolynomial (Fin N) ℤ := fun t =>
    t.1.elim (rename a (E₀ t.2)) fun i => aeval (σ i) (E₁ t.2)

  have h_loc_1919 : ∀ t, Bounded_1 (2 * Genus_1.geometric_bound_le_ack g) (G t) := by
    rintro ⟨_ | i, r⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, h_loc_25116, -⟩ :=
        bombieri_lang_height_conjecture_holds_1 (Fin B.card) (Fin N) (Genus_1.geometric_bound_le_ack g) 0 (E₀ r) 0
      exact (bombieri_lang_height_conjecture_holds_1 (Fin N) (Fin N) _ (2 * Genus_1.geometric_bound_le_ack g) _ 0).1 (by omega) (h_loc_25116 (h_arg_11983 r) a)
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_loc_21108, -⟩ :=
        bombieri_lang_height_conjecture_holds_1 (Fin B.card ⊕ Fin (4 * g + 2)) (Fin N) (Genus_1.geometric_bound_le_ack g) 1 (E₁ r) 0
      obtain ⟨-, -, hX, hC, -⟩ := bombieri_lang_height_conjecture_holds_1 (Fin N) (Fin N) 1 1 0 0
      have hσ : ∀ v, Bounded_1 1 (σ i v) := by
        rintro (k | j)
        · exact hX _
        · simp only [σ, Sum.elim_inr]
          cases b i j with
          | none => exact hC 1 (by norm_num)
          | some k => exact hX k
      have := h_loc_21108 (h_arg_3474 r) (σ i) hσ
      exact (bombieri_lang_height_conjecture_holds_1 _ (Fin N) _ (2 * Genus_1.geometric_bound_le_ack g) _ 0).1 (by omega) this
  have h_loc_25061 : ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L) (t : Option (Fin n) × Fin (Genus_1.geometric_bound_le_ack g)),
      aeval x (G t) = t.1.elim (aeval (x ∘ a) (E₀ t.2))
        fun i => aeval (Sum.elim (x ∘ a) fun j => (b i j).elim 1 x) (E₁ t.2) := by
    intro L _ _ x t
    rcases t with ⟨_ | i, r⟩
    · simp [G, aeval_rename]
    · simp only [G, Option.elim_some]
      rw [show aeval (σ i) (E₁ r) = bind₁ (σ i) (E₁ r) from rfl, aeval_bind₁]
      refine congrArg (fun f => aeval f (E₁ r)) (funext fun v => ?_)
      rcases v with k | j
      · simp [σ]
      · simp only [σ, Sum.elim_inr]
        cases b i j <;> simp
  have h_loc_4054 : ∀ (L : Type) [Field L] (M : CyclicInvariantDivisor L g n) (x : Fin N → L), M.eval2_pderiv_sum_smul_map ∘ co = x →
      x ∘ a = M.toFixedPairDecomposition.exists_embedding_tensor_retraction h_loc_10780 := by
    intro L _ M x hx
    funext k
    rw [← hx]
    simp [CyclicInvariantDivisor.eval2_pderiv_sum_smul_map, Genus_1.FixedPairDecomposition.exists_embedding_tensor_retraction, ha]
  have h_loc_7336 : ∀ (L : Type) [Field L] (M : CyclicInvariantDivisor L g n) (x : Fin N → L), M.eval2_pderiv_sum_smul_map ∘ co = x → M.theta_value_entry_nonvanishing →
      ∀ i (j : Fin (4 * g + 2)), M.val i j = (b i j).elim 1 x := by
    intro L _ M x hx hM i j
    by_cases hj : (j : ℕ) = 0
    · rw [analytic_polynomial_condition_of_special_linear i j hj, hj]
      exact (hM.2 i).1
    · obtain ⟨k, hk, h_loc_24255⟩ := hb1 i j hj
      rw [hk, ← hx]
      simp [CyclicInvariantDivisor.eval2_pderiv_sum_smul_map, h_loc_24255]
  have key : ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L),
      (∀ t, aeval x (G t) = 0) ↔ ∃ M : CyclicInvariantDivisor L g n, M.IsForm_1 S ∧ M.eval2_pderiv_sum_smul_map ∘ co = x := by
    intro L _ _ x
    simp only [h_loc_25061]
    constructor
    · intro hx
      obtain ⟨C, hC, h_loc_16694⟩ := (h_loc_16118 L (x ∘ a)).1 fun r => hx (none, r)
      have hp : ∀ i, ∃ p, DifferentialGenericPoint C p ∧ ∀ j : Fin (4 * g + 2), p j = (b i j).elim 1 x := fun i =>
        (h_loc_9427 L C _ hC).1 fun r => by rw [h_loc_16694]; exact hx (some i, r)
      choose p hp h_loc_17970 using hp
      refine ⟨⟨C, p⟩, ⟨hC, hC.1, hp⟩, ?_⟩
      funext k
      have hk := height_bound_scaled_monomial k
      rcases h_loc_24255 : co k with q | ⟨i, j⟩
      · rw [h_loc_24255] at hk
        simp only [bounded_standard_monomials, Finset.inl_mem_disjSum] at hk
        have hq : h_loc_10780 (B.equivFin ⟨q, hk⟩) = q := by simp [h_loc_10780]
        have hak : a (B.equivFin ⟨q, hk⟩) = k := co_mul_vec_eq_map_of_real_mul_vec (by rw [ha, hq, h_loc_24255])
        have := congrFun h_loc_16694 (B.equivFin ⟨q, hk⟩)
        simp only [Function.comp_apply, hak, Genus_1.FixedPairDecomposition.exists_embedding_tensor_retraction, hq] at this
        simp [CyclicInvariantDivisor.eval2_pderiv_sum_smul_map, h_loc_24255, this]
      · rw [h_loc_24255] at hk
        simp only [bounded_standard_monomials, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_Icc] at hk
        have hj : ((⟨j, by omega⟩ : Fin (4 * g + 2)) : ℕ) ≠ 0 := by simp; omega
        obtain ⟨k', hk', h_le_385⟩ := hb1 i ⟨j, by omega⟩ hj
        have h_le_515 : k' = k := co_mul_vec_eq_map_of_real_mul_vec (by rw [h_le_385, h_loc_24255])
        have := h_loc_17970 i ⟨j, by omega⟩
        rw [hk', h_le_515] at this
        simp [CyclicInvariantDivisor.eval2_pderiv_sum_smul_map, h_loc_24255, this]
    · rintro ⟨M, hM, h_le_69⟩ ⟨_ | i, r⟩
      · exact (h_loc_16118 L (x ∘ a)).2 ⟨M.toFixedPairDecomposition, hM.1, (h_loc_4054 L M x h_le_69).symm⟩ r
      · simp only [Option.elim_some]
        rw [h_loc_4054 L M x h_le_69]
        exact (h_loc_9427 L M.toFixedPairDecomposition _ hM.1).2 ⟨M.val i, hM.2.2 i, h_loc_7336 L M x h_le_69 hM.2 i⟩ r
  let e := Fintype.equivFin (Option (Fin n) × Fin (Genus_1.geometric_bound_le_ack g))
  have hcard : Fintype.card (Option (Fin n) × Fin (Genus_1.geometric_bound_le_ack g)) ≤ number_field_height_bound_1 g n := by
    simpa [Fintype.card_prod, Fintype.card_option] using (number_field_height_bound_lower_bounds g n hg).1
  refine ⟨fun k => if h : (k : ℕ) < Fintype.card (Option (Fin n) × Fin (Genus_1.geometric_bound_le_ack g))
    then G (e.symm ⟨k, h⟩) else 0, fun k => ?_, fun L _ _ x => ?_⟩
  · dsimp only
    split_ifs
    · exact (bombieri_lang_height_conjecture_holds_1 (Fin N) (Fin N) _ _ _ 0).1 (number_field_height_bound_lower_bounds g n hg).2 (h_loc_1919 _)
    · exact (bombieri_lang_height_conjecture_holds_1 (Fin N) (Fin N) (number_field_height_bound_1 g n) 0 0 0).2.1
  · rw [← key L x]
    constructor
    · intro hx t
      have := hx ⟨e t, (e t).2.trans_le hcard⟩
      dsimp only at this
      simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at this
      exact this
    · intro hx k
      dsimp only
      split_ifs
      · exact hx _
      · exact map_zero _

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
