import P.PointTransferHypotheses_M36082
import P.ExistsLipschitzRemainder_M21359
import P.DerivationMemAdjoin_M83040
import P.AlgebraicOfLargerCoefficientRing_M65292

namespace w_arith.dyadic_derivation_condition.ValuedFieldTower

open w_arith.V w_arith.V.SchemeSetting_1 IntermediateFieldMembership

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem derivations_agree_on_adjoin {p : ℕ} (τ : Fin p → K) (D D' : Derivation k K K)
    (h : ∀ i, D (τ i) = D' (τ i)) {y : K} (hy : y ∈ IntermediateField.adjoin k (Set.range τ)) : D y = D' y := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, Derivation.leibniz, hx, hy]
  | inv x _ hx => rw [Derivation.leibniz_inv, Derivation.leibniz_inv, hx]

theorem algebraic_independent_in_adjoin {p : ℕ} (τ : Fin p → K) (hτ : AlgebraicIndependent k τ) :
    IsTranscendenceBasis k fun i =>
      (⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : IntermediateField.adjoin k (Set.range τ)) := by
  set E := IntermediateField.adjoin k (Set.range τ)
  let τ' : Fin p → E := fun i => ⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have ind : AlgebraicIndependent k τ' := AlgebraicIndependent.of_comp E.val hτ
  refine ind.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun y => ?_⟩
  obtain ⟨y, hy⟩ := y
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact isAlgebraic_algebraMap (⟨τ' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (Set.range τ'))
  | algebraMap x => exact isAlgebraic_algebraMap (algebraMap k (Algebra.adjoin k (Set.range τ')) x)
  | add x y _ _ hx hy => exact hx.add hy
  | inv x _ h => exact h.inv
  | mul x y _ _ hx hy => exact hx.mul hy

theorem algebraic_independent_and_algebraic (h_le_8086 : global_valuation_condition) (h_loc_24243 : polynomial_bound_hypothesis) [CharZero k] {Y : ProjectiveImageCriterion k K}
    (Δ : GradedEquationFamily Y) {p m : ℕ} (τ : Fin p → K) (f : Fin (p + 1) → K) (hF : Δ.projective_tuple_condition_1 m τ f) :
    AlgebraicIndependent k τ ∧ ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i) := by
  obtain ⟨hp, ⟨h0, g, hg, hgf⟩, hreg⟩ := hF
  replace h0 : exists_joint_modular_model k m τ (f 0) ≠ 0 := h0
  replace hgf : ∀ i : Fin p, exists_joint_modular_model k m τ (f i.succ) = g i • exists_joint_modular_model k m τ (f 0) := hgf
  set W : PluriForm_1 k K p m := PiTensorProduct.tprod K fun _ => wedgeD_1 k p τ with hW
  have ten_101 : ∀ y, exists_joint_modular_model k m τ y = y • W := fun _ => rfl
  have h_ne_zero_699 : W ≠ 0 := fun h => h0 (by rw [ten_101, h, smul_zero])
  have eq_zero_of_rat_mul_integral : f 0 ≠ 0 := fun h => h0 (by rw [ten_101, h, zero_smul])
  have pairing_sub_left : ∀ i : Fin p, f i.succ = g i * f 0 := by
    intro i
    have h := hgf i
    rw [ten_101, ten_101, smul_smul, ← sub_eq_zero, ← sub_smul] at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right h_ne_zero_699)
  have h_loc_20021 : ∀ i : Fin p, g i = f i.succ / f 0 := fun i => by
    rw [pairing_sub_left i, mul_div_cancel_right₀ _ eq_zero_of_rat_mul_integral]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · exfalso
    subst hm
    have dependent_of_height_axioms : ∀ i, f i ∈ algebraicClosure k K := by
      intro i
      have h := algebraic_of_larger_coefficient_ring (⊥ : IntermediateField k K) (f i) fun O hO =>
        mem_valuation_subring_of_plane_condition Δ τ (f i) O
          (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))
      exact mem_algebraicClosure_iff.mpr (Subalgebra.isAlgebraic_of_isAlgebraic_bot h)
    have h1 : g ⟨0, hp⟩ ∈ algebraicClosure k K := by
      rw [h_loc_20021]
      exact div_mem (dependent_of_height_axioms _) (dependent_of_height_axioms _)
    exact hg.transcendental _ (mem_algebraicClosure_iff.mp h1)
  have hτ : AlgebraicIndependent k τ := by
    refine (h_loc_24243 k K p).1 τ fun h => h_ne_zero_699 ?_
    rw [hW]
    exact MultilinearMap.map_coord_zero _ (⟨0, hm⟩ : Fin m) h
  exact ⟨hτ, fun i => algebraic_of_larger_coefficient_ring _ (f i) fun O hO =>
    valuation_model_of_local_bounds h_le_8086 h_loc_24243 Δ τ hτ (f i) O
      (fun a => hO _ (IntermediateField.algebraMap_mem _ a)) hO
      (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))⟩

end w_arith.dyadic_derivation_condition.ValuedFieldTower

namespace w_arith.dyadic_derivation_condition

open w_arith.V w_arith.V.SchemeSetting_1 RationalCoordinates ValuedFieldTower

theorem valuation_extension_condition_holds_6 : point_transfer_valuation_extension_condition := by
  intro h_le_8086 h_loc_24243 k K _ _ _ _ Y Δ p m τ f hlo_133
  classical
  obtain ⟨hτ, hf⟩ := algebraic_independent_and_algebraic h_le_8086 h_loc_24243 Δ τ f hlo_133
  set E := IntermediateField.adjoin k (Set.range τ) with h_loc_18443
  let τ' : Fin p → E := fun i => ⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have hτ' : IsTranscendenceBasis k τ' := algebraic_independent_in_adjoin τ hτ
  obtain ⟨-, D₀, -, h_loc_8654, -, -⟩ := h_le_8086 k K ⊤ E p τ' ∅ (fun _ => ValuationSubring.mem_top _) hτ'
  have h_loc_4096 : ∀ a i, D₀ a (τ i) = if a = i then 1 else 0 := h_loc_8654
  refine ⟨hτ, hf, D₀, h_loc_4096, fun O h_loc_6529 => ?_⟩
  choose t c z scaled_pair_sum outside_exceptional_primes hc heq using fun i => hlo_133.2.2 i O h_loc_6529
  let T : Finset K := Finset.univ.biUnion fun i =>
    Finset.univ.image fun q : Fin (t i) × Fin m × Fin p => z i q.1 q.2.1 q.2.2
  have hT : ∀ i a e j, z i a e j ∈ T := fun i a e j =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨(a, e, j), Finset.mem_univ _, rfl⟩⟩
  obtain ⟨u, D, h_mem_758, h_loc_13017, h_loc_16021, blo_104⟩ := h_le_8086 k K O E p τ' T h_loc_6529 hτ'
  have h_loc_7668 : ∀ a i, D a (τ i) = if a = i then 1 else 0 := h_loc_13017
  have h_loc_15262 : complement_jacobian D₀ u = complement_jacobian D u := by
    unfold complement_jacobian
    congr 1
    ext a i
    simp only [Matrix.of_apply]
    rw [derivations_agree_on_adjoin τ (D₀ a) (D a) (fun i => by rw [h_loc_4096, h_loc_7668]) (h_mem_758 i)]
  set J := complement_jacobian D u with h_loc_2352
  have h_mem_2031 : ∀ i, u i ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f) := fun i =>
    IntermediateField.adjoin.mono k _ _ Set.subset_union_left (h_mem_758 i)
  obtain ⟨-, exi_115⟩ := h_loc_24243 k K p
  obtain ⟨ev, exi_115⟩ := exi_115 m D
  have hf' : ∀ i, f i / J ^ m = ∑ a, c i a * ∏ e, (complement_jacobian D (z i a e) / J) := fun i => by
    rw [exists_tensor_wedge_evaluation D ev exi_115 τ h_loc_7668 (f i) (c i) (z i) (heq i), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]
  have h_lt_451 : O.valuation J ≠ 0 := (map_ne_zero _).2 h_loc_16021
  have coordinate_height_bound_one : ∀ i a e j, O.valuation (z i a e j) ^ (scaled_pair_sum i a e j).elim 0 Δ.weight ≤ 1 := fun i a e j => by
    have := outside_exceptional_primes i a e j
    cases hl : scaled_pair_sum i a e j with
    | none => simp
    | some sec_103 =>
      rw [hl] at this
      rcases this with h | ⟨hw, -⟩
      · exact pow_le_one' (valuation_le_one_of_monic_relation_1 Δ O h_loc_6529 h) _
      · simp [hw]
  have tangent_size_one_of_height_axioms : ∀ i a e, O.valuation (complement_jacobian D (z i a e) / J) ≤ 1 := fun i a e => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 h_lt_451)]
    exact (blo_104 _ fun j => hT i a e j).1
  have h_loc_10755 : ∀ i a e, (∏ j, O.valuation (z i a e j) ^ (scaled_pair_sum i a e j).elim 0 Δ.weight) *
      O.valuation (complement_jacobian D (z i a e) / J) ^ Δ.level ≤ 1 := fun i a e =>
    mul_le_one' (Finset.prod_le_one fun j _ => coordinate_height_bound_one i a e j) (pow_le_one' (tangent_size_one_of_height_axioms i a e) _)
  refine ⟨u, ?_⟩
  rw [h_loc_15262]
  by_cases hunit : ∀ i, O.valuation (u i) = 1
  ·
    obtain ⟨y, rfl, hy0, hy⟩ := exists_lipschitz_remainder O Δ.trace_constant_pos c z (fun i a e j => (scaled_pair_sum i a e j).elim 0 Δ.weight)
      (fun i a e => complement_jacobian D (z i a e) / J) hc (· = 1) 1 one_ne_zero rfl
      fun i a e => ⟨1, rfl, by simpa using h_loc_10755 i a e⟩
    refine ⟨1, h_mem_2031, h_loc_16021, one_ne_zero, fun i => ?_, Or.inl ⟨hunit, rfl⟩⟩
    rw [hf']
    exact hy i
  · push Not at hunit
    obtain ⟨i₀, hi₀⟩ := hunit
    have hu0 : u i₀ ≠ 0 := fun h0 => h_loc_16021 (Matrix.det_eq_zero_of_column_eq_zero i₀ fun a => by simp [h0])
    obtain ⟨x₀, h_ne_zero_1128, hx₀⟩ : ∃ x₀ : K, x₀ ≠ 0 ∧ O.valuation x₀ < 1 := by
      rcases lt_or_gt_of_ne hi₀ with hlt | hgt
      · exact ⟨u i₀, hu0, hlt⟩
      · refine ⟨(u i₀)⁻¹, inv_ne_zero hu0, ?_⟩
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
    let Num_100 : K → Prop := fun y => ∃ x, O.valuation x < 1 ∧
      (y = x ^ Δ.level ∨ ∃ j, Δ.IntegralMonicRelation O j x ∧ y = x ^ Δ.weight j)
    have height_bihomogeneous_le : ∀ i a e, ∃ y, Num_100 y ∧ (∏ j, O.valuation (z i a e j) ^ (scaled_pair_sum i a e j).elim 0 Δ.weight) *
        O.valuation (complement_jacobian D (z i a e) / J) ^ Δ.level ≤ O.valuation y := by
      intro i a e
      by_cases hex : ∃ j, O.valuation (z i a e j) ≠ 1
      ·
        obtain ⟨j, hj⟩ := hex
        have hlj := outside_exceptional_primes i a e j
        cases hl : scaled_pair_sum i a e j with
        | none => rw [hl] at hlj; exact absurd hlj hj
        | some sec_103 =>
          rw [hl] at hlj
          obtain hlj | ⟨hw, x, hx, hx1⟩ := hlj
          swap
          · exact ⟨x ^ Δ.weight sec_103, ⟨x, hx1, Or.inr ⟨sec_103, hx, rfl⟩⟩, by simpa [hw] using h_loc_10755 i a e⟩
          replace hj := lt_of_le_of_ne (valuation_le_one_of_monic_relation_1 Δ O h_loc_6529 hlj) hj
          refine ⟨z i a e j ^ Δ.weight sec_103, ⟨z i a e j, hj, Or.inr ⟨sec_103, hlj, rfl⟩⟩, ?_⟩
          calc _ ≤ (∏ j', O.valuation (z i a e j') ^ (scaled_pair_sum i a e j').elim 0 Δ.weight) * 1 :=
                mul_le_mul_right (pow_le_one' (tangent_size_one_of_height_axioms i a e) _) _
            _ ≤ O.valuation (z i a e j) ^ (scaled_pair_sum i a e j).elim 0 Δ.weight := by
                rw [mul_one]
                exact prod_le_factor_of_le_one _ (fun j' => coordinate_height_bound_one i a e j') j
            _ = O.valuation (z i a e j ^ Δ.weight sec_103) := by rw [hl, map_pow]; rfl
      ·
        push Not at hex
        have hu1 : ∀ j, O.valuation (z i a e j) = 1 := hex
        have hlt : O.valuation (complement_jacobian D (z i a e) / J) < 1 := by
          rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 h_lt_451)]
          exact (blo_104 _ fun j => hT i a e j).2 ⟨i₀, hi₀⟩ hu1
        refine ⟨(complement_jacobian D (z i a e) / J) ^ Δ.level, ⟨_, hlt, Or.inl rfl⟩, ?_⟩
        simp [hu1, map_pow]
    obtain ⟨y, h_loc_24887, hy0, hy⟩ := exists_lipschitz_remainder O Δ.trace_constant_pos c z (fun i a e j => (scaled_pair_sum i a e j).elim 0 Δ.weight)
      (fun i a e => complement_jacobian D (z i a e) / J) hc Num_100 (x₀ ^ Δ.level) (pow_ne_zero _ h_ne_zero_1128)
      ⟨x₀, hx₀, Or.inl rfl⟩ height_bihomogeneous_le
    refine ⟨y, h_mem_2031, h_loc_16021, hy0, fun i => ?_, Or.inr h_loc_24887⟩
    rw [hf']
    exact hy i

end w_arith.dyadic_derivation_condition
