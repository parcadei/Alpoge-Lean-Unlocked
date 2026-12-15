import P.ModelLiftingPrinciples_M96061
import P.DerivationVanishesOnBaseField_M63629
import P.ValuationLeOneOfMonicRelation_M89061
import P.ExistsTensorWedgeEvaluation_M97099
import P.TranscendenceBasisFieldRange_M93413

namespace w_arith.dyadic_derivation_condition.RationalCoordinates

variable {K : Type} [Field K]

theorem prod_le_factor_of_le_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {n : ℕ} (g : Fin n → Γ)
    (hg : ∀ j, g j ≤ 1) (j : Fin n) : ∏ j', g j' ≤ g j := by
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ j)]
  exact mul_le_of_le_one_right' (Finset.prod_le_one fun j' _ => hg j')

theorem exists_lipschitz_remainder (O : ValuationSubring K) {ι₁ : Type} [Fintype ι₁] {n m : ℕ} {t : ι₁ → ℕ} {level : ℕ}
    (h_loc_13319 : 0 < level) (c : ∀ i, Fin (t i) → K) (z : ∀ i, Fin (t i) → Fin m → Fin n → K)
    (wt : ∀ i, Fin (t i) → Fin m → Fin n → ℕ) (q : ∀ i, Fin (t i) → Fin m → K)
    (hc : ∀ i a, O.valuation (c i a) ^ level ≤ ∏ e, ∏ j, O.valuation (z i a e j) ^ wt i a e j)
    (Num_100 : K → Prop) (x₀ : K) (hx₀ : x₀ ≠ 0) (h_arg_4819 : Num_100 x₀)
    (height_bihomogeneous_le : ∀ i a e, ∃ y, Num_100 y ∧
      (∏ j, O.valuation (z i a e j) ^ wt i a e j) * O.valuation (q i a e) ^ level ≤ O.valuation y) :
    ∃ y, Num_100 y ∧ y ≠ 0 ∧ ∀ i, (∑ a, c i a * ∏ e, q i a e) ^ level / y ^ m ∈ O := by
  classical
  choose y hy h_loc_15048 using height_bihomogeneous_le
  let g : Option (Σ i, Fin (t i) × Fin m) → K := fun r => match r with
    | none => x₀
    | some ⟨i, a, e⟩ => if y i a e = 0 then x₀ else y i a e
  have hg0 : ∀ r, g r ≠ 0 := by
    rintro (_ | ⟨i, a, e⟩)
    · exact hx₀
    · simp only [g]
      split_ifs with h
      exacts [hx₀, h]
  have h_le_7478 : ∀ r, Num_100 (g r) := by
    rintro (_ | ⟨i, a, e⟩)
    · exact h_arg_4819
    · simp only [g]
      split_ifs
      exacts [h_arg_4819, hy i a e]
  have h_le_472 : ∀ i a e, (∏ j, O.valuation (z i a e j) ^ wt i a e j) * O.valuation (q i a e) ^ level ≤
      O.valuation (g (some ⟨i, a, e⟩)) := by
    intro i a e
    simp only [g]
    split_ifs with h
    · have := h_loc_15048 i a e
      rw [h, map_zero] at this
      exact this.trans zero_le
    · exact h_loc_15048 i a e
  obtain ⟨r, hr⟩ := Finite.exists_max fun r => O.valuation (g r)
  refine ⟨g r, h_le_7478 r, hg0 r, fun i => ?_⟩
  have h_loc_5629 : ∀ a, O.valuation (c i a * ∏ e, q i a e) ^ level ≤ O.valuation (g r) ^ m := by
    intro a
    calc O.valuation (c i a * ∏ e, q i a e) ^ level
        = O.valuation (c i a) ^ level * ∏ e, O.valuation (q i a e) ^ level := by
          rw [map_mul, map_prod, mul_pow, Finset.prod_pow]
      _ ≤ (∏ e, ∏ j, O.valuation (z i a e j) ^ wt i a e j) * ∏ e, O.valuation (q i a e) ^ level :=
          mul_le_mul_left (hc i a) _
      _ = ∏ e, ((∏ j, O.valuation (z i a e j) ^ wt i a e j) * O.valuation (q i a e) ^ level) :=
          Finset.prod_mul_distrib.symm
      _ ≤ ∏ _e : Fin m, O.valuation (g r) :=
          Finset.prod_le_prod fun e _ => (h_le_472 i a e).trans (hr (some ⟨i, a, e⟩))
      _ = O.valuation (g r) ^ m := by simp
  have hpos : 0 < O.valuation (g r) ^ m := pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (hg0 r))) m
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow, map_pow, div_le_one₀ hpos]
  rcases isEmpty_or_nonempty (Fin (t i)) with h | h
  · simp [Finset.univ_eq_empty, zero_pow h_loc_13319.ne']
  · obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => O.valuation (c i a * ∏ e, q i a e)
    exact (pow_le_pow_left' (Valuation.map_sum_le _ fun a _ => ha₀ a) level).trans (h_loc_5629 a₀)

end w_arith.dyadic_derivation_condition.RationalCoordinates

namespace w_arith.dyadic_derivation_condition

open w_arith.V w_arith.V.SchemeSetting_1 RationalCoordinates

theorem valuation_matrix_criterion_1 : jacobian_witness_of_valuation_and_bounds := by
  intro h_le_8086 h_loc_24243 k K _ _ _ _ Y Δ p m τ f P ι h τ₀ f₀ hlo_133 hbase O h_loc_6529
  classical
  subst h
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨-, hτ, -, h_loc_6163, has_deriv_at_radial_eval⟩ := hbase
  have hτ' : ∀ i, ι (τ₀ i) = τ i := fun i => by simpa using hτ i
  choose t c z scaled_pair_sum outside_exceptional_primes hc heq using fun i => hlo_133.2.2 i O h_loc_6529
  let T : Finset K := Finset.univ.biUnion fun i =>
    Finset.univ.image fun q : Fin (t i) × Fin m × Fin P.n => z i q.1 q.2.1 q.2.2
  have hT : ∀ i a e j, z i a e j ∈ T := fun i a e j =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨(a, e, j), Finset.mem_univ _, rfl⟩⟩
  have h_le_6249 : ∀ a : ℚ, algebraMap ℚ K a ∈ O := fun a => by simpa using h_loc_6529 (a : k)
  obtain ⟨u', D, h_mem_2196, h_loc_13017, h_loc_16021, blo_104⟩ := h_le_8086 ℚ K O ι.toRatAlgHom.fieldRange P.n
    (fun i => ⟨ι (τ₀ i), ⟨τ₀ i, rfl⟩⟩) T h_le_6249 (transcendence_basis_field_range ι τ₀ h_loc_6163)
  choose u hu using fun i => AlgHom.mem_fieldRange.1 (h_mem_2196 i)
  have hu' : ∀ i, ι (u i) = u' i := hu
  have hcomp : ∀ a y, D a (ι y) = ι (P.aev_100 a y) := fun a =>
    derivation_commutes_of_transcendence_basis ι (D a) (P.aev_100 a) τ₀ h_loc_6163 fun i => by
      rw [show ι (τ₀ i) = ((⟨ι (τ₀ i), ⟨τ₀ i, rfl⟩⟩ : ι.toRatAlgHom.fieldRange) : K) from rfl, h_loc_13017 a i, has_deriv_at_radial_eval a i]
      split_ifs <;> simp
  set J := complement_jacobian D u' with h_loc_2352
  have h_loc_5244 : ι (P.der_117 u) = J := by
    rw [h_loc_2352, complement_jacobian, ← Matrix.det_transpose, AbcStatement_1.Pair.der_117, RingHom.map_det]
    congr 1
    ext i a
    simp only [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀,
      ← hu', hcomp]
  let D' : Fin P.n → Derivation k K K := fun a => derivation_over_number_field (D a)
  obtain ⟨-, exi_115⟩ := h_loc_24243 k K P.n
  obtain ⟨ev, exi_115⟩ := exi_115 m D'
  have h_loc_9979 : ∀ a i, D' a (τ i) = if a = i then 1 else 0 := fun a i => by
    rw [derivation_over_number_field_apply, ← hτ' i]
    exact h_loc_13017 a i
  have h_loc_2086 : ∀ w : Fin P.n → K, complement_jacobian D' w = complement_jacobian D w := fun w => by
    simp [complement_jacobian, D', derivation_over_number_field_apply]
  have hf : ∀ i, f i / J ^ m = ∑ a, c i a * ∏ e, (complement_jacobian D (z i a e) / J) := fun i => by
    rw [exists_tensor_wedge_evaluation D' ev exi_115 τ h_loc_9979 (f i) (c i) (z i) (heq i), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]
    simp [h_loc_2086]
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
  have h_lt_325 : P.der_117 u ≠ 0 := fun h0 => h_loc_16021 (by rw [← h_loc_5244, h0, map_zero])
  by_cases hunit : ∀ i, O.valuation (u' i) = 1
  ·
    obtain ⟨y, rfl, hy0, hy⟩ := exists_lipschitz_remainder O Δ.trace_constant_pos c z (fun i a e j => (scaled_pair_sum i a e j).elim 0 Δ.weight)
      (fun i a e => complement_jacobian D (z i a e) / J) hc (· = 1) 1 one_ne_zero rfl
      fun i a e => ⟨1, rfl, by simpa using h_loc_10755 i a e⟩
    refine ⟨1, h_lt_325, one_ne_zero, fun i => ?_, Or.inl ⟨fun i => by rw [hu']; exact hunit i, rfl⟩⟩
    rw [h_loc_5244, hf]
    exact hy i
  · push Not at hunit
    obtain ⟨i₀, hi₀⟩ := hunit
    have hu0 : u' i₀ ≠ 0 := fun h0 => h_loc_16021 (Matrix.det_eq_zero_of_column_eq_zero i₀ fun a => by simp [h0])
    obtain ⟨x₀, h_ne_zero_1128, hx₀⟩ : ∃ x₀ : K, x₀ ≠ 0 ∧ O.valuation x₀ < 1 := by
      rcases lt_or_gt_of_ne hi₀ with hlt | hgt
      · exact ⟨u' i₀, hu0, hlt⟩
      · refine ⟨(u' i₀)⁻¹, inv_ne_zero hu0, ?_⟩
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
    refine ⟨y, h_lt_325, hy0, fun i => ?_, Or.inr h_loc_24887⟩
    rw [h_loc_5244, hf]
    exact hy i

end w_arith.dyadic_derivation_condition
