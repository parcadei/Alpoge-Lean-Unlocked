import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

namespace polynomial_valuation_of_finite_set

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem exists_integral_reindexing (p : ℕ) (O : ValuationSubring K) {ι : Type} [Fintype ι] (c : ι → K)
    (z : ι → Fin p → K) (hc : ∀ a, c a ∈ O) (hz : ∀ a i, z a i ∈ O) :
    ∃ (t : ℕ) (c' : Fin t → K) (z' : Fin t → Fin p → K), (∀ a, c' a ∈ O) ∧ (∀ a i, z' a i ∈ O) ∧
      ∑ a, c a • wedgeD_1 L p (z a) = ∑ a, c' a • wedgeD_1 L p (z' a) := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, c ∘ e.symm, z ∘ e.symm, fun a => hc _, fun a i => hz _ _, ?_⟩
  exact Fintype.sum_equiv e _ _ fun x => by simp

theorem regular_on_sum_smul_tprod (p m : ℕ) (O : ValuationSubring K) {ι : Type} [Fintype ι] (c : ι → K)
    (z : ι → Fin m → Fin p → K) (hc : ∀ a, c a ∈ O) (hz : ∀ a e i, z a e i ∈ O) :
    IsRegularOn_1 L p m (O : Set K)
      (∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD_1 L p (z a e) : PluriForm_1 L K p m)) := by
  let eq := Fintype.equivFin ι
  refine ⟨Fintype.card ι, c ∘ eq.symm, z ∘ eq.symm, fun a => hc _, fun a e i => hz _ _ _, ?_⟩
  exact Fintype.sum_equiv eq _ _ fun x => by simp

theorem regular_on_smul_constant_tprod (p m : ℕ) (O : ValuationSubring K) (t : ℕ) (c : Fin t → K) (z : Fin t → Fin p → K)
    (hc : ∀ a, c a ∈ O) (hz : ∀ a i, z a i ∈ O) (d : K) (hd : d ∈ O) :
    IsRegularOn_1 L p m (O : Set K)
      (d • (PiTensorProduct.tprod K fun _ : Fin m => ∑ a, c a • wedgeD_1 L p (z a) :
        PluriForm_1 L K p m)) := by
  classical
  have h := (PiTensorProduct.tprod (s := fun _ : Fin m => ⋀[K]^p (Ω[K⁄L])) K).map_sum
    (fun _ a => c a • wedgeD_1 L p (z a))
  rw [h, Finset.smul_sum]
  have h2 : ∀ r : Fin m → Fin t,
      d • (PiTensorProduct.tprod K fun e => c (r e) • wedgeD_1 L p (z (r e)) : PluriForm_1 L K p m) =
        (d * ∏ e, c (r e)) •
        (PiTensorProduct.tprod K fun e => wedgeD_1 L p (z (r e)) : PluriForm_1 L K p m) := by
    intro r
    rw [MultilinearMap.map_smul_univ, smul_smul]
  simp_rw [h2]
  exact regular_on_sum_smul_tprod (L := L) p m O (fun r : Fin m → Fin t => d * ∏ e, c (r e)) (fun r e => z (r e))
    (fun r => mul_mem hd (prod_mem fun e _ => hc (r e))) fun r e i => hz _ _

theorem derivation_eval_quotient (u ε : K) (hu : u ≠ 0) (hε : ε ≠ 0) (k : ℤ) :
    (u ^ k * ε)⁻¹ • KaehlerDifferential.D L K (u ^ k * ε) =
      (k : K) • (u⁻¹ • KaehlerDifferential.D L K u) + ε⁻¹ • KaehlerDifferential.D L K ε := by
  rw [Derivation.leibniz, Derivation.leibniz_zpow, ← Int.cast_smul_eq_zsmul K]
  simp only [smul_add, smul_smul]
  rw [add_comm]
  congr 2
  · rw [zpow_sub_one₀ hu]; field_simp
  · field_simp

theorem exists_integral_tensor_expansion (p : ℕ) (O : ValuationSubring K) (u : K) (h_mem_540 : u ∈ O) (hu : u ≠ 0)
    (k : Fin p → ℤ) (ε : Fin p → K) (hε : ∀ i, ε i ∈ O) (hε' : ∀ i, (ε i)⁻¹ ∈ O) :
    ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin p → K), (∀ a, c a ∈ O) ∧ (∀ a i, z a i ∈ O) ∧
      u • exteriorPower.ιMulti K p (fun i => (k i : K) • (u⁻¹ • KaehlerDifferential.D L K u) +
        (ε i)⁻¹ • KaehlerDifferential.D L K (ε i)) = ∑ a, c a • wedgeD_1 L p (z a) := by
  classical
  set D := KaehlerDifferential.D L K
  let s : (Fin p → Bool) → Fin p → K := fun r i => if r i then (k i : K) else (ε i)⁻¹
  let n : (Fin p → Bool) → ℕ := fun r => (Finset.univ.filter fun i => r i = true).card
  let adjoint_conjugate_bracket_coordinates : (Fin p → Bool) → Fin p → K := fun r i => if r i then u else ε i
  let C : (Fin p → Bool) → K := fun r => if n r ≤ 1 then (∏ i, s r i) * (u * u⁻¹ ^ n r) else 0
  have hg : ∀ r : Fin p → Bool, (exteriorPower.ιMulti K p fun i =>
      (if r i then (k i : K) • (u⁻¹ • D u) else (ε i)⁻¹ • D (ε i))) =
        ((∏ i, s r i) * u⁻¹ ^ n r) • wedgeD_1 L p (adjoint_conjugate_bracket_coordinates r) := by
    intro r
    have : (fun i => if r i then (k i : K) • (u⁻¹ • D u) else (ε i)⁻¹ • D (ε i)) =
        fun i => (s r i * if r i then u⁻¹ else 1) • D (adjoint_conjugate_bracket_coordinates r i) := by
      funext i
      by_cases h : r i <;> simp [s, adjoint_conjugate_bracket_coordinates, h, smul_smul]
    have height_bound_prod : (∏ x, if r x = true then u⁻¹ else (1 : K)) = u⁻¹ ^ n r := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [this, AlternatingMap.map_smul_univ, Finset.prod_mul_distrib, height_bound_prod]
    rfl
  have hsum : u • exteriorPower.ιMulti K p (fun i => (k i : K) • (u⁻¹ • D u) + (ε i)⁻¹ • D (ε i)) =
      ∑ r, C r • wedgeD_1 L p (adjoint_conjugate_bracket_coordinates r) := by
    have wed_100 : (fun i => (k i : K) • (u⁻¹ • D u) + (ε i)⁻¹ • D (ε i)) = fun i => ∑ b : Bool,
        (if b then (k i : K) • (u⁻¹ • D u) else (ε i)⁻¹ • D (ε i)) := by
      funext i; simp
    have hm := (exteriorPower.ιMulti K p (M := Ω[K⁄L])).toMultilinearMap.map_sum
      (fun i (b : Bool) => if b then (k i : K) • (u⁻¹ • D u) else (ε i)⁻¹ • D (ε i))
    rw [wed_100]
    erw [hm]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    erw [hg r]
    rw [smul_smul]
    simp only [C]
    split_ifs with h1
    · congr 1; ring
    · rw [zero_smul]
      have : 1 < (Finset.univ.filter fun i => r i = true).card := by simp only [n] at h1; omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 this
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have h0 : wedgeD_1 L p (adjoint_conjugate_bracket_coordinates r) = 0 :=
        (exteriorPower.ιMulti K p).map_eq_zero_of_eq (fun i => D (adjoint_conjugate_bracket_coordinates r i))
          (by simp [adjoint_conjugate_bracket_coordinates, hi, hj]) hij
      rw [h0, smul_zero]
  refine exists_integral_reindexing (L := L) p O C adjoint_conjugate_bracket_coordinates (fun r => ?_) (fun r i => ?_) |>.imp fun t h => ?_
  · simp only [C]
    split_ifs with h1
    · refine mul_mem (prod_mem fun i _ => ?_) ?_
      · simp only [s]; split_ifs
        exacts [intCast_mem _ _, hε' i]
      · interval_cases (n r)
        · simpa using h_mem_540
        · simp [hu]
    · exact zero_mem _
  · simp only [adjoint_conjugate_bracket_coordinates]; split_ifs
    exacts [h_mem_540, hε i]
  · obtain ⟨c, z, h1, h2, h3⟩ := h
    exact ⟨c, z, h1, h2, hsum.trans h3⟩

end polynomial_valuation_of_finite_set

theorem polynomial_valuation_of_finite_set : global_height_condition_5 := by
  intro L K _ _ _ p m O u c w hd hw hc
  classical
  have hu : u ≠ 0 := hd.1.1
  have hvu : O.valuation u ≠ 0 := (Valuation.ne_zero_iff _).2 hu
  choose k hk using fun i => hd.2 (w i) (hw i)
  set ε : Fin p → K := fun i => w i / u ^ k i
  have h_lt_363 : ∀ i, O.valuation (ε i) = 1 := fun i => by
    simp only [ε]; rw [map_div₀, map_zpow₀, hk i, div_self (zpow_ne_zero _ hvu)]
  have h_mem_941 : ∀ i, ε i ∈ O := fun i => (O.valuation_le_one_iff _).1 (h_lt_363 i).le
  have h_mem_2547 : ∀ i, (ε i)⁻¹ ∈ O := fun i =>
    (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h_lt_363 i, inv_one])
  have hε0 : ∀ i, ε i ≠ 0 := fun i => div_ne_zero (hw i) (zpow_ne_zero _ hu)
  have h_le_7083 : ∀ i, w i = u ^ k i * ε i := fun i => by
    simp only [ε]; rw [mul_div_cancel₀ _ (zpow_ne_zero _ hu)]
  have h_mem_540 : u ∈ O := (O.valuation_le_one_iff _).1 hd.1.valuation_comparison_of_uniformizer.le
  obtain ⟨t, c', z, hc', hz, hsum⟩ := polynomial_valuation_of_finite_set.exists_integral_tensor_expansion (L := L) p O u h_mem_540 hu k ε h_mem_941 h_mem_2547
  have h_loc_23334 : c / u ^ m ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀, map_pow,
      div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ hvu))]
    exact hc
  have key := polynomial_valuation_of_finite_set.regular_on_smul_constant_tprod (L := L) p m O t c' z hc' hz _ h_loc_23334
  rw [← hsum] at key
  convert key using 1
  set v : Fin p → Ω[K⁄L] := fun i => (k i : K) • (u⁻¹ • KaehlerDifferential.D L K u) +
    (ε i)⁻¹ • KaehlerDifferential.D L K (ε i)
  have hwv : wedgeD_1 L p w = (∏ i, w i) • exteriorPower.ιMulti K p v := by
    rw [← AlternatingMap.map_smul_univ]
    unfold wedgeD_1
    congr 1
    funext i
    simp only [v]
    rw [← polynomial_valuation_of_finite_set.derivation_eval_quotient u (ε i) hu (hε0 i) (k i), ← h_le_7083 i, smul_smul, mul_inv_cancel₀ (hw i),
      one_smul]
  have ten_101 : ∀ (a : K) (x : ⋀[K]^p (Ω[K⁄L])),
      (PiTensorProduct.tprod K fun _ : Fin m => a • x : PluriForm_1 L K p m) =
        a ^ m • (PiTensorProduct.tprod K fun _ : Fin m => x : PluriForm_1 L K p m) := by
    intro a x
    rw [MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold exists_joint_modular_model
  rw [hwv, ten_101, ten_101, smul_smul, smul_smul]
  congr 1
  have h1 : (∏ i, w i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hw i
  field_simp

end w_arith.ValuedFieldExtensions_1
