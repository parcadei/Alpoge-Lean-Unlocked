import P.CutOutInWeight_M09808
import P.ResidueCongrMul_M50120
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair.GeneratingSet

open Module
open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

def order_filtration_submodule (hL : Bou_101) (P : Place_1 k F) (n : ℤ) : Submodule k F where
  carrier := {f | P.finrank_le_sum_local_contributions n f}
  add_mem' ha hb := hL.to_add_valuation_1 k F P n _ _ ha hb
  zero_mem' := P.local_contribution_bound_zero n
  smul_mem' c f hf := by
    rw [Algebra.smul_def]
    simpa using P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (P.constant_regular_at_place hL.field_algebra_condition c) hf

theorem mem_order_filtration_submodule_iff (hL : Bou_101) (P : Place_1 k F) (n : ℤ) (f : F) :
    f ∈ order_filtration_submodule hL P n ↔ P.finrank_le_sum_local_contributions n f := Iff.rfl

theorem order_add_eq_of_higher_order_1 (hL : Bou_101) (P : Place_1 k F) {n : ℤ} {a b : F} (ha0 : a ≠ 0)
    (ha : P.valuation_pow_degree_le_of_total_degree_le a = n) (hb : P.finrank_le_sum_local_contributions (n + 1) b) : a + b ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (a + b) = n := by
  have hsum : P.finrank_le_sum_local_contributions n (a + b) :=
    hL.to_add_valuation_1 k F P n _ _ (Or.inr ha.ge) (P.place_order_antitone (by omega) hb)
  have eva_108 : a + b ≠ 0 := by
    intro h
    have hab : a = -b := eq_neg_of_add_eq_zero_left h
    rcases P.local_bound_neg hL.intermediate_field_polynomial_condition_holds_6 hb with h1 | h1
    · exact ha0 (hab.trans h1)
    · rw [← hab] at h1
      omega
  refine ⟨eva_108, ?_⟩
  rcases hsum with h | h
  · exact absurd h eva_108
  by_contra hlt
  have h2 : P.finrank_le_sum_local_contributions (n + 1) (a + b) := Or.inr (by omega)
  have h3 : P.finrank_le_sum_local_contributions (n + 1) a := by simpa using P.local_bound_sub hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 h2 hb
  rcases h3 with h3 | h3
  · exact ha0 h3
  · omega

theorem constant_laurent_coefficient (hL : Bou_101) (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (a : k) (i : ℤ) :
    P.exists_nonzero_coeff_expansion z i (algebraMap k F a) = if i = 0 then a else 0 := by
  have hmem : i ∈ Finset.Ico (min i 0) (max i 0 + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  refine (hL.finite_field_data_2 k F P z (algebraMap k F a) 0 (min i 0) (max i 0 + 1)
    (fun j => if j = 0 then a else 0) hz (P.local_contribution_bound_zero 0) (by omega) ?_).2 i hmem
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h0
    exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h0

theorem valuation_exponent_eq_one_1 (hL : Bou_101) (Φ : Frame k F) (P : Place_1 k F) {g : F} (hg : g ≠ 0)
    (hD : Φ.D g = 1) (h1 : 1 ≤ P.valuation_pow_degree_le_of_total_degree_le g) (hK : Φ.K P = 0) : P.valuation_pow_degree_le_of_total_degree_le g = 1 := by
  have : CharZero k := IsCurveFunctionField.field_identity_eq (k := k) (F := F)
  have hz := P.rec_101 hL.algebraic_extension_condition_3
  obtain ⟨hDz, h_loc_21352⟩ := Φ.canonical_order_of_uniformizer hL.field_algebra_condition hL.continuous_polynomial_eq hL.field_algebra_condition_10 hL.field_extension_condition_11 P hz
  have h_loc_19604 : P.valuation_pow_degree_le_of_total_degree_le (Φ.D P.exists_bounded_homogeneous_reduction) = 0 := by omega
  have hE := (hL.field_finset_condition k F P P.exists_bounded_homogeneous_reduction (Φ.D.restrictScalars ℤ) 0 hz
    (by intro c; simp)).2 g (P.valuation_pow_degree_le_of_total_degree_le g - 1)
  simp only [Derivation.coe_restrictScalars, hD, h_loc_19604, Derivation.zero_apply, zero_add] at hE
  have h_loc_14752 : P.valuation_pow_degree_le_of_total_degree_le g - 1 + 1 - P.valuation_pow_degree_le_of_total_degree_le g = 0 := by ring
  rw [h_loc_14752, Finset.Icc_self, Finset.sum_singleton, ← map_one (algebraMap k F),
    constant_laurent_coefficient hL P hz] at hE
  have hm : P.valuation_pow_degree_le_of_total_degree_le g - 1 - 0 + 1 = P.valuation_pow_degree_le_of_total_degree_le g := by ring
  rw [hm] at hE
  by_contra eva_108
  have hne' : P.valuation_pow_degree_le_of_total_degree_le g - 1 ≠ 0 := by omega
  simp only [hne', ↓reduceIte] at hE
  have hc1 := (hL.field_algebra_condition_21 k F P P.exists_bounded_homogeneous_reduction (Φ.D P.exists_bounded_homogeneous_reduction) hz hDz).2
  rw [h_loc_19604] at hc1
  have nor_101 := (hL.field_algebra_condition_21 k F P P.exists_bounded_homogeneous_reduction g hz hg).2
  have hc3 : ((P.valuation_pow_degree_le_of_total_degree_le g : ℤ) : k) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (mul_ne_zero hc1 hc3) nor_101 hE.symm

theorem exists_generic_evaluation (hL : Bou_101) {U : Submodule k F} {E : CartierDivisor k F} (hU : IndependentTriple U E)
    (S : Finset (Place_1 k F)) (V : Submodule k F) (hV : ¬ U ≤ V) :
    ∃ u ∈ U, u ∉ V ∧ ∀ P ∈ S, P.valuation_pow_degree_le_of_total_degree_le u = -E P := by
  have : IsAlgClosed k := IsCurveFunctionField.is_alg_closed (k := k) (F := F)
  let p : Option S → Submodule k U := fun o => match o with
    | none => V.comap U.subtype
    | some P => (order_filtration_submodule hL P.1 (-E P.1 + 1)).comap U.subtype
  have hp : ∀ o, p o ≠ ⊤ := by
    intro o
    cases o with
    | none =>
      intro h
      apply hV
      intro u hu
      have hmem : (⟨u, hu⟩ : U) ∈ p none := h ▸ Submodule.mem_top
      simpa [p] using hmem
    | some P =>
      intro h
      obtain ⟨u, hu, hu0, h_loc_11950⟩ := hU.2 P.1
      have hmem : (⟨u, hu⟩ : U) ∈ p (some P) := h ▸ Submodule.mem_top
      simp only [p, Submodule.mem_comap, Submodule.subtype_apply, mem_order_filtration_submodule_iff] at hmem
      rcases hmem with h0 | h0
      · exact hu0 h0
      · omega
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨x.1, x.2, fun h => hx none (by simpa [p] using h), fun P hP => ?_⟩
  have h1 := hx (some ⟨P, hP⟩)
  have h2 : P.finrank_le_sum_local_contributions (-E P) x.1 := (hL.algebraic_extension_condition_1 k F E x.1).1 (hU.1 x.2) P
  simp only [p, Submodule.mem_comap, Submodule.subtype_apply, mem_order_filtration_submodule_iff, Place_1.finrank_le_sum_local_contributions,
    not_or, not_le] at h1
  rcases h2 with h2 | h2
  · exact absurd h2 h1.1
  · omega

end w_arith.IntermediateFieldIndependence_2.Pair.GeneratingSet
