module
public import P.UniformTestBounds_M41613
import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.EffectiveFormBoundMono_M83746

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

namespace valuation_extension_polynomial_height_condition

theorem alg_106 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) :
    Alg_102 1 y (y i) := by
  classical
  refine ⟨X (some i) - X none, sub_ne_zero.mpr fun h => Option.some_ne_none i (X_injective h),
    ⟨?_, ?_⟩, ?_⟩
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  · have hsub : (X (some i) - X none : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single (some i) 1, Finsupp.single none 1} := by
      refine (support_sub _ _ _).trans ?_
      rw [support_X, support_X]
      intro m hm
      simp only [Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
    have hcoeff : ∀ m, ((X (some i) - X none : MvPolynomial (Option τ) ℤ).coeff m).natAbs ≤ 1 := by
      intro m
      rw [coeff_sub, coeff_X, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, _
        ≤ ∑ _m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, 1 :=
          Finset.sum_le_sum fun m _ => hcoeff m
      _ ≤ 2 ^ 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · simp

theorem eval₂_mem {σ K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K)
    (v : σ → K) (wed_100 : ∀ i, v i ∈ L) (q : MvPolynomial σ ℤ) :
    eval₂Hom (Int.castRingHom K) v q ∈ L := by
  induction q using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, eval₂Hom_X']; exact mul_mem hp (wed_100 i)

theorem map_nested_polynomial_eval_1 {K : Type} [Field K] [CharZero K] {n : ℕ} (c : Empty → K) (z : Fin n → K) (y : K)
    (p : Polynomial (MvPolynomial (Empty ⊕ Fin n) ℤ)) :
    eval_section_at_point z y (p.map (rename (Equiv.emptySum Empty (Fin n))).toRingHom) = eval_polynomial_mv_polynomial c z y p := by
  have h : (aeval z).toRingHom.comp (rename (Equiv.emptySum Empty (Fin n))).toRingHom = eval_nested_mv_polynomial c z := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [eval_nested_mv_polynomial]
    · rintro (k | i)
      · exact k.elim
      · simp [eval_nested_mv_polynomial]
  rw [eval_section_at_point, Polynomial.eval₂_map, h]
  rfl

end valuation_extension_polynomial_height_condition

theorem polynomial_height_condition_holds : valuation_extension_polynomial_height_condition := by
  intro hS dual G G' hL h_loc_2020 hmonic g K _ _ n z hlo_136
  classical
  have hG := hL.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := hlo_136
  have hb : IsTranscendenceBasis ℚ z := (hS K n z).1 g ⟨hz, hn, s, hs, w, hw, hgen⟩
  let c : Empty → K := fun k => k.elim
  have hbot : gen c = ⊥ := by
    change IntermediateField.adjoin ℚ (Set.range c) = ⊥
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  have : Algebra.IsIntegral ℚ (gen c) := by rw [hbot]; infer_instance
  have hbasis : IsTranscendenceBasis (gen c) z := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (gen c)).1 hb
  obtain ⟨D, h_loc_9241, h_loc_16134⟩ := dual K (gen c) n z hbasis
  have hmem : ∀ x : K, x ∈ gen w := fun x => hgen ▸ IntermediateField.mem_top
  have hfg : (⊤ : IntermediateField (gen c) K).FG := by
    refine ⟨(Set.finite_range w).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro x _
    have h1 : IntermediateField.adjoin ℚ (Set.range w) ≤
        (IntermediateField.adjoin (gen c) (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin (gen c) (Set.range w))
    exact h1 (hmem x)
  let X : FieldWithFinitelyGeneratedSubfield :=
    { K := K
      κ := gen c
      local_field_condition_5 := ⟨(Set.finite_range c).toFinset, by rw [Set.Finite.coe_toFinset]⟩
      fg := hfg
      s := n
      T := z
      basis := hbasis
      D := D
      vertical := h_loc_9241
      dual := h_loc_16134 }
  have h_loc_17504 : Field.Sized_1 (3 * g + 1) X z c w := by
    refine ⟨hz, rfl, ?_, ?_, fun k => k.elim, fun l => NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111 (by omega) (hw l),
      fun i => NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111 (by omega) (valuation_extension_polynomial_height_condition.alg_106 z i)⟩
    · change IntermediateField.adjoin ℚ (Set.range (Sum.elim c w)) = ⊤
      rw [Set.Sum.elim_range, Set.range_eq_empty, Set.empty_union]
      exact hgen
    · change Fintype.card (Fin n) + Fintype.card Empty + Fintype.card (Fin s) + n ≤ 3 * g + 1
      simp only [Fintype.card_fin, Fintype.card_empty]
      omega
  obtain ⟨ϑ, W, theta_pos_1, h_le_6269, h_loc_23711, scaled_root_bound, has_deriv_at_radial_eval, -, hrep⟩ := hmonic (3 * g + 1) X _ _ _ z c w h_loc_17504
  have hbound : G (3 * g + 1) ≤ G' g := by
    have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 3 * g + 1 ≤ (g + 2) ^ 2 := by nlinarith
    exact hL.le (i := 2) (show G (3 * g + 1) ≤ G (G g) from hG.1 ((h2.trans h1).trans (hG.2 g))) (by norm_num)
  have htop : (gen fun o : Option (Fin n) => o.elim ϑ z) = ⊤ := by
    set L := gen fun o : Option (Fin n) => o.elim ϑ z
    have h_mem_2075 : ∀ i, z i ∈ L := fun i => IntermediateField.subset_adjoin ℚ _ ⟨some i, rfl⟩
    have h_le_6918 : ϑ ∈ L := IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
    have hcz : ∀ k, Sum.elim c z k ∈ L := by
      rintro (k | i)
      · exact k.elim
      · exact h_mem_2075 i
    have h_loc_2962 : ∀ p : Polynomial (MvPolynomial (Empty ⊕ Fin n) ℤ), eval_polynomial_mv_polynomial c z ϑ p ∈ L := by
      intro p
      rw [eval_polynomial_mv_polynomial, Polynomial.eval₂_eq_sum_range]
      exact sum_mem fun k _ => mul_mem (valuation_extension_polynomial_height_condition.eval₂_mem L _ hcz _) (pow_mem h_le_6918 _)
    rw [eq_top_iff]
    intro x _
    refine IntermediateField.adjoin_le_iff.mpr ?_ (hmem x)
    rintro _ ⟨l, rfl⟩
    obtain ⟨q, p, -, -, tan_101, h_loc_5649⟩ := hrep (3 * g + 1) le_rfl (w l)
      (NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111 (by omega) (hw l))
    have hwl : w l = eval_polynomial_mv_polynomial c z ϑ p / eval_nested_mv_polynomial c z q := eq_div_of_mul_eq tan_101 (by rw [mul_comm]; exact h_loc_5649)
    rw [hwl]
    exact div_mem (h_loc_2962 p) (valuation_extension_polynomial_height_condition.eval₂_mem L _ hcz q)
  refine ⟨ϑ, W.map (rename (R := ℤ) (Equiv.emptySum Empty (Fin n))).toRingHom,
    ⟨h_loc_23711.map _, ?_, ?_, htop⟩, ⟨?_, fun k => ?_⟩,
    NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111 hbound theta_pos_1⟩
  · rw [valuation_extension_polynomial_height_condition.map_nested_polynomial_eval_1 c]
    exact scaled_root_bound
  · rw [Polynomial.derivative_map, valuation_extension_polynomial_height_condition.map_nested_polynomial_eval_1 c]
    exact has_deriv_at_radial_eval
  · exact (Polynomial.natDegree_map_le).trans (h_le_6269.1.trans hbound)
  · rw [Polynomial.coeff_map]
    exact NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.effective_form_bound_mono hbound
      ((bombieri_lang_height_conjecture_holds_1 _ (Fin n) (G (3 * g + 1)) 0 (W.coeff k) 0).2.2.2.2.2.2.2.2.2.1 (h_le_6269.2 k) _)

end w_arith.polynomial_submodule_integrality_condition
