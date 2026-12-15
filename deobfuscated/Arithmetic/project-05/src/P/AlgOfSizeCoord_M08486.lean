module
public import P.UniformTestBounds_M41613
import P.Jump_M35996
import P.EffectiveFormBoundMono_M83746

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

namespace integral_matrix_condition_2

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

theorem not_independent_of_mem_rational_subalgebra {K : Type} [Field K] [CharZero K] {n : ℕ} {t : Fin n → K}
    (ht : IsTranscendenceBasis ℚ t) (x : K) (y : Fin n → K) :
    ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim x y := by
  intro h
  have h1 := h.cardinalMk_le_trdeg
  rw [← ht.cardinalMk_eq_trdeg] at h1
  simp only [Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin] at h1
  have h2 : n + 1 ≤ n := by exact_mod_cast h1
  omega

theorem algebraic_size_of_independent {G : ℕ → ℕ} (hD : Pol_100.pol_104 G) {K : Type} [Field K] [CharZero K] {n m : ℕ}
    {t b y : Fin n → K} (ht : IsTranscendenceBasis ℚ t) (hb : AlgebraicIndependent ℚ b) (hm : n + 1 ≤ m)
    (hy : ∀ l, Alg_102 m b (y l)) {x : K} (hx : Alg_102 m b x) : Alg_102 (G m) y x := by
  let E : FinitelyIndexedField := ⟨K, Fin n, b, hb⟩
  refine hD E m (Option (Fin n)) (fun o => o.elim x y) ⟨?_, ?_, ?_⟩ (not_independent_of_mem_rational_subalgebra ht x y)
  · change Fintype.card (Fin n) ≤ m
    rw [Fintype.card_fin]
    omega
  · rw [Fintype.card_option, Fintype.card_fin]
    exact hm
  · rintro (_ | l)
    exacts [hx, hy l]

end integral_matrix_condition_2

theorem integral_matrix_condition_holds_4 : integral_matrix_condition_2 := by
  intro hS G G' hL h_loc_2020 g K _ _ n z z' hlo_136 hz' h_arg_8691
  have hD : Pol_100.pol_104 G := h_loc_2020.2.2.1
  have hG := hL.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := hlo_136
  have hb : IsTranscendenceBasis ℚ z := (hS K n z).1 g ⟨hz, hn, s, hs, w, hw, hgen⟩
  have fwd : ∀ m, g ≤ m → n + 1 ≤ m → ∀ x, Alg_102 m z x → Alg_102 (G m) z' x := fun m hgm hnm x hx =>
    integral_matrix_condition_2.algebraic_size_of_independent hD hb hz hnm (fun l => NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111 hgm (h_arg_8691 l)) hx
  have h_loc_20426 : ∀ l, Alg_102 (G (g + 1)) z' (z l) := fun l =>
    fwd (g + 1) (by omega) (by omega) (z l)
      (NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111 (by omega) (integral_matrix_condition_2.alg_106 z l))
  have h_le_7478 : ∀ b, b + 2 ≤ G b := hG.add_two_le_majorant_1
  have continuous_matrix_eq : ∀ h, G (h + 1) ≤ G' h := fun h =>
    hL.le (i := 2) (show G (h + 1) ≤ G (G h) from hG.1 (by have := h_le_7478 h; omega)) (by norm_num)
  refine ⟨⟨hz', hn.trans (hL.le (i := 0) le_rfl (by norm_num)), s, hs.trans (hL.le (i := 0) le_rfl (by norm_num)),
    w, fun l => NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111 (continuous_matrix_eq g) (fwd (g + 1) (by omega) (by omega) (w l)
      (NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111 (by omega) (hw l))), hgen⟩, fun h hh x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111 (continuous_matrix_eq h)
      (fwd (h + 1) (by omega) (by omega) x (NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111 (by omega) hx))
  · have h_le_3732 : h + 1 ≤ G (h + 1) := by have := h_le_7478 (h + 1); omega
    have hlo_120 := integral_matrix_condition_2.algebraic_size_of_independent         hD hb hz' (m := G (h + 1)) (by omega)
      (fun l => NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111     (hG.1 (by omega)) (h_loc_20426 l))
      (NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111              (by omega) hx)
    refine NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111          ?_ hlo_120
    exact hL.le (i := 3) (show G (G (h +    1)) ≤ G (G (G h)) from hG.1 (hG.1 (by have := h_le_7478 h; omega)))
      (by norm_num)

end w_arith.polynomial_submodule_integrality_condition
