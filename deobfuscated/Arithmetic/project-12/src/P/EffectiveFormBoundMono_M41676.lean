module

public import P.Sized_M66245
public import P.CoordinateNeZeroOfJacobian_M50913

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open MvPolynomial
open Fintype (card)

namespace lifted_abs_estimate

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

theorem le_lift_of_le_iterate {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : G (g + 1) ≤ G' g := by
  obtain ⟨⟨hmono, h_loc_15676⟩, hle⟩ := hG
  have homogeneous_component_eq_self_1 : ∀ b, b + 1 ≤ G b := fun b =>
    ((Nat.le_succ (b + 1)).trans (Nat.le_self_pow (by omega) (b + 2))).trans (h_loc_15676 b)
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b => (Nat.le_succ b).trans (homogeneous_component_eq_self_1 b)
  calc G (g + 1) ≤ G (G g) := hmono (homogeneous_component_eq_self_1 g)
    _ = G^[2] g := rfl
    _ ≤ G^[97] (G^[2] g) := by exact Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 97 (G^[2] g)
    _ = G^[99] g := by rw [← Function.iterate_add_apply]
    _ ≤ G' g := hle g

theorem derivation_mv_polynomial_aeval {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : D (a : K) = 0 := by
      rw [show (a : K) = algebraMap ℚ K (a : ℚ) by simp]
      exact D.map_algebraMap _
    simp [this]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    classical
    have aux : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) = D (x i) := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X i)) * D (x j) = x i * ∑ j, aeval x (pderiv j p) * D (x j) +
        aeval x p * ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [hsum, aux, ← hp, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem coo_100 {K : Type} [Field K] [CharZero K] {s : ℕ} (D : Fin s → Derivation ℚ K K)
    {u : Fin s → K} (hu : der_108 D u ≠ 0) (i : Fin s) : u i ≠ 0 := fun h0 =>
  hu (Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0])

end lifted_abs_estimate

open lifted_abs_estimate in
theorem lifted_absolute_estimate : lifted_abs_estimate := by
  intro G G' hG hL g X τ γ ι _ _ _ y c w hS η η' i₀ log_height_le_of_size_bound hη complex_coordinates heq
  let E : FinitelyIndexedField := ⟨X.K, τ, y, hS.indep⟩
  set z : Option (Fin X.s) → X.K := fun o => o.elim (η' i₀) η with hz
  have hcard := hS.card_le
  have hc : E.Inv_100 (g + 1) c :=
    ⟨by change card τ ≤ g + 1; omega, by omega, fun j => alg_111 (Nat.le_succ g) (hS.size.1 j)⟩
  have h_loc_4881 : E.Inv_100 (g + 1) z := by
    refine ⟨by change card τ ≤ g + 1; omega, by simp; omega, fun o => ?_⟩
    cases o with
    | none => exact alg_111 (Nat.le_succ g) (log_height_le_of_size_bound i₀).2
    | some i => exact alg_111 (Nat.le_succ g) (log_height_le_of_size_bound i).1
  have h_linIndep_45 : ¬ AlgebraicIndependent X.κ z := by
    intro hind
    have h1 := hind.lift_cardinalMk_le_trdeg
    have h2 := X.basis.lift_cardinalMk_eq_trdeg
    simp only [Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin] at h1 h2
    rw [← h2] at h1
    norm_cast at h1
    omega
  rw [hS.base] at h_linIndep_45
  obtain ⟨P, hPb, hP0, j, hj⟩ := hL.2.2.2.1 E (g + 1) γ (Option (Fin X.s)) c z hc h_loc_4881 h_linIndep_45
  have exi_115 : ∀ Q, eval_nested_mv_polynomial c z Q = aeval (Sum.elim c z) Q := fun Q => by
    simp [eval_nested_mv_polynomial, aeval_eq_eval₂Hom, algebraMap_int_eq]
  have hc0 : ∀ a k, X.D a (c k) = 0 := fun a k =>
    X.vertical a (c k) (hS.base ▸ IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩)
  have chain : ∀ a, ∑ k, aeval (Sum.elim c z) (pderiv (.inr k) P) * X.D a (z k) = 0 := fun a => by
    have := derivation_mv_polynomial_aeval (X.D a) (Sum.elim c z) P
    rw [hP0, map_zero, Fintype.sum_sum_type] at this
    simpa [hc0] using this.symm
  obtain ⟨local_valuation_transfer_of_variable_family, house_zero_2⟩ := ParametricPolynomialPresentation.jacobian_single_coordinate_change X.D η η' i₀ hη complex_coordinates heq _ chain
  have hnone : aeval (Sum.elim c z) (pderiv (.inr none) P) ≠ 0 := fun h0 => hj (house_zero_2 h0 j)
  have hsome : aeval (Sum.elim c z) (pderiv (.inr (some i₀)) P) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, neg_zero] at local_valuation_transfer_of_variable_family
    exact hnone ((mul_eq_zero.mp local_valuation_transfer_of_variable_family).resolve_left (mul_ne_zero complex_coordinates (coo_100 X.D complex_coordinates i₀)))
  refine ⟨P, effective_form_bound_mono (le_lift_of_le_iterate hG g) hPb, ?_, ?_, ?_, ?_⟩
  · rw [exi_115]; exact hP0
  · rw [exi_115]; exact hnone
  · rw [exi_115]; exact hsome
  · rw [exi_115, exi_115]; exact local_valuation_transfer_of_variable_family


end w_arith.V.EffectiveForm_1.Field
