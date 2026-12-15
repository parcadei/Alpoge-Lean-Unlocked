module

public import P.ProjectiveGeneratorsTrdegBound_M88508
import P.ExistsReindexDisjointDependencies_M70154
import P.ExistsBoundAfterMatrixMap_M83006

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

@[reducible] def Val.differential_bound_of_chart_power (r b D : ℕ) : Val := ⟨b + 2, Fin r, Fin.val, fun _ v =>
  (if v 0 = 0 then 0 else if v 1 = 0 then 1 else -1, (integral_field_realization_norm_of_coords (fun k : Fin b => v k.succ.succ) : ℤ) - D)⟩

theorem finite_family_of_chart_power {V : Val} {T s α r b D : ℕ} {ι I : Type} {Φ : I → (modular_matrix_space T → ι → F) → DifferentialHeightData} (hV : V.AffineRelationSystem D 0 r)
    (h1 : card V.WeightedColumnData * 2 ^ V.a ≤ 2 ^ b) (h2 : 2 * D < 2 ^ b) (h : @differential_height_family_condition V _ _ _ s α Φ) :
    @differential_height_family_condition (Val.differential_bound_of_chart_power r b D) _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  have square_corner_bounds_reindex : (Val.differential_bound_of_chart_power r b D).SignExponentEncoding V ((Val.differential_bound_of_chart_power (r + 1) b D).φ (0 : Fin (r + 1))) (signed_integer_vector b D) :=
    ⟨fun t => ⟨(⟨V.var t, (hV t).2.1⟩ : Fin r), Function.Embedding.refl _, rfl, fun _ => rfl⟩,
      fun t v => shifted_coordinate_norm_identity h2 ((hV t).2.2 v)⟩
  exact differential_height_family_condition.finite_family_transfer square_corner_bounds_reindex h1 (Fintype.card_fin _) h

private lemma exists_differential_height_family {r b D : ℕ} (h4 : D ≤ 2 ^ b) (f : @padic_presentation_condition (Val.differential_bound_of_chart_power (r + 1) b D)) :
    ∃ (j : Fin (r + 1)) (sg : (Fin 3 ⊕ Fin (b + 2) → F) → SignType) (nb : (Fin 3 ⊕ Fin (b + 2) → F) → Fin (b + 1) → F),
      differential_data_joint_weight_filtration 1 (fun x => (sg x : DifferentialHeightData)) ∧
      (∀ k, differential_data_joint_weight_filtration 1 fun x : (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit → F => algebraic_independent_of_adjoin_eq_top (x (.inr ()) = nb (fun t => x (.inl t)) k)) ∧
      (∀ x, integral_field_realization_norm_of_coords (nb x) ≤ 2 ^ b) ∧ ∀ x, @padic_presentation_condition.ev (Val.differential_bound_of_chart_power (r + 1) b D) f x =
        AddMonoidAlgebra.single (Finsupp.single (j : ℕ) ((integral_field_realization_norm_of_coords (nb x) : ℤ) - D)) (sg x : ℤ) := by
  let _ := Val.aeval_zero_of_universal_vanishing
  let R := Fin 3 ⊕ Fin (b + 2)
  have hD : integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero (b + 1) D) = D := decode_encode_of_lt_two_pow (by have := Nat.two_pow_pos b; omega)
  rcases f with s | ⟨j, γ, l⟩
  · refine ⟨0, fun x => s fun t => x (.inl t), fun _ => valuation_nat_cast_eq_one_of_ne_zero (b + 1) D, ?_,
      fun k => joint_weight_filtration_ternary (ι := R ⊕ Unit) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr ())) (depends_on_one_coordinate.const 0) (depends_on_one_coordinate.const 0)
        fun o _ _ => o = valuation_nat_cast_eq_one_of_ne_zero (b + 1) D k, fun _ => hD.trans_le h4, fun x => ?_⟩
    · refine joint_weight_filtration_congr (joint_weight_filtration.val (depends_on_one_coordinate.exists_complex_lattice_realization (.inl 0)) (depends_on_one_coordinate.exists_complex_lattice_realization (.inl 1)) (depends_on_one_coordinate.exists_complex_lattice_realization (.inl 2))
        fun p q o => (s ![p, q, o] : DifferentialHeightData)) fun x => ?_
      exact congrArg (fun v => (s v : DifferentialHeightData)) (funext fun t => by fin_cases t <;> rfl)
    · simp only [padic_presentation_condition.ev, Sum.elim_inl, hD, sub_self, Finsupp.single_zero]
      generalize s _ = σ
      cases σ
      exacts [by simp, by simp [AddMonoidAlgebra.single_neg, AddMonoidAlgebra.one_def], rfl]
  · let sg : F → F → F → SignType := fun g p q =>
      if γ g = 1 then (if l 0 p = 0 then 0 else if l 1 q = 0 then 1 else -1) else 1
    let num : (R → F) → Fin b → F := fun x k => l k.succ.succ (x (.inr k.succ.succ))
    refine ⟨j, fun x => sg (x (.inl 0)) (x (.inr 0)) (x (.inr 1)),
      fun x k => if γ (x (.inl 0)) = 1 then generic_point_degree_comparison (b + 1) (num x) k else valuation_nat_cast_eq_one_of_ne_zero (b + 1) D k,
      joint_weight_filtration.val (depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.exists_complex_lattice_realization _) fun g p q => (sg g p q : DifferentialHeightData),
      fun k => joint_weight_filtration_ternary (ι := R ⊕ Unit) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr ())) (depends_on_one_coordinate.exists_complex_lattice_realization (.inl (.inl 0)))
        (depends_on_one_coordinate_comparison (a := fun x => num fun t => x (.inl t)) (fun i => (depends_on_one_coordinate.exists_complex_lattice_realization _).map (l i.succ.succ)) k)
        fun o g p => o = if γ g = 1 then p else valuation_nat_cast_eq_one_of_ne_zero (b + 1) D k, fun x => ?_, fun x => ?_⟩
    · by_cases hg : γ (x (.inl 0)) = 1 <;> simp only [hg, ite_true, ite_false]
      exacts [(coordinate_norm_invariant b.le_succ _).trans_le (binary_encoding_lt_two_pow _).le, hD.trans_le h4]
    · by_cases hg : γ (x (.inl 0)) = 1 <;> simp only [padic_presentation_condition.ev, Sum.elim_inr, sg, hg, ite_true, ite_false]
      · rw [show (fun k => generic_point_degree_comparison (b + 1) (num x) k) = generic_point_degree_comparison (b + 1) (num x) from rfl, coordinate_norm_invariant b.le_succ]; rfl
      · rw [show (fun k => valuation_nat_cast_eq_one_of_ne_zero (b + 1) D k) = valuation_nat_cast_eq_one_of_ne_zero (b + 1) D from rfl, hD, sub_self, Finsupp.single_zero]; rfl

theorem binary_height_recursion_bound {T s α r b D w h₀ : ℕ} {H : ℕ → ℕ} {ι I : Type} {Φ : I → (modular_matrix_space T → ι → F) → DifferentialHeightData} (hr : 1 ≤ r)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (h1 : H (r - 1) = H 0) (h2 : ∀ j, H j < 2 ^ w) (h3 : (s + 1) * 2 ^ (b + T) + D < 2 ^ w)
    (h4 : D ≤ 2 ^ b) (h : @differential_height_family_condition (Val.differential_bound_of_chart_power r b D) _ _ _ s α Φ) :
    ∃ Ψ : I → (modular_matrix_space T → ι → F) → ℤ, @differential_height_family_condition Val.aeval_zero_of_universal_vanishing _ _ _
      (10 ^ 5 * (s * (b + 1) + r * (T + r + 1) * (w + r + 1) + h₀)) (α + T) (fun i x => (Ψ i x : DifferentialHeightData)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * local_derivation_defect_le H r (tripotent_period_estimate (Finsupp.single 0 (H 0)) * Φ i x) := by
  let _ := Val.aeval_zero_of_universal_vanishing
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  choose j sg nb c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation using exists_differential_height_family (r := r) h4
  have hw : 0 < w := Nat.pos_of_ne_zero fun e => by have := h2 0; rw [e, h0] at this; omega
  have hm : 2 ^ T * (s * 2 ^ b) < 2 ^ w := by
    refine lt_of_le_of_lt ?_ h3
    rw [pow_add]; nlinarith [Nat.zero_le (2 ^ b * 2 ^ T)]
  obtain ⟨Ψ, shifted_commutator_sandwich_eq_zero, mul_106⟩ := prime_transform_condition.signed_neighbor_height_estimate (r := r) (V := Val.differential_bound_of_chart_power (r + 1) b D) h1 h0 hw hm h4 ⟨j, sg, nb, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ integer_ring_criterion_of_saturation h
  refine ⟨Ψ, shifted_commutator_sandwich_eq_zero.mono ?_ le_rfl fun _ _ => rfl, mul_106⟩
  have a1 : s * (b + 1 + 1) ≤ 3 * (s * (b + 1)) := by
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have a2 : (r + 1) * (T + r + 5) * (w + 1) ≤ 3 * ((r + 1) * (T + (r + 1) + 1) * (w + (r + 1) + 1)) := by
    rw [← mul_assoc, mul_left_comm]
    gcongr <;> omega
  omega

end
end Ari_102.PolynomialEliminationData
