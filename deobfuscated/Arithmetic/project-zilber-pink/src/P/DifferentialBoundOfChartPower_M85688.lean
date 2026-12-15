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
    @differential_height_family_condition (Val.differential_bound_of_chart_power r b D) _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ :=
  differential_height_family_condition.finite_family_transfer (W := Val.differential_bound_of_chart_power r b D) (V := V) (K := Fin (b + 2))
    (dec := @Val.φ (Val.differential_bound_of_chart_power (r + 1) b D) (0 : Fin (r + 1))) (enc := signed_integer_vector b D)
    ⟨fun t => ⟨⟨V.var t, (hV t).2.1⟩, Function.Embedding.refl _, rfl, fun _ => rfl⟩,
      fun t v => shifted_coordinate_norm_identity h2 ((hV t).2.2 v)⟩ h1 (by simp) h

private lemma exists_differential_height_family {r b D : ℕ} (h4 : D ≤ 2 ^ b) (f : @padic_presentation_condition (Val.differential_bound_of_chart_power (r + 1) b D)) :
    ∃ (j : Fin (r + 1)) (sg : (Fin 3 ⊕ Fin (b + 2) → F) → SignType) (nb : (Fin 3 ⊕ Fin (b + 2) → F) → Fin (b + 1) → F),
      differential_data_joint_weight_filtration 1 (fun x => (sg x : DifferentialHeightData)) ∧
      (∀ k, differential_data_joint_weight_filtration 1 fun x : (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit → F => algebraic_independent_of_adjoin_eq_top (x (.inr ()) = nb (fun t => x (.inl t)) k)) ∧
      (∀ x, integral_field_realization_norm_of_coords (nb x) ≤ 2 ^ b) ∧ ∀ x, @padic_presentation_condition.ev (Val.differential_bound_of_chart_power (r + 1) b D) f x =
        AddMonoidAlgebra.single (Finsupp.single (j : ℕ) ((integral_field_realization_norm_of_coords (nb x) : ℤ) - D)) (sg x : ℤ) := by
  have wed_100 : integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero (b + 1) D) = D := decode_encode_of_lt_two_pow (by have := Nat.one_le_two_pow (n := b); rw [pow_succ]; omega)
  have hc : ∀ c : SignType, (c : DifferentialHeightData) = AddMonoidAlgebra.single 0 (c : ℤ) := by
    intro c; cases c <;> simp [AddMonoidAlgebra.one_def]
  rcases f with s | ⟨t, gt, lits⟩
  · refine ⟨0, fun x => s fun t => x (.inl t), fun _ => valuation_nat_cast_eq_one_of_ne_zero (b + 1) D, ?_, fun k => ?_,
      fun _ => (le_of_eq wed_100).trans h4, fun x => ?_⟩
    · exact joint_weight_filtration_congr (V₀ := Val.aeval_zero_of_universal_vanishing) (joint_weight_filtration.val (V₀ := Val.aeval_zero_of_universal_vanishing) (ι := Fin 3 ⊕ Fin (b + 2)) (depends_on_one_coordinate.exists_complex_lattice_realization (.inl 0))
        (depends_on_one_coordinate.exists_complex_lattice_realization (.inl 1)) (depends_on_one_coordinate.exists_complex_lattice_realization (.inl 2)) fun a b c => ((s ![a, b, c] : SignType) : DifferentialHeightData)) fun x =>
          congrArg (fun v => ((s v : SignType) : DifferentialHeightData)) (funext fun i => by fin_cases i <;> rfl)
    · exact joint_weight_filtration_ternary (V₀ := Val.aeval_zero_of_universal_vanishing) (ι := (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr ()))
        (depends_on_one_coordinate.exists_complex_lattice_realization (.inr ())) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr ())) fun a _ _ => a = valuation_nat_cast_eq_one_of_ne_zero (b + 1) D k
    · show ((s _ : SignType) : DifferentialHeightData) = _
      rw [wed_100, sub_self, Finsupp.single_zero, hc]
  · let ring_condition_6 : F → F → F → SignType := fun a c d =>
      if gt a = 1 then (if lits 0 c = 0 then 0 else if lits 1 d = 0 then 1 else -1) else 1
    let bits : (Fin 3 ⊕ Fin (b + 2) → F) → Fin b → F := fun y i => lits i.succ.succ (y (.inr i.succ.succ))
    refine ⟨t, fun y => ring_condition_6 (y (.inl 0)) (y (.inr 0)) (y (.inr 1)),
      fun y k => if gt (y (.inl 0)) = 1 then generic_point_degree_comparison (b + 1) (bits y) k else valuation_nat_cast_eq_one_of_ne_zero (b + 1) D k, ?_, fun k => ?_,
      fun y => ?_, fun y => ?_⟩
    · exact joint_weight_filtration.val (V₀ := Val.aeval_zero_of_universal_vanishing) (ι := Fin 3 ⊕ Fin (b + 2)) (depends_on_one_coordinate.exists_complex_lattice_realization (.inl 0)) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr 0))
        (depends_on_one_coordinate.exists_complex_lattice_realization (.inr 1)) fun a c d => ((ring_condition_6 a c d : SignType) : DifferentialHeightData)
    · exact joint_weight_filtration_ternary (V₀ := Val.aeval_zero_of_universal_vanishing) (ι := (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr ()))
        (depends_on_one_coordinate.exists_complex_lattice_realization (.inl (.inl 0)))
        (@depends_on_one_coordinate_comparison Val.aeval_zero_of_universal_vanishing _ _ _ _ (fun x i => bits (fun t => x (.inl t)) i)
          (fun i => (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inl (Sum.inr i.succ.succ))).map (lits i.succ.succ)) k)
        fun a g c => a = if gt g = 1 then c else valuation_nat_cast_eq_one_of_ne_zero (b + 1) D k
    · by_cases hg : gt (y (.inl 0)) = 1
      · simp only [hg, ite_true]
        rw [@coordinate_norm_invariant Val.aeval_zero_of_universal_vanishing _ _ (by omega)]
        exact (binary_encoding_lt_two_pow _).le
      · simp only [hg, ite_false]
        exact (le_of_eq wed_100).trans h4
    · by_cases hg : gt (y (.inl 0)) = 1
      · simp only [hg, ite_true]
        rw [@coordinate_norm_invariant Val.aeval_zero_of_universal_vanishing _ _ (by omega)]
        simp only [padic_presentation_condition.ev, Sum.elim_inr, hg, ite_true, mono, ring_condition_6]
        rfl
      · simp only [hg, ite_false]
        rw [wed_100, sub_self, Finsupp.single_zero]
        simp only [padic_presentation_condition.ev, Sum.elim_inr, hg, ite_false, ring_condition_6]
        simp [AddMonoidAlgebra.one_def]

theorem binary_height_recursion_bound {T s α r b D w h₀ : ℕ} {H : ℕ → ℕ} {ι I : Type} {Φ : I → (modular_matrix_space T → ι → F) → DifferentialHeightData} (hr : 1 ≤ r)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (h1 : H (r - 1) = H 0) (h2 : ∀ j, H j < 2 ^ w) (h3 : (s + 1) * 2 ^ (b + T) + D < 2 ^ w)
    (h4 : D ≤ 2 ^ b) (h : @differential_height_family_condition (Val.differential_bound_of_chart_power r b D) _ _ _ s α Φ) :
    ∃ Ψ : I → (modular_matrix_space T → ι → F) → ℤ, @differential_height_family_condition Val.aeval_zero_of_universal_vanishing _ _ _
      (10 ^ 5 * (s * (b + 1) + r * (T + r + 1) * (w + r + 1) + h₀)) (α + T) (fun i x => (Ψ i x : DifferentialHeightData)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * local_derivation_defect_le H r (tripotent_period_estimate (Finsupp.single 0 (H 0)) * Φ i x) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1
  choose j sg nb hsg hnb hle exi_115 using fun f => exists_differential_height_family (r := r) h4 f
  let K : prime_transform_condition.SignedNeighborSystem (@padic_presentation_condition (Val.differential_bound_of_chart_power (r + 1) b D)) (@ConjugateIntegralOrder (Val.differential_bound_of_chart_power (r + 1) b D)) (r + 1) (b + 1) (2 ^ b) :=
    ⟨j, sg, nb, hsg, hnb, hle⟩
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · have := h2 0; simp at this; omega
    · exact hw
  have hm : 2 ^ T * (s * 2 ^ b) < 2 ^ w := by
    have : 2 ^ T * (s * 2 ^ b) = s * 2 ^ (b + T) := by rw [pow_add]; ring
    rw [this]; nlinarith [Nat.one_le_two_pow (n := b + T)]
  obtain ⟨Ψ, hΨ, e⟩ := prime_transform_condition.signed_neighbor_height_estimate (V := Val.differential_bound_of_chart_power (r + 1) b D) (w := w) h1 h0 hw hm h4 K exi_115 h
  refine ⟨Ψ, differential_height_family_condition.mono (V := Val.aeval_zero_of_universal_vanishing) hΨ ?_ le_rfl fun _ _ => rfl, e⟩
  have e1 : s * (b + 1 + 1) ≤ 3 * (s * (b + 1)) := by nlinarith
  have e2 : (r + 1) * (T + r + 5) * (w + 1) ≤ 3 * ((r + 1) * (T + (r + 1) + 1) * (w + (r + 1) + 1)) := by
    have : T + r + 5 ≤ 3 * (T + (r + 1) + 1) := by omega
    calc (r + 1) * (T + r + 5) * (w + 1) ≤ (r + 1) * (3 * (T + (r + 1) + 1)) * (w + (r + 1) + 1) := by gcongr; omega
      _ = _ := by ring
  omega

end
end Ari_102.PolynomialEliminationData
