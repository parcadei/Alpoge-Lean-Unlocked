module
public import P.GaloisCoordinateApply_M07334
public import P.TraceBoundObservableOfProjection_M48425
public import P.ThetaResidueMeasureData_M54921
public import P.EventualResidueModelMove_M10682

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1.FieldIntegration_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ : ℝ}
  (T : w.PrimeIndexedIdealData ω Y ζ)

theorem integral_pair_shear_identity (β : L ≃ₐ[ℚ] L) {H' : ℕ} {G : Subgroup residue_coordinate_space} {Hn : ℕ} {t₀ lam σ : ℝ}
    (D : SeparatedUnimodularFamily w Hn t₀ lam σ) (y : Fin D.k → (Bool × (w.D → Fin H')) × G)
    (h_ne_zero_105 : ∀ i, D.exists_factorial_unit_threshold_of_std i = !![1, -T.prime_ideal_extension_step (w.encode_integral_pair β (y i).1); 0, 1]) {P : Nat.Primes} {n : ℕ} (hIn : w.GeneratedFunctionAlgebra ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {N'' : Finset (ZMod P)}
    (hoff : ∀ b : Bool × (w.D → Fin H'), ((T.height_estimate_of_quartic_duplication P n (w.encode_integral_pair β b) : ℤ) : ZMod P) ∉ N'') :
    D.Num_100 P ↔ projective_tuple_condition (GeneralPosition_1.residue_projective_point (P : ℕ) (T.height_estimate_of_quartic_duplication P n ∘ w.encode_integral_pair β) G) (GeneralPosition_1.padic_residue_locus (P : ℕ) N'') y := by
  classical
  have hSp : P ∈ w.GermExpressionBound := hIn hP
  have hι : ∀ x, w.reduce_to_prime_closure P x = w.ι P hSp x := fun x => by simp [FlatUltrafilterModel.reduce_to_prime_closure, hSp]
  set κ : prime_field_alg_closure P := (((T.exists_integral_lift_of_integer P n).val : ℕ) : prime_field_alg_closure P) with hκ
  have h_loc_8506 : κ ≠ 0 := by
    obtain ⟨u, hu⟩ := (T.integral_lift_mul_prime hIn hP hn).1
    have hcop : Nat.Coprime (T.exists_integral_lift_of_integer P n).val ((P : ℕ) ^ (n + 1)) := by
      rw [← hu]; exact ZMod.val_coe_unit_coprime u
    have hcp : Nat.Coprime (T.exists_integral_lift_of_integer P n).val (P : ℕ) :=
      Nat.Coprime.coprime_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) hcop
    rw [hκ, Ne, CharP.cast_eq_zero_iff (prime_field_alg_closure P) (P : ℕ)]
    intro hd
    exact P.2.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcp.symm hd)
  let f : Fin D.k → ZMod (P : ℕ) := fun i => ((T.height_estimate_of_quartic_duplication P n (w.encode_integral_pair β (y i).1) : ℤ) : ZMod (P : ℕ))
  let e : ZMod (P : ℕ) → OnePoint (prime_field_alg_closure P) := fun c =>
    ((κ * algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P) c : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))
  have he : Function.Injective e := fun a b h =>
    (algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P)).injective (mul_right_injective₀ h_loc_8506 (OnePoint.coe_injective h))
  have ind_103 : D.prime_ideal_extension_step P = e ∘ f := by
    funext i
    simp only [SeparatedUnimodularFamily.prime_ideal_extension_step, h_ne_zero_105 i, Function.comp_apply, e, f]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, hι, map_one, map_neg, one_ne_zero,
      if_false, div_one, neg_neg, T.quartic_height_cast_product hIn hP hn, map_intCast]
    rfl
  let r : ZMod (P : ℕ) → OnePoint (padic_matrix_set_transform (P : ℕ)) := fun c => exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform (P : ℕ)) (P : ℕ) (c : OnePoint (ZMod (P : ℕ)))
  have hr : Function.Injective r := fun a b h => OnePoint.coe_injective ((exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform (P : ℕ)) (P : ℕ)).injective h)
  have hd : GeneralPosition_1.residue_projective_point (P : ℕ) (T.height_estimate_of_quartic_duplication P n ∘ w.encode_integral_pair β) G ∘ y = r ∘ f := rfl
  unfold SeparatedUnimodularFamily.Num_100 projective_tuple_condition
  rw [ind_103, hd]
  refine and_congr ((he.of_comp_iff f).trans (hr.of_comp_iff f).symm) (forall_congr' fun i => ?_)
  have h0 : ((0 : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) = e 0 := by simp [e]
  rw [h0, Function.comp_apply, he.ne_iff]
  show f i ≠ 0 ↔ r (f i) ∈ GeneralPosition_1.padic_residue_locus (P : ℕ) N''
  constructor
  · intro h
    exact ⟨f i, rfl, hoff _, h⟩
  · rintro ⟨c, hc, -, hc0⟩ h
    exact hc0 ((hr hc).symm.trans h)

end com_125.Field.Quantitative_1.FieldIntegration_1
