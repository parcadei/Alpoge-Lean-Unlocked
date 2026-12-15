module
public import P.ResidueEvaluationCondition_M28601
public import P.ExistsSpecializationEquations_M50107
public import P.Sized_M89556
public import P.EffectiveFormBoundMono_M38929

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion
open Polynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.PolynomialSpecialization_14

namespace PolynomialSupport_6

theorem eval_rename_matrix {γ ι S : Type} [CommRing S] {s : ℕ} (c : γ → S) (u : ι → S) (t : Fin s → S) (θ : S)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    eval_polynomial_mv_polynomial (Sum.elim c u) t θ (W.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom) =
      eval_polynomial_mv_polynomial c t θ W := by
  unfold eval_polynomial_mv_polynomial
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => by simp [eval_nested_mv_polynomial]) (fun i => ?_)
  cases i <;> simp [eval_nested_mv_polynomial]

theorem sized_of_height_bound {τ : Type} {b : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (h : height_polynomial_bound b F) :
    Sized_1 b b F := h

end PolynomialSupport_6

open PolynomialSupport_6 in
theorem multivariate_polynomial_condition_33 : polynomial_relation_of_degree_condition := by
  intro _ γ ι s b W D P hW h_le_6269 h_loc_20842 hPb
  classical
  set W' : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
    W.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom with h_arg_11844
  have hW' : W'.Monic := hW.map _
  have exists_weighted_homogeneous_monic_relation : W'.natDegree = W.natDegree := hW.natDegree_map _
  set F := (D * P) ^ W'.natDegree %ₘ W' with hF
  have h_loc_8608 : Sized_1 b b W' := by
    refine ⟨natDegree_map_le.trans h_le_6269.1, fun k => ?_⟩
    rw [coeff_map]
    have hinj : Function.Injective (Sum.map (Sum.inl : γ → γ ⊕ ι) (id : Fin s → Fin s)) :=
      Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩
    exact w_arith.quadratic_field_conjugate_height_bound.ExplicitInequalities_1.witt_homogeneous_certificate.smooth_frame_bounds.bounded_rename_of_le hinj (h_le_6269.2 k)
  have hsF : Sized_1 b ((b + 2) ^ 4) F := by
    have h1 := sized_mul (sized_of_height_bound h_loc_20842) (sized_of_height_bound hPb)
    have h2 := sized_pow h1 W'.natDegree
    have hd : W'.natDegree ≤ b := exists_weighted_homogeneous_monic_relation ▸ h_le_6269.1
    have h3 := monic_remainder_size_bound hW' h_loc_8608 h2
    refine sized_mono h3 le_rfl ?_
    have e1 : W'.natDegree * (b + b) ≤ b * (2 * b) := by nlinarith
    have e2 : W'.natDegree * (b + b + (b + 1) + (W'.natDegree + 1) * (b + b + 1)) ≤
        b * (3 * b + 1 + (b + 1) * (2 * b + 1)) := by
      apply Nat.mul_le_mul hd
      have : (W'.natDegree + 1) * (b + b + 1) ≤ (b + 1) * (2 * b + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have spe_100 : (b + 1) * (W'.natDegree * (b + b)) ≤ (b + 1) * (b * (2 * b)) := Nat.mul_le_mul_left _ e1
    calc _ ≤ b * (3 * b + 1 + (b + 1) * (2 * b + 1)) + (b + 1) * (b * (2 * b)) + (b * (2 * b) + 2) := by
          linarith
      _ ≤ (b + 2) ^ 4 := by
          ring_nf
          nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 4), Nat.zero_le (b ^ 2)]
  obtain ⟨κ, _, E, hE, hiff⟩ := arithmetic_system_condition.exists_specialization_equations F _ hsF.2
  refine ⟨κ, inferInstance, E, hE, fun S _ c u => ?_⟩
  rw [← hiff S (Sum.elim c u), hF, ← MatrixPolynomialImage.fiber_vanishing_iff_power_remainder (Sum.elim c u) hW']
  refine forall_congr' fun S' => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun t =>
    forall_congr' fun θ => ?_
  have hcomp : algebraMap S S' ∘ Sum.elim c u = Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u) := by
    funext x; cases x <;> rfl
  rw [hcomp, eval_rename_matrix]
  have hmul : eval_polynomial_mv_polynomial (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ (D * P) =
      eval_polynomial_mv_polynomial (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ D *
        eval_polynomial_mv_polynomial (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ P := by
    simp [eval_polynomial_mv_polynomial, eval₂_mul]
  rw [hmul]
  constructor
  · intro h h_ne_zero_699
    by_cases hD : eval_polynomial_mv_polynomial (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ D = 0
    · rw [hD, zero_mul]
    · rw [h h_ne_zero_699 hD, mul_zero]
  · intro h h_ne_zero_699 hD
    exact (mul_eq_zero.mp (h h_ne_zero_699)).resolve_left hD

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion
