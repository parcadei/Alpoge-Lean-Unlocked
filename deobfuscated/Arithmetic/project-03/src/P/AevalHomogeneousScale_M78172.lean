module
public import P.ThetaCoordinatePair_M33885

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

private theorem aeval_homogeneous_scale {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {P : MvPolynomial σ R} {e : ℕ} (hP : P.IsHomogeneous e) (t : S) (r : σ → S) :
    aeval (fun c => t * r c) P = t ^ e * aeval r P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ d.support, d i = e := by
    have := hP (mem_support_iff.mp hd)
    simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private theorem coe_aeval_evaluation_coordinate {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F)
    (P : MvPolynomial (Der_100 g M) L) :
    ((aeval (evaluation_coordinate hM ρ) P : evaluation_field hM ρ) : F) =
      aeval (fun c => ρ (X c) / ρ (X (standard_derivation_conditions hM))) P := by
  change (evaluation_field hM ρ).val (aeval (evaluation_coordinate hM ρ) P) = _
  rw [comp_aeval_apply]
  rfl

private theorem homogeneous_representation_identity {L : Type} [Field L] (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F)
    (h0 : ρ (X (standard_derivation_conditions hM)) ≠ 0) {P : MvPolynomial (Der_100 g M) L} {e : ℕ}
    (hP : P.IsHomogeneous e) :
    ρ P = ρ (X (standard_derivation_conditions hM)) ^ e *
      ((aeval (evaluation_coordinate hM ρ) P : evaluation_field hM ρ) : F) := by
  rw [coe_aeval_evaluation_coordinate, ← aeval_homogeneous_scale hP]
  simp_rw [mul_div_cancel₀ _ h0]
  exact DFunLike.congr_fun (aeval_unique ρ) P

private theorem evaluation_field_scalar_extension {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) :
    IntermediateField.adjoin L (Set.range (evaluation_coordinate hM ρ)) = ⊤ := by
  apply IntermediateField.map_injective (evaluation_field hM ρ).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val,
    ← Set.range_comp]
  rfl

theorem number_field_extension_of_algebraic_extension : number_field_hypothesis_1 := by
  intro hTop g M hM L _ y F _ _ ρ b A B e x hA hB h_le_5125 h_loc_19218 hyb h0 hx
  classical
  have h_loc_4851 := homogeneous_representation_identity hM ρ h0 hA
  have hBe := homogeneous_representation_identity hM ρ h0 hB
  have ha : (aeval (evaluation_coordinate hM ρ) A : evaluation_field hM ρ) ≠ 0 := by
    intro h
    apply h_le_5125
    rw [h_loc_4851, h, IntermediateField.coe_zero, mul_zero]
  have hb : (aeval (evaluation_coordinate hM ρ) B : evaluation_field hM ρ) ≠ 0 := by
    intro h
    apply h_loc_19218
    rw [hBe, h, IntermediateField.coe_zero, mul_zero]
  have hy : algebraMap L (evaluation_field hM ρ) (y b ^ 2) ≠ 0 :=
    (map_ne_zero _).mpr (pow_ne_zero 2 hyb)
  have hS : IntermediateField.adjoin L
      ((Finset.univ.image (evaluation_coordinate hM ρ) : Finset (evaluation_field hM ρ)) :
        Set (evaluation_field hM ρ)) = ⊤ := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact evaluation_field_scalar_extension hM ρ
  obtain ⟨m, h_loc_18213, hcoeff⟩ := hTop L (evaluation_field hM ρ) g _ hS x
    (aeval (evaluation_coordinate hM ρ) B /
      (aeval (evaluation_coordinate hM ρ) A * algebraMap L (evaluation_field hM ρ) (y b ^ 2)))
    hx (div_ne_zero hb (mul_ne_zero ha hy))
  refine ⟨m, h_loc_18213, ?_⟩
  have hcoe : ((algebraMap L (evaluation_field hM ρ) (y b ^ 2) : evaluation_field hM ρ) : F) =
      algebraMap L F (y b ^ 2) := rfl
  rw [hcoeff, h_loc_4851, hBe, IntermediateField.coe_div, IntermediateField.coe_mul, hcoe, mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero e h0)]

end w_arith.AbelianHeights_1
