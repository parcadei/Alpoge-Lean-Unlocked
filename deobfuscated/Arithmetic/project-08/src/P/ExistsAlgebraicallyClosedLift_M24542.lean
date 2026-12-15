module

public import P.NumberFieldExtensionHypothesis_M04836

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep
open MvPolynomial Module
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field
open Fintype (card)

namespace IntermediateFieldPolynomials_3

variable {ι K : Type} [Field K] [CharZero K]

def exists_algebraically_closed_lift (w : ι → K) (l : ι) : gen w :=
  ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem algebra_map_comp_generator_lift (w : ι → K) : algebraMap (gen w) K ∘ exists_algebraically_closed_lift w = w := rfl

theorem gen_lift_eq_top (w : ι → K) : gen (exists_algebraically_closed_lift w) = ⊤ := by
  apply IntermediateField.map_injective (gen w).val
  rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  rfl

theorem fg_top_of_polynomial_reconstruction [Fintype ι] (w : ι → K) : (⊤ : IntermediateField ℚ (gen w)).FG := by
  classical
  refine ⟨Finset.univ.image (exists_algebraically_closed_lift w), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact gen_lift_eq_top w

omit [CharZero K] in
theorem map_aeval_int {L : Type} [Field L] (f : L →+* K) (x : ι → L) (p : MvPolynomial ι ℤ) :
    f (aeval x p) = aeval (f ∘ x) p := by
  rw [MvPolynomial.map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

end IntermediateFieldPolynomials_3

open IntermediateFieldPolynomials_3 in
theorem number_field_base_change_condition_holds : number_field_base_change_condition := by
  intro hTU h_loc_17789 σ ν K _ _ _ _ _ _ ρ x' v' ht' hind
  have hzero' := ht'.1
  have hdet' := ht'.2.1
  set ι : gen x' →+* K := algebraMap (gen x') K
  have hinj : Function.Injective ι := ι.injective
  set x₀ := exists_algebraically_closed_lift x'
  have hcomp : ι ∘ x₀ = x' := algebra_map_comp_generator_lift x'
  have exi_115 : ∀ p : MvPolynomial (σ ⊕ ν) ℤ, ι (aeval x₀ p) = aeval x' p := fun p => by
    rw [map_aeval_int, hcomp]
  have house_zero_2 : ∀ i, aeval x₀ (ρ i) = 0 := fun i => hinj (by rw [exi_115, hzero', map_zero])
  have dif_105 : (Matrix.of fun i j => aeval x₀ (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h
    apply hdet'
    have := congrArg ι h
    rw [RingHom.map_det, map_zero] at this
    rw [← this]
    congr 1
    ext i j
    simp [exi_115]
  have h_loc_21084 : AlgebraicIndependent ℚ (x₀ ∘ .inl) :=
    AlgebraicIndependent.of_comp (gen x').val (by exact hind)
  obtain ⟨aev_100, has_deriv_at_radial_eval⟩ := h_loc_17789 σ ν (gen x') ρ x₀ (gen_lift_eq_top x') house_zero_2 dif_105 h_loc_21084
  have wed_100 : (fun s l => ι (aev_100 s (x₀ l))) = v' := by
    refine hTU σ ν K ρ x' _ v' ?_ ht'
    · obtain ⟨-, -, hδ, hsum⟩ := has_deriv_at_radial_eval
      refine ⟨hzero', hdet', fun s t => ?_, fun s i => ?_⟩
      · have h := hδ s t
        simp only at h ⊢
        rw [h]
        split_ifs <;> simp
      · have := congrArg ι (hsum s i)
        rw [map_zero, map_sum] at this
        rw [← this]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, exi_115]
  refine ⟨gen x', inferInstance, inferInstance, ι, aev_100.reindex (Fintype.equivFin σ), x₀,
    (Fintype.equivFin σ).symm, fg_top_of_polynomial_reconstruction x', hcomp, fun I => ?_⟩
  rw [der_108, RingHom.map_det, coordinate_minor, ← Matrix.det_submatrix_equiv_self (Fintype.equivFin σ).symm]
  congr 1
  ext a i
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Basis.reindex_apply, Function.comp_apply, map_div₀]
  rw [← wed_100]
  rfl

end w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep
