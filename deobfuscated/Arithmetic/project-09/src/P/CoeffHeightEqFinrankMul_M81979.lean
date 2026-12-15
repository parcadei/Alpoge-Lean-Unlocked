import P.Value_M35703
import P.MulHeightAlgebraMapEqPowFinrank_M41668

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.number_field_polynomial_height_condition_3
open NumberField MvPolynomial

variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

theorem coeff_height_eq_finrank_mul {ι τ : Type} [Finite ι] (f : ι → MvPolynomial τ k) :
    witt_homogeneous_certificate.coeffHeight_1 (fun i => map (algebraMap k F) (f i)) =
      Module.finrank k F * witt_homogeneous_certificate.coeffHeight_1 f := by
  have hinj : Function.Injective (algebraMap k F) := (algebraMap k F).injective
  let e : (Σ i, (map (algebraMap k F) (f i)).support) ≃ Σ i, (f i).support :=
    Equiv.sigmaCongrRight fun i =>
      Equiv.subtypeEquivRight fun m => by rw [support_map_of_injective _ hinj]
  have h : (fun p : Σ i, (map (algebraMap k F) (f i)).support =>
      (map (algebraMap k F) (f p.1)).coeff p.2) =
      (fun p : Σ i, (f i).support => algebraMap k F ((f p.1).coeff p.2)) ∘ e := by
    ext ⟨i, m⟩
    simp only [Function.comp_apply, coeff_map]
    rfl
  rw [witt_homogeneous_certificate.coeffHeight_1, witt_homogeneous_certificate.coeffHeight_1, h, Height.logHeight_comp_equiv, log_height_base_change_1]

end w_arith.NumberFieldProjectiveHeights.number_field_polynomial_height_condition_3
