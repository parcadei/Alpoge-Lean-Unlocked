import P.ReflectedPolynomialDerivationBound_M68923

noncomputable section

namespace w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

open Height

namespace log_height_le_empty_tangent_height

theorem augmented_minor_scale_columns {F τ : Type} [Field F] (Λ : Set τ) (z : τ → F) (y : Fin 0 → τ → F) (l : τ) :
    jacobian_minor Λ z (Fin.cons z y) (fun _ => l) (fun _ => l) = z l := by
  classical
  unfold jacobian_minor
  erw [Matrix.det_fin_one]
  by_cases h : z l = 0 <;> simp [h]

end log_height_le_empty_tangent_height

theorem log_height_le_tangent_height_empty : log_height_le_empty_tangent_height := by
  intro F τ _ _ _ Λ z y
  unfold number_field_family_height_1
  have hz : z = (fun p : (Fin (0 + 1) → τ) × (Fin (0 + 1) → τ) => jacobian_minor Λ z (Fin.cons z y) p.1 p.2) ∘
      fun l => ((fun _ => l), (fun _ => l)) := by
    funext l
    exact (log_height_le_empty_tangent_height.augmented_minor_scale_columns Λ z y l).symm
  conv_lhs => rw [hz]
  exact logHeight_comp_le _ _

end w_arith.witt_homogeneous_certificate.polynomial_height_condition_1
