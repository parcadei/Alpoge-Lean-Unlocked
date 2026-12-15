import P.ExistsChartForParameterFiber_M53953
import P.ResidueCongrMul_M67842

noncomputable section

namespace w_arith.ExtensionMatrices
namespace subfield_condition

open MvPolynomial Matrix w_arith.V w_arith.V.EffectiveForm_1 w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep

theorem projective_point_field_condition_mono_1 {ι F τ : Type} [Fintype ι] [Field F] [NumberField F] {Λ Λ' : ℝ} {x : ι → F} {u : τ → ι → F}
    (h : projective_point_field_condition Λ x u) (hΛ : Λ ≤ Λ') : projective_point_field_condition Λ' x u :=
  ⟨fun v a l => (h.1 v a l).trans (Real.exp_le_exp.2 hΛ), h.2⟩

theorem coordinate_pair_condition_antitone {ι F : Type} [Fintype ι] [Field F] {g g' : ℕ} {x u : ι → F} (h : augmented_coordinate_pair_condition g' x u)
    (hg : g ≤ g') : augmented_coordinate_pair_condition g x u :=
  fun p hp hx => h p (EffectiveHeightBounds.Moc_101.height_discriminant_specialization_criterion.polynomial_bounded_mono_2 hg hp) hx

theorem directional_derivative_linear_combination {ι τ F : Type} [Fintype ι] [Fintype τ] [Field F] (x : ι → F) (c : τ → F) (v : τ → ι → F)
    (p : MvPolynomial ι ℤ) : differentiable_on_fderiv_apply x (fun l => ∑ b, c b * v b l) p = ∑ b, c b * differentiable_on_fderiv_apply x (v b) p := by
  unfold differentiable_on_fderiv_apply
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring

theorem coordinate_pair_condition_linear_combination {ι τ F : Type} [Fintype ι] [Fintype τ] [Field F] {g : ℕ} {x : ι → F} (c : τ → F)
    {v : τ → ι → F} (h : ∀ b, augmented_coordinate_pair_condition g x (v b)) : augmented_coordinate_pair_condition g x fun l => ∑ b, c b * v b l :=
  fun p hp hx => by
    rw [directional_derivative_linear_combination]
    exact Finset.sum_eq_zero fun b _ => by rw [h b p hp hx, mul_zero]

theorem polynomial_condition_of_equivariant_combinations {ι τ σ F : Type} [Fintype ι] [Fintype σ] [Field F] {x : ι → F} {v : σ → ι → F}
    (M : τ → σ → ℚ) (wed_100 : ∀ (φ : F →+* F) l l', φ (x l) = x l' → ∀ b, φ (v b l) = v b l') :
    homogeneous_point_condition x fun a l => ∑ b, (M a b : F) * v b l := by
  intro φ l l' h a
  simp only [map_sum, map_mul, map_ratCast, wed_100 φ l l' h]


end subfield_condition
end w_arith.ExtensionMatrices
