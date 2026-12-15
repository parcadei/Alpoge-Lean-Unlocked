import P.ScaleDominates_M61470
import P.FinrankAdjoinLeCardOfGaloisLabels_M86264
import P.AlgebraicRelationOfCofiniteSpecializat_M81389
set_option autoImplicit false

namespace UniformPoints_1.FieldArithmetic_1.C
open UniformPoints_1.C
theorem uniform_points_of_coefficient_bounds (uniform_points_of_polynomial_bounds : UniformPoints_1.C.intermediate_field_valuation_condition_43) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) : UniformPoints_1.C.bounded_complex_family_false_of_true := by
  intro n B h k K _ _ _ _ fg σ _ _ z D exists_valuation_comparison_family _ μ l projective_realization_bound _ cd p group_action_of_lie_data lw
  obtain ⟨F, _, _, _, _, _, _, f1, f2, ge, tb, bounded_complexity_of_uniform_implication⟩ := algebraic_relation_of_cofinite_specializations DynamicalSetting_1.base_field projective_realization_bound fg (GT.AdjoinTower.fg_of_le le_top fg)
  obtain ⟨D', h_loc_15331, -⟩ := (exists_homogeneous_of_bounded_polynomial F K f2 σ z ((tb _ z).1 exists_valuation_comparison_family.tb)).1
  obtain ⟨c, c0, hc⟩ := (uniform_points_of_polynomial_bounds k K fg σ z D exists_valuation_comparison_family).2.2 F σ z D' h_loc_15331
  have e : ∀ m g, g * c ^ m ∈ valuation_filtration_piece D' μ m ↔ g ∈ valuation_filtration_piece D μ m := fun m g => (((uniform_points_of_polynomial_bounds F K f2 σ z D' h_loc_15331).1 μ m).1 _).trans (Iff.trans (forall_congr' fun O =>
    (imp_congr_left (bounded_complexity_of_uniform_implication O).symm).trans (imp_congr_right fun d => forall₂_congr fun π _ => by
      rw [mul_right_comm]
      exact hc O ((bounded_complexity_of_uniform_implication O).1 d) _ _ _)) (((uniform_points_of_polynomial_bounds k K fg σ z D exists_valuation_comparison_family).1 μ m).1 g).symm)
  have w : ∀ m, Lw D' μ m ↔ Lw D μ m := fun m => and_congr_right fun _ => ⟨fun ⟨y, g, a, b, d⟩ => ⟨y, g / c ^ m, (tb _ y).2 a, div_ne_zero b (pow_ne_zero _ c0), fun x u => (e m _).1 (by
    rw [mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero _ c0)]
    exact d x u)⟩, fun ⟨y, g, a, b, d⟩ => ⟨y, g * c ^ m, (tb _ y).1 a, mul_ne_zero b (pow_ne_zero _ c0), fun x u => by
      rw [mul_right_comm]
      exact (e m _).2 (d x u)⟩⟩
  exact (h F K f2 σ z D' h_loc_15331 μ l f1 (fun _ => ge) cd p (group_action_of_lie_data.imp fun _ t O d => t O ((bounded_complexity_of_uniform_implication O).2 d)) ((w l).2 lw)).imp fun m a => ⟨a.1, (w m).1 a.2⟩
end UniformPoints_1.FieldArithmetic_1.C
