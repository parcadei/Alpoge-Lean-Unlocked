import P.DifferentiableThetaValue_M12865
import P.ProjectiveTorusDependence_M09820
import P.Core_M04962

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix w_arith.AbelianHeights_1 MvPolynomial

theorem polynomial_coordinate_criterion_3 : level_two_theta_cone_by_homogeneous_equations := fun g => ⟨polynomial_level_bound g 2, by
  unfold polynomial_level_bound
  positivity, fun _ h _ _ => exists_smul_theta_value h two_ne_zero even_two⟩

theorem exists_double_period_of_theta_data_equivalent : exists_double_period_translation_1 := by
  rintro g τ z z' h ⟨κ, -, e⟩
  obtain ⟨P, hP⟩ := Adj_101.exists_continuous_linear_equiv_uniformization h
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨a', rfl⟩ := P.surjective z'
  obtain ⟨d, -, hd⟩ := normalized_point_identity (M := 2) h a
  obtain ⟨d', d₀, hd'⟩ := normalized_point_identity (M := 2) h a'
  obtain ⟨l, hl⟩ := lattice_embedding_smul h two_ne_zero even_two (a := a') (a' := a) (c := κ * d / d') (funext fun b => by
    have := congrFun e b
    simp only [theta_coordinates, hP, hd, hd', Pi.smul_apply, smul_eq_mul] at this ⊢
    refine mul_left_cancel₀ (a := d' * complex_relation_coefficient b) (mul_ne_zero d₀ (ex_ne_zero_2 _)) (this.trans ?_)
    field_simp)
  refine ⟨l.1, l.2, ?_⟩
  rw [eq_add_of_sub_eq' hl, map_add, hP, scale_estimate_real_smul]
  rfl

end NumberFieldEmbeddings_1
