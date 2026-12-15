module
public import P.WittCoordinateRelations_M53833
public import P.AffineModelOfProperFlat_M86639

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual
open scoped NNReal ENNReal

private def field_point_functor_1 : FieldPointFunctor base_field where
  P _ _ _ := .of PUnit
  map _ := 0
  pt _ := 0
  injective a b _ := AlgHom.ext fun c => (a.commutes c).trans (b.commutes c).symm
  map_pt _ _ := rfl
  add a _ h := ⟨a, rfl, h⟩
  neg := ⟨AlgHom.id _ _, rfl⟩

public theorem dedekind_order_ring_property : ring_condition_1 := by
  intro K₀ hB hS hP hI ⟨R, C, int_109⟩ K _ A m hm
  obtain h₀ | hg := Nat.eq_zero_or_pos A.dim
  · obtain ⟨ψ, hψ, local_orbit_comparison⟩ := number_field_descent_condition_1.exists_proper_flat_specialization (algebraMap K base_field) ((K₀.small K A).1 h₀).2 h₀
      (m.coeff : A.coordinate_field_of_two_families) (fun j => m.coord j) (by simpa using m.coeff_ne_zero)
    have r := number_field_descent_condition_1.affine_model_of_proper_flat K₀.dual_additive_lattice_condition K₀.dual_integral_subgroup_condition hψ m hm
    exact ⟨base_field, _, _, ψ, field_point_functor_1, hψ, local_orbit_comparison, ⟨r.1, r.2.1, fun _ _ _ a b c _ _ =>
      .inl (by rw [field_point_functor_1.injective c a rfl])⟩, fun _ _ _ _ _ => rfl⟩
  obtain ⟨_, τ, k, u, W, T, k₀, hτ, -, hu, -⟩ := int_109 0 K A
  obtain ⟨M₀, h_arg_6128, hω⟩ := K₀.torsion_coordinate_value
  have hM : 0 < 2 * k * M₀ A.dim := by have := h_arg_6128 A.dim; positivity
  have leibniz_defect_le_1 : Even (2 * k * M₀ A.dim) := (even_two.mul_right k).mul_right _
  obtain ⟨E, _, _, x, hx⟩ := K₀.dual_intermediate_polynomial_property _ _ hM τ leibniz_defect_le_1 hτ
  obtain ⟨φ₀, x₀, sp⟩ := hω _ _ hM τ leibniz_defect_le_1 hτ E x hx hg (dvd_mul_left _ _)
  obtain ⟨F, _, _, ψ, j, b⟩ := hB _ _ hM τ leibniz_defect_le_1 hτ E x hx K A _ k u hu ((dvd_mul_left k 2).mul_right _)
  obtain ⟨a⟩ := b.back
  have s := K₀.dual_field_algebra_property E F a j _ φ₀ x₀ sp
  have r := number_field_descent_condition_1.affine_model_of_proper_flat K₀.dual_additive_lattice_condition K₀.dual_integral_subgroup_condition b.closure m hm
  obtain ⟨c, hc⟩ := (s.2.2 _ _).1 r
  have sum := hS _ _ hM τ leibniz_defect_le_1 hτ E x hx K F A _ u ψ j hg b
  obtain ⟨G, hG⟩ := hP K F A _ ψ _ b.closure sum
  obtain ⟨⟨Φ, _, _, i₁, i₂, -, -, -, φ', x', p, -, -, -, -, h_exists_141⟩, -⟩ := sum
  obtain ⟨w⟩ : Nonempty (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (NumberField.RingOfIntegers K)
    exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (NumberField.RingOfIntegers.not_isField K)⟩⟩
  obtain ⟨t, -⟩ := (K₀.dual_extends_number_field_embedding K (algebraMap K base_field)).1 w
  exact ⟨F, _, _, ψ, G, b.closure, K₀.dual_polynomial_continuity_condition.1 E F a _ φ₀ x₀ _ _ c sp.2.1 hc, hI F G t _ _ _ Φ i₁ i₂ φ' x' r p h_exists_141, hG⟩

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
