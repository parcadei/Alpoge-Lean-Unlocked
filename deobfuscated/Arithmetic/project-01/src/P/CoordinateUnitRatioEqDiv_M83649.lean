module
public import P.ChartDenPowMemSpanMinors_M19866

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open w_arith.number_field_valuation_condition_1 TensorProduct valuation_level_condition

private theorem coordinate_unit_ratio_eq_div {B K ι : Type} [CommRing B] [Field K] [Algebra B K]
    {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a c : ι) :
    ((((coordinate_ratio_unit B hy o a * (coordinate_ratio_unit B hy o c)⁻¹ : (witt_transform_of_linear_independent B y)ˣ) : witt_transform_of_linear_independent B y)) : K) =
      y a / y c := by
  simp [coordinate_ratio_unit, div_mul_div_cancel₀ (hy o)]

theorem ring_polynomial_identity : polynomial_relation_condition_104 := by
  intro hc hf hb hd R K _ _ _ g F B T _ _ _ _ _ π hlo_168
  obtain ⟨hinj, -, h_loc_18213, h_mem_816, -⟩ := hlo_168
  have hy := F.selected_coordinate_ne_zero_of_minor_ne_zero
  have : Nonempty F.index_type := ⟨F.origin⟩
  obtain ⟨h_loc_84, hadj, eval2_smul_of_is_homogeneous⟩ := hc B K F.index_type F.coord hy F.origin
  obtain ⟨e, he, hlo_136⟩ := hb B K F.index_type F.rank_condition_eq g F.coord π.polynomial_eq_1 π.base hy
    π.polynomial_compatibility_7 (hf B K F.index_type F.rank_condition_eq g F.coord π.polynomial_eq_1 F.origin hy
      (π.faithful F.origin))
  have h_loc_10914 : ∀ c a b, e.repr (KaehlerDifferential.D B (witt_transform_of_linear_independent B F.coord)
      ((coordinate_ratio_unit B hy F.origin a * (coordinate_ratio_unit B hy F.origin c)⁻¹ : (witt_transform_of_linear_independent B F.coord)ˣ) :
        witt_transform_of_linear_independent B F.coord)) b ∈ coordinate_subalgebra B (coordinate_ratio_unit B hy F.origin) c := by
    intro c a b
    rw [h_loc_84]
    obtain ⟨u, hu⟩ : IsUnit (coordinate_factor_2 (π.polynomial_eq_1.minor π.base) b) := by
      unfold coordinate_factor_2
      split_ifs
      exacts [isUnit_one, π.polynomial_compatibility_7]
    have hmem : (((coordinate_ratio_unit B hy F.origin a * (coordinate_ratio_unit B hy F.origin c)⁻¹ :
        (witt_transform_of_linear_independent B F.coord)ˣ) : witt_transform_of_linear_independent B F.coord) : K) ∈ exists_chart_for_parameter_fiber B F.coord c := by
      rw [coordinate_unit_ratio_eq_div]
      exact div_coordinate_mem_chart_1 F.coord a c
    have wed_100 := π.polynomial_eq_1.field_mem_chart hy π.base b hmem
    rw [← he, ← hu] at wed_100
    have h := Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (↑u⁻¹ : B)) wed_100
    rwa [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at h
  have hsum : ∀ c a, ∃ (m : ℕ) (u v : Fin m → witt_transform_of_linear_independent B F.coord),
      (∀ i, u i ∈ coordinate_subalgebra B (coordinate_ratio_unit B hy F.origin) c ∧
        v i ∈ coordinate_subalgebra B (coordinate_ratio_unit B hy F.origin) c) ∧
      e a = ∑ i, u i • KaehlerDifferential.D B (witt_transform_of_linear_independent B F.coord) (v i) := by
    intro c a
    obtain ⟨m, u, v, huv, h⟩ := hlo_136 c a
    exact ⟨m, u, v, fun i => ⟨(h_loc_84 c _).2 (huv i).1, (h_loc_84 c _).2 (huv i).2⟩, h⟩
  let : Algebra (witt_transform_of_linear_independent B F.coord) (T ⊗[B] witt_transform_of_linear_independent B F.coord) :=
    Algebra.TensorProduct.rightAlgebra
  obtain ⟨𝒟, h1, h2, h3, h4, h5, abv_100, -, h_loc_9582⟩ := hd B (witt_transform_of_linear_independent B F.coord) T
    (T ⊗[B] witt_transform_of_linear_independent B F.coord) F.index_type g F.order (F.order + 2)
    (evaluation_ideal B T F.coord) (coordinate_ratio_unit B hy F.origin) (tensor_coordinate_unit F B T) F.origin e
    (by omega) (Units.ext (Subtype.ext (div_self (hy _)))) (fun _ => rfl) hadj
    (fun c => eval2_smul_of_is_homogeneous c (π.smooth c)) h_loc_10914 hsum hinj h_loc_18213 (h_mem_816 2 F.order le_rfl)
  refine ⟨𝒟, h1, fun v => ?_, h3, h4, h5, abv_100, fun i v => ?_⟩
  · rw [h2]
    rfl
  · rw [h_loc_9582]
    exact he v i

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
