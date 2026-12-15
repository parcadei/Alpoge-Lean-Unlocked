import P.RegularityHypothesis_M42059
import P.ExistsValuationAdaptedCoordinates_M09240

namespace w_arith.AbelianHeights_1

open NumberFieldEmbeddings_1

private theorem tower_bound_id : Tow_100 id 0 fun g : ℕ => g :=
  .exists_valuation_adapted_coordinates .id fun _ => le_rfl

private theorem tower_constants_add_small {c : ℕ} (hc : c ≤ 99) : Tow_100 id 1 fun g : ℕ => g + c :=
  tower_bound_id.add (.const hc)

private theorem tower_bound_pow {c : ℕ} (hc : c ≤ 99) : Tow_100 id 1 fun g : ℕ => c ^ g :=
  (Tow_100.const hc).pow tower_bound_id

private theorem tower_constants_matrix_dimension : Tow_100 id 3 matrix_dimension_bound_1 :=
  show Tow_100 id 3 fun g => 2 ^ (g + 4) * (g + 2).factorial from
    ((Tow_100.const (c := 2) (by decide)).pow (tower_constants_add_small (by decide))).mul
      (tower_constants_add_small (by decide)).counting_profile_condition_factorial

private theorem tower_constants_polynomial_level : Tow_100 id 4 fun g => polynomial_level_bound g 2 :=
  show Tow_100 id 4 fun g => (g + 1) * ((g + 1) * 2 ^ 2) ^ g from
    ((tower_constants_add_small (by decide)).mono (by decide)).mul
      (((tower_constants_add_small (by decide)).mul (.const (c := 2 ^ 2) (by decide))).pow
        (tower_bound_id.mono (by decide)))

private theorem tower_constants_genus_degree : Tow_100 id 9 fun g => genus_level_degree_bound g 2 := by
  have e := tower_constants_polynomial_level
  have p : Tow_100 id 5 fun g => (g + 2) ^ polynomial_level_bound g 2 :=
    ((tower_constants_add_small (by decide)).mono (by decide)).pow e
  have q : Tow_100 id 2 fun g : ℕ => 2 ^ g * 2 ^ g :=
    (tower_bound_pow (by decide)).mul (tower_bound_pow (by decide))
  change Tow_100 id 9 fun g => 2 ^ g * 2 ^ g * ((g + 2) ^ polynomial_level_bound g 2 *
    ((g + 2) ^ polynomial_level_bound g 2 + polynomial_level_bound g 2)) + polynomial_level_bound g 2
  exact ((q.mono (by decide)).mul ((p.mono (by decide)).mul (p.add (e.mono (by decide))))).add
    (e.mono (by decide))

private theorem tower_constants_differential_dimension : Tow_100 id 12 differential_dimension_bound :=
  show Tow_100 id 12 fun g => 2 * ((4 ^ g + 1) * genus_level_degree_bound g 2).factorial from
    (Tow_100.const (by decide)).mul
      (((((tower_bound_pow (by decide)).add (.const (c := 1) (by decide))).mono (by decide)).mul
        tower_constants_genus_degree).counting_profile_condition_factorial)

private theorem tower_constants_polynomial_dimension : Tow_100 id 13 polynomial_dimension_bound :=
  show Tow_100 id 13 fun g => matrix_dimension_bound_1 g * differential_dimension_bound g from
    (tower_constants_matrix_dimension.mono (by decide)).mul tower_constants_differential_dimension

theorem tower_constants_comparison_with_ack : comparison_hypothesis_11 := fun g =>
  (tower_constants_polynomial_dimension.tower_constants_le_ack (by decide) g).trans (ack_mono_left _ (by decide))

end w_arith.AbelianHeights_1
