import P.TowerConstantsCombine_M58924
import P.ExistsValuationAdaptedCoordinates_M09240

namespace NumberFieldEmbeddings_1

open ArithmeticAnalysis

variable {α : Type} [Primcodable α] {s x y : α → ℕ} {i : ℕ}

private theorem Tow_100.large_degree_power_bounds (hx : Tow_100 s i x) : (Tow_100 s (i + 4) fun a => genus_bound_3 (x a)) ∧
    (Tow_100 s (i + 8) fun a => polynomial_size_majorant (x a)) ∧ Tow_100 s (i + 14) fun a => cone_polynomial_height_bound (x a) := by
  unfold genus_bound_3 matrix_dimension_bound_1 cone_polynomial_height_bound model_bound polynomial_size_majorant
  refine ⟨?_, ?_, ?_⟩ <;>
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | with_reducible first | apply Tow_100.add | apply Tow_100.mul | apply Tow_100.pow | apply Tow_100.counting_profile_condition_factorial

private theorem Tow_100.tower_constants_binary_op (hx : Tow_100 s i x) (hy : Tow_100 s i y) :
    Tow_100 s (i + 20) fun a => tower_constants_binary_op (x a) (y a) := by
  unfold NumberFieldEmbeddings_1.tower_constants_binary_op period_matrix_size_bound
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | exact hy.mono (by omega)
    | with_reducible first | apply Tow_100.add | apply Tow_100.mul | apply Tow_100.pow | apply Tow_100.counting_profile_condition_factorial

private theorem Tow_100.tower_constants_combine (hx : Tow_100 s i x) (hy : Tow_100 s i y) :
    Tow_100 s (i + 25) fun a => tower_constants_combine (x a) (y a) := by
  unfold NumberFieldEmbeddings_1.tower_constants_combine exponent_bound_1
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | exact (hx.tower_constants_binary_op hy).mono (by omega)
    | with_reducible first | apply Tow_100.add | apply Tow_100.mul | apply Tow_100.pow

theorem tower_constants_identity : Tow_100 id 4 genus_bound_3 := (Tow_100.exists_valuation_adapted_coordinates .id fun _ => le_rfl).large_degree_power_bounds.1

theorem tower_constants_pair_sum : Tow_100 (fun p : ℕ × ℕ => p.1 + p.2) 42 fun p => core_height_bound p.1 p.2 := by
  have hx : Tow_100 (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.1 := .exists_valuation_adapted_coordinates .fst fun _ => le_self_add
  have hy : Tow_100 (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.2 := .exists_valuation_adapted_coordinates .snd fun _ => le_add_self
  obtain ⟨-, degree, size⟩ := (hx.tower_constants_combine hy).large_degree_power_bounds
  unfold core_height_bound level_parameter_bound
  generalize tower_constants_combine = B, polynomial_size_majorant = u, cone_polynomial_height_bound = v at degree size ⊢
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | exact hy.mono (by omega)
    | exact degree.mono (by omega)
    | exact size.mono (by omega)
    | with_reducible first | apply Tow_100.add | apply Tow_100.mul | apply Tow_100.pow | apply Tow_100.counting_profile_condition_factorial

end NumberFieldEmbeddings_1
