import P.MatrixConditionOfLevelBound_M55969
import P.InvariantPairApproximation_M88224
import P.TorusApproximationOfLinearMaps_M68889

namespace NumberFieldEmbeddings_1

variable {β D S : ℕ → ℕ}

theorem degree_bound_of_uniformization (h : ∀ n, uniformization_principle (β n) n fun F => complex_structure_condition F.complex (D n).factorial) :
    number_field_degree_bound_condition_1 β fun n k => torus_approximation_matrix_bound (D n + k + 2 * β n) := by
  intro n k K _ A e g F hb hg hK good B F' χ E E' _ hE hle_121 inv inv' iso
  have d : k.factorial ∣ (D n + k + 2 * β n).factorial := Nat.factorial_dvd_factorial (le_add_right le_add_self)
  exact iso.integral_period_matrix_comparison F F' (le_add_left (Nat.mul_le_mul_left 2 hg)) ((h n K A e g F hb hg hK good).integral_condition_of_dvd
    (Nat.factorial_dvd_factorial (le_add_right le_self_add))) (hE.integral_condition_of_dvd d) (hle_121.integral_condition_of_dvd d) inv inv'

theorem exists_computable_binary_matrix_map (hβ : Computable β) (b : number_field_matrix_bound_13 β) : ∃ H, Computable₂ H ∧ number_field_degree_bound_condition_1 β H := by
  obtain ⟨D, hD, b⟩ := b
  exact ⟨fun n k => torus_approximation_matrix_bound (D n + k + 2 * β n), computable_number_field_matrix_1.comp (by fun_prop),
    degree_bound_of_uniformization fun n K _ A e g F hb hg hK good => (b n K A e g F hb hg hK good).1⟩

namespace denominator_number_field_valuation_condition

def computable_parameter_bound_1 (b S k : ℕ) : ℕ := torus_approximation_matrix_bound (field_degree_bound_4 (S + 16 * b) + k + 2 * b)

theorem matrix_bound_of_frame (s : ∀ n, frame_index_condition (β n) n (S n)) : number_field_degree_bound_condition_1 β fun n k => computable_parameter_bound_1 (β n) (S n) k :=
  degree_bound_of_uniformization (D := fun n => field_degree_bound_4 (S n + 16 * β n)) fun n K _ A e g F hb hg hK good =>
    ((s n).exists_factorial_polarization le_rfl K A e g F hb hg hK good).1

end denominator_number_field_valuation_condition

end NumberFieldEmbeddings_1
