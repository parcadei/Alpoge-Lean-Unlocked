import P.Core_M96112
import P.UniformSectionFrameBounds_M00167
import P.ThetaCoordinateProducts_M09064

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ}

def matrix_quadratic_poly (t : Option (upper_triangular_indices g)) (x : Fin g → ℝ) : ℂ := t.elim 1 fun p => x p.1.1 * x p.1.2

noncomputable def period_matrix_entry_1 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (t : Option (upper_triangular_indices g)) : ℂ :=
  plane_curve_coordinates Ω a (matrix_quadratic_poly t)

noncomputable def period_coordinate_expression (Ω : Matrix (Fin g) (Fin g) ℂ) (A : Option (upper_triangular_indices g) → V (Fin g)) : ℂ :=
  (of fun s t => period_matrix_entry_1 Ω (A s) t).det

noncomputable def complex_relation_coefficient (b : FiniteRelationWitnesses (Fin g) M) : ℂ := ex (complex_of_rooted_direction_system (field_range_le_of_ratios_generate b).1 ⬝ᵥ complex_of_rooted_direction_system (field_range_le_of_ratios_generate b).2)

@[ext] structure CharacteristicPhaseAction (g M : ℕ) where
  map : FiniteRelationWitnesses (Fin g) M → FiniteRelationWitnesses (Fin g) M
  phase : FiniteRelationWitnesses (Fin g) M → ℂ
  surjective : Function.Surjective map
  phase_pow_eq_one : ∀ b, phase b ^ (4 * M ^ 2) = 1
  perturbed_intersection_bound : ∀ χ, relation_map_condition χ → relation_map_condition (map ∘ χ)

namespace CharacteristicPhaseAction

variable (s : CharacteristicPhaseAction g M)

noncomputable def null (Ω : Matrix (Fin g) (Fin g) ℂ) (b : FiniteRelationWitnesses (Fin g) M) : ℂ :=
  s.phase b * theta_value_at_level M Ω (s.map b)

noncomputable def gram_form_eq_quadratic_of_sum (Ω : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) : ℂ :=
  ((∏ i, s.phase (f i)) * derivation_divergence M Ω (s.map ∘ f)) ^ 4

def PrescribedLocalFactors (Ω W : Matrix (Fin g) (Fin g) ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ theta_value_at_level M Ω = c • s.null W ∧
  (fun f => derivation_divergence M Ω f ^ 4) = c ^ (4 * matrix_size_bound_3 g) • s.gram_form_eq_quadratic_of_sum W

def torsion_phase_transformation : Prop := (∀ Ω, Adj_101 Ω → ∃ W, Adj_101 W ∧ s.PrescribedLocalFactors Ω W) ∧ ∀ W, Adj_101 W → ∃ Ω, Adj_101 Ω ∧ s.PrescribedLocalFactors Ω W

end CharacteristicPhaseAction

end NumberFieldEmbeddings_1
