import P.ExistsPolynomialRelationOnCone_M74614
import P.DerivationRankConditions_M30620
import P.PrescribedLocalFactors_M87789

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ}

def matrix_quadratic_poly (t : Option (upper_triangular_indices g)) (x : Fin g → ℝ) : ℂ :=
  t.elim 1 fun p => x p.1.1 * x p.1.2

noncomputable def period_matrix_entry_1 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : period_coordinate_space (Fin g))
    (t : Option (upper_triangular_indices g)) : ℂ :=
  plane_curve_coordinates Ω a (matrix_quadratic_poly t)

noncomputable def period_coordinate_expression (Ω : Matrix (Fin g) (Fin g) ℂ) (A : Option (upper_triangular_indices g) →
    period_coordinate_space (Fin g)) : ℂ :=
  (of fun s t => period_matrix_entry_1 Ω (A s) t).det

noncomputable def complex_relation_coefficient (b : paired_residue_indices (Fin g) M) : ℂ :=
  complex_phase (complexify_vector_1 (residue_period_coordinates b).1 ⬝ᵥ complexify_vector_1 (residue_period_coordinates b).2)

@[ext] structure CharacteristicPhaseAction (g M : ℕ) where
  map : paired_residue_indices (Fin g) M → paired_residue_indices (Fin g) M
  phase : paired_residue_indices (Fin g) M → ℂ
  surjective : Function.Surjective map
  phase_pow_eq_one : ∀ b, phase b ^ (4 * M ^ 2) = 1
  perturbed_intersection_bound : ∀ χ, relation_map_condition χ → relation_map_condition (map ∘ χ)

namespace CharacteristicPhaseAction

variable (s : CharacteristicPhaseAction g M)

noncomputable def null (Ω : Matrix (Fin g) (Fin g) ℂ) (b : paired_residue_indices (Fin g) M) : ℂ :=
  s.phase b * theta_value_at_level M Ω (s.map b)

noncomputable def gram_form_eq_quadratic_of_sum (Ω : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) : ℂ :=
  ((∏ i, s.phase (f i)) * derivation_divergence M Ω (s.map ∘ f)) ^ 4

def PrescribedLocalFactors (Ω W : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ theta_value_at_level M Ω = c • s.null W ∧
  (fun f => derivation_divergence M Ω f ^ 4) = c ^ (4 * matrix_size_bound_3 g) • s.gram_form_eq_quadratic_of_sum W

def torsion_phase_transformation : Prop :=
  (∀ Ω, is_period_matrix Ω → ∃ W, is_period_matrix W ∧ s.PrescribedLocalFactors Ω W) ∧ ∀ W, is_period_matrix W → ∃ Ω,
  is_period_matrix Ω ∧ s.PrescribedLocalFactors Ω W

end CharacteristicPhaseAction

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem quadratic_poly_analytic_weight (t : Option (upper_triangular_indices g)) : analytic_weight_condition_2 (matrix_quadratic_poly t) := by
  cases t with
  | none => exact analytic_weight_option (none : Option (Fin g))
  | some p =>
    intro x
    have h := valuation_quadratic_form (D := single p.1.1 p.1.2 (1 : ℂ)) (fun i j => by
      rw [single_apply]
      split_ifs <;> simp) x
    simpa [matrix_quadratic_poly, single_mulVec, complexify_vector_1, dotProduct, Function.update_apply] using h

theorem weighted_term_bound (a : period_coordinate_space (Fin g)) (t : Option (upper_triangular_indices g)) : period_matrix_entry_1 Ω a t =
    ∑' l, (t.elim 1 fun p => exists_uniform_model_threshold a l p.1.1 * exists_uniform_model_threshold a l p.1.2) * term Ω a l := by
  rw [period_matrix_entry_1, plane_curve_coordinates_eq_tsum]
  refine tsum_congr fun l => ?_
  cases t <;> simp [matrix_quadratic_poly, exists_uniform_model_threshold]

theorem period_entry_none (h : Ω.IsSymm) (a : period_coordinate_space (Fin g)) :
    period_matrix_entry_1 Ω a none = theta_value_1 Ω a := by
  rw [weighted_term_bound, ← period_coordinate_none_1 h, period_coordinate_eq_tsum]
  rfl

theorem period_matrix_translation (a : period_coordinate_space (Fin g)) (l : (Fin g → ℤ) × (Fin g →
    ℤ)) (t : Option (upper_triangular_indices g)) :
    period_matrix_entry_1 Ω (a + period_lattice_vector l) t = complex_phase ((l.1 ⬝ᵥ l.2 : ℤ) + real_pairing a
      (period_lattice_vector l)) * period_matrix_entry_1 Ω a t := by
  rw [weighted_term_bound, weighted_term_bound, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    (t.elim 1 fun p => exists_uniform_model_threshold a n p.1.1 * exists_uniform_model_threshold a n p.1.2) * term Ω a n), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : exists_uniform_model_threshold (a + period_lattice_vector l) n = exists_uniform_model_threshold a (n + l.1) := by
    funext i; simp [exists_uniform_model_threshold, period_lattice_vector]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + period_lattice_vector l).1 i) ⬝ᵥ complexify_vector_1
    (a + period_lattice_vector l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + real_pairing a (period_lattice_vector l)) + (fun i =>
        2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ complexify_vector_1 a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, real_pairing, complexify_vector_1, period_lattice_vector, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← complex_phase_add, ← add_assoc,
    complex_phase_add _ (2 * _),
    complex_phase_even, mul_one, add_left_comm]

theorem norm_period_matrix_entry_le {R : ℕ} (hR : R ≠ 0) (h : matrix_tolerance_condition (1 / R) Ω) (a : period_coordinate_space (Fin g))
    (t : Option (upper_triangular_indices g)) : ‖period_matrix_entry_1 Ω a t‖ ≤ 12 ^ (R * g) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have k : UniformSectionFrameBounds R Ω := fun x => by
    have h1 := h x
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' hR'] at h1
    simpa [dotProduct, sq, period_quadratic_value] using h1
  have h2 := k.norm_theta_summand_le (quadratic_poly_analytic_weight t) a (m := 0) fun l =>
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)).trans (h _)
  simpa [period_matrix_entry_1] using h2

theorem relation_factor_pow_eq_one (b : paired_residue_indices (Fin g) M) : complex_relation_coefficient b ^ (2 * M ^ 2) = 1 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [complex_relation_coefficient, complex_phase, ← exp_nat_mul, ← complex_phase_even (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)),
    complex_phase]
  congr 1
  simp only [dotProduct, complexify_vector_1, residue_period_coordinates]
  push_cast
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by field_simp

private theorem theta_value_residue_period (b : paired_residue_indices (Fin g) M) :
    theta_value_at_level M Ω b = complex_relation_coefficient b * period_coordinate_2 Ω (residue_period_coordinates b) none := by
  rw [period_coordinate_eq_tsum, theta_value_at_level, the_102, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = exists_uniform_model_threshold (residue_period_coordinates b) l := by
    funext j; simp [exists_uniform_model_threshold, residue_period_coordinates]
  simp only [e]
  rw [Option.elim_none, one_mul, complex_relation_coefficient, term, ← complex_phase_add, complex_phase, mul_add, mul_add,
    add_left_comm, ← mul_add,
    mul_assoc 2, mul_right_comm 2, mul_comm _ (Real.pi * I : ℂ)]
  congr 3
  simp only [dotProduct, exists_uniform_model_threshold, complexify_vector_1, residue_period_coordinates, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; simp; ring

theorem theta_value_factorization (h : Ω.IsSymm) (b : paired_residue_indices (Fin g) M) :
    theta_value_at_level M Ω b = complex_relation_coefficient b * theta_value_1 Ω (residue_period_coordinates b) := by
  rw [theta_value_residue_period, period_coordinate_none_1 h]

private theorem triangular_matrix_differential_identity (h : is_period_matrix Ω) (b : paired_residue_indices (Fin g) M)
    (p : upper_triangular_indices g) :
    period_upper_entry M Ω b p = complex_relation_coefficient b * period_matrix_entry_1 Ω (residue_period_coordinates b) (some p) := by
  have e : ∀ x : Fin g → ℂ, x ⬝ᵥ upper_triangular_basis_matrix p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := fun x => by
    simp [upper_triangular_basis_matrix, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := ((theta_quadratic_sum_zero h.2 (upper_triangular_basis_matrix p) (residue_period_coordinates b)).const_mul
    (complex_relation_coefficient b)).deriv
  simp only [e, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [period_upper_entry, theta_value_residue_period, h1, weighted_term_bound,
    Option.elim_some]
  field_simp

theorem siegel_divergence_bound (h : is_period_matrix Ω) (f : Frame g M) :
    derivation_divergence M Ω f = (∏ i, complex_relation_coefficient (f i)) * period_coordinate_expression Ω fun i =>
      residue_period_coordinates (f i) := by
  rw [derivation_divergence, period_coordinate_expression, ← det_mul_column]
  congr 1
  ext s t
  cases t with
  | none => simp [theta_value_factorization h.1, period_entry_none h.1]
  | some p => simp [triangular_matrix_differential_identity h]

end NumberFieldEmbeddings_1

end
