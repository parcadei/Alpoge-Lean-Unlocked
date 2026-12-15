module
public import P.PeriodDerivationDiv_M85353
public import P.PeriodFractionMapAlgebraMap_M94049

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.composite_growth_bound

open w_arith.AbelianHeights_1 w_arith.AnalyticHypotheses w_arith.number_field_valuation_condition_1 Matrix Complex

variable {g M : ℕ}

def map_mv_polynomial_coefficients (f : Frame g M) (i t : polynomial_grid g) : period_scalar_algebra g :=
  local_prime_weight_2 g * ((selected_row_matrix f).updateRow i (Pi.single t 1)).det

def frame_derivation (f : Frame g M) (i : polynomial_grid g) (a₀ : Der_100 g M) :
    Derivation ℂ (period_scalar_algebra g) (period_scalar_algebra g) :=
  ∑ t, map_mv_polynomial_coefficients f i t • period_scalar_derivation_1 a₀ t

theorem frame_coordinate_eq_sum (f : Frame g M) (i : polynomial_grid g) (v : polynomial_grid g → period_scalar_algebra g) :
    frame_coordinate_1 f i v = ∑ t, map_mv_polynomial_coefficients f i t * v t := rfl

theorem frame_coordinate_expansion (f : Frame g M) (i : polynomial_grid g) (a₀ : Der_100 g M) (x : period_scalar_algebra g) :
    frame_derivation f i a₀ x = frame_coordinate_1 f i fun t => period_scalar_derivation_1 a₀ t x := by
  rw [show frame_derivation f i a₀ x = Derivation.coeFnAddMonoidHom (frame_derivation f i a₀) x from rfl, frame_derivation, map_sum,
    Finset.sum_apply]
  rfl

theorem theta_polynomial_update (f : Frame g M) (i : polynomial_grid g) (a₀ : Der_100 g M) (F : polynomial_index_space_1 g) :
    frame_derivation f i a₀ (period_algebra_map g F) =
      period_algebra_map g (combine_polynomial_indices (Function.update (fun s => theta_constant M (f s)) i F)) := by
  rw [frame_coordinate_expansion, ← frame_coordinate_update_formula]
  simp only [period_derivation_coordinate_formula]

theorem theta_frame_coordinate_identity (f : Frame g M) (i : polynomial_grid g) (a₀ e : Der_100 g M) :
    frame_derivation f i a₀ (period_algebra_map g (theta_constant M e)) = frame_coordinate_1 f i (grid_period_scalar M e) := by
  rw [frame_coordinate_expansion]
  simp only [period_derivation_coordinate_formula]
  rfl

theorem frame_coordinate_basis_delta (f : Frame g M) (i j : polynomial_grid g) (a₀ : Der_100 g M) :
    frame_derivation f i a₀ (period_algebra_map g (theta_constant M (f j))) =
      if i = j then period_algebra_map g (frame_index M f) else 0 := by
  rw [theta_polynomial_update]
  split_ifs with hij
  · subst hij
    rw [Function.update_eq_self]
    rfl
  · rw [theta_relation_update_eq_zero f hij, map_zero]

theorem frame_coordinate_mem_range {c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : PeriodCoefficientAlgebra g M c B)
    (hW : ∀ f : Frame g M, period_algebra_map g (frame_index M f) ∈ (algebraMap B (period_scalar_algebra g)).range)
    (f : Frame g M) (i : polynomial_grid g) (a₀ a : Der_100 g M) :
    frame_derivation f i a₀ (period_scalar_of_rank_data_1 M a / period_scalar_of_rank_data_1 M a₀) ∈ exists_chart_for_parameter_fiber B (period_scalar_of_rank_data_1 M) a₀ := by
  have hw := period_ne_zero a₀
  have hmem : ∀ r, period_derivation_coefficient 0 M r / period_derivation_coefficient 0 M a₀ ∈ exists_chart_for_parameter_fiber B (period_scalar_of_rank_data_1 M) a₀ :=
    fun r => div_coordinate_mem_chart_1 (period_scalar_of_rank_data_1 M) r a₀
  rw [frame_coordinate_expansion]
  simp only [period_quotient_derivative]
  rw [show (fun t => ((period_derivation_coefficient 0 M a₀ ^ 2)⁻¹ • ((distinguished_period_scalar g)⁻¹ • period_grid_pairing M a a₀) -
      (period_derivation_coefficient 0 M a / period_derivation_coefficient 0 M a₀ / period_derivation_coefficient 0 M a₀ ^ 2) •
        ((distinguished_period_scalar g)⁻¹ • period_grid_pairing M a₀ a₀)) t) = _ from rfl, frame_coordinate_sub]
  refine sub_mem (coefficient_mem_period_chart hW f i (fun r q => ?_) (T.normalized_period_mem hM h2 a a₀))
    (coefficient_mem_period_chart hW f i (fun r q => ?_) (T.normalized_period_mem hM h2 a₀ a₀))
  · rw [show (period_derivation_coefficient 0 M a₀ ^ 2)⁻¹ * period_derivation_coefficient 0 M r * period_derivation_coefficient 0 M q =
        period_derivation_coefficient 0 M r / period_derivation_coefficient 0 M a₀ * (period_derivation_coefficient 0 M q / period_derivation_coefficient 0 M a₀) by
      field_simp]
    exact mul_mem (hmem r) (hmem q)
  · rw [show period_derivation_coefficient 0 M a / period_derivation_coefficient 0 M a₀ / period_derivation_coefficient 0 M a₀ ^ 2 * period_derivation_coefficient 0 M r *
        period_derivation_coefficient 0 M q = period_derivation_coefficient 0 M a / period_derivation_coefficient 0 M a₀ *
          (period_derivation_coefficient 0 M r / period_derivation_coefficient 0 M a₀) * (period_derivation_coefficient 0 M q / period_derivation_coefficient 0 M a₀) by
      field_simp]
    exact mul_mem (mul_mem (hmem a) (hmem r)) (hmem q)

theorem frame_submodule_membership {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)]
    (hW : ∀ f : Frame g M, period_algebra_map g (frame_index M f) ∈ (algebraMap B (period_scalar_algebra g)).range)
    (f : Frame g M) (i : polynomial_grid g) {v : polynomial_grid g → period_scalar_algebra g} (wed_100 : v ∈ period_grid_submodule_1 M B) :
    frame_coordinate_1 f i v ∈ (algebraMap B (period_scalar_algebra g)).range := by
  induction wed_100 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    rw [frame_coordinate_eq_updated_index]
    exact hW _
  | zero =>
    simp [frame_coordinate_1]
  | add x y _ _ hx hy =>
    rw [frame_coordinate_add]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [← algebraMap_smul (period_scalar_algebra g) b x, frame_coordinate_smul]
    exact mul_mem ⟨b, rfl⟩ hx

def bordered_int_matrix (f : Frame g M) (i : polynomial_grid g) : Matrix (Fin g) (Fin g) (period_scalar_algebra g) :=
  Matrix.of fun j l => period_scalar g * ∑ p : upper_triangular_indices g, map_mv_polynomial_coefficients f i (some p) *
    ((if p.1.1 = l ∧ p.1.2 = j then 1 else 0) + (if p.1.2 = l ∧ p.1.1 = j then 1 else 0))

private theorem sum_sum_diagonal_off_diagonal {X : Fin g → Fin g → period_scalar_algebra g} (a b : Fin g) :
    ∑ j, ∑ l, (if a = l ∧ b = j then (1 : period_scalar_algebra g) else 0) * X j l = X b a := by
  simp only [ite_and, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq, eq_comm]

theorem symmetric_matrix_coordinate_expansion (f : Frame g M) (i : polynomial_grid g) (X : Fin g → Fin g → period_scalar_algebra g) :
    ∑ j, ∑ l, bordered_int_matrix f i j l * X j l =
      period_scalar g * ∑ p : upper_triangular_indices g, map_mv_polynomial_coefficients f i (some p) * (X p.1.2 p.1.1 + X p.1.1 p.1.2) := by
  have h : ∀ j l, bordered_int_matrix f i j l * X j l = period_scalar g * ∑ p : upper_triangular_indices g, map_mv_polynomial_coefficients f i (some p) *
      ((if p.1.1 = l ∧ p.1.2 = j then 1 else 0) * X j l + (if p.1.2 = l ∧ p.1.1 = j then 1 else 0) * X j l) := by
    intro j l
    simp only [bordered_int_matrix, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  have key : ∀ p : upper_triangular_indices g, ∑ j, ∑ l, map_mv_polynomial_coefficients f i (some p) *
      ((if p.1.1 = l ∧ p.1.2 = j then 1 else 0) * X j l + (if p.1.2 = l ∧ p.1.1 = j then 1 else 0) * X j l) =
        map_mv_polynomial_coefficients f i (some p) * (X p.1.2 p.1.1 + X p.1.1 p.1.2) := by
    intro p
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_sum_diagonal_off_diagonal, sum_sum_diagonal_off_diagonal]
  simp only [h, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_congr rfl fun p _ => key p]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem symmetric_coefficient_expansion (f : Frame g M) (i : polynomial_grid g) (u w : Fin g → period_scalar_algebra g) :
    u ⬝ᵥ bordered_int_matrix f i *ᵥ w =
      period_scalar g * ∑ p : upper_triangular_indices g, map_mv_polynomial_coefficients f i (some p) * (u p.1.2 * w p.1.1 + u p.1.1 * w p.1.2) := by
  rw [← symmetric_matrix_coordinate_expansion f i (fun j l => u j * w l)]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

theorem period_generator_eq_singleton_term (e : Der_100 g M) (j : Fin g) :
    period_generator M e j = distinguished_period_scalar g * period_term {j} M e :=
  map_mul _ _ _

theorem frame_coordinate_scaled_pair (f : Frame g M) (i : polynomial_grid g) (e e' : Der_100 g M) :
    period_generator M e ⬝ᵥ bordered_int_matrix f i *ᵥ period_generator M e' =
      frame_coordinate_1 f i (distinguished_period_scalar g • period_grid_scalar M e e') := by
  rw [symmetric_coefficient_expansion, frame_coordinate_eq_sum, Fintype.sum_option, Finset.mul_sum]
  simp only [Pi.smul_apply, period_grid_scalar, Option.elim_none, Option.elim_some, smul_zero, mul_zero, zero_add,
    smul_eq_mul, period_generator_eq_singleton_term]
  exact Finset.sum_congr rfl fun p _ => by ring

private theorem period_derivation_div (D : Derivation ℂ (period_scalar_algebra g) (period_scalar_algebra g)) (u : period_scalar_algebra g)
    {w : period_scalar_algebra g} (hw : w ≠ 0) : D (u / w) = (w * D u - u * D w) / w ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hw), mul_comm, sq_mul_derivation_div D u hw]

theorem period_ratio_difference (c c₀ : Der_100 g M) (l : Fin g) :
    period_coord_derivation l (period_scalar_of_rank_data_1 M c / period_scalar_of_rank_data_1 M c₀) /
        (period_scalar_of_rank_data_1 M c / period_scalar_of_rank_data_1 M c₀) =
      period_coordinate_1 c l - period_coordinate_1 c₀ l := by
  have h1 := characteristic_ideal_ne_zero M c
  have h2 := characteristic_ideal_ne_zero M c₀
  rw [period_derivation_div _ _ h2, period_coordinate_1, period_coordinate_1]
  field_simp

theorem period_derivation_ratio_identity (f : Frame g M) (i : polynomial_grid g) (c c₀ : Der_100 g M) (z : period_scalar_algebra g) :
    frame_derivation f i c z = frame_derivation f i c₀ z - ∑ j, ∑ l, bordered_int_matrix f i j l *
      (period_coord_derivation l (period_scalar_of_rank_data_1 M c / period_scalar_of_rank_data_1 M c₀) /
        (period_scalar_of_rank_data_1 M c / period_scalar_of_rank_data_1 M c₀) * period_coord_derivation j z) := by
  rw [symmetric_matrix_coordinate_expansion, frame_coordinate_expansion, frame_coordinate_expansion, frame_coordinate_eq_sum, frame_coordinate_eq_sum,
    Fintype.sum_option, Fintype.sum_option]
  simp only [period_scalar_derivation_1, Option.elim_none, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply,
    Derivation.add_apply, smul_eq_mul, period_ratio_difference]
  rw [Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

end w_arith.AbelianHeights_1.GradedOperatorExpansion.composite_growth_bound
