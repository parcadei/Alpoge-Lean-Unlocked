module
public import P.ThetaPartialAtZero_M23187
public import P.MemErrorCutoffSucc_M25607

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses w_arith.number_field_valuation_condition_1

section Lift

variable {M : ℕ}

variable {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)]

def period_coordinate_1 (a₀ : Der_100 g M) (j : Fin g) : period_scalar_algebra g :=
  period_coord_derivation j (period_scalar_of_rank_data_1 M a₀) / period_scalar_of_rank_data_1 M a₀

def period_scalar_derivation_1 (a₀ : Der_100 g M) (t : polynomial_grid g) : Derivation ℂ (period_scalar_algebra g) (period_scalar_algebra g) :=
  t.elim (period_scalar_derivation none) fun p => period_scalar_derivation (some p) - period_scalar g •
    (period_coordinate_1 a₀ p.1.1 • period_coord_derivation p.1.2 + period_coordinate_1 a₀ p.1.2 • period_coord_derivation p.1.1)

theorem period_derivation_coordinate_formula (a₀ : Der_100 g M) (t : polynomial_grid g) (F : polynomial_index_space_1 g) :
    period_scalar_derivation_1 a₀ t (period_algebra_map g F) =
      period_algebra_map g (holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) F) := by
  cases t with
  | none => exact period_derivation_apply none F
  | some p =>
    simp only [period_scalar_derivation_1, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply, Derivation.add_apply,
      period_derivation_of_algebra_map_eq_zero, smul_zero, add_zero, sub_zero, period_derivation_apply]

private theorem period_derivation_div (D : Derivation ℂ (period_scalar_algebra g) (period_scalar_algebra g)) (u : period_scalar_algebra g)
    {w : period_scalar_algebra g} (hw : w ≠ 0) : D (u / w) = (w * D u - u * D w) / w ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hw), mul_comm, sq_mul_derivation_div D u hw]

theorem period_quotient_derivative (a₀ a : Der_100 g M) (t : polynomial_grid g) :
    period_scalar_derivation_1 a₀ t (period_scalar_of_rank_data_1 M a / period_scalar_of_rank_data_1 M a₀) =
      ((period_derivation_coefficient 0 M a₀ ^ 2)⁻¹ • ((distinguished_period_scalar g)⁻¹ • period_grid_pairing M a a₀) -
        (period_derivation_coefficient 0 M a / period_derivation_coefficient 0 M a₀ / period_derivation_coefficient 0 M a₀ ^ 2) •
          ((distinguished_period_scalar g)⁻¹ • period_grid_pairing M a₀ a₀)) t := by
  have hw := period_ne_zero a₀
  have hκ := distinguished_period_scalar_ne_zero (g := g)
  simp only [period_scalar_eq_zero_order_coefficient, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  cases t with
  | none =>
    simp only [period_scalar_derivation_1, period_grid_pairing, Option.elim_none]
    rw [period_derivation_div _ _ hw, period_coefficient_specializes_to_zero, period_coefficient_specializes_to_zero]
    field_simp
    ring
  | some p =>
    have h1 : ∀ j (e : Der_100 g M), period_coord_derivation j (period_derivation_coefficient 0 M e) = period_derivation_coefficient {j} M e :=
      fun j e => period_coefficient_derivation_eq_cons j 0 e
    have h2 : ∀ e : Der_100 g M, period_scalar_derivation (some p) (period_derivation_coefficient 0 M e) =
        period_scalar g * period_derivation_coefficient {p.1.1, p.1.2} M e := fun e => period_matrix_derivative_eq_scaled_double_cons p 0 e
    simp only [period_scalar_derivation_1, period_grid_pairing, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply,
      Derivation.add_apply, smul_eq_mul, period_coordinate_1, period_scalar_eq_zero_order_coefficient]
    rw [period_derivation_div _ _ hw, period_derivation_div _ _ hw, period_derivation_div _ _ hw, h1, h1, h1, h1, h2, h2, period_matrix_entry,
      period_matrix_entry]
    field_simp
    ring

def local_prime_weight_2 (g : ℕ) : period_scalar_algebra g :=
  period_algebra_map g (((2 * Real.pi * I) ^ Fintype.card (upper_triangular_indices g))⁻¹ • distinguished_polynomial_index g ^ (2 * g + 3))

def selected_row_matrix (f : Frame g M) : Matrix (polynomial_grid g) (polynomial_grid g) (period_scalar_algebra g) :=
  Matrix.of fun s t => grid_period_scalar M (f s) t

def frame_coordinate_1 (f : Frame g M) (i : polynomial_grid g) (v : polynomial_grid g → period_scalar_algebra g) : period_scalar_algebra g :=
  ∑ t, local_prime_weight_2 g * ((selected_row_matrix f).updateRow i (Pi.single t 1)).det * v t

theorem frame_coordinate_eq_update_det (f : Frame g M) (i : polynomial_grid g) (v : polynomial_grid g → period_scalar_algebra g) :
    frame_coordinate_1 f i v = local_prime_weight_2 g * ((selected_row_matrix f).updateRow i v).det := by
  have h : v = ∑ t, v t • (Pi.single t 1 : polynomial_grid g → period_scalar_algebra g) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h, ← Matrix.cramer_transpose_apply, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.cramer_transpose_apply,
    frame_coordinate_1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem frame_coordinate_add (f : Frame g M) (i : polynomial_grid g) (v w : polynomial_grid g → period_scalar_algebra g) :
    frame_coordinate_1 f i (v + w) = frame_coordinate_1 f i v + frame_coordinate_1 f i w := by
  simp only [frame_coordinate_1, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem frame_coordinate_sub (f : Frame g M) (i : polynomial_grid g) (v w : polynomial_grid g → period_scalar_algebra g) :
    frame_coordinate_1 f i (v - w) = frame_coordinate_1 f i v - frame_coordinate_1 f i w := by
  simp only [frame_coordinate_1, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem frame_coordinate_smul (f : Frame g M) (i : polynomial_grid g) (u : period_scalar_algebra g) (v : polynomial_grid g → period_scalar_algebra g) :
    frame_coordinate_1 f i (u • v) = u * frame_coordinate_1 f i v := by
  simp only [frame_coordinate_1, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem frame_coordinate_update_formula (f : Frame g M) (i : polynomial_grid g) (F : polynomial_index_space_1 g) :
    frame_coordinate_1 f i (fun t => period_algebra_map g (holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) F)) =
      period_algebra_map g (combine_polynomial_indices (Function.update (fun s => theta_constant M (f s)) i F)) := by
  have hA : (Matrix.of fun s t : polynomial_grid g => holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1)
      (Function.update (fun s => theta_constant M (f s)) i F s)) =
      (Matrix.of fun s t : polynomial_grid g => holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (theta_constant M (f s))).updateRow
        i fun t => holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) F := by
    ext s t
    by_cases hs : s = i
    · subst hs
      simp
    · simp [hs]
  rw [frame_coordinate_eq_update_det, combine_polynomial_indices, holomorphic_subalgebra.complement_jacobian, hA, ← smul_mul_assoc, map_mul, AlgHom.map_det,
    AlgHom.mapMatrix_apply, Matrix.map_updateRow]
  rfl

theorem frame_coordinate_eq_updated_index (f : Frame g M) (i : polynomial_grid g) (e : Der_100 g M) :
    frame_coordinate_1 f i (grid_period_scalar M e) = period_algebra_map g (frame_index M (Function.update f i e)) := by
  have h : Function.update (fun s => theta_constant M (f s)) i (theta_constant M e) =
      fun s => theta_constant M (Function.update f i e s) := by
    funext s
    by_cases hs : s = i
    · subst hs
      simp
    · simp [hs]
  rw [frame_index, ← h, ← frame_coordinate_update_formula]
  rfl

theorem frame_coordinate_mem (hW : ∀ f : Frame g M, period_algebra_map g (frame_index M f) ∈
      (algebraMap B (period_scalar_algebra g)).range) (f : Frame g M) (i : polynomial_grid g) {a₀ : Der_100 g M}
    {v : polynomial_grid g → period_scalar_algebra g} (wed_100 : v ∈ period_grid_submodule_1 M B) :
    frame_coordinate_1 f i v ∈ exists_chart_for_parameter_fiber B (period_scalar_of_rank_data_1 M) a₀ := by
  induction wed_100 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hW (Function.update f i e)
    rw [frame_coordinate_eq_updated_index, ← hb]
    exact Subalgebra.algebraMap_mem _ b
  | zero =>
    simp [frame_coordinate_1]
  | add x y _ _ hx hy =>
    rw [frame_coordinate_add]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [← algebraMap_smul (period_scalar_algebra g) b x, frame_coordinate_smul]
    exact mul_mem (Subalgebra.algebraMap_mem _ b) hx

theorem coefficient_mem_period_chart (hW : ∀ f : Frame g M, period_algebra_map g (frame_index M f) ∈
      (algebraMap B (period_scalar_algebra g)).range) (f : Frame g M) (i : polynomial_grid g) {a₀ : Der_100 g M}
    {u : period_scalar_algebra g} (hu : ∀ a b, u * period_derivation_coefficient 0 M a * period_derivation_coefficient 0 M b ∈ exists_chart_for_parameter_fiber B (period_scalar_of_rank_data_1 M) a₀)
    {v : polynomial_grid g → period_scalar_algebra g} (wed_100 : v ∈ period_grid_submodule M B) :
    frame_coordinate_1 f i (u • v) ∈ exists_chart_for_parameter_fiber B (period_scalar_of_rank_data_1 M) a₀ := by
  induction wed_100 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, w, hw, rfl⟩ := hx
    rw [smul_smul, frame_coordinate_smul, ← mul_assoc]
    exact mul_mem (hu a b) (frame_coordinate_mem hW f i hw)
  | zero =>
    simp [frame_coordinate_1]
  | add x y _ _ hx hy =>
    rw [smul_add, frame_coordinate_add]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [smul_comm, ← algebraMap_smul (period_scalar_algebra g) b, frame_coordinate_smul]
    exact mul_mem (Subalgebra.algebraMap_mem _ b) hx

end Lift

theorem PeriodCoefficientAlgebra.frame_index_descent {M c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : PeriodCoefficientAlgebra g M c B)
    (hW : ∀ f : Frame g M, period_algebra_map g (frame_index M f) ∈ (algebraMap B (period_scalar_algebra g)).range)
    (f : Frame g M) (i : polynomial_grid g) (a₀ : Der_100 g M) :
    ∃ E : Derivation ℂ (period_scalar_algebra g) (period_scalar_algebra g),
      (∀ F : polynomial_index_space_1 g, E (period_algebra_map g F) =
        period_algebra_map g (combine_polynomial_indices (Function.update (fun s => theta_constant M (f s)) i F))) ∧
      ∀ a, E (period_scalar_of_rank_data_1 M a / period_scalar_of_rank_data_1 M a₀) ∈ exists_chart_for_parameter_fiber B (period_scalar_of_rank_data_1 M) a₀ := by
  let E : Derivation ℂ (period_scalar_algebra g) (period_scalar_algebra g) :=
    ∑ t, (local_prime_weight_2 g * ((selected_row_matrix f).updateRow i (Pi.single t 1)).det) • period_scalar_derivation_1 a₀ t
  have hE : ∀ x, E x = frame_coordinate_1 f i fun t => period_scalar_derivation_1 a₀ t x := by
    intro x
    rw [show E x = Derivation.coeFnAddMonoidHom E x from rfl, map_sum, Finset.sum_apply]
    rfl
  refine ⟨E, fun F => ?_, fun a => ?_⟩
  · rw [hE, ← frame_coordinate_update_formula]
    simp only [period_derivation_coordinate_formula]
  · have hw := period_ne_zero a₀
    have hmem : ∀ r, period_derivation_coefficient 0 M r / period_derivation_coefficient 0 M a₀ ∈ exists_chart_for_parameter_fiber B (period_scalar_of_rank_data_1 M) a₀ :=
      fun r => div_coordinate_mem_chart_1 (period_scalar_of_rank_data_1 M) r a₀
    rw [hE]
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

end w_arith.AbelianHeights_1
