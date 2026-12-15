import P.AnalyticCoordinateData_M41451
import P.ReindexSigmaOfAdmissible_M78981

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.analytic_matrix_data
open Matrix Complex SiegelGeometry

variable {g r : ℕ}

theorem admissible_coefficient_condition (M : ℕ) (k : is_admissible_complex_matrix g r M) : analytic_level_condition M fun T => co M T k := by
  let a : Fin g → ℚ := fun j => -(((k.2 (.inr j) : ℕ) : ℚ) / M)
  let b : Fin g → ℚ := fun j => ((k.2 (.inl j) : ℕ) : ℚ) / M
  refine ⟨fun j => ((k.2 (.inr j) : ℕ) : ℤ), fun j => k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0,
    fun n => ex ((∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) : ℂ), fun j => ?_, fun n => ?_,
    fun T => tsum_congr fun n => ?_⟩
  · rcases k with ⟨_ | p, c⟩
    · exact Or.inl rfl
    · simp only [Option.elim]
      split_ifs <;> simp
  · dsimp only
    generalize (∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) = x
    rw [ex, Complex.norm_exp]
    simp
  · have key : ∀ u u' : Fin (g + r) → ℂ, u = u' → ∀ x y z : ℂ, x - y = z →
        ex (u ⬝ᵥ T *ᵥ u / 2 + x - y) = ex z * exp (2 * Real.pi * I * (u' ⬝ᵥ T *ᵥ u' / 2)) := by
      rintro u _ rfl x y _ rfl
      rw [ex, ex, ← Complex.exp_add]
      congr 1
      ring
    refine key _ _ (funext fun j => ?_) _ _ _ ?_
    · induction j using Fin.addCases with
      | left i => simp [eva_110, sub_eq_add_neg]
      | right j =>
        rcases k with ⟨_ | p, c⟩
        · simp [eva_110]
        · simp only [eva_110, Fin.addCases_right, Sum.elim_inr, Option.elim]
          split_ifs <;> simp
    · simp [a, b, dotProduct, Fin.sum_univ_add]

theorem reduced_period_matrix_bound {c : ℝ} {T : WittCoordinateLift (g + r)} (h : period_matrix_bound_3 c T) : ReducedPeriodMatrixBounds c (1 + g * (1 + g) + g) T := by
  obtain ⟨h0, ⟨h1, h2, h3, h4, h5⟩, abv_100, h7⟩ := h
  have symmetric_shear_conjugation : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have g1 : (0 : ℝ) ≤ g * (1 + g) := by positivity
  have hV : ∀ a j, |(((local_component_lifting T).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates T).map im) a j| ≤ 1 := fun a j => by
    simpa [elliptic_quotient_parameter] using abv_100 (.inr a) j
  have cont_diff_at_smul_fderiv_apply : ∀ (x y : Fin g → ℝ) (B : ℝ), (∀ a, |x a| ≤ 1) → (∀ a, |y a| ≤ B) → |∑ a, x a * y a| ≤ g * B := by
    intro x y B hx hy
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) fun a _ => (abs_mul (x a) (y a)).le.trans
      ((mul_le_of_le_one_left (abs_nonneg _) (hx a)).trans (hy a))
  have hz : ∀ a j, |(adjoint_conjugate_bracket_coordinates T a j).re| ≤ 1 + g := fun a j => by
    have evr_100 : |(adjoint_conjugate_bracket_coordinates T a j).re - ∑ b, (local_component_lifting T a b).re * (((local_component_lifting T).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates T).map im) b j| ≤ 1 :=
      abv_100 (.inl a) j
    have blm_100 := abs_le.1 (cont_diff_at_smul_fderiv_apply _ _ 1 (fun b => (h5 a b).trans (by norm_num)) fun b => hV b j)
    rw [abs_le] at evr_100 ⊢
    constructor <;> linarith [evr_100.1, evr_100.2, blm_100.1, blm_100.2]
  refine ⟨h0.1, fun a b => ?_, h2, h3, h4, _, hV, fun a j => ?_⟩
  · induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b => exact (h5 a b).trans (by linarith)
      | right j => exact (hz a j).trans (by linarith)
    | right i =>
      induction b using Fin.addCases with
      | left b =>
        rw [h0.1.apply]
        exact (hz b i).trans (by linarith)
      | right j =>
        have e : (is_semisimple_ad_of_commuting T i j).re = (T (Fin.natAdd g i) (Fin.natAdd g j)).re +
            2⁻¹ * (∑ a, elliptic_quotient_parameter T (.inr a) i * (adjoint_conjugate_bracket_coordinates T a j).re + ∑ a, elliptic_quotient_parameter T (.inr a) j * (adjoint_conjugate_bracket_coordinates T a i).re) := by
          simp [is_semisimple_ad_of_commuting, exists_nonzero_twisted_power_sum, Matrix.mul_apply, toRows₂, mul_comm, mul_add]
        have evr_100 := abs_le.1 (h7 i j)
        have blm_100 := abs_le.1 (cont_diff_at_smul_fderiv_apply _ _ _ (fun a => abv_100 (.inr a) i) fun a => hz a j)
        have def_100 := abs_le.1 (cont_diff_at_smul_fderiv_apply _ _ _ (fun a => abv_100 (.inr a) j) fun a => hz a i)
        rw [abs_le]
        constructor <;> linarith [evr_100.1, evr_100.2, blm_100.1, blm_100.2, def_100.1, def_100.2]
  · have := mul_nonsing_inv_cancel_left ((local_component_lifting T).map im) ((adjoint_conjugate_bracket_coordinates T).map im)
      ((isUnit_iff_isUnit_det _).1 h1.2.isUnit)
    exact (congrFun (congrFun this a) j).symm

theorem polynomial_bound_of_siegel_count (h0 : SiegelGeometry.Count_1.analytic_polynomial_comparison_1) (hch : SiegelGeometry.Count_1.valuation_subring_cover_condition) (ha : SiegelGeometry.Count_1.analytic_at_of_summable_monomial_majorant) : local_coordinate_solution_condition := by
  intro g r M δ c ε ι L κ β _ _ _ _ hM hc hε
  obtain ⟨C, hC⟩ := theta_family_analytic_estimate h0 hch ha M hM δ ι L κ β (co M) (admissible_coefficient_condition M) hε hc
    (show (0 : ℝ) ≤ 1 + g * (1 + g) + g by positivity)
  refine ⟨C, fun X S v f R hX h1 h2 hS hA hcard => ?_⟩
  obtain ⟨p, hp, p', hp', hG⟩ := hC X S v f R hX h1 h2 (fun p hp => ⟨reduced_period_matrix_bound (hS p hp).1, (hS p hp).2⟩) hA hcard
  obtain ⟨T, d, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7⟩ := symmetric_vanishing_criterion hG (show 0 < c * c / (g + 1) by positivity)
  refine ⟨p, hp, p', hp', T, d, ⟨fun q => a1 q.1 q.2, fun t ht => ⟨(a7 t ht).1, (a7 t ht).1.submatrix _, ?_⟩⟩,
    a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, fun t ht => (a7 t ht).2.2⟩
  obtain ⟨-, blm_100, -, par_102, -⟩ := (hS p hp).1.2.1
  refine SiegelGeometry.Count_1.positive_definite_imaginary_part_nearby (τ := local_component_lifting p) (mul_pos hc hc) (fun m => le_trans ?_ (par_102 m))
    ((a7 t ht).1.submatrix _) fun a b => (a7 t ht).2.1 _ _
  rw [mul_assoc, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_right (blm_100 a) (sq_nonneg _)) hc.le

end is_admissible_matrix.analytic_matrix_data
