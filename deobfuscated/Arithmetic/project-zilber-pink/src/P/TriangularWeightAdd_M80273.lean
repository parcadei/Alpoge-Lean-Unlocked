module
public import P.FourierCoefficientEqZeroOfNotTriangula_M21756
public import P.TriangularWeightAdd_M68474
public import P.ConstantHasDegreeZero_M75388
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

private theorem abs_entry_le_triangular_weight_1 {m : upper_triangular_indices g → ℤ} (hm : triangular_exponent_condition m) (p : upper_triangular_indices g) :
    |m p| ≤ triangular_index_weight_1 m := by
  have hdiag : ∀ j, 0 ≤ m (diagonal_index j) := fun j => by
    have h := hm (diagonal_index j)
    change 2 * |m (diagonal_index j)| ≤ m (diagonal_index j) + m (diagonal_index j) at h
    linarith [abs_nonneg (m (diagonal_index j)), le_abs_self (m (diagonal_index j))]
  have hle : ∀ j, m (diagonal_index j) ≤ triangular_index_weight_1 m := fun j =>
    Finset.single_le_sum (f := fun k => m (diagonal_index k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

private theorem finite_bounded_triangular_indices (D B : ℕ) :
    {q : {q : ℕ × (upper_triangular_indices g → ℤ) | triangular_exponent_condition q.2} |
      q.1.1 ≤ D ∧ triangular_index_weight_1 q.1.2 ≤ B}.Finite := by
  have hfin : (Set.Iic D ×ˢ Set.pi Set.univ fun _ : upper_triangular_indices g => Set.Icc (-(B : ℤ)) B).Finite :=
    (Set.finite_Iic D).prod (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨⟨d, m⟩, hm⟩ ⟨hd, hB⟩
  exact ⟨hd, fun p _ => abs_le.mp ((abs_entry_le_triangular_weight_1 hm p).trans hB)⟩

private theorem triangular_weight_add (m m' : upper_triangular_indices g → ℤ) :
    triangular_index_weight_1 (m + m') = triangular_index_weight_1 m + triangular_index_weight_1 m' := by
  simp [triangular_index_weight_1, Finset.sum_add_distrib]

private theorem theta_summand_add_1 (M d d' : ℕ) (m m' : upper_triangular_indices g → ℤ) (x : polynomial_grid g → ℂ) :
    theta_exponential_summand M (d + d') (m + m') x = theta_exponential_summand M d m x * theta_exponential_summand M d' m' x := by
  simp only [theta_exponential_summand, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem fourier_coeff_mul_eq_zero {M : ℕ} (hM : 0 < M) {F G : polynomial_index_space_1 g} (hF : defined_over_with_bound ⊤ M F)
    (hG : defined_over_with_bound ⊤ M G) {B : ℤ} (h : ∀ d m, triangular_index_weight_1 m < B → fourier_coefficient_linear_map M d m F = 0) :
    ∀ d m, triangular_index_weight_1 m < B → fourier_coefficient_linear_map M d m (F * G) = 0 := by
  intro d₀ m₀ hm₀
  obtain ⟨J, lift_residue_coordinates_2, h_mem_952, combine_residue_coordinates_with_add_hom, -, h_loc_10918, h_arg_10122, h_le_3485⟩ := hG
  let S : Set (ℕ × (upper_triangular_indices g → ℤ)) := {q | triangular_exponent_condition q.2}
  have hfin : ∀ D B : ℕ, {i : S × J | i.1.1.1 + lift_residue_coordinates_2 i.2 ≤ D ∧ triangular_index_weight_1 (i.1.1.2 + h_mem_952 i.2) ≤ B}.Finite := by
    intro D B
    refine ((finite_bounded_triangular_indices D B).prod (h_arg_10122 D B)).subset ?_
    rintro ⟨q, j⟩ ⟨hd, hB⟩
    have h1 := triangular_index_weight_nonneg q.2
    have h2 := triangular_index_weight_nonneg (h_loc_10918 j)
    rw [triangular_weight_add] at hB
    exact ⟨⟨by omega, by linarith⟩, by omega, by linarith⟩
  have hsum : ∀ x : complex_coordinate_domain g,
      HasSum (fun i : S × J => fourier_coefficient_linear_map M i.1.1.1 i.1.1.2 F * combine_residue_coordinates_with_add_hom i.2 *
        theta_exponential_summand M (i.1.1.1 + lift_residue_coordinates_2 i.2) (i.1.1.2 + h_mem_952 i.2) x.1) ((F * G).1 x) ∧
      Summable fun i : S × J => ‖fourier_coefficient_linear_map M i.1.1.1 i.1.1.2 F * combine_residue_coordinates_with_add_hom i.2 *
        theta_exponential_summand M (i.1.1.1 + lift_residue_coordinates_2 i.2) (i.1.1.2 + h_mem_952 i.2) x.1‖ := by
    intro x
    obtain ⟨h_ne_zero_818, hFn⟩ := hF.theta_series_derivative_summable hM x
    obtain ⟨h_ne_zero_1114, h_le_7775⟩ := h_le_3485 x
    have hsupp : Function.support
        (fun q : ℕ × (upper_triangular_indices g → ℤ) => fourier_coefficient_linear_map M q.1 q.2 F * theta_exponential_summand M q.1 q.2 x.1) ⊆ S := by
      intro q hq
      by_contra h_mem_1460
      refine hq ?_
      change fourier_coefficient_linear_map M q.1 q.2 F * theta_exponential_summand M q.1 q.2 x.1 = 0
      rw [hF.fourier_coefficient_eq_zero_of_not_triangular hM q.1 h_mem_1460, zero_mul]
    let arithmetic_parameter_bound_3 : S → ℂ := fun q => fourier_coefficient_linear_map M q.1.1 q.1.2 F * theta_exponential_summand M q.1.1 q.1.2 x.1
    let polynomial_coordinate_error : J → ℂ := fun j => combine_residue_coordinates_with_add_hom j * theta_exponential_summand M (lift_residue_coordinates_2 j) (h_mem_952 j) x.1
    have h_loc_24208 : HasSum arithmetic_parameter_bound_3 (F.1 x) := (hasSum_subtype_iff_of_support_subset hsupp).mpr h_ne_zero_818
    have h_loc_15718 : Summable fun q => ‖arithmetic_parameter_bound_3 q‖ := hFn.subtype S
    have h_loc_5629 : ∀ i : S × J, fourier_coefficient_linear_map M i.1.1.1 i.1.1.2 F * combine_residue_coordinates_with_add_hom i.2 *
        theta_exponential_summand M (i.1.1.1 + lift_residue_coordinates_2 i.2) (i.1.1.2 + h_mem_952 i.2) x.1 =
        fourier_coefficient_linear_map M i.1.1.1 i.1.1.2 F * theta_exponential_summand M i.1.1.1 i.1.1.2 x.1 *
          (combine_residue_coordinates_with_add_hom i.2 * theta_exponential_summand M (lift_residue_coordinates_2 i.2) (h_mem_952 i.2) x.1) := by
      intro i
      rw [theta_summand_add_1]
      ring
    have hmul : HasSum (fun i : S × J => fourier_coefficient_linear_map M i.1.1.1 i.1.1.2 F * theta_exponential_summand M i.1.1.1 i.1.1.2 x.1 *
        (combine_residue_coordinates_with_add_hom i.2 * theta_exponential_summand M (lift_residue_coordinates_2 i.2) (h_mem_952 i.2) x.1)) (F.1 x * G.1 x) :=
      HasSum.mul (f := arithmetic_parameter_bound_3) (g := polynomial_coordinate_error) h_loc_24208 h_ne_zero_1114 (summable_mul_of_summable_norm (f := arithmetic_parameter_bound_3) (g := polynomial_coordinate_error) h_loc_15718 h_le_7775)
    have hnorm : Summable fun i : S × J => ‖fourier_coefficient_linear_map M i.1.1.1 i.1.1.2 F * theta_exponential_summand M i.1.1.1 i.1.1.2 x.1 *
        (combine_residue_coordinates_with_add_hom i.2 * theta_exponential_summand M (lift_residue_coordinates_2 i.2) (h_mem_952 i.2) x.1)‖ := Summable.mul_norm (f := arithmetic_parameter_bound_3) (g := polynomial_coordinate_error) h_loc_15718 h_le_7775
    have wed_100 : (F * G).1 x = F.1 x * G.1 x := rfl
    simp only [h_loc_5629, wed_100]
    exact ⟨hmul, hnorm⟩
  rw [period_series_of_locally_finite_weights (I := S × J) hM (fun i => (i.1.2 : triangular_exponent_condition i.1.1.2).add (h_loc_10918 i.2))
    hfin hsum d₀ m₀]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  split_ifs with hi
  · obtain ⟨-, hm⟩ := hi
    have h2 := triangular_index_weight_nonneg (h_loc_10918 i.2)
    have trace_bound_of_entry_bounds := triangular_weight_add i.1.1.2 (h_mem_952 i.2)
    rw [hm] at trace_bound_of_entry_bounds
    rw [h _ _ (by linarith), zero_mul]
  · rfl

theorem fourier_coeff_zero_of_degree_ne {M : ℕ} (hM : 0 < M) {F : polynomial_index_space_1 g} {d : ℕ}
    (hF : defined_over_with_bound ⊤ M F) (hd : period_degree_condition d F) {d' : ℕ} (h : d' ≠ d) (m : upper_triangular_indices g → ℤ) :
    fourier_coefficient_linear_map M d' m F = 0 := by
  obtain ⟨f, hf⟩ := hd
  set c : ℂ := ((d : ℂ) - d') * I with h_arg_3144
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ v : ℝ × (upper_triangular_indices g → ℝ), polynomial_phase M d' m F v =
      exp (c * v.1) * (f (matrix_of_coordinates (period_coordinates_on_grid ((0 : ℝ), v.2))) *
        exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (v.2 p + upper_triangular_weight_1 g p * I) / (M : ℂ) ^ 2))) := by
    intro v
    have hx := hf ⟨_, period_coordinates_mem_domain v⟩
    have ring_hom_ext_of_surjective_mod : holomorphic_subalgebra.exists_countable_compatible_extension F (period_coordinates_on_grid v) = F.1 ⟨period_coordinates_on_grid v, period_coordinates_mem_domain v⟩ :=
      holomorphic_subalgebra.extend_apply_coe_1 F ⟨_, period_coordinates_mem_domain v⟩
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : exp (c * v.1) = exp (v.1 * I) ^ d * exp (-(d' * v.1 * I)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, h_arg_3144]
      congr 1
      ring
    rw [polynomial_phase, ring_hom_ext_of_surjective_mod, hx, parabolic_lie_automorphism_exp_of_nilpotent_ad]
    have hb : matrix_of_coordinates (period_coordinates_on_grid v) = matrix_of_coordinates (period_coordinates_on_grid ((0 : ℝ), v.2)) := rfl
    change exp (v.1 * I) ^ d * f (matrix_of_coordinates (period_coordinates_on_grid v)) * _ * _ = _
    rw [hb]
    ring
  have hθ : ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), exp (c * θ) = 0 := by
    have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne h.symm)) I_ne_zero
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      integral_exp_mul_complex hc]
    have h1 : exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I ((d : ℤ) - d'), h_arg_3144]
      congr 1
      push_cast
      ring
    rw [h1]
    simp
  simp only [fourier_coefficient_linear_map, LinearMap.coe_mk, AddHom.coe_mk]
  refine mul_eq_zero_of_right _ ?_
  simp_rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
  rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict,
    MeasureTheory.integral_prod_mul (fun θ : ℝ => exp (c * θ)) (fun X : upper_triangular_indices g → ℝ =>
      f (matrix_of_coordinates (period_coordinates_on_grid ((0 : ℝ), X))) *
        exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (X p + upper_triangular_weight_1 g p * I) / (M : ℂ) ^ 2))), hθ, zero_mul]

end w_arith.AbelianHeights_1
