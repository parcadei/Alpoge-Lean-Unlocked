import Mathlib
import P.DifferentialHeightData_M94773
import P.PeriodCoordinateListHolds_M61749
import P.ToRealMul_M50828
import P.CoefficientNormEstimate_M19542
import P.CoordinateDegreeHolds_M79144
import P.DifferentialHeightDataMono_M70020
import P.BinaryPolynomialRelations_M87296
import P.ArithmeticPolynomialEstimate_M06889
import P.PolynomialConditionOfMatrixSubmodule_M67527

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma eq_zero_of_trace_orthogonal_1 (period_coordinates_2 : period_coordinate_list) (trace_nondegenerate : lie_trace_nondegeneracy) {𝔩 : Lie g} {τ : WittCoordinateLift g}
    (hN : lie_subspace_compatible 𝔩 τ) {W : upper_half_plane_relation g ℚ} (hW : W ∈ 𝔩) (hWY : ∀ Y ∈ 𝔩, (W * Y).trace = 0) : W = 0 := by
  have hR : toR W ∈ derivation_residue_set 𝔩 := Submodule.subset_span ⟨W, hW, rfl⟩
  have h_loc_2977 : ∀ Z ∈ derivation_residue_set 𝔩, (toR W * Z).trace = 0 := by
    intro Z int_109
    have hZ' : Z ∈ real_span_of_rational_matrices {A : upper_half_plane_relation g ℚ | ∀ B ∈ ({W} : Set (upper_half_plane_relation g ℚ)), (B * A).trace = 0} :=
      Submodule.span_mono (Set.image_mono fun Y hY B hB => by
        rw [Set.mem_singleton_iff.mp hB]; exact hWY Y hY) int_109
    exact ((period_coordinates_2 g).2.1 {W} Z).1 hZ' W rfl
  have h0 : toR W = 0 := (trace_nondegenerate g 𝔩 τ hN).2.1 _ hR h_loc_2977
  ext i j
  have := congrFun (congrFun h0 i) j
  simpa [toR] using this

private lemma exists_integral_denominator_2 (X : upper_half_plane_relation g ℚ) : ∃ (B : upper_half_plane_relation g ℤ) (k : ℤ), k ≠ 0 ∧ exists_derivation_over_algebraic_extension B = (k : ℚ) • X := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ)
    (Finset.univ : Finset (power_series_order_ideal g × power_series_order_ideal g)) (fun p => X p.1 p.2)
  choose z hz using fun p : power_series_order_ideal g × power_series_order_ideal g => hb p (Finset.mem_univ p)
  refine ⟨Matrix.of fun i j => z (i, j), b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  ext i j
  have := hz (i, j)
  simp only [algebraMap_int_eq, eq_intCast] at this
  simp [exists_derivation_over_algebraic_extension, this, zsmul_eq_mul]

private def bounded_matrix_locus (N : ℕ) (v : HomogeneousDerivationPolynomial g ℤ) : Set (upper_half_plane_relation g ℚ) :=
  {X | ∃ (B : upper_half_plane_relation g ℤ) (k : ℤ), k ≠ 0 ∧ exists_derivation_over_algebraic_extension B = (k : ℚ) • X ∧ (N : ℚ) • exists_derivation_over_algebraic_extension B = exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v B)}

private lemma exists_integral_lie_element (period_coordinates_2 : period_coordinate_list) (trace_nondegenerate : lie_trace_nondegeneracy) {𝔩 : Lie g} {τ : WittCoordinateLift g} (hN : lie_subspace_compatible 𝔩 τ)
    {N : ℕ} (lie_103 : 0 < N) {v : HomogeneousDerivationPolynomial g ℤ}
    (wed_100 : ∀ A : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v A) ∈ 𝔩 ∧
      ∀ Y ∈ 𝔩, (((N : ℚ) • exists_derivation_over_algebraic_extension A - exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v A)) * Y).trace = 0) (X : upper_half_plane_relation g ℚ) :
    X ∈ 𝔩 ↔ X ∈ bounded_matrix_locus N v := by
  constructor
  · intro hX
    obtain ⟨B, k, hk, hB⟩ := exists_integral_denominator_2 X
    refine ⟨B, k, hk, hB, ?_⟩
    have weight_le : exists_derivation_over_algebraic_extension B ∈ 𝔩 := hB ▸ 𝔩.smul_mem (k : ℚ) hX
    have hW : (N : ℚ) • exists_derivation_over_algebraic_extension B - exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v B) ∈ 𝔩 :=
      𝔩.sub_mem (𝔩.smul_mem _ weight_le) (wed_100 B).1
    exact sub_eq_zero.mp (eq_zero_of_trace_orthogonal_1 period_coordinates_2 trace_nondegenerate hN hW (wed_100 B).2)
  · rintro ⟨B, k, hk, hB, hNB⟩
    have hm : ((N : ℚ) * k) • X ∈ 𝔩 := by
      rw [mul_smul, ← hB, hNB]; exact (wed_100 B).1
    have eva_108 : ((N : ℚ) * k) ≠ 0 := mul_ne_zero (by exact_mod_cast lie_103.ne') (by exact_mod_cast hk)
    have h := 𝔩.smul_mem ((N : ℚ) * k)⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ eva_108, one_smul] at h

private lemma finite_bounded_int_mv_polynomials (K : ℝ) : {v : HomogeneousDerivationPolynomial g ℤ | ∀ a b, |(v a b : ℝ)| ≤ K}.Finite := by
  set M : ℤ := ⌈K⌉
  refine ((Set.finite_Icc (fun _ : (power_series_order_ideal g × power_series_order_ideal g) × (power_series_order_ideal g × power_series_order_ideal g) => -M) fun _ => M).image
    fun f => Matrix.of fun a b => f (a, b)).subset ?_
  intro v wed_100
  refine ⟨fun p => v p.1 p.2, ⟨fun p => ?_, fun p => ?_⟩, rfl⟩
  · have h := (abs_le.mp ((wed_100 p.1 p.2).trans (Int.le_ceil K))).1
    have : ((-M : ℤ) : ℝ) ≤ (v p.1 p.2 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have h := (abs_le.mp ((wed_100 p.1 p.2).trans (Int.le_ceil K))).2
    exact_mod_cast h

private lemma finite_compatible_lie_subspaces (period_coordinates_2 : period_coordinate_list) (trace_nondegenerate : lie_trace_nondegeneracy) (hS : unlikely_intersection_height_bound) (g : ℕ) (c : ℝ) (N : ℕ) (hc : 0 < c) :
    {𝔩 : Lie g | subalgebra_compatibility (𝔩 : Set (upper_half_plane_relation g ℚ)) N ∧ ∃ τ, Med_100 c τ ∧ lie_subspace_compatible 𝔩 τ}.Finite := by
  obtain ⟨C, hC⟩ := hS g c hc
  refine ((finite_bounded_int_mv_polynomials (C * N ^ 2)).biUnion fun v _ => Set.Subsingleton.finite
    (s := {𝔩 : Lie g | 0 < N ∧ ∃ τ, lie_subspace_compatible 𝔩 τ ∧ ∀ A : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v A) ∈ 𝔩 ∧
      ∀ Y ∈ 𝔩, (((N : ℚ) • exists_derivation_over_algebraic_extension A - exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v A)) * Y).trace = 0}) ?_).subset ?_
  · rintro 𝔩 ⟨lie_103, τ, hN, wed_100⟩ h_arg_6425 ⟨-, τ', hN', hv'⟩
    ext X
    rw [exists_integral_lie_element period_coordinates_2 trace_nondegenerate hN lie_103 wed_100, exists_integral_lie_element period_coordinates_2 trace_nondegenerate hN' lie_103 hv']
  · rintro 𝔩 ⟨hD, τ, hτ, hN⟩
    obtain ⟨v, hvb, wed_100⟩ := hC 𝔩 τ N hτ hN hD
    exact Set.mem_biUnion hvb ⟨hD.1, τ, hN, wed_100⟩

theorem multivariate_polynomial_hypothesis_holds : multivariate_polynomial_hypothesis_2 := by
  intro g c N hc
  exact finite_compatible_lie_subspaces period_coordinate_list_holds lie_trace_nondegenerate (polynomial_condition_of_matrix_submodule coefficient_norm_estimate period_coordinate_list_holds lie_trace_nondegenerate coordinate_degree_holds type_a_root_relations_1 binary_polynomial_relations arithmetic_polynomial_estimate) g c N hc

end SiegelGeometry
