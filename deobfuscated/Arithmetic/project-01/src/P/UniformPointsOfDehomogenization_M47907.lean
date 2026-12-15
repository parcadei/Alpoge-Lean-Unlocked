import P.ResidueMatrixCondition_M90018
import P.TrdegOfIndependentCoordinatePolynomial_M10328
import P.FinrankAdjoinLeCardOfGaloisLabels_M47652
import P.CoefficientNormEstimate_M19542
import P.ExistsCommonPolynomialDenominator_M63649

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.hypersurface_transform_condition
open Matrix finite_scale_index.ClosedProjectiveEmbedding
variable {a b c : Type}
theorem dvd_of_common_eval_zero {N : ℕ+} {A B : Matrix a b ℤ} (k : local_parameter (ZMod N) A = local_parameter (ZMod N) B) (i : a) (j : b) : ((N : ℕ) : ℤ) ∣ (A - B) i j :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun k i) j).symm
def thi_100 (N : ℕ+) : compatible_residues →+* ZMod N := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N).comp compatible_residues.subtype
theorem reduce_matrix_mul_1 [Fintype b] (N : ℕ+) (A : Matrix a b compatible_residues) (B : Matrix b c compatible_residues) : pow_100 N (A * B) = pow_100 N A * pow_100 N B := Matrix.map_mul (f := thi_100 N)
theorem local_parameter_mod (N : ℕ+) (A : Matrix a b ℤ) : pow_100 N (local_parameter compatible_residues A) = local_parameter (ZMod N) A := by ext i j; exact map_intCast (thi_100 N) _
theorem uniform_points_of_dehomogenization_2 (N : ℕ+) (A : Matrix a b compatible_residues) : ∃ r, local_parameter (ZMod N) r = pow_100 N A := ⟨(pow_100 N A).map ZMod.cast, by ext i j; exact ZMod.intCast_zmod_cast _⟩
theorem local_parameter_power_sum (A : Matrix a b ℤ) : exists_nonzero_twisted_power_sum (finite_type_countable_fibre_relations A) = local_parameter ℝ A := by ext i j; exact Rat.cast_intCast _
end TorsionPoints_1.P.hypersurface_transform_condition

open Matrix finite_scale_index.ClosedProjectiveEmbedding TorsionPoints_1.P.hypersurface_transform_condition in
theorem TorsionPoints_1.P.exists_period_isogeny_data_1 (_ : TorsionPoints_1.multivariate_polynomial_condition_3) (a1 : SiegelGeometry.unlikely_intersection_height_bound_2) : TorsionPoints_1.ideal_factorization_condition_1 := by
  rintro k ι _ _ L ⟨h, τ, E, φ, rfl, hτ, hE, blo_104, hj, hm⟩
  obtain ⟨α, sp, ⟨a, b, bounded_aeval_int, f⟩, N₀, o, g⟩ := exists_quartic_duplication_matrix rfl hE blo_104
  obtain ⟨s1, s2⟩ := SiegelGeometry.number_field_prime_condition_16.symplectic_action_mem_and_intertwine SiegelGeometry.nondegenerate_matrix_conditions_hold sp hτ
  simp only [local_parameter_power_sum] at f
  refine ⟨_, ⟨s1, fun σ fx => ?_⟩, a, b, bounded_aeval_int, f _ _ _ hj (by rw [mul_neg, neg_mul]; exact congrArg Neg.neg s2)⟩
  obtain ⟨s, rfl⟩ : ∃ s : ThetaLevelHypotheses k, s.1 = σ := ⟨⟨σ, (mem_fixingSubgroup_iff _).2 fx⟩, rfl⟩
  obtain ⟨u, ⟨u', mk, hu⟩, hφ⟩ := hm s
  refine finite_scale_index.ClosedProjectiveEmbedding.symplectic_similitude_product_transport SiegelGeometry.coefficient_norm_estimate SiegelGeometry.nondegenerate_matrix_conditions_hold a1 mk sp o fun N is_compatible_lie_extension exists_monic_division_degree_bound => ?_
  obtain ⟨N, rfl⟩ : ∃ N' : ℕ+, N' = N := ⟨⟨N, is_compatible_lie_extension⟩, rfl⟩
  obtain ⟨r, hr⟩ := uniform_points_of_dehomogenization_2 N (L.ρ s)
  obtain ⟨r', hr'⟩ := uniform_points_of_dehomogenization_2 N (L.ρ s⁻¹)
  obtain ⟨c, -, hc⟩ := mk.mul N is_compatible_lie_extension
  refine g N exists_monic_division_degree_bound (u' N) r r' c (fun i => dvd_of_common_eval_zero ?_) hc (dvd_of_common_eval_zero ?_)
  · rw [local_parameter_mul, local_parameter_mul, hr, ← hu, ← local_parameter_mod, ← reduce_matrix_mul_1, ← reduce_matrix_mul_1, hφ]
  · rw [local_parameter_mul, hr, hr', ← reduce_matrix_mul_1, ← map_mul, mul_inv_cancel, map_one, ← local_parameter_mod]
    exact congrArg (pow_100 N) (Matrix.map_one _ Int.cast_zero Int.cast_one).symm
