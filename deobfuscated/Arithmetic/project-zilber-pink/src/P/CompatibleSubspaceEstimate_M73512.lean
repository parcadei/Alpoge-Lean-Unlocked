import P.ProjectionEqOfBracketEqZero_M34072
import P.HomIntertwinesAd_M13423
import P.OneMatrixAction_M12715
import P.CoordinateEqZeroOfSingleMemSpan_M10160
import P.HeightGrowthBoundsMono_M77963

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.IntegerMatrix
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.fib_100 PolynomialMethods PolynomialMethods.K
open PolynomialMethods.multivariate_polynomial_condition_29 (height_growth_bounds_mono_1 weight_condition_mono)
variable {F : ℕ → ℕ} {R : ℕ} {D D' E : IsHypersurfacePresentation}
variable (g : GradedFractionGenerators F)
include g
theorem compatible_subspace_estimate {c : ℕ} (c1 : c ≤ A 30 R) (h : ∀ U X, finite_index_span_condition U X → ∀ y, D.lie_subspace_compatible U y → ∃ N ≤ (X + 2) ^ c, D.subalgebra_compatibility U N) (red : PolynomialMethods.valuation_reduction_principle F) (s : HeightGrowthBounds D R)
    {U V : RootCorootAxioms D.n} {y m n} (u : D.lie_subspace_compatible U y) (v : D.lie_subspace_compatible V y) (w : D.lie_subspace_compatible (U ⊔ V) y)
    (m1 : m ≤ R) (d : D.subalgebra_compatibility U m) (n1 : n ≤ R) (e : D.subalgebra_compatibility V n) : ∃ N ≤ mem_succ_of_bounded_iteration F R, D.subalgebra_compatibility (U ⊔ V) N := by
  obtain ⟨γ, hγ, r⟩ := (red D R s).1 y u.1
  have a := fun γ h => (((canonical_heights D 3).1 γ).1 h).1
  have tr := fun U (o : D.lie_subspace_compatible U y) => (local_approximation_bound.trdeg_of_independent_coordinate_polynomials canonical_heights group_module_condition_2 (a γ hγ) o).1
  have k : ∀ U N, D.lie_subspace_compatible U y → N ≤ R → D.subalgebra_compatibility U N → finite_index_span_condition (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) ((product_coordinate_model_of_automorphic_norm g s.1).arithmetic_function_family_of_intertwining 2 * R ^ 2) := fun U N o l d => by
    obtain ⟨p, q⟩ := finite_scale_index.fib_100.exists_homogeneous_metric_data_1 (local_approximation_bound.matrix_condition_map (a γ hγ) d)
    refine InvariantSubmodule.pow_le_restrict_scalars q (tr U o) fun i => Submodule.subset_span ⟨(q.2 _).1, _, rfl, fun j => ?_⟩
    rw [show (p *ᵥ Pi.single i 1) j = p j i by simp]
    exact ((red D _ (height_growth_bounds_mono_1 s (J.id_le_prime_power_window g R))).2.1 _ _ N p r (tr U o) q j i).trans
      (by exact_mod_cast Nat.mul_le_mul_left (F (F R)) (Nat.pow_le_pow_left l 2))
  obtain ⟨N, l, exi_145⟩ := h _ _ (bounded_integral_flat_relation.ana_100 (k U m u m1 d) (k V n v n1 e)) _ (Submodule.map_sup U V (inv_height_bound_iff_mul_mem γ).mulVecLin ▸ tr _ w)
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g s.1) c 4 := ⟨c1.trans (generated_subring_le g (n := 4) (by omega) R)⟩
  refine ⟨N, l.trans (o097893 (product_coordinate_model_of_automorphic_norm g s.1) _ 99), ?_⟩
  have := local_approximation_bound.matrix_condition_map (a _ (inv_mem hγ)) exi_145
  rwa [← Submodule.map_sup, ← Submodule.map_comp, ← mulVecLin_mul, show inv_height_bound_iff_mul_mem γ⁻¹ * inv_height_bound_iff_mul_mem γ = 1 from (lift_mul_inv_and_inv_mul γ).2, mulVecLin_one,
    Submodule.map_id] at this
end ArithmeticAlgebra.IntegerMatrix
