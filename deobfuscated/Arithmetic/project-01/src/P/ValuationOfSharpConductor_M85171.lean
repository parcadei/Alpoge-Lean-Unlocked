import P.SharpConductorHypotheses_M17918
import P.ExistsBoundedLocalIdealExpansion_M41528
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties_1.C
open MvPolynomial SmoothHypersurfaces_1 ProjectiveVarieties_1.E ProjectiveVarieties_1.B Set

theorem valuation_of_sharp_conductor : SharpConductorHypotheses → homogeneous_representation_of_valuation_ratios := by
  intro o N n d k R J _ _ _ _ _ _ G x y D pro_100 compatible_lift_of_unit_eval _ M e s σ he h l
  obtain ⟨l₀, x0⟩ := Function.ne_iff.1 compatible_lift_of_unit_eval.1.1
  have exists_uniform_factorial_threshold : ∀ (f : is_polynomial_map N k) m, homogeneousComponent m f ∈ exists_nsmul_mem_lattice_span (gen G) ↔ aeval x (homogeneousComponent m f) = 0 := fun f m => compatible_lift_of_unit_eval.1.2 _ m (homogeneousComponent_isHomogeneous m f)
  have z : ∀ f : is_polynomial_map N k, aeval (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) f = 0 ↔ f ∈ exists_nsmul_mem_lattice_span (gen G) := fun f => (assemble_complex_blocks.exists_bounded_local_ideal_expansion f).trans
    ⟨fun q => (congrArg (· ∈ exists_nsmul_mem_lattice_span (gen G)) (sum_homogeneousComponent f)).mp (sum_mem fun m _ => (exists_uniform_factorial_threshold f m).2 (q m)),
      fun q m => (exists_uniform_factorial_threshold f m).1 (((o.gen N k J G).2.1 (fun _ => d) pro_100.1).2.1 f q m)⟩
  have c := o.conductor N n d 0 0 k J G pro_100.1 M (RatFunc R) (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) (algebraMap R (RatFunc R) σ * RatFunc.X ^ s)
    (assemble_complex_blocks.top compatible_lift_of_unit_eval.2 x0 RatFunc.X_ne_zero RatFunc.adjoin_X) z (assemble_complex_blocks.int x0 h)
  refine assemble_complex_blocks.exists_prime_le_of_derivative_det_not_mem (H := exists_character_of_lie_compatibility (N - (n + 1)) G) (he l) (Sum.forall.2 ⟨fun a => ?_, fun a => c a.1 a.2⟩)
  rw [(z (exists_character_of_lie_compatibility (N - (n + 1)) G (Sum.inl a))).2 ((o.sat N k _).1 (Ideal.subset_span ⟨a, rfl⟩)), zero_mul]
  exact zero_mem _
end ProjectiveVarieties_1.C
