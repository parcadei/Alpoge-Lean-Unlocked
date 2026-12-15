import P.ExistsPrimeKernelFactor_M51316
import P.ExistsGeneratorOfNonzeroImage_M50576
import P.ExistsWittLiftOfSimpleRoot_M80448
import P.CharpolySimpleRootCriterion_M33674
import P.ExistsWittHomOfRoot_M02761
import P.ResidueHomExtOfGenerator_M63563

noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module Polynomial

theorem number_field_polynomial_condition_holds_16 : exists_witt_lift_of_residue_map := by
  intro 𝔽 _ _ P ψ hP
  obtain ⟨J, θ, blo_104, h_arg_7749, hθ, h_loc_16524, hgen⟩ := exists_prime_kernel_factor P ψ hP
  obtain ⟨hr, hd⟩ := exists_generator_of_nonzero_image P ψ J θ blo_104 h_arg_7749 hθ h_loc_16524 hgen
  obtain ⟨β, hβ, h_ne_zero_1056⟩ := exists_witt_lift_of_simple_root_1 P _ (LinearMap.charpoly_monic _) (ψ θ) hr hd
  obtain ⟨τ, hτ⟩ := exists_witt_hom_of_root P θ (charpoly_simple_root_criterion P θ (ψ θ) hr hd) β hβ
  refine ⟨τ, residue_hom_ext_of_generator P _ ψ J θ blo_104 hθ h_loc_16524 hgen ?_⟩
  change (τ θ).coeff 0 = ψ θ
  rw [hτ, h_ne_zero_1056]

end w_arith.AllDegreesForm_1
