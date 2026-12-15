module

public import P.EtaleSolutionProductRatio_M96269
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Fin_101
variable {R : Type} [CommRing R] {M N P : Fin_101.{u} R}
open MetricCone
section h_arg_8475
variable (φ : M.toint_102.Hom N.toint_102) (h : ∀ A : M.Sub Unit, eta_100 (M := N) (φ.app Unit A) = eta_100 A)
@[simp] theorem map_filtration_step_2 (x : M.F) (a : ℝ) : (map_mem_cone_of_maps_generators φ h x).step a = φ.app Unit (x.step a) := rfl
theorem isometry_cone_map : Isometry (map_mem_cone_of_maps_generators φ h) :=
  Mri_100.isometry_ultraproduct_transfer _ h φ.app_top φ.app_inf
theorem map_binary_sum (x y : M.F) : map_mem_cone_of_maps_generators φ h (x ⊞₂ y) = map_mem_cone_of_maps_generators φ h x ⊞₂ map_mem_cone_of_maps_generators φ h y :=
  Mri_100.transfer_binary_sum _ h _ φ.app_inf x y
theorem map_cone_smul (t : ℝ≥0) (x : M.F) : map_mem_cone_of_maps_generators φ h (t • x) = t • map_mem_cone_of_maps_generators φ h x :=
  Mri_100.filtration_map_smul_1 _ h _ t x
theorem cone_map_zero : map_mem_cone_of_maps_generators φ h 0 = 0 :=
  Mri_100.order_transfer_zero _ h _
theorem pairing_map_map (x y : M.F) : matrix_family_bilinear_form (map_mem_cone_of_maps_generators φ h x) (map_mem_cone_of_maps_generators φ h y) = matrix_family_bilinear_form x y :=
  Mri_100.bilinear_form_transfer _ h _ φ.app_inf x y
theorem map_preserves_theta_level (x : M.F) : (map_mem_cone_of_maps_generators φ h x).exists_computable_theta_level = x.exists_computable_theta_level :=
  Mri_100.filtration_map_level _ h _ x
theorem map_prime_weight (A : ℝ≥0) (x : M.F) : map_mem_cone_of_maps_generators φ h (x.prime_weight_bound_of_uniform_estimate A) = (map_mem_cone_of_maps_generators φ h x).prime_weight_bound_of_uniform_estimate A :=
  Mri_100.transfer_smul_1 _ h _ A x
theorem compatible_pair_map_iff {x x' : M.F} (e : Mri_100.compatible_ring_filtrations x x') : Mri_100.compatible_ring_filtrations (map_mem_cone_of_maps_generators φ h x) (map_mem_cone_of_maps_generators φ h x') :=
  e.ultraproduct_order_hom_transfer _ h _ <| (isometry_cone_map φ h).dist_eq x x'
end h_arg_8475

structure AdmissibleSubobjectAction (G : Type) [Group G] (M : Fin_101.{u} R) extends int_102.AdmissibleSubobjectAction G M.toint_102 where
  eta_100 : ∀ g ι [Fintype ι] (S : M.Sub ι), Fin_101.eta_100 (M := M) ((hom g).app ι S) = Fin_101.eta_100 S
namespace AdmissibleSubobjectAction
variable {G : Type} [Group G] (a : AdmissibleSubobjectAction G M)
theorem action_measure_preserving (g : G) : is_measure_preserving (a.hom g) := a.eta_100 g
def adjoint_sub_eq_smul_imaginary_unit (g : G) (x : M.F) : M.F := map_mem_cone_of_maps_generators (a.hom g) (a.eta_100 g Unit) x
@[simp] theorem step_eq_1 (g : G) (x : M.F) (c : ℝ) :
    (a.adjoint_sub_eq_smul_imaginary_unit g x).step c = (a.hom g).app Unit (x.step c) := rfl
theorem unit_action_apply (x : M.F) : a.adjoint_sub_eq_smul_imaginary_unit 1 x = x :=
  Mri_100.ext <| funext fun _ => a.one Unit _
theorem action_mul_apply_1 (g h : G) (x : M.F) : a.adjoint_sub_eq_smul_imaginary_unit (g * h) x = a.adjoint_sub_eq_smul_imaginary_unit g (a.adjoint_sub_eq_smul_imaginary_unit h x) :=
  Mri_100.ext <| funext fun _ => a.mul g h Unit _
@[reducible] def weight_space_action : MulAction G M.F where
  smul := a.adjoint_sub_eq_smul_imaginary_unit
  one_smul := a.unit_action_apply
  mul_smul := a.action_mul_apply_1
theorem shadow_map_add_pair (g : G) (x y : M.F) : a.adjoint_sub_eq_smul_imaginary_unit g (x ⊞₂ y) = a.adjoint_sub_eq_smul_imaginary_unit g x ⊞₂ a.adjoint_sub_eq_smul_imaginary_unit g y :=
  map_binary_sum _ _ x y
theorem adjoint_difference_zero (g : G) : a.adjoint_sub_eq_smul_imaginary_unit g 0 = 0 :=
  cone_map_zero _ _
def exi_108 {H : Type} [Group H] (f : H →* G) : AdmissibleSubobjectAction H M := ⟨a.toAdmissibleSubobjectAction.exi_108 f, fun h => a.eta_100 (f h)⟩
@[simp] theorem adjoint_pullback_apply {H : Type} [Group H] (f : H →* G) (h : H) (x : M.F) :
    (a.exi_108 f).adjoint_sub_eq_smul_imaginary_unit h x = a.adjoint_sub_eq_smul_imaginary_unit (f h) x := rfl
end AdmissibleSubobjectAction
end Fin_101

end Ari_102
