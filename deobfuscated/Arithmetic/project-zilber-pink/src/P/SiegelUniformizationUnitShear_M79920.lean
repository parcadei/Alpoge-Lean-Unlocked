module
public import P.FlatUltrafilterModel_M04735
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ExistsUniformTraceBound_M17797

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

def residue_product_equiv_1 (p : ℕ) [NeZero p] : ZMod (p ^ 1) ≃ ZMod p where
  toFun := admissible_ray_of_local_bounds p 0
  invFun y := (y.val : ZMod (p ^ 1))
  left_inv x := by
    have hx : x.val < p := by simpa using ZMod.val_lt x
    show (((admissible_ray_of_local_bounds p 0 x).val : ℕ) : ZMod (p ^ 1)) = x
    rw [show admissible_ray_of_local_bounds p 0 x = (x.val : ZMod p) by simp [admissible_ray_of_local_bounds], ZMod.val_natCast_of_lt hx, ZMod.natCast_zmod_val]
  right_inv y := by
    have hy : y.val < p ^ 1 := by simpa using ZMod.val_lt y
    show admissible_ray_of_local_bounds p 0 ((y.val : ZMod (p ^ 1))) = y
    rw [show admissible_ray_of_local_bounds p 0 ((y.val : ZMod (p ^ 1))) = (((y.val : ZMod (p ^ 1))).val : ZMod p) by simp [admissible_ray_of_local_bounds],
      ZMod.val_natCast_of_lt hy, ZMod.natCast_zmod_val]

variable {p : ℕ} [NeZero p]

theorem admissible_ray_zero_eq_cast (x : ZMod (p ^ 1)) : admissible_ray_of_local_bounds p 0 x = (x.cast : ZMod p) := by
  simp [admissible_ray_of_local_bounds, ZMod.natCast_val]

theorem local_ray_sub_mul (a b : ZMod (p ^ 1)) (c : ℕ) :
    admissible_ray_of_local_bounds p 0 (a - (c : ZMod (p ^ 1)) * b) = admissible_ray_of_local_bounds p 0 a - (c : ZMod p) * admissible_ray_of_local_bounds p 0 b := by
  have hd : p ∣ p ^ 1 := by simp
  rw [admissible_ray_zero_eq_cast, admissible_ray_zero_eq_cast, admissible_ray_zero_eq_cast, ZMod.cast_sub hd, ZMod.cast_mul hd,
    ZMod.cast_natCast hd]

theorem uniformization_reduce {E : characteristic_locus → ZMod (p ^ 1)} (h : siegel_uniformization_1 E) : siegel_uniformization_1 (admissible_ray_of_local_bounds p 0 ∘ E) :=
  siegel_uniformization_comp_equiv h (residue_product_equiv_1 p)

theorem uniformization_digit {E E₀ : characteristic_locus → ZMod (p ^ 1)} (h : siegel_uniformization_1 (exi_114 E E₀)) :
    siegel_uniformization_1 (exi_114 (admissible_ray_of_local_bounds p 0 ∘ E) (admissible_ray_of_local_bounds p 0 ∘ E₀)) :=
  siegel_uniformization_comp_equiv h ((residue_product_equiv_1 p).prodCongr (residue_product_equiv_1 p))

private def coordinate_triple_equiv (c : ZMod p) : ZMod p × ZMod p ≃ ZMod p × ZMod p where
  toFun x := (x.1 - c * x.2, x.2)
  invFun x := (x.1 + c * x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem siegel_uniformization_unit_shear {a b : characteristic_locus → ZMod p} (h : siegel_uniformization_1 (exi_114 a b)) (c : ZMod p) :
    siegel_uniformization_1 (exi_114 (fun ω => a ω - c * b ω) b) :=
  siegel_uniformization_comp_equiv h (coordinate_triple_equiv c)

end com_125
