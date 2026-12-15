import Mathlib
import P.WittCoordinateLift_M28223
import P.ExistsQuarticDuplicationMatrix_M72940
import P.AnalyticImpliesFiniteCondition_M55562

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldSubfield_1

open IntermediateField

noncomputable section

theorem affine_height_mul_le (u v : ℂ) (hu : IsAlgebraic ℚ u) (wed_100 : IsAlgebraic ℚ v) :
    residue_matrix_condition_6.affineHeight_1 (u * v) ≤ residue_matrix_condition_6.affineHeight_1 u + residue_matrix_condition_6.affineHeight_1 v := by
  have hu' : IsIntegral ℚ u := isAlgebraic_iff_isIntegral.mp hu
  have hv' : IsIntegral ℚ v := isAlgebraic_iff_isIntegral.mp wed_100
  have h_le_73 : ∀ x ∈ ({u, v} : Set ℂ), IsIntegral ℚ x := by
    intro x hx
    rcases hx with rfl | hx
    · exact hu'
    · rw [Set.mem_singleton_iff.mp hx]; exact hv'
  haveI : Finite ({u, v} : Set ℂ) := ((Set.finite_singleton v).insert u).to_subtype
  haveI : FiniteDimensional ℚ (adjoin ℚ ({u, v} : Set ℂ)) := finiteDimensional_adjoin h_le_73
  haveI : NumberField (adjoin ℚ ({u, v} : Set ℂ)) := {}
  let u' : adjoin ℚ ({u, v} : Set ℂ) := ⟨u, subset_adjoin ℚ _ (Set.mem_insert u _)⟩
  let v' : adjoin ℚ ({u, v} : Set ℂ) :=
    ⟨v, subset_adjoin ℚ _ (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩
  have h1 : residue_matrix_condition_6.affineHeight_1 u = Height.logHeight₁ u' /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    residue_matrix_condition_6.G.WeierstrassHeights.affine_height_embedding (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) u'
  have h2 : residue_matrix_condition_6.affineHeight_1 v = Height.logHeight₁ v' /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    residue_matrix_condition_6.G.WeierstrassHeights.affine_height_embedding (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) v'
  have h3 : residue_matrix_condition_6.affineHeight_1 (u * v) = Height.logHeight₁ (u' * v') /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    residue_matrix_condition_6.G.WeierstrassHeights.affine_height_embedding (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) (u' * v')
  have hd : (0 : ℝ) < (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) := by
    exact_mod_cast Module.finrank_pos
  rw [h1, h2, h3, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le u' v') hd.le

end

end AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldSubfield_1

namespace AnalyticFieldExtensions_1.EllipticFieldExtensions

theorem elliptic_extension_property : AnalyticFieldExtensions_1.EllipticFieldExtensions.affine_height_mul_le_add_of_algebraic :=
  fun u v hu wed_100 => AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldSubfield_1.affine_height_mul_le u v hu wed_100

end AnalyticFieldExtensions_1.EllipticFieldExtensions
