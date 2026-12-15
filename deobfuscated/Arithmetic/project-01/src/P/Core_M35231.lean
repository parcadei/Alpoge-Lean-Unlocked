import P.DifferentialGeneratingSystem_M97374
import P.CompareCompatibleMatrixImages_M23895

set_option autoImplicit false

theorem TorsionPoints_1.P.up : TorsionPoints_1.SubobjectUltraproduct := fun _ _ A _ => TorsionPoints_1.P.SchemeMorphism_1.up _ (by simp [AbelianSetting_1.specMap_1]) A.toGrp
