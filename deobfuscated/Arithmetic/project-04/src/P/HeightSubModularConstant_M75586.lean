module
public import P.KroneckerReductionHypotheses_M40439
import P.HeightMulLe_M99787

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem height_sub_modular_constant_1 {K : Type} [Field K] [NumberField K] (x : K) : ht (x - 1728) ≤ ht x + Real.log 3456 := by
  have h1728 : ht (1728 : K) = Real.log 1728 := by
    have hc : (1728 : K) = ((1728 : ℤ) : K) := by norm_num
    rw [hc, height_int_cast_1]
    norm_num
  have exh_100 : Real.log 1728 + Real.log 2 = Real.log 3456 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  calc ht (x - 1728) ≤ ht x + ht (1728 : K) + Real.log 2 := height_sub_le_1 x 1728
    _ = ht x + Real.log 3456 := by rw [h1728, add_assoc, exh_100]

end Corollaries_1
