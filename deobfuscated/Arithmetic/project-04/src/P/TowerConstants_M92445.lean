import P.SqLeSumNormPowSq_M53664
import P.SumOverCompatiblePlaces_M62027
import P.InertiaActionOfFiniteOrder_M82492
import P.NumberFieldCoordinateConditions_M42693
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

namespace CompatibleThetaTower
variable {S : DerivationEmbeddingInvariance base_field} {Ω : Type} [Field Ω] [Algebra base_field Ω] (T : CompatibleThetaTower S Ω)
end CompatibleThetaTower

structure Tow_100 (S : DerivationEmbeddingInvariance base_field) (x : S.ι → base_field) (σ : RationalUltrascale) (Ω : Type) [Field Ω] [Algebra base_field Ω] extends CompatibleThetaTower S Ω where
  n : σ.I → ℕ
  cmp : σ.separates_subsets S.d n
  e : σ.WittCoordinateLift Ω
  mem : ∀ u i, w u i ∈ e.O
  val : ∀ u i, e.val (w u i) = σ.mem_of_iterate_smul_relation S x (fun j => n j - u) i
  faithful : ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → aeval (σ.mem_of_iterate_smul_relation S x n) P = 0 → aeval (w 0) P = 0
  small : ∀ z ∈ Z, σ.projective_point_field_condition (e.val z)

end
end ValuedFieldExtensions_6
