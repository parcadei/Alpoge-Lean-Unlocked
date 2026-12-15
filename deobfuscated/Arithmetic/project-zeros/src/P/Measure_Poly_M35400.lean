module
public import P.DataReindexShift_M26028
public import P.ProjectiveImageCriterion_M17294
import P.ArithmeticCompatibilityOfThreeComparis_M54693

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ}

def Indep (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), int_102.GeneratedSublattice 𝒰 ι S → int_102.GeneratedSublattice 𝒰' κ T →
    Fin_101.eta_100 (M := M) (S.sum_bilinear_columns_mul_transpose T) = Fin_101.eta_100 S * Fin_101.eta_100 T
theorem add [Infinite K] {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') (E E' E'' : Data_1 M k)
    (hE : ∀ v a, int_102.GeneratedSublattice 𝒰 Unit ((E.z v).step a)) (hle_121 : ∀ v a, int_102.GeneratedSublattice 𝒰' Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v) (p : K × K) (hp : p ≠ 0) :
    E''.exi_107.exi_113 p = E.exi_107.exi_113 p ⊞₂ E'.exi_107.exi_113 p := by
  let D : Data_1 M k := ⟨E''.g, E''.det, E''.exists_uniform_weight_relation, E''.z, fun v => E.R v + E'.R v,
    fun v => by rw [hz v]; exact (E.int v).box (E'.int v)⟩
  have hs : PolynomialMatrixFamilies.SmoothHomogeneousPresentation 𝒰 𝒰' E E' D :=
    { prod := fun _ _ _ _ S T hS hT => h S T hS hT, word := hE, step_mem := hle_121, g' := hg.1, g'' := hg.2,
      z := hz, R := fun _ => rfl }
  simpa [hs.add hp] using data_reindex_shift D E'' (.refl _) 0 (fun _ => ⟨1, by simp [D]⟩) (fun _ => by simp [D])
    (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
end weighted_atlas_transform
end Ari_102
