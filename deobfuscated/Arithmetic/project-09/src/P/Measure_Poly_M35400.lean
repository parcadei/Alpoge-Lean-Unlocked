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
  let D : Data_1 M k :=
    { E'' with R := fun v => E.R v + E'.R v, int := fun v => hz v ▸ (E.int v).box (E'.int v) }
  have ranges : E''.exi_107.exi_113 p = D.exi_107.exi_113 p := by
    simpa [Mri_100.scalar_action_zero] using data_reindex_shift D E'' (.refl _) 0 (fun v => ⟨1, (one_smul K _).symm⟩)
      (fun v => by simp [D, Mri_100.scalar_action_zero]) (by simp) p 1 one_ne_zero
  exact ranges.trans (PolynomialMatrixFamilies.SmoothHomogeneousPresentation.add (D := E) (D' := E') (D'' := D) ⟨@h, hE, hle_121, hg.1, hg.2, hz, fun _ => rfl⟩ hp)
end weighted_atlas_transform
end Ari_102
