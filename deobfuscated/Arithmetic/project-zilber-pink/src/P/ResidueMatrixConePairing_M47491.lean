module
public import P.ResidueMatrixConePairing_M44785
public import P.PrimePowerSumEqSumComponents_M87564
public import P.ExistsUnitBasisImage_M90820

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone Ari_102.PrimeLocalAnalysis.FiniteMeasureModels Ari_102.PrimeLocalAnalysis.ResidueSums com_125.Field

section Cube
variable {D : Type} [Fintype D] [DecidableEq D] {Ω v : ℕ} [NeZero Ω] [NeZero v]

def coordinate_extension_equiv_1 (D : Type) (Ω v : ℕ) [NeZero Ω] [NeZero v] : mem_of_coordinate_extension D (Ω * v) ≃ mem_of_coordinate_extension D Ω × (D → Fin v) where
  toFun x := (fun j => (com_125.coordinate_extension_equiv_1 Ω v (x j)).1, fun j => (com_125.coordinate_extension_equiv_1 Ω v (x j)).2)
  invFun p := fun j => (com_125.coordinate_extension_equiv_1 Ω v).symm (p.1 j, p.2 j)
  left_inv x := by
    funext j
    simp
  right_inv p := by
    ext j
    · simp
    · simp

theorem coordinate_extension_snd_val (x : mem_of_coordinate_extension D (Ω * v)) (j : D) :
    ((coordinate_extension_equiv_1 D Ω v x).2 j).val = optional_coordinate_row Ω x j := rfl

theorem indep_coordinate_extension_components {X : characteristic_locus → mem_of_coordinate_extension D (Ω * v)} (hX : siegel_uniformization_1 X) :
    siegel_uniformization_1 (fun ω => (coordinate_extension_equiv_1 D Ω v (X ω)).1) ∧ siegel_uniformization_1 (fun ω => (coordinate_extension_equiv_1 D Ω v (X ω)).2) ∧
      Indep (fun ω => (coordinate_extension_equiv_1 D Ω v (X ω)).1) (fun ω => (coordinate_extension_equiv_1 D Ω v (X ω)).2) :=
  uniform_pair_iff.mp (siegel_uniformization_comp_equiv hX (coordinate_extension_equiv_1 D Ω v))

theorem coordinate_extension_decomposition {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (x : mem_of_coordinate_extension D (Ω * v)) :
    exists_uniform_adjoint_residual_bound b x = exists_uniform_adjoint_residual_bound b (coordinate_extension_equiv_1 D Ω v x).1 + ∑ c, (((Ω * ((coordinate_extension_equiv_1 D Ω v x).2 c).val : ℕ) : ℤ)) • b c := by
  unfold exists_uniform_adjoint_residual_bound
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← add_smul]
  congr 1
  show (((x c).val : ℕ) : ℤ) = (((((x c).val % Ω : ℕ) : ZMod Ω).val : ℕ) : ℤ) + ((Ω * ((x c).val / Ω) : ℕ) : ℤ)
  rw [ZMod.val_natCast, Nat.mod_mod]
  exact_mod_cast (Nat.mod_add_div _ _).symm

end Cube

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem residue_matrix_cone_pairing (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a)
    {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) {Γ : Type} {Z : characteristic_locus → Γ} (h_subset_72 : Indep E Z) :
    matrix_family_bilinear_form (witt_lift_matrix_condition (w.A.res P) Z) (w.exists_derivation_over_algebraic_extension.con_100 P n a E) = 0 :=
  w.exists_derivation_over_algebraic_extension.residue_matrix_cone_pairing P ha hE h_subset_72

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
