module

public import P.VariableConditionExtend_M12880
public import P.ProductTransferLeft_M99404
public import P.ScaledPairSumEqIff_M89896
public import P.PairedIntegralsEqDiagonal_M76592
import P.TendstoOfControlledProduct_M12280

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations

variable {I I' : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix} {j : ℕ}

theorem configuration_level_of_eventual (hx : x.EventualResidueModel) : configuration_level_condition x (exists_uniform_witnesses x) :=
  PeriodMatrix.configuration_level_of_eventual hx
theorem witnesses_subset_level {E : Finset ℝ} (h : configuration_level_condition x E) : exists_uniform_witnesses x ⊆ E :=
  PeriodMatrix.witnesses_subset_level h
theorem configuration_integral_poly_data : (configuration_valuation_transfer I j configuration_space.exists_bounded_local_ideal_expansion).Int_103 :=
  PeriodMatrix.configuration_integral_poly_data
theorem valuation_transfer_scale_equiv (hx : x.EventualResidueModel) {y : ℝ} (hy : 0 ≤ y) :
    (configuration_valuation_transfer I j (configuration_condition_transform x y)).Eqv ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale y) :=
  PeriodMatrix.valuation_transfer_scale_equiv hx hy
theorem valuation_transfer_equiv_transpose : (configuration_valuation_transfer I j x).flat_condition_transpose.Eqv (configuration_valuation_transfer I j x) :=
  PeriodMatrix.valuation_transfer_equiv_transpose
theorem valuation_cover_tendsto_zero (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) :
    Tendsto (fun j => (configuration_valuation_transfer I j x).inv_product_pos_and_le_inv_mul_pow) atTop (𝓝 0) :=
  PeriodMatrix.valuation_cover_tendsto_zero I x
theorem configuration_transfer_bound (F : Flat) {x y : configuration_space indexed_three_by_three_matrix} (hx : configuration_constraint I x) (hy : configuration_constraint I y)
    {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (exi_114 s (configuration_valuation_transfer I j y) (configuration_valuation_transfer I j x)).ex F s ≤ B :=
  PeriodMatrix.configuration_transfer_bound F hx hy hs

theorem disjoint_configuration_matrix_bound (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix)) (a : ι → Tag (configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, configuration_constraint I (b k).c.1 ∧ configuration_constraint I' (b k).c.2)
    (ha : ∀ i, configuration_constraint I (a i).c.1 ∧ configuration_constraint I' (a i).c.2) {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (homogeneous_zero_of_linear_tests 1 (fun k => (configuration_valuation_transfer (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (configuration_valuation_transfer (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (homogeneous_zero_of_linear_tests 1 (fun k => ((configuration_valuation_transfer I j (b k).c.1).mul (configuration_valuation_transfer I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((configuration_valuation_transfer I j (a i).c.1).mul (configuration_valuation_transfer I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P :=
  PeriodMatrix.disjoint_configuration_matrix_bound F hd b a m hb ha hη

theorem exists_flat_preserving_scaling (F : Flat) : ∃ r, preserves_flat F r ∧ r.MatrixNormScaling :=
  PeriodMatrix.exists_flat_preserving_scaling F

theorem preserves_flat.flat_condition_transpose {F F' : Flat} (hm : flat_compatible F F') {r} (h : preserves_flat F r) :
    preserves_flat F' r.flat_condition_transpose :=
  PeriodMatrix.transpose_preserves_flat hm h

end Ari_102.FiniteConfigurations
