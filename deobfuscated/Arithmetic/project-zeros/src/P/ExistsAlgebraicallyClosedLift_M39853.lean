module
public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.PairingResidueWeights_M05742

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {r n : ℕ}

structure ThetaMeasureExtension (S : DerivationEmbeddingInvariance D) (n : ℕ) (σ : SignOrderData r) (Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)) {J : Type}
    (y : J → SignOrderData r) (δ : ℝ) where
  η : scalar_extension_condition_1 p W.M
  frobenius_scaling_of_admissible : η.transcendental_parameter_condition
  bounded_parameter_fibers : ∀ s : OnePoint (padic_matrix_set_transform p), bou_100 Z (η.exi_113 s)
  residue_dist_le : ∀ v : marked_geometric_fiber, dist (η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (v.exists_multiple_of_eigenvalue_mem p))) (optional_residue_weight S n σ Z v) ≤ δ
  pos : ∀ u : W.M.F, admissible_parameter u → 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) η
  neg : ∀ B : FilteredNilpotentGenerators, -sign_weight p n σ - δ ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.exi_106 W)) η
  index_le_of_coeff_not_dvd : η.coefficient_bound_of_algebraic_independence ≤ sign_order_measure p n σ + δ
  gen : ∀ j, denominator_growth_condition p (y j) → ∀ v : marked_geometric_fiber, sign_order_pairing p n (y j) σ - δ ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (optional_residue_weight S n (y j) Z v)) η
  con : ∀ j, (∀ (i : Fin r) (l : ℕ), ∀ μ ∈ ima_100 p, (∃ i' l', σ i' l' μ ≠ 0) →
      y j i.castSucc l μ ≤ y j i.succ l μ + μ.toNNReal) →
    ∀ v : marked_geometric_fiber, (v = none → denominator_growth_condition p (y j)) →
      sign_order_distance p n (y j) σ - δ ≤ TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (v.exists_multiple_of_eigenvalue_mem p)) (optional_residue_weight S n (y j) Z v) η

variable (S : DerivationEmbeddingInvariance D) {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} {σ : SignOrderData r}

def ThetaMeasureExtension.exists_algebraically_closed_lift {J J' : Type} {y : J → SignOrderData r} {y' : J' → SignOrderData r} (f : J → J') (hf : ∀ j, y' (f j) = y j)
    {δ δ' : ℝ} (h_loc_4262 : δ' ≤ δ) (c : ThetaMeasureExtension S n σ Z y' δ') : ThetaMeasureExtension S n σ Z y δ where
  η := c.η
  frobenius_scaling_of_admissible := c.frobenius_scaling_of_admissible
  bounded_parameter_fibers := c.bounded_parameter_fibers
  residue_dist_le v := (c.residue_dist_le v).trans h_loc_4262
  pos := c.pos
  neg B := le_trans (by linarith) (c.neg B)
  index_le_of_coeff_not_dvd := c.index_le_of_coeff_not_dvd.trans (by linarith)
  gen j hj v := by
    have h := c.gen (f j) (by rw [hf]; exact hj) v
    rw [hf] at h
    linarith
  con j hj v wed_100 := by
    have h := c.con (f j) (by rw [hf]; exact hj) v (by rw [hf]; exact wed_100)
    rw [hf] at h
    linarith

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory
