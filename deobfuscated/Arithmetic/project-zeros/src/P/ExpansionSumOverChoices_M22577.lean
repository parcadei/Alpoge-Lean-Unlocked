module

public import P.LocalValuationTransfer_M87689
public import P.ExistsBoundAfterMatrixMap_M00506
import P.Value_M59074

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace finite_index_family_2
variable {g k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem expansion_sum_over_choices {ι : Type} [Fintype ι] [DecidableEq ι] (B : EquivariantResidueModel g → ι → (MarkedLabel → Q) → ℚ) :
    exists_biquadratic_expansion (fun s => ∑ i, B s i) = ∑ i : EquivariantResidueModel g → ι, exists_biquadratic_expansion fun s => B s (i s) :=
  NaturalScalarFamilyCondition.expansion_sum_over_choices B
theorem abs_expansion_le_prod_sum_abs (B : EquivariantResidueModel g → (MarkedLabel → Q) → ℚ) (x) : |(exists_biquadratic_expansion B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| :=
  NaturalScalarFamilyCondition.abs_expansion_le_prod_sum_abs B x
theorem evaluation_value_le_sum {P : Type} (F : MonotoneTensorFunctional P) (B : EquivariantResidueModel g → (MarkedLabel → Q) → ℚ) (Φ : PairedFrameCondition g → P) :
    F.val (is_term_eval_section (exists_biquadratic_expansion B) (Φ ∘ measure_condition_of_local_transfer)) ≤ ∑ s, F.val (is_term_eval_section (B s) (Φ ∘ marked_residue_condition s)) :=
  NaturalScalarFamilyCondition.evaluation_value_le_sum F B Φ

variable (L : Fin 3 → (MarkedLabel → Q) → ℚ)

theorem product_comap_sum_formula (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    prime_bound_finset_combination L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * com_108 L k τ M z :=
  NaturalScalarFamilyCondition.product_comap_sum_formula L τ hμ z
theorem comap_congr (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : MarkedLabel → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : com_108 L k τ M z = com_108 L k τ M z' :=
  NaturalScalarFamilyCondition.comap_congr L τ M h

theorem exists_dual_tangent_expansion {e b : ℝ} (h : MatrixSplittingConditions L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (Moc_101 g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * exists_uniform_valuation_bound_of_is_algebraic j (exists_finite_coordinates_of_rel_prime g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ local_derivation_defect_le g k j A A',
          (family_comparison_of_pointwise (X := fun _ _ => Fin k → Q) (fun i => bal_100 L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') :=
  NaturalScalarFamilyCondition.exists_dual_tangent_expansion h g k j A A' θ

theorem power_bound_reindex_product [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ e : Moc_101 (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : Moc_101 a → Fin n → Q,
      exists_uniform_valuation_bound_of_is_algebraic n (exists_finite_coordinates_of_rel_prime a Q) x = exists_uniform_valuation_bound_of_is_algebraic j (exists_finite_coordinates_of_rel_prime (a * h) (Fin k → Q)) fun e => r e (x (rescale_ultrascale e)) :=
  NaturalScalarFamilyCondition.power_bound_reindex_product hn

end finite_index_family_2

end Ari_102
