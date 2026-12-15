module
public import P.FgAdjoinAndIsTranscendenceBasis_M22600
public import P.HomogeneousMonomialCircuit_M18918
import P.PairedIntegralsEqDiagonal_M53076

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section
open scoped NNReal
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101
open _root_.Ari_102
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p}

structure DerivationEmbeddingInvariance (D : CommonMeasureFamily W) where
  Z : (ℝ → ℝ≥0) → ∀ j, ReductionCompatible W j
  meromorphic_data : 7 ≤ p
  zero : ∀ γ E, InseparableResidueComparison p γ → siegel_uniformization_1 E → Z γ 0 E = 0
  equivariant_filtration_assignment_of_approx : ∀ γ j, InseparableResidueComparison p γ → EquivariantFiltrationAssignment (Z γ j)
  unit : ∀ γ j (β : (ZMod (p ^ j))ˣ) E, InseparableResidueComparison p γ → siegel_uniformization_1 E → Z γ j (fun ω => β * E ω) = Z γ j E
  sh : ∀ γ (n j j' : ℕ) (i : Fin 2), InseparableResidueComparison p γ → j ≤ n → j' ≤ n → j ≤ j' + i →
    PrimeResidueMeasures.HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((Z γ j).up n) ((Z γ j').up n)
  mab_100 : ∀ γ j E, InseparableResidueComparison p γ → siegel_uniformization_1 E → SquareCornerBounds (invariant_form_matrix W j E) (Z γ j E) (residue_profile_mem D j (fun _ => γ) E)
  gram : ∀ γ γ' (n j j' : ℕ) E, InseparableResidueComparison p γ → InseparableResidueComparison p γ' → j ≤ n → j' ≤ n → siegel_uniformization_1 E →
    matrix_family_bilinear_form ((Z γ j).up n E) ((Z γ' j').up n E) = (min j j' : ℕ) * pri_101 p γ γ'
  mass : ∀ γ j E, InseparableResidueComparison p γ → siegel_uniformization_1 E → matrix_family_bilinear_form (witt_lift_matrix_condition W E) (Z γ j E) = j * prime_profile_value p γ
  link : ∀ η l, PrimeLocalAnalysis.HomogeneousEliminationData p η l → exists_group_factorization η l ⊆ ima_100 p → ∀ (L : FiltrationBreakpoints D η l) j E, siegel_uniformization_1 E →
    Z (window_indicator η l) j E = L.G j E

abbrev DerivationEmbeddingInvariance.G {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) (γ : ℝ → ℝ≥0) (n j : ℕ) : ReductionCompatible W n := (S.Z γ j).up n

variable [W.IsDense] {D : CommonMeasureFamily W}

theorem bound_of_linear_weight (D : CommonMeasureFamily W) (hp : 7 ≤ p) : Nonempty (DerivationEmbeddingInvariance D) := by
  classical
  let A : ∀ γ, InseparableResidueComparison p γ → PrimeReduction_4.ReductionApproximation D γ := fun γ h => (PrimeReduction_4.nonempty_reduction_approximation D hp h).some
  exact ⟨{
    Z := fun γ j => if h : InseparableResidueComparison p γ then (A γ h).Z j else fun _ => 0
    meromorphic_data := hp
    zero := fun γ E h hE => by simp only [h, ↓reduceDIte]; exact (A γ h).exists_bounded_local_ideal_expansion hE
    equivariant_filtration_assignment_of_approx := fun γ j h => by simp only [h, ↓reduceDIte]; exact (A γ h).equivariant_filtration_assignment_of_approx j
    unit := fun γ j β E h hE => by simp only [h, ↓reduceDIte]; exact (A γ h).exists_adjoin_coeffs_of_valuation_cover β hE
    sh := fun γ n j j' i h hj hj' hi => by
      simp only [h, ↓reduceDIte]; exact (A γ h).valuation_of_directional_difference i hj hj' hi
    mab_100 := fun γ j E h hE => by simp only [h, ↓reduceDIte]; exact (A γ h).mab_100 hE
    gram := fun γ γ' n j j' E h h' hj hj' hE => by
      simp only [h, h', ↓reduceDIte]; exact (A γ h).sum_100 (A γ' h') hj hj' hE
    mass := fun γ j E h hE => by simp only [h, ↓reduceDIte]; exact (A γ h).paired_integrals_eq_diagonal hE
    link := fun η l hP hI L j E hE => by
      simp only [residue_comparison_of_window_subset hI, ↓reduceDIte]
      exact (A _ (residue_comparison_of_window_subset hI)).model_eq_of_uniformization (PrimeReduction_4.invariant_family_of_elimination hP hI L) hE }⟩

end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101
