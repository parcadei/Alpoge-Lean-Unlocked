module

public import P.ExistsIndicatorLift_M70822
public import P.LiftOfOneLe_M94315

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {η l : ℝ}

def compatible_reduction_step (D : CommonMeasureFamily W) (η l : ℝ) {j : ℕ} (G : ReductionCompatible W j) (G' q : ReductionCompatible W (j + 1)) : Prop :=
  ∃ O : PrimeLinearModel D η l G, O.Lift 1 (window_indicator η l) G' ∧ O.Lift (RationalSymplecticTransport η l) (exists_bounded_degree_map η l) q ∧
    ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, siegel_uniformization_1 L →
    dist (bounded_multiplier_of_cell_bounds W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ

variable [W.IsDense]
theorem invariant_span_of_bounded_generators (h : HomogeneousEliminationData p η l) {j : ℕ} {G : ReductionCompatible W j} (hG : Num_100 D η l j G) :
    ∃ G' q, Num_100 D η l (j + 1) G' ∧ compatible_reduction_step D η l G G' q := by
  obtain ⟨O⟩ := exists_prime_linear_model h hG
  have hx : O.Lift l.toNNReal (Set.univ.indicator fun _ => l.toNNReal)
      (fun E => l.toNNReal • reduction_compatible_succ G E) := by
    simpa [Set.indicator_univ, Pi.smul_def] using (O.unit_lift h hG).smul h hG l.toNNReal
  obtain ⟨q, hq, -⟩ := O.exists_indicator_lift h hG MeasurableSet.univ (Set.subset_univ _) hx
  have ⟨G', hG', hd⟩ := O.exists_window_indicator_lift h hG hq
  exact ⟨_, q, hG'.lie_word_functional_of_index_bounds h hG, O, hG', hq, hd⟩
structure FiltrationBreakpoints (D : CommonMeasureFamily W) (η l : ℝ) where
  G : ∀ j, ReductionCompatible W j
  q : ∀ j, ReductionCompatible W (j + 1)
  zero : G 0 = fun _ => 0
  good : ∀ j, Num_100 D η l j (G j)
  step : ∀ j, compatible_reduction_step D η l (G j) (G (j + 1)) (q j)

theorem exists_additive_lp_isometry (h : HomogeneousEliminationData p η l) : Nonempty (FiltrationBreakpoints D η l) := by
  choose mem_succ_of_bounded_iteration q hg hs using fun j G (hG : Num_100 D η l j G) => invariant_span_of_bounded_generators h hG
  let T : ∀ j, {G : ReductionCompatible W j // Num_100 D η l j G} := fun j =>
    Nat.rec ⟨_, prime_power_window_zero h⟩ (fun j G => ⟨_, hg j _ G.2⟩) j
  exact ⟨⟨fun j => (T j).1, fun j => q j _ (T j).2, rfl, fun j => (T j).2, fun j => hs j _ (T j).2⟩⟩
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
