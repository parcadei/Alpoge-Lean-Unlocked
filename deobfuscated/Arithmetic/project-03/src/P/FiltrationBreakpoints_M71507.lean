module

public import P.ExistsIndicatorLift_M76836
public import P.LiftOfOneLe_M52542

@[expose] public section

open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {η l : ℝ}

def compatible_reduction_step (D : CommonMeasureFamily W) (η l : ℝ) {j : ℕ} (G : ReductionCompatible W j) (G' q : ReductionCompatible W (j + 1)) : Prop :=
  ∃ O : PrimeLinearModel D η l G, O.Lift 1 (window_indicator η l) G' ∧ O.Lift (RationalSymplecticTransport η l) (exists_bounded_degree_map η l) q ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, siegel_uniformization_1 L →
    dist (bounded_multiplier_of_cell_bounds W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ

variable [W.IsDense]
theorem invariant_span_of_bounded_generators (h : HomogeneousEliminationData p η l) {j : ℕ} {G : ReductionCompatible W j} (hG : Num_100 D η l j G) :
    ∃ G' q, Num_100 D η l (j + 1) G' ∧ compatible_reduction_step D η l G G' q := by
  obtain ⟨O⟩ := exists_prime_linear_model h hG
  have hf : O.Lift l.toNNReal (Set.univ.indicator fun _ => l.toNNReal) fun E => l.toNNReal • reduction_compatible_succ G E := by
    have := (O.unit_lift h hG).smul h hG l.toNNReal
    convert this using 1
    · simp
    · funext μ; simp
  obtain ⟨q, hq, -⟩ := O.exists_indicator_lift h hG MeasurableSet.univ (Set.subset_univ _) hf
  obtain ⟨G', hG', hρ⟩ := O.exists_window_indicator_lift h hG hq
  exact ⟨G', q, hG'.lie_word_functional_of_index_bounds h hG, O, hG', hq, hρ⟩

structure FiltrationBreakpoints (D : CommonMeasureFamily W) (η l : ℝ) where
  G : ∀ j, ReductionCompatible W j
  q : ∀ j, ReductionCompatible W (j + 1)
  zero : G 0 = fun _ => 0
  good : ∀ j, Num_100 D η l j (G j)
  step : ∀ j, compatible_reduction_step D η l (G j) (G (j + 1)) (q j)

theorem exists_additive_lp_isometry (h : HomogeneousEliminationData p η l) : Nonempty (FiltrationBreakpoints D η l) := by
  choose mem_succ_of_bounded_iteration q hg hs using fun (j : ℕ) (G : {G : ReductionCompatible W j // Num_100 D η l j G}) => invariant_span_of_bounded_generators h G.2
  let S : ∀ j, {G : ReductionCompatible W j // Num_100 D η l j G} := fun j =>
    Nat.rec ⟨fun _ => 0, prime_power_window_zero h⟩ (fun j G => ⟨mem_succ_of_bounded_iteration j G, hg j G⟩) j
  exact ⟨⟨fun j => (S j).1, fun j => q j (S j), rfl, fun j => (S j).2, fun j => hs j (S j)⟩⟩

end Ari_102.PrimeLocalAnalysis
