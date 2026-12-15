module

public import P.SquareCornerBounds_M08298
public import P.ExistsMultipleOfEigenvalueMem_M18644
import P.EqZeroOfDerivationRelation_M91936
import P.BoundedParameterSetOfLoc_M68071
import P.FinitePolynomialSystemEstimate_M26091

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {w : com_125.FlatUltrafilterModel}

def fiber_transform {m : ℕ} : marked_geometric_fiber → (Fin (m + 1) → ℤ) → Fin (m + 1) → ℤ
  | none, Z => Z ∘ Fin.rev
  | some v, Z => exists_unique_power_series_lift v Z

def restrict_initial_coordinates {Φ : Type} {m : ℕ} (v : marked_geometric_fiber) (i : ℕ) (x : Φ × Fin (m + 1) → ℤ) :
    Φ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ℤ :=
  fun p => fiber_transform v (fun l => x (p.1, l)) p.2

section valued_subfield_condition_3

variable {Γ Φ : Type} [Fintype Γ] {m : ℕ}

def weighted_character (v : marked_geometric_fiber) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : characteristic_locus → Γ) : w.A.M.F :=
  prime_power_fiber_scaling_finset_sum (Finset.range m) fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (T (X o))

theorem marked_fiber_transform_equivariant (v : marked_geometric_fiber) (T : Γ → Φ × Fin (m + 1) → ℤ) : Eqv (weighted_character (w := w) v T) := by
  intro g X hX
  simp only [weighted_character]
  rw [smul_finset_sum_character_1]
  exact finset_sum_character_congr_1 fun i _ => smul_local_observable g (hX.1.comp fun x => restrict_initial_coordinates v i (T x))

theorem uniformized_fiber_transform (v : marked_geometric_fiber) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    (weighted_character (w := w) v T X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  simp only [weighted_character]
  rw [com_125.projection_weighted_sum_eq_zero]
  exact Finset.sum_eq_zero fun i _ =>
    (w.A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local (hX.1.comp fun x => restrict_initial_coordinates v i (T x)))).1

theorem bounded_parameter_sum_4 {Δ τ : Type} {Z : characteristic_locus → Δ} (s : Finset τ) {u : τ → w.A.M.F}
    (hu : ∀ i ∈ s, bou_100 Z (u i)) : bou_100 Z (prime_power_fiber_scaling_finset_sum s u) := by
  intro g hg
  rw [smul_finset_sum_character_1]
  exact finset_sum_character_congr_1 fun i hi => hu i hi g hg

theorem bounded_parameter_of_uniformization (v : marked_geometric_fiber) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    bou_100 X (weighted_character (w := w) v T X) := by
  simp only [weighted_character]
  exact bounded_parameter_sum_4 _ fun i _ => (bounded_parameter_set_of_loc (hX.1.comp fun x => restrict_initial_coordinates v i (T x))).mono
    fun ω ω' h => congrArg (fun x => restrict_initial_coordinates v i (T x)) h

def invariant_family_of_fiber (m : ℕ) (v : marked_geometric_fiber) (T : Γ → Φ × Fin (m + 1) → ℤ) : Inv_100 w Γ where
  Y := weighted_character v T
  eqv := marked_fiber_transform_equivariant v T
  mean := uniformized_fiber_transform v T
  fix := bounded_parameter_of_uniformization v T

end valued_subfield_condition_3

section h_arg_9725

variable {Γ : Type} [Fintype Γ]

def marked_fiber_triple : Fin 3 → marked_geometric_fiber := ![none, some (-2), some (-1)]

def bounded_weighted_family_estimate : marked_geometric_fiber → ℝ≥0
  | none => 4
  | some _ => 3

theorem zero_one_two_injective : Function.Injective (![0, 1, 2] : Fin 3 → ℤ) := by
  unfold Function.Injective
  decide

def siegel_family_average (ϖ : ℝ≥0) (R : ℕ) (z : marked_geometric_fiber → Inv_100 w Γ) : Inv_100 w Γ :=
  Inv_100.smul 3 (FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R fun i => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (z (marked_fiber_triple i)))

end h_arg_9725

end ExtendedRiemannHypothesis_1.Filter
