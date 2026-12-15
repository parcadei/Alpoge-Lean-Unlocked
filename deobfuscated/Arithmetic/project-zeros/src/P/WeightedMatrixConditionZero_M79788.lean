module
public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.PolynomialExpressionBoundMapOfMonomial_M92575
public import P.BoxGluingCoordinate_M38897

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeRestriction

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ)

theorem weighted_matrix_condition_zero (N : Sig_100 Ω) : N.weighted_witt_matrix_condition 0 := (N.adj_100.filtration_split_iff 0).2 (by simp)

theorem local_approximation_smul {N : Sig_100 Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.local_approximation_bound p D c y) (hc : 0 ≤ c) (a : ℝ≥0) :
    N.local_approximation_bound p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using Sig_100.local_approximation_bound.prime_condition_of_weighted_matrix (N := N) (p := p) (D := D) (weighted_matrix_condition_zero N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [Mri_100.smul_step_bounds ha, Mri_100.smul_step_bounds ha, e]
    exact h1

theorem signed_level_smul_1 {N : Sig_100 Ω} {ι : Type} {y : ℕ → ι → Ω.F} (h : signed_level_condition N p y) (a : ℝ≥0) :
    signed_level_condition N p fun D i => a • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => local_approximation_smul ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

theorem character_sum_coordinates (k : ℕ →₀ ℤ) {ι : Type} [Fintype ι] (w : ι → weighted_polynomial_submodule_of_lattice_pairs p m) (j : ι → ℕ) (a : ι → ℝ≥0) :
    signed_level_condition (X.sq_box_card_le_pow k) p fun _ (_ : Unit) => prime_power_fiber_scaling_finset_sum Finset.univ fun i => a i • X.ζ (homogeneous_gluing_base_change (w i) (j i)) := by
  have hi : ∀ i, signed_level_condition (X.sq_box_card_le_pow k) p fun _ (_ : Unit) => a i • X.ζ (homogeneous_gluing_base_change (w i) (j i)) := fun i =>
    signed_level_smul_1 (PrimeFiberMeasure_1.box_gluing_coordinate X k (w i) (j i)) (a i)
  unfold prime_power_fiber_scaling_finset_sum
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => exact signed_level_condition.prime_condition_of_weighted_matrix fun _ _ => weighted_matrix_condition_zero _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (hi i).box ih

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeRestriction
