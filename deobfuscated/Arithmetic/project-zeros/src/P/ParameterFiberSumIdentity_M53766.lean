module

public import P.AdjointInvariantProjector_M93831
public import P.SumCharacterEqJointCondition_M70864
public import P.BoxConeOfObservable_M48550

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueIntegral

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable (w : FlatUltrafilterModel) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem parameter_fiber_sum_identity (A : DenseRationalPlaceSystem) {κ : Type} [Fintype κ] {Γ : κ → Type} {h_loc_24608 : ∀ k, characteristic_locus → Γ k}
    (hX : joint_observable_condition h_loc_24608) {ι : Type} (u : ι → κ → A.M.F) (hu : ∀ l k, u l k ∈ parameter_fiber_set A (h_loc_24608 k)) (t : List ι) :
    prime_power_fiber_scaling_finset_sum Finset.univ (fun k => ((t.map fun l => u l k).foldr (· ⊞₂ ·) 0)) =
      (t.map fun l => prime_power_fiber_scaling_finset_sum Finset.univ (u l)).foldr (· ⊞₂ ·) 0 := by
  induction t with
  | nil => simpa using finset_sum_character_eq_zero (s := (Finset.univ : Finset κ)) (u := fun _ => (0 : A.M.F)) (fun _ _ => rfl)
  | cons a t ih =>
    have hmem : ∀ k, (t.map fun l => u l k).foldr (· ⊞₂ ·) 0 ∈ parameter_fiber_set A (h_loc_24608 k) := by
      intro k
      clear ih
      induction t with
      | nil => exact (box_cone_of_observable A (h_loc_24608 k)).zero
      | cons b t ih' => exact (box_cone_of_observable A (h_loc_24608 k)).box _ (hu b k) _ ih'
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih, ← (dist_character_sum_le_1 A hX (fun k => hu a k) hmem).2]

private theorem character_sum_identity (A : DenseRationalPlaceSystem) {κ : Type} [Fintype κ] {Γ : κ → Type} {h_loc_24608 : ∀ k, characteristic_locus → Γ k}
    (hX : joint_observable_condition h_loc_24608) {ι : Type} [Fintype ι] (u : ι → κ → A.M.F) (hu : ∀ l k, u l k ∈ parameter_fiber_set A (h_loc_24608 k)) :
    prime_power_fiber_scaling_finset_sum Finset.univ (fun k => prime_power_fiber_scaling_finset_sum Finset.univ fun l => u l k) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun l => prime_power_fiber_scaling_finset_sum Finset.univ (u l) := by
  exact parameter_fiber_sum_identity A hX u hu _

theorem invariant_pair_coordinate_bound {sc sc' : RationalUltrascale} (N L : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} {b : σ → Fin L → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (h_mem_1601 : ∀ α l, w.InvariantPairApproximation sc' (q α) (b α l)) (c : ℝ≥0)
    (blo_104 : ∀ α (V : characteristic_locus → ZMod (q α)), (J α).Y V = prime_power_fiber_scaling_finset_sum Finset.univ fun l => c • (h_mem_1601 α l).Y V)
    (X : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1)) (hX : siegel_uniformization_1 (fun ω k => X k ω)) :
    w.invariant_pair_value N J X = prime_power_fiber_scaling_finset_sum Finset.univ fun l => c • w.invariant_pair_value N (fun α => h_mem_1601 α l) X := by
  obtain ⟨hU, hI⟩ := joint_iff_marginals_and_independence.1 hX
  have hmem : ∀ (l : Fin L) (k : σ × Fin N), c • (h_mem_1601 k.1 l).Y (X k) ∈ parameter_fiber_set w.A (X k) := fun l k =>
    (box_cone_of_observable w.A (X k)).smul c _ ⟨(h_mem_1601 k.1 l).fix _ (hU k), (h_mem_1601 k.1 l).mean _ (hU k)⟩
  have e1 : w.invariant_pair_value N J X = prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ × Fin N => prime_power_fiber_scaling_finset_sum Finset.univ fun l => c • (h_mem_1601 k.1 l).Y (X k) :=
    finset_sum_character_congr_1 fun k _ => blo_104 k.1 (X k)
  rw [e1, character_sum_identity w.A hI (fun l k => c • (h_mem_1601 k.1 l).Y (X k)) hmem]
  refine finset_sum_character_congr_1 fun l _ => ?_
  unfold com_125.FlatUltrafilterModel.invariant_pair_value com_125.FlatUltrafilterModel.invariant_approximation_element
  rw [Ari_102.PrimeLocalAnalysis.smul_finset_sum_character]

theorem uniform_family_distance {sc sc' : RationalUltrascale} (N : ℕ) {a a' : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α))
    (J' : ∀ α, w.InvariantPairApproximation sc' (q α) (a' α)) (X : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1))
    (hX : siegel_uniformization_1 (fun ω k => X k ω)) :
    dist (w.invariant_pair_value N J X) (w.invariant_pair_value N J' X) ^ 2 = ∑ k : σ × Fin N, dist ((J k.1).Y (X k)) ((J' k.1).Y (X k)) ^ 2 := by
  obtain ⟨hU, hI⟩ := joint_iff_marginals_and_independence.1 hX
  exact dist_sum_sq_eq_sum w.A hI _ _ (fun k => ⟨(J k.1).fix _ (hU k), (J k.1).mean _ (hU k)⟩)
    (fun k => ⟨(J' k.1).fix _ (hU k), (J' k.1).mean _ (hU k)⟩)

end ExtendedRiemannHypothesis_1.ResidueIntegral

end
