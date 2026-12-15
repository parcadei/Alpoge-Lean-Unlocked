import P.AdmissiblePairOfWeightNonpos_M74285
import P.EventuallyNormSubFderivLeSecondVariabl_M36795

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures Ari_102.PrimeLocalAnalysis.FiniteWeights_9 MetricCone

private theorem triple_add_rearrange {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    {x y : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantFiltrationAssignment y) {A D : characteristic_locus → Γ} {Z : characteristic_locus → Δ}
    {z : W.M.F} (hz : bou_100 Z z) (t : IndependentTriple A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.exists_base_coordinates_of_galois_stable_line t.siegel_uniformization).mono (observable_relation_prime_power_zero_one A Z)
  have finite_of_separating_valuations := hz.mono (coordinate_pair_relation A Z)
  have n := hy.preserved_under_nonneg_shift D t.siegel_uniformization_data
  have exists_map_of_commuting_action := hy.eqv.exists_base_coordinates_of_galois_stable_line t.siegel_uniformization_data
  exact ⟨by rw [(indep_dist_and_assoc t.indep_pair n exists_map_of_commuting_action fx finite_of_separating_valuations).2, binary_sum_comm (y D)],
    by rw [binary_sum_comm (x A), (indep_dist_and_assoc t.indep_pair n exists_map_of_commuting_action finite_of_separating_valuations fx).2]⟩

private theorem filtration_assignment_bound {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantFiltrationAssignment y) {A D : characteristic_locus → Γ} {Z : characteristic_locus → Δ}
    {z : W.M.F} {a : ℝ} (hz : bou_100 Z z) (h : observable_family_close a x y) (t : IndependentTriple A D Z) :
    dist (y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ a := by
  rw [(triple_add_rearrange hx hy hz (t.left Prod.fst)).1, (triple_add_rearrange hx hy hz t).1]
  exact (dist_add_right_le _ _ _).trans (h _ _ t.eventually_norm_sub_fderiv_le_second_variable)

private theorem filtration_assignment_comp {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantFiltrationAssignment y) {A D : characteristic_locus → Γ} {Z : characteristic_locus → Δ}
    {f : Δ → Γ} {z : W.M.F} {b : ℝ} (hz : bou_100 Z z) (h : finite_group_approximation_condition b y Z f z) (t : IndependentTriple A D Z) :
    dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ b := by
  rw [(triple_add_rearrange hx hy hz (t.right f)).2, (triple_add_rearrange hx hy hz t).2]
  exact (dist_add_right_le _ _ _).trans (h _ t.siegel_uniformization_data t.coordinate_derivation_criterion)

theorem finite_prime_condition_holds_1 : admissible_pair_prime_residue_condition_1 := by
  intro p _ _ W _ Γ Δ _ _ x y Z f z a b hx hy hz h h' E hE hi
  obtain ⟨D, t⟩ := homogeneous_tangent_relation hE hi
  have filtration_estimate_of_indep : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) := funext fun _ => by abel
  have f₁ : bou_100 (exi_114 E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.exists_base_coordinates_of_galois_stable_line (shift hE hi f).1).mono (observable_relation_comp_1 (fun q : Γ × Δ => q.1 + f q.2) (exi_114 E Z))
  have finite_of_separating_valuations := hz.mono (coordinate_pair_relation E Z)
  rw [← (indep_dist_and_assoc t.indep_pair (hy.preserved_under_nonneg_shift D t.siegel_uniformization_data) (hy.eqv.exists_base_coordinates_of_galois_stable_line t.siegel_uniformization_data) ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ f₁ _ finite_of_separating_valuations)
    ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ ((hx.exists_base_coordinates_of_galois_stable_line hE).mono (observable_relation_prime_power_zero_one E Z)) _ finite_of_separating_valuations)).1]
  have s₁ : dist (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) ≤ a :=
    filtration_assignment_bound hx hy hz h (t.left fun q => f q.2)
  have s₂ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) ≤ b :=
    filtration_assignment_comp hx hy hz h' ((t.left fun q => f q.2).left Prod.fst)
  have s₃ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
      (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)) ≤ a :=
    filtration_assignment_bound hx hy hz h (t.right f)
  have s₄ := filtration_assignment_comp hx hy hz h' t (x := x) (A := E)
  rw [filtration_estimate_of_indep] at s₁ s₂
  rw [dist_comm] at s₁ s₂
  linarith [dist_triangle4 (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
    (y D ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)),
    dist_triangle (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z))
      (y D ⊞₂ (x E ⊞₂ z))]

end w_arith.E.PrimePowerResidues
