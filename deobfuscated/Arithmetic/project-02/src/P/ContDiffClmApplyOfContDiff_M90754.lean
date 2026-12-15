import P.ModelLiftingPrinciples_M50454

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Count_1

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace differentiability_measure_property

theorem con_101 (l : EquivariantRadialContraction) (sc : boundary_regularity_property) (pc : uniform_bounded_height_cardinality_bound) {X : Type} [TopologicalSpace X]
    (C : BoundaryClosedFlags X 1) (B : X → ℝ) (m : ℕ) (hC : C.radial_contraction_condition) (hB : C.SeparatedBasisData B) (hm : 1 ≤ m) :
    dim (C.exists_spanning_families_of_power_bound (B + ((m + 1 : ℕ) : ℝ) • C.α)) = dim (C.exists_spanning_families_of_power_bound (B + (m : ℝ) • C.α)) + C.finrank_adjoin_le_card_of_galois_labels := by
  have h1 := sc 0 X C B m hC hB hm
  have h2 := (l.slice 0 X C hC).1
  obtain ⟨a, harnack_imaginary_part, polynomial_differentiation⟩ := (h1.and h2).exists
  obtain ⟨hs, hd, -⟩ := (l.slice 0 X C hC).2 a polynomial_differentiation
  rw [harnack_imaginary_part, pc X _ _ hs, hd]

theorem trace_dual_embedding_orthogonality {k : ℕ} (β : Fin k → Option ℂ) (e : Fin k → ℕ) (a : Fin k → ℤ) :
    ∑ i, (2 * (a i - complex_order (β i) (e i)) + e i - 1) =
      2 * ∑ i, a i - ∑ i, complex_order (β i) (e i) + 2 * ∑ i with β i = none, (e i : ℤ) := by
  have key : ∀ i, 2 * (a i - complex_order (β i) (e i)) + e i - 1 =
      2 * a i - complex_order (β i) (e i) + 2 * if β i = none then (e i : ℤ) else 0 := by
    intro i
    cases β i <;> simp [complex_order] <;> ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_filter]

end differentiability_measure_property

theorem differentiability_measure_property : complex_differentiability_condition_2 := by
  intro l sc pc om lc X _ C k β e σ r B m hC hE hB hm
  obtain ⟨-, -, -, -, -, h_loc_534, -, -, h_loc_3113⟩ := l.germ_control_of_bounded_norm 1 X C hC
  obtain ⟨-, -, h_loc_11950, -, exists_weighted_homogeneous_monic_relation, hsum, -⟩ := l.meromorphic_differential_condition_2 X C k β e σ r hC hE
  have hInt : C.regular_real_function B := ⟨B, 0, hB, h_loc_534, by simp⟩
  choose a ha using fun i => h_loc_11950 B i hInt
  have hcont : ContinuousOn B C.Ω := (h_loc_3113 B (Submodule.subset_span hB)).1
  have h_loc_9944 : C.residue_degree_eq_finrank_of_surjective B = -∑ i, (a i : ℝ) :=
    (l.degree X C hC).1 _ _ (exists_weighted_homogeneous_monic_relation B (fun i => (a i : ℝ)) hcont ha)
  have hnone : ∑ i with β i = none, e i = C.finrank_adjoin_le_card_of_galois_labels := hsum none (by simp)
  have h_loc_23341 := (om X C k β e σ r B hC hE hcont).2 a
  have h_loc_16619 := lc X C k β e σ r (fun i => a i - complex_order (β i) (e i)) hC hE
  have exi_115 : ∀ᶠ M : ℕ in atTop, 2 * (dim (C.exists_spanning_families_of_power_bound (B + (M : ℝ) • C.α)) : ℤ) =
      2 * M * C.finrank_adjoin_le_card_of_galois_labels - 2 * ∑ i, a i + ∑ i, complex_order (β i) (e i) := by
    filter_upwards [h_loc_16619] with M hM
    rw [h_loc_23341 M ha, hM, differentiability_measure_property.trace_dual_embedding_orthogonality]
    have : (∑ i with β i = none, (e i : ℤ)) = C.finrank_adjoin_le_card_of_galois_labels := by exact_mod_cast hnone
    rw [this]
    ring
  set g : ℕ → ℤ := fun j => 2 * (dim (C.exists_spanning_families_of_power_bound (B + (j : ℝ) • C.α)) : ℤ) - 2 * j * C.finrank_adjoin_le_card_of_galois_labels with hg
  have exists_square_parameter_configuration : ∀ j, g (m + j) = g m := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih, ← add_assoc]
      simp only [hg]
      rw [differentiability_measure_property.con_101 l sc pc C B (m + j) hC hB (by omega)]
      push_cast
      ring
  obtain ⟨M, hM, h_monic_27⟩ := (exi_115.and (eventually_ge_atTop m)).exists
  have h_le_8841 : g M = g m := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h_monic_27
    exact exists_square_parameter_configuration j
  have int_109 : 2 * (dim (C.exists_spanning_families_of_power_bound (B + (m : ℝ) • C.α)) : ℤ) =
      2 * m * C.finrank_adjoin_le_card_of_galois_labels - 2 * ∑ i, a i + ∑ i, complex_order (β i) (e i) := by
    simp only [hg] at h_le_8841
    linarith
  have hR := congrArg (fun z : ℤ => (z : ℝ)) int_109
  push_cast at hR
  rw [h_loc_9944]
  linarith

end w_arith.PolynomialLinearAlgebra_1.Count_1
