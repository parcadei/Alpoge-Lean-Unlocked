import P.LargeParameterBoundAdd_M40161

open scoped NNReal
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

section boundedness_dedekind_hypothesis
variable {B σ : Type} [Fintype B] [DecidableEq σ]

private theorem induced_residue_map_zero (top bot : B → σ) {c : B → ℤ}
    (Z : σ → residue_measure) (hc : ∀ β, c β = 0) : induced_residue_map (weighted_incidence_update top bot c) Z = Z := by
  funext α ω
  simp [induced_residue_map, weighted_incidence_update, hc]

private theorem induced_residue_map_bot {top bot : B → σ} (hs : endpoint_condition top bot)
    (c : B → ℤ) (Z : σ → residue_measure) (β : B) :
    induced_residue_map (weighted_incidence_update top bot c) Z (bot β) = Z (bot β) := by
  funext ω
  simp [induced_residue_map, weighted_incidence_update, hs.2]

private theorem induced_residue_map_insert [DecidableEq B] {top bot : B → σ}
    (hs : endpoint_condition top bot) (c : B → ℤ) (Z : σ → residue_measure) {b : B} {s : Finset B}
    (hb : b ∉ s) :
    induced_residue_map (weighted_incidence_update top bot fun β => if β ∈ insert b s then c β else 0) Z =
      residue_pair_transform (induced_residue_map (weighted_incidence_update top bot fun β => if β ∈ s then c β else 0) Z)
        (top b) (bot b) 1 (c b) := by
  funext α ω
  rw [residue_pair_transform, induced_residue_map_bot hs]
  by_cases hα : α = top b
  · subst hα
    simp only [Function.update_self, induced_residue_map, weighted_incidence_update, hs.1.eq_iff]
    simp [hb]
  · simp only [Function.update_of_ne hα, induced_residue_map, weighted_incidence_update]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · simp [hβ, show β ≠ b by rintro rfl; exact hα hβ.symm]
    · simp [hβ]

end boundedness_dedekind_hypothesis

namespace LevelParameters
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {K : LevelParameters d n}

theorem LargeParameterBounds.modular_profile_interpolation (h : K.LargeParameterBounds) {σ : Type} [Fintype σ] [DecidableEq σ]
    {B : Type} [Fintype B] {top bot : B → σ} (c : B → ℤ) {Z : σ → residue_measure} {z : σ → ℝ}
    (hs : endpoint_condition top bot) (hB : Fintype.card B ≤ K.Q) (int_109 : modular_profile_condition Z z 0)
    (hc : ∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.measure_condition_3) ≤ Real.exp (z (top β))) :
    ∃ g : configuration_permutation_subgroup, residue_family_comparison_1 (permute_configuration_1 g Z) (induced_residue_map (weighted_incidence_update top bot c) Z) (K.π / 4) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_arg_266, h_loc_24619⟩ := auxiliary_arithmetic_condition_holds
  set ε := 2 * Real.exp (-K.measure_condition_3)
  have hε : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ ε := fun β => by
    rw [show z (bot β) - z (top β) = z (bot β) + K.measure_condition_3 + (-K.measure_condition_3 - z (top β)) by ring,
      Real.exp_add]
    calc 2 * |(c β : ℝ)| * (Real.exp (z (bot β) + K.measure_condition_3) * Real.exp (-K.measure_condition_3 - z (top β)))
        = 2 * (|(c β : ℝ)| * Real.exp (z (bot β) + K.measure_condition_3)) *
            Real.exp (-K.measure_condition_3 - z (top β)) := by ring
      _ ≤ 2 * Real.exp (z (top β)) * Real.exp (-K.measure_condition_3 - z (top β)) := by gcongr; exact hc β
      _ = ε := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have key : ∀ s : Finset B,
      modular_profile_condition (induced_residue_map (weighted_incidence_update top bot fun β => if β ∈ s then c β else 0) Z) z
        (s.card * ε) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [induced_residue_map_zero] using int_109
    | insert b s hb ih =>
      rw [induced_residue_map_insert hs c Z hb, Finset.card_insert_of_notMem hb]
      have h := h_arg_266 _ z _ ih (top b) (bot b) (hs.2 b b) (c b)
      exact ⟨h.1, h.2.trans (by push_cast; linarith [hε b])⟩
  obtain ⟨g, hg⟩ := h_loc_24619 Z _ z 0 _ int_109 (by simpa using key Finset.univ)
  refine ⟨g, hg.trans ?_⟩
  have hQ : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := h.hundred_mul_pow_le_pow (by norm_num)
  have hcard : (Fintype.card B : ℝ) ≤ K.Q := by exact_mod_cast hB
  have he : 0 < Real.exp (-K.measure_condition_3) := Real.exp_pos _
  nlinarith [h.analytic_component_size.2.1, mul_le_mul_of_nonneg_right hcard he.le,
    mul_le_mul_of_nonneg_right hQ he.le]

theorem residue_transform_of_support_condition {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type}
    [Fintype B] {top bot : B → σ} (c : B → ℤ) (Z : σ → residue_measure) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i m : ℕ) (hs : endpoint_condition top bot)
    (hc : ∀ β, c β = 0 ∨
      ∀ l, norm_kronecker_eq_mul (fun j => a (top β, j)) l ≤ norm_kronecker_eq_mul (fun j => a (bot β, j)) l) :
    K.weighted_residue_condition_1 (induced_residue_map (weighted_incidence_update top bot c) Z) a y e i m ↔ K.weighted_residue_condition_1 Z a y e i m := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_arg_266, -⟩ :=
    meromorphic_valuation_condition_2.valuation_norm_condition_holds
  refine and_congr_right' ?_
  have key : ∀ s : Finset B, meromorphic_valuation_condition_2.prime_cutoff_bound K.level
      (induced_residue_map (weighted_incidence_update top bot fun β => if β ∈ s then c β else 0) Z) a y e (i * K.π)
        (m * K.μ) ↔ meromorphic_valuation_condition_2.prime_cutoff_bound K.level Z a y e (i * K.π) (m * K.μ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [induced_residue_map_zero]
    | insert b s hb ih =>
      rw [induced_residue_map_insert hs c Z hb, ← ih]
      rcases hc b with h0 | hl
      · simp [h0, residue_pair_transform]
      · have h := h_arg_266 K.level
          (induced_residue_map (weighted_incidence_update top bot fun β => if β ∈ s then c β else 0) Z) a y e (i * K.π)
          (m * K.μ) (top b) (bot b) 1 (c b) 0 (hs.2 b b) one_ne_zero (by simp) hl
        simp only [mul_zero, add_zero] at h
        exact ⟨h.2, h.1⟩
  simpa using key Finset.univ

theorem filtered_generator_vanishing {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (F : NormalizedWeightCoordinates dep → residue_measure) (z : ι → ℤ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F)
    (e : ℝ)
    (i m : ℕ) (hst : ∀ β, s β ≤ t β ∨ z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = 0) :
    K.weighted_residue_condition_1 (G.exists_fraction_of_adjoin_eq dep z F) (ξ • G.wt dep s t) y e i m ↔
      K.weighted_residue_condition_1 F (ξ • G.wt dep s t) y e i m := by
  have hfr : G.exists_fraction_of_adjoin_eq dep z F =
      induced_residue_map (weighted_incidence_update (fun β : FilteredNilpotentGenerators dep => ((β, false) : NormalizedWeightCoordinates dep)) (fun β => (β, true))
        fun β => z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) F := by
    funext x ω
    rcases x with ⟨β, _ | _⟩ <;> simp [G.exists_fraction_of_adjoin_eq, induced_residue_map, weighted_incidence_update]
  rw [hfr]
  refine residue_transform_of_support_condition _ F _ y e i m
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩ fun β => ?_
  refine (hst β).symm.imp id fun h l => Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt]
  split_ifs <;> simp_all [mul_le_mul_of_nonneg_left h ξ.2]

end LevelParameters

end ExplicitBounds_1.RationalUltrascale
