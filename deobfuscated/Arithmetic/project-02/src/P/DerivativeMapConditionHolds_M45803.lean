import P.ExistsValuationAdaptedCoordinates_M66415

open MeasureTheory Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Core

section
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma eq_zero_of_positive_regularity_order {U : BoundaryClosedFlags X n} {f : X → ℂ} {x : X} {m : ℕ} (hx : x ∈ U.Ω)
    (hm : 0 < m) (h : U.regular_at_point f x m) : f x = 0 := by
  obtain ⟨C, hC⟩ := h
  have hle := hC.self_of_nhdsWithin hx
  rw [sub_self, norm_zero, zero_pow hm.ne', mul_zero] at hle
  exact norm_le_zero_iff.mp hle

private lemma exists_ne_zero_of_image_volume_ne_zero (exists_bihomogeneous_coordinates : EquivariantRadialContraction) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_and_connected)
    {φ : X → ℝ} {σ : X → ℂ} (hσ : σ ∈ U.derivation_coordinate_valuation φ) (h_le_6533 : σ ≠ 0) {S : Set X} (hS : S ⊆ U.Ω)
    (hvol : volume (U.p '' S) ≠ 0) : ∃ w ∈ S, σ w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hx : ∃ x ∈ U.Ω, σ x ≠ 0 := by
    by_contra h
    push Not at h
    apply h_le_6533
    funext x
    by_cases hx : x ∈ U.Ω
    · exact h x hx
    · exact hσ.2.1 x hx
  have h_loc_13536 := ((exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected σ hσ.1 hx).2
  exact hvol (measure_mono_null (image_mono (t := {x ∈ U.Ω | σ x = 0}) fun w hw => ⟨hS hw, hcon w hw⟩) h_loc_13536)

end

theorem derivative_map_condition_holds : derivative_map_condition := by
  classical
  intro exists_bihomogeneous_coordinates _ hbound n c μ t X _ U Λ hU hΛ hμ ht hvol
  let Chain : ℕ → Prop := fun r => ∃ x : Fin r → X, ∀ i, x i ∈ U.Ω ∧ U.NormalizedMomentBounds c (x i) (t * μ) ∧
    ∃ k : ℕ, 0 < k ∧ ∃ σ ∈ U.derivation_coordinate_valuation ((k : ℝ) • Λ), σ (x i) ≠ 0 ∧ ∀ j < i, U.regular_at_point σ (x j) (k * μ)
  set N := ⌈U.compact_chart_density_gluing (Λ + (c / t : ℝ) • U.α)⌉₊
  have hle : ∀ r, Chain r → r ≤ N := by
    rintro r ⟨x, hx⟩
    have hb := hbound n c μ t r X U Λ x hU hΛ ht hx
    have ten_101 : (1 : ℝ) ≤ (μ : ℝ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast hμ)
    have hr : (r : ℝ) ≤ N :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg r) ten_101) (hb.trans (Nat.le_ceil _))
    exact_mod_cast hr
  have h0 : Chain 0 := ⟨Fin.elim0, fun i => i.elim0⟩
  obtain ⟨r, h_arg_5195⟩ : ∃ r, r = Nat.findGreatest Chain N := ⟨_, rfl⟩
  have hr : Chain r := h_arg_5195 ▸ Nat.findGreatest_spec (Nat.zero_le N) h0
  obtain ⟨x, hx⟩ := hr
  refine ⟨r, x, ?_, fun i => (hx i).1, hbound n c μ t r X U Λ x hU hΛ ht hx, ?_⟩
  · intro i j hij
    by_contra eva_108
    have key : ∀ a b : Fin r, a < b → x a ≠ x b := by
      intro a b hab heq
      obtain ⟨-, -, k, hk, σ, -, h_loc_9138, h_mem_816⟩ := hx b
      have := eq_zero_of_positive_regularity_order (hx a).1 (Nat.mul_pos hk hμ) (h_mem_816 a hab)
      exact h_loc_9138 (heq ▸ this)
    rcases lt_or_gt_of_ne eva_108 with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  · intro k hk σ hσ szp_100
    by_contra h_le_6533
    obtain ⟨w, ⟨h_arg_12095, h_le_8654⟩, hw⟩ :=
      exists_ne_zero_of_image_volume_ne_zero exists_bihomogeneous_coordinates hU hσ h_le_6533 (fun w hw => hw.1) hvol
    have hnext : Chain (r + 1) := by
      refine ⟨fun i => if h : (i : ℕ) < r then x ⟨i, h⟩ else w, fun i => ?_⟩
      by_cases hi : (i : ℕ) < r
      · obtain ⟨hm, hj, k', hk', σ', hσ', eva_108, h_mem_816⟩ := hx ⟨i, hi⟩
        simp only [hi, ↓reduceDIte]
        refine ⟨hm, hj, k', hk', σ', hσ', eva_108, fun j hj => ?_⟩
        have hji : (j : ℕ) < i := hj
        have h_loc_17545 : (j : ℕ) < r := hji.trans hi
        simp only [h_loc_17545, ↓reduceDIte]
        exact h_mem_816 ⟨j, h_loc_17545⟩ hji
      · simp only [hi, ↓reduceDIte]
        refine ⟨h_arg_12095, h_le_8654, k, hk, σ, hσ, hw, fun j hj => ?_⟩
        have h_loc_17545 : (j : ℕ) < r := lt_of_lt_of_le hj (Nat.lt_succ_iff.mp i.isLt)
        simp only [h_loc_17545, ↓reduceDIte]
        exact szp_100 ⟨j, h_loc_17545⟩
    exact Nat.findGreatest_is_greatest (h_arg_5195 ▸ Nat.lt_succ_self r) (hle _ hnext) hnext

end w_arith.PolynomialLinearAlgebra_1.Core
