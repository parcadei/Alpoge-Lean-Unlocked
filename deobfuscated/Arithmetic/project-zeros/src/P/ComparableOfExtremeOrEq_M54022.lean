module

public import P.CompleteFiltrationOfLocalConstancy_M96634
public import P.EvalSumElimEqAlgebraMapMul_M86931

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Fin_101
variable {R : Type} [CommRing R] {M : Fin_101.{u} R}
open MetricCone

private theorem comparable_of_extreme_or_eq {L : Type*} [CompleteValuedLattice L] {c d S : L} (hc : c = ⊤ ∨ c = ⊥ ∨ c = d)
    (h : d ≤ S ∨ S ≤ d) : c ≤ S ∨ S ≤ c := by
  rcases hc with rfl | rfl | rfl
  exacts [Or.inr le_top, Or.inl bot_le, h]

namespace DescendingFiltration
variable (C : M.DescendingFiltration) {V : M.F} (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
include hC

theorem filtration_map_preserves_pairing (x : M.F) : matrix_family_bilinear_form (C.filtration_map_preserves_condition x) (C.filtration_map_preserves_condition V) = matrix_family_bilinear_form x V := by
  refine C.filtration_map_preserves_bilinear_form x fun j a => ?_
  rcases hC j with h | h | ⟨b, h⟩ <;> rw [h]
  exacts [Or.inr le_top, Or.inl bot_le, (le_total a b).imp (V.anti ·) (V.anti ·)]

private theorem filtration_map_preserves_distance {x : M.F} {A : ℝ≥0} (hx : Mri_100.BoundedFiltration x A) (y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.filtration_map_preserves_condition x) (C.filtration_map_preserves_condition y) := by
  have hg : ∀ j, ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = V.step a := fun j => by
    rcases hC j with h | h | ⟨a, h⟩
    exacts [⟨0, .inl h⟩, ⟨0, .inr (.inl h)⟩, ⟨a, .inr (.inr h)⟩]
  choose g hg using hg
  set s := Finset.univ.image g
  set W := Mri_100.comp _ (Mri_100.concatenation_backward_orbit s (2 * A)) V
  have hxW : ∀ j a, C.c j ≤ (x ⊞₂ W).step a ∨ (x ⊞₂ W).step a ≤ C.c j := fun j a =>
    comparable_of_extreme_or_eq (hg j) (Mri_100.translated_steps_comparable s hx V (by simp [s]) a)
  have hW : ∀ j a, C.c j ≤ W.step a ∨ W.step a ≤ C.c j := fun j a =>
    comparable_of_extreme_or_eq (hg j) (Mri_100.reindexed_steps_comparable _ V (g j) a)
  have height_bound_scaled_monomial (z : M.F) : C.filtration_map_preserves_condition (z ⊞₂ W) = C.filtration_map_preserves_condition z ⊞₂ C.filtration_map_preserves_condition W := by
    simpa [induced_map_apply] using
      C.siegel_value_le_of_polynomial_map.shadow_map_add_pair (x := z) (y := W) (by simpa [induced_map_apply] using C.filtration_map_preserves_bilinear_form z hW)
  have hn (z : M.F) : isi_100 (C.filtration_map_preserves_condition z) = isi_100 z := by simpa [induced_map_apply] using C.siegel_value_le_of_polynomial_map.integral_test_invariant_2 z
  have hdist : dist (x ⊞₂ W) (y ⊞₂ W) = dist (C.filtration_map_preserves_condition (x ⊞₂ W)) (C.filtration_map_preserves_condition (y ⊞₂ W)) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, hn, hn, matrix_family_pairing_comm (C.filtration_map_preserves_condition _),
      C.filtration_map_preserves_bilinear_form _ hxW, matrix_family_pairing_comm]
  refine (Mri_100.common_translation_distance_bound s (2 * A) V x y).trans ?_
  rw [hdist, height_bound_scaled_monomial, height_bound_scaled_monomial]
  simpa using dist_translate_scaled_sum (C.filtration_map_preserves_condition x) (C.filtration_map_preserves_condition W) (C.filtration_map_preserves_condition y) (C.filtration_map_preserves_condition W)

theorem translated_dist_le (x y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.filtration_map_preserves_condition x) (C.filtration_map_preserves_condition y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨z, A, -, hz, hxz⟩ := Mri_100.exists_finite_step_approximation x (half_pos hε)
  have hshift : (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V)) - dist x z ≤
      ⨅ t : ℝ≥0, dist (z ⊞₂ t • V) (y ⊞₂ t • V) := le_ciInf fun t => by
    have h := dist_translate_scaled_sum x (t • V) z (t • V)
    rw [dist_self, add_zero] at h
    refine sub_le_iff_le_add.2 ((ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ t).trans ?_)
    linarith [dist_triangle (x ⊞₂ t • V) (z ⊞₂ t • V) (y ⊞₂ t • V)]
  linarith [C.filtration_map_preserves_distance hC hz y, dist_triangle (C.filtration_map_preserves_condition z) (C.filtration_map_preserves_condition x) (C.filtration_map_preserves_condition y),
    dist_comm x z, (by simpa [induced_map_apply] using C.siegel_value_le_of_polynomial_map.action_map_lipschitz.dist_le_mul z x :
      dist (C.filtration_map_preserves_condition z) (C.filtration_map_preserves_condition x) ≤ dist z x)]
end DescendingFiltration

theorem exists_coordinate_filtration {W : M.F} (hW : (Set.range W.step).Finite) :
    ∃ (C : M.DescendingFiltration) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊥ ∨ ∃ a, C.c j = W.step a) ∧ C.filtration_map_preserves_condition W = C.coordinate_observable v := by
  obtain ⟨n, β, hβ, htop, hrep⟩ := Mri_100.exists_strict_mono_step_representation hW
  let c : Fin (n + 2) → M.Sub Unit := fun k => ⨆ i : Fin (n + 1), ⨆ _ : (k : ℕ) ≤ i, W.step (β i)
  have truncated_cubic_coefficient_le : ∀ (k : Fin (n + 2)) (i : Fin (n + 1)), (k : ℕ) ≤ i → W.step (β i) ≤ c k :=
    fun k i h => le_iSup₂ (f := fun (i : Fin (n + 1)) (_ : (k : ℕ) ≤ i) => W.step (β i)) i h
  have finite_valuation_depth_eq : ∀ (k : Fin (n + 2)) (i : Fin (n + 1)), (i : ℕ) ≤ k → c k ≤ W.step (β i) :=
    fun k i h => iSup₂_le fun i' h' => W.anti (hβ.monotone (Fin.le_def.2 (h.trans h')))
  let C : M.DescendingFiltration :=
    { n := n + 1, c := c
      anti := fun k k' h =>
        iSup₂_mono' fun i hi => ⟨i, (Fin.le_def.1 h).trans hi, le_rfl⟩
      first := top_unique (htop ▸ truncated_cubic_coefficient_le 0 0 (by simp))
      last := bot_unique (iSup₂_le fun i hi => by simp at hi; omega) }
  refine ⟨C, β, fun k => ?_, C.filtration_map_eq_coordinate_observable (fun j => finite_valuation_depth_eq _ j (by simp)) fun j a h => ?_⟩
  · by_cases hk : (k : ℕ) ≤ n
    · refine Or.inr ⟨β ⟨k, by omega⟩, le_antisymm (finite_valuation_depth_eq _ _ le_rfl) ?_⟩
      rw [hrep]
      exact iSup₂_le fun i hi => truncated_cubic_coefficient_le k i (hβ.le_iff_le.1 hi)
    · exact Or.inl (bot_unique (iSup₂_le fun i hi => by omega))
  · rw [hrep a]
    exact iSup₂_le fun i hi => truncated_cubic_coefficient_le _ i (by simpa using hβ.lt_iff_lt.1 (h.trans_le hi))

theorem exists_close_coordinate_observable (V : M.F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : M.DescendingFiltration) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ dist (C.filtration_map_preserves_condition V) (C.coordinate_observable v) < ε := by
  obtain ⟨W, hfin, hW, hVW⟩ := Mri_100.exists_finite_step_approximation_1 V hε
  obtain ⟨C, v, hC, hgr⟩ := exists_coordinate_filtration hfin
  refine ⟨C, v, fun j => (hC j).elim (.inr ∘ .inl) fun ⟨a, h⟩ => h ▸ hW a, ?_⟩
  rw [← hgr]
  simpa [DescendingFiltration.induced_map_apply] using (C.siegel_value_le_of_polynomial_map.action_map_lipschitz.dist_le_mul V W).trans_lt (by simpa using hVW)
end Fin_101

end Ari_102
