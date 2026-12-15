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

private theorem translated_dist_bdd_below (V x y : M.F) : BddBelow (Set.range fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V)) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

private theorem comparable_of_extreme_or_eq {L : Type*} [CompleteValuedLattice L] {c d S : L} (hc : c = ⊤ ∨ c = ⊥ ∨ c = d)
    (h : d ≤ S ∨ S ≤ d) : c ≤ S ∨ S ≤ c := by
  rcases hc with rfl | rfl | rfl
  exacts [.inr le_top, .inl bot_le, h]

namespace DescendingFiltration
variable (C : M.DescendingFiltration) {V : M.F} (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
include hC

theorem filtration_map_preserves_pairing (x : M.F) : matrix_family_bilinear_form (C.filtration_map_preserves_condition x) (C.filtration_map_preserves_condition V) = matrix_family_bilinear_form x V :=
  C.filtration_map_preserves_bilinear_form x fun j a => by
    rcases hC j with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [.inr le_top, .inl bot_le, (le_total a t).imp (V.anti ·) (V.anti ·)]

private theorem filtration_map_preserves_distance {x : M.F} {A : ℝ≥0} (hx : Mri_100.BoundedFiltration x A) (y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.filtration_map_preserves_condition x) (C.filtration_map_preserves_condition y) := by
  classical
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = V.step a by
    simpa only [exists_or, exists_const] using hC j
  refine (Mri_100.common_translation_distance_bound (Finset.univ.image g) (2 * A) V x y).trans ?_
  have int_109 := fun j a => comparable_of_extreme_or_eq (hg j)
    (Mri_100.reindexed_steps_comparable (Mri_100.concatenation_backward_orbit (Finset.univ.image g) (2 * A)) V (g j) a)
  have hX := fun j a => comparable_of_extreme_or_eq (hg j)
    (Mri_100.translated_steps_comparable _ hx V (Finset.mem_image_of_mem g (Finset.mem_univ j)) a)
  generalize Mri_100.comp _ (Mri_100.concatenation_backward_orbit (Finset.univ.image g) (2 * A)) V = Z at int_109 hX ⊢
  have iso : dist (C.filtration_map_preserves_condition (y ⊞₂ Z)) (C.filtration_map_preserves_condition (x ⊞₂ Z)) = dist (y ⊞₂ Z) (x ⊞₂ Z) :=
    Mri_100.dist_ultraproduct_transfer_1 _ _ _ (C.filtration_map_preserves_bilinear_form _ hX)
  have box : ∀ z, C.filtration_map_preserves_condition (z ⊞₂ Z) = C.filtration_map_preserves_condition z ⊞₂ C.filtration_map_preserves_condition Z := fun z =>
    C.siegel_value_le_of_polynomial_map.shadow_map_add_pair (C.filtration_map_preserves_bilinear_form z int_109)
  rw [dist_comm, ← iso, box, box, dist_comm]
  simpa only [dist_self, add_zero] using dist_translate_scaled_sum _ (C.filtration_map_preserves_condition Z) _ (C.filtration_map_preserves_condition Z)

theorem translated_dist_le (x y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.filtration_map_preserves_condition x) (C.filtration_map_preserves_condition y) := by
  have lim : Tendsto (fun n : ℕ => dist (C.filtration_map_preserves_condition x) (C.filtration_map_preserves_condition y) + 2 * dist x (x.prime_weight_bound_of_uniform_estimate n)) atTop
      (𝓝 (dist (C.filtration_map_preserves_condition x) (C.filtration_map_preserves_condition y))) := by
    simpa using ((Mri_100.tendsto_dist_approx_zero x).const_mul 2).const_add (dist (C.filtration_map_preserves_condition x) (C.filtration_map_preserves_condition y))
  refine ge_of_tendsto' lim fun n => ?_
  have h₁ := filtration_map_preserves_distance C hC (Mri_100.bounded_filtration_truncate x n) y
  have h₂ : (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V)) - dist x (x.prime_weight_bound_of_uniform_estimate n) ≤
      ⨅ t : ℝ≥0, dist (x.prime_weight_bound_of_uniform_estimate n ⊞₂ t • V) (y ⊞₂ t • V) := le_ciInf fun t => by
    have := dist_translate_scaled_sum x (t • V) (x.prime_weight_bound_of_uniform_estimate n) (t • V)
    rw [dist_self, add_zero] at this
    linarith [ciInf_le (translated_dist_bdd_below V x y) t, dist_triangle (x ⊞₂ t • V) (x.prime_weight_bound_of_uniform_estimate n ⊞₂ t • V) (y ⊞₂ t • V)]
  have h₃ : dist (C.filtration_map_preserves_condition x) (C.filtration_map_preserves_condition (x.prime_weight_bound_of_uniform_estimate n)) ≤ dist x (x.prime_weight_bound_of_uniform_estimate n) := by
    simpa [DescendingFiltration.induced_map_apply] using C.siegel_value_le_of_polynomial_map.action_map_lipschitz.dist_le_mul x (x.prime_weight_bound_of_uniform_estimate n)
  linarith [dist_triangle_left (C.filtration_map_preserves_condition (x.prime_weight_bound_of_uniform_estimate n)) (C.filtration_map_preserves_condition y) (C.filtration_map_preserves_condition x)]
end DescendingFiltration

theorem exists_coordinate_filtration {W : M.F} (hW : (Set.range W.step).Finite) : ∃ (C : M.DescendingFiltration) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊥ ∨ ∃ a, C.c j = W.step a) ∧ C.filtration_map_preserves_condition W = C.coordinate_observable v := by
  obtain ⟨n, β, mono, top, eq⟩ := Mri_100.exists_strict_mono_step_representation hW
  let c : Fin (n + 2) → M.Sub Unit := Fin.snoc (fun i => W.step (β i)) ⊥
  have cast : ∀ i, c i.castSucc = W.step (β i) := fun i => Fin.snoc_castSucc ..
  have last : c (Fin.last _) = ⊥ := Fin.snoc_last ..
  have anti : Antitone c := fun i j h => by
    induction j using Fin.lastCases with
    | last => rw [last]; exact bot_le
    | cast j =>
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (h.trans_lt (Fin.castSucc_lt_last j)).ne
      rw [cast, cast]
      exact W.anti (mono.monotone (Fin.castSucc_le_castSucc_iff.1 h))
  refine ⟨⟨n + 1, c, anti, (cast 0).trans top, last⟩, β, fun j => ?_,
    DescendingFiltration.filtration_map_eq_coordinate_observable _ (fun j => (cast j).le) fun j a ha => ?_⟩
  · induction j using Fin.lastCases with
    | last => exact .inl last
    | cast j => exact .inr ⟨_, cast j⟩
  · rw [eq a]
    refine iSup₂_le fun i hi => (cast i).ge.trans (anti ?_)
    exact Fin.succ_le_castSucc_iff.2 (mono.lt_iff_lt.1 (ha.trans_le hi))

theorem exists_close_coordinate_observable (V : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (C : M.DescendingFiltration) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ dist (C.filtration_map_preserves_condition V) (C.coordinate_observable v) < ε := by
  obtain ⟨W, fin, steps, mab_100⟩ := V.exists_finite_step_approximation_1 hε
  obtain ⟨C, v, hC, e⟩ := exists_coordinate_filtration fin
  refine ⟨C, v, fun j => ?_, ?_⟩
  · rcases hC j with h | ⟨a, h⟩
    · exact .inr (.inl h)
    · rw [h]; exact steps a
  · rw [← e]
    exact lt_of_le_of_lt (by simpa [DescendingFiltration.induced_map_apply] using C.siegel_value_le_of_polynomial_map.action_map_lipschitz.dist_le_mul V W) mab_100
end Fin_101

end Ari_102
