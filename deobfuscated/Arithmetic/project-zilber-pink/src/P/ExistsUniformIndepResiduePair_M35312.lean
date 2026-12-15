module

public import P.FiltrationBreakpoints_M93973

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
export _root_.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels (observable_relation_comp_1 random_variable_relation_refl)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Indep
export _root_.Ari_102.PrimeLocalAnalysis.Indep (indep_pair_reassoc)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Indep
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (filtration_add_independent)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.weighted_witt_coordinate_set_inclusion
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {Γ Δ Θ : Type} [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]

private theorem exists_uniform_indep_residue_pair (φ : Γ →+ Δ) (hφ : Function.Surjective φ) :
    ∃ (s : Δ → Γ) (ψ : Γ → φ.ker), (∀ x, s (φ x) + ψ x = x) ∧
      (∀ x (k : φ.ker), ψ (x + k) = k + ψ x) ∧ Function.Bijective fun x => (ψ x, φ x) := by
  obtain ⟨t, hs⟩ := hφ.hasRightInverse
  refine ⟨t, fun x => ⟨x - t (φ x), by simp [hs _]⟩,
    fun x => add_sub_cancel _ _, fun x k => Subtype.ext ?_, fun x y h => ?_, fun ⟨k, d⟩ => ?_⟩
  · change x + (k : Γ) - _ = k + (x - _)
    rw [map_add, AddMonoidHom.mem_ker.1 k.2, add_zero]
    abel
  · simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    rw [h.2] at h
    exact sub_left_injective h.1
  · have hd : φ (t d + k) = d := by
      rw [map_add, AddMonoidHom.mem_ker.1 k.2, hs, add_zero]
    exact ⟨_, Prod.ext (Subtype.ext (by simp only [hd]; abel)) hd⟩
variable [Fintype Γ] [Fintype Δ] [Fintype Θ] {E E' : characteristic_locus → Γ}
omit [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ] in
private theorem siegel_uniformization_indep_comp (hE : siegel_uniformization_1 E) {ψ : Γ → Θ} {φ : Γ → Δ}
    (bij : Function.Bijective fun x => (ψ x, φ x))
    {Λ : Type} {Z : characteristic_locus → Λ} (h : Indep Z E) : siegel_uniformization_1 (ψ ∘ E) ∧ Indep (ψ ∘ E) (exi_114 Z (φ ∘ E)) := by
  have u : siegel_uniformization_1 (exi_114 (ψ ∘ E) (φ ∘ E)) := FiniteMeasureModels.siegel_uniformization_comp_equiv hE (Equiv.ofBijective _ bij)
  obtain ⟨u, -, i⟩ := uniform_pair_iff.1 u
  exact ⟨u, (Indep.indep_pair_reassoc (h.mono (FiniteMeasureModels.random_variable_relation_refl Z)
    (FiniteMeasureModels.observable_relation_comp_1 E fun x => (ψ x, φ x))) i).2⟩
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense]
theorem independent_lift_estimate {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {χ : Γ →+ Θ}
    (hχ : Function.Surjective χ) {μ : Γ →+ Γ}
    (maps : ∀ x, χ x = 0 → φ (μ x) = 0) (exists_theta_mem_mul_with_smul_identity : ∀ y, φ y = 0 → ∃ x, χ x = 0 ∧ μ x = y)
    (hE : siegel_uniformization_1 (exi_114 E E'))
    (c : ℝ≥0) {y : W.M.F} (hy : bou_100 (χ ∘ E') y) : filtration_level_condition_bounded_filtration_map E (c • witt_lift_matrix_condition W (fun ω => E ω + μ (E' ω)) ⊞₂ y) =
      filtration_level_condition_bounded_filtration_map (φ ∘ E) (c • witt_lift_matrix_condition W (fun ω => φ (E ω + μ (E' ω))) ⊞₂ y) := by
  open FiniteMeasureModels in
  classical
  obtain ⟨successor_subspace, h_loc_3626, h_loc_17204⟩ := uniform_pair_iff.1 hE
  set Z := fun ω => E ω + μ (E' ω)
  obtain ⟨-, ψ, -, hψ, h_le_2442⟩ := exists_uniform_indep_residue_pair φ hφ
  obtain ⟨s, ψ', hs, -, h_arg_6694⟩ := exists_uniform_indep_residue_pair χ hχ
  obtain ⟨submodule_rank_bound, iK⟩ := siegel_uniformization_indep_comp h_loc_3626 h_arg_6694 h_loc_17204
  let μ' := (μ.comp χ.ker.subtype).codRestrict φ.ker fun x =>
    AddMonoidHom.mem_ker.2 (maps x (AddMonoidHom.mem_ker.1 x.2))
  have h_surj_37 : Function.Surjective μ' := fun k => by
    obtain ⟨x, hx, e⟩ := exists_theta_mem_mul_with_smul_identity k (AddMonoidHom.mem_ker.1 k.2)
    exact ⟨⟨x, AddMonoidHom.mem_ker.2 hx⟩, Subtype.ext e⟩
  have h_loc_24813 : Indep (ψ ∘ Z) (exi_114 E (χ ∘ E')) := by
    convert (Indep.finite_polynomial_system_estimate (submodule_rank_bound.comp (prime_condition_of_surjective μ' h_surj_37)) (iK.mono (observable_relation_comp_1 _ μ') (random_variable_relation_refl _))
      fun t => Equiv.addRight (ψ (t.1 + μ (s t.2)))).2 using 1
    funext ω
    show ψ (E ω + μ (E' ω)) = _
    simp only [Equiv.coe_addRight, ← hψ]
    conv_lhs => rw [← hs (E' ω)]
    rw [map_add, add_assoc]
    rfl
  have h_loc_16374 : ∀ a b, χ a = χ b → φ (μ a) = φ (μ b) := fun a b h => by
    have := maps (a - b) (by rw [map_sub, h, sub_self])
    rwa [map_sub, map_sub, sub_eq_zero] at this
  have h_loc_210 : ∀ {Λ : Type} (f : Γ → Λ) (hf : ∀ a b, f a = f b → φ a = φ b),
      observable_relation (φ ∘ Z) (exi_114 (f ∘ E) (χ ∘ E')) := fun f hf ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    change φ (E ω + μ (E' ω)) = φ (E ω' + μ (E' ω'))
    rw [map_add, map_add, hf _ _ e₁, h_loc_16374 _ _ e₂]
  have loc : Loc Z := hE.1.comp fun p => p.1 + μ p.2
  have fix : ∀ {Λ : Type} (f : Γ → Λ), bou_100 (f ∘ Z) (c • witt_lift_matrix_condition W (f ∘ Z)) :=
    fun f => (box_cone_and_is_closed_of_bounded_parameters _).1.smul c _ (bounded_parameter_set_of_loc (loc.comp f))
  have n := (mem_polar_cone_of_local (W := W) (loc.comp ψ)).smul c
  have f₀ := h_loc_210 id fun _ _ => congrArg φ
  have rational_box_approximation_of_coordinates := (fix φ).mono f₀
  have hT := hy.mono (coordinate_pair_relation E (χ ∘ E'))
  rw [((valuation_matrix_eq_of_same_fibers (observable_relation_comp_1 Z fun x => (ψ x, φ x)) fun _ _ e => h_le_2442.1 e).symm.trans
    (independent_sum_and_orthogonality (h_loc_24813.mono (random_variable_relation_refl _) f₀)).1), smul_metric_cone_box, ← (indep_dist_and_assoc h_loc_24813 n (fix ψ) rational_box_approximation_of_coordinates hT).2,
    filtration_add_independent h_loc_24813 (observable_relation_prime_power_zero_one _ _) n (fix ψ)
      ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ rational_box_approximation_of_coordinates _ hT)]
  have key := filtration_map_independent_sum (siegel_uniformization_indep_comp successor_subspace h_le_2442 (h_loc_17204.symm.mono (observable_relation_comp_1 _ χ) (random_variable_relation_refl E))).2
    (coordinate_pair_relation _ _) (fun q _ => (bilinear_form_zero_left q).le)
    (box_cone_and_is_closed_of_bounded_parameters _).1.zero (((box_cone_and_is_closed_of_bounded_parameters _).1.box _ ((fix φ).mono (h_loc_210 φ fun _ _ => id))
      _ (hy.mono (coordinate_pair_relation _ _))).mono (observable_relation_comp_1 _ Prod.swap))
  rw [zero_box_add_1, zero_box_add_1] at key
  rw [← filtration_map_eq_of_mutual_observability (observable_relation_comp_1 E fun x => (ψ x, φ x)) fun _ _ e => h_le_2442.1 e]
  exact key
theorem bounded_multiplier_comp {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {y : (characteristic_locus → Δ) → W.M.F} (hy : Eqv y)
    (c : ℝ≥0) (hE : siegel_uniformization_1 E) : bounded_multiplier_of_cell_bounds W c (fun E => y (φ ∘ E)) E = bounded_multiplier_of_cell_bounds W c y (φ ∘ E) := by
  obtain ⟨E', u', i⟩ := exists_independent_subset_rank_bound Γ hE.1
  have b := prime_condition_of_surjective φ hφ
  have u := uniform_pair_iff.2 ⟨hE, u', i.symm⟩
  have key := independent_lift_estimate hφ hφ (μ := AddMonoidHom.id Γ) (fun _ h => h)
    (fun x hx => ⟨x, hx, rfl⟩) u c (hy.exists_base_coordinates_of_galois_stable_line (u'.comp b))
  simp only [AddMonoidHom.id_apply, map_add] at key
  rw [equivariant_transport_eq (hy.comp b) c u, equivariant_transport_eq hy c (uniform_pair_iff.2
    ⟨hE.comp b, u'.comp b, i.symm.mono (FiniteMeasureModels.observable_relation_comp_1 _ _)
      (FiniteMeasureModels.observable_relation_comp_1 _ _)⟩), binary_sum_comm _ (c • _), binary_sum_comm _ (c • _)]
  exact key
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.weighted_witt_coordinate_set_inclusion
