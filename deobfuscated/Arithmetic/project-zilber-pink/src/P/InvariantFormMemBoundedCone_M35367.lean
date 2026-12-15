module

public import P.DistLeOfRareResidueError_M22460

public import P.ExistsRootReflectionMatrix_M22305

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
export _root_.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels (probability_eq_one_of_forall)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.bou_100
export _root_.Ari_102.PrimeLocalAnalysis.bou_100 (parameter_condition_of_loc)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.bou_100
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.mem_polar_cone_1
export _root_.Ari_102.PrimeLocalAnalysis.mem_polar_cone_1 (bilinear_form_eq_zero_of_polar)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.mem_polar_cone_1
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Loc
export _root_.Ari_102.PrimeLocalAnalysis.Loc (wei_100)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Loc
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1
export _root_.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1 (periodic_relation_of_coefficients)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (dist_finset_sum_le_sum_dist_1 weighted_pairing matrix_weight_nonneg digit_sum_product additive_pairing_cone_pair polar_cone_smul_add)
export _root_.Ari_102.PrimeLocalAnalysis (independent_shift_identity smul_finset_sum_character tendsto_dist_weighted_pairing)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

section Products

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] {σ : Type} [Fintype σ]
  {Γ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α} {x y V : σ → W.M.F}

theorem sum_character_add_smul (h : joint_observable_condition Z) (hx : ∀ α, mem_polar_cone_1 (x α) ∧ bou_100 (Z α) (x α))
    (hV : ∀ α, mem_polar_cone_1 (V α) ∧ bou_100 (Z α) (V α)) (hs : ∀ α, mem_polar_cone_1 (x α ⊞₂ V α)) (t : ℝ≥0) :
    prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ t • prime_power_fiber_scaling_finset_sum Finset.univ V = prime_power_fiber_scaling_finset_sum Finset.univ fun α => x α ⊞₂ t • V α := by
  have hinv : ∀ α (q : W.M.F), admissible_point q → matrix_family_bilinear_form (x α) q = 0 ∧ matrix_family_bilinear_form (V α) q = 0 := fun α q hq =>
    ⟨mem_polar_cone_1.bilinear_form_eq_zero_of_polar (hx α).1 (bou_100.parameter_condition_of_loc (hx α).2 (h.1 α)) hq,
      mem_polar_cone_1.bilinear_form_eq_zero_of_polar (hV α).1 (bou_100.parameter_condition_of_loc (hV α).2 (h.1 α)) hq⟩
  have hind : Indep (fun ω α => Z α ω) (fun _ : characteristic_locus => ()) := by
    refine ⟨Loc.wei_100 h.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    simp [FiniteMeasureModels.probability_eq_one_of_forall (fun _ => trivial : ∀ _ : characteristic_locus, True)]
  let C : σ → Set W.M.F := fun α => {y | ∃ a b : NNReal, y = a • x α ⊞₂ b • V α}
  have hC : ∀ α, ∀ y ∈ C α, mem_polar_cone_1 y ∧ bou_100 (Z α) y := by
    rintro α y ⟨a, b, rfl⟩
    exact ⟨polar_cone_smul_add (hx α).1 (hV α).1 (hs α) (hinv α) a b,
      (box_cone_and_is_closed_of_bounded_parameters _).1.box _ ((box_cone_and_is_closed_of_bounded_parameters _).1.smul a _ (hx α).2) _ ((box_cone_and_is_closed_of_bounded_parameters _).1.smul b _ (hV α).2)⟩
  rw [smul_finset_sum_character]
  exact (independent_box_cone_estimate h hind (fun α => let hf := additive_pairing_cone_pair (x α) (V α); ⟨hf.zero, hf.smul, hf.box⟩) hC
    (fun α => ⟨1, 0, by rw [one_smul, MetricCone.zero_smul', box_zero_eq_top]⟩)
    (fun α => ⟨0, t, by rw [MetricCone.zero_smul', zero_box_add_1]⟩) (box_cone_and_is_closed_of_bounded_parameters _).1.zero
    (box_cone_and_is_closed_of_bounded_parameters _).1.zero).2.2.2

theorem polar_cone_family_bound (h : joint_observable_condition Z) (hx : ∀ α, mem_polar_cone_1 (x α) ∧ bou_100 (Z α) (x α))
    (hy : ∀ α, mem_polar_cone_1 (y α) ∧ bou_100 (Z α) (y α)) (hV : ∀ α, mem_polar_cone_1 (V α) ∧ bou_100 (Z α) (V α))
    (variable_degree_and_coeff_le : ∀ α, mem_polar_cone_1 (x α ⊞₂ V α)) (auxiliary_polynomial_substitution_1 : ∀ α, mem_polar_cone_1 (y α ⊞₂ V α)) (mab_100 : ∀ α, SquareCornerBounds (V α) (x α) (y α)) :
    SquareCornerBounds (prime_power_fiber_scaling_finset_sum Finset.univ V) (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ y) := by
  have hsum :
      Tendsto (fun t : NNReal => ∑ α, dist (x α ⊞₂ t • V α) (y α ⊞₂ t • V α)) atTop (𝓝 0) := by
    rw [← Finset.sum_eq_zero (s := Finset.univ) fun α _ => mab_100 α]
    exact tendsto_finsetSum Finset.univ fun α _ => tendsto_dist_weighted_pairing (V α) (x α) (y α)
  refine le_antisymm (le_of_tendsto_of_tendsto' (tendsto_dist_weighted_pairing _ _ _) hsum fun t => ?_)
    (matrix_weight_nonneg _ _ _)
  rw [sum_character_add_smul h hx hV variable_degree_and_coeff_le t, sum_character_add_smul h hy hV auxiliary_polynomial_substitution_1 t]
  exact dist_finset_sum_le_sum_dist_1 _ _ _

theorem weighted_pairing_independent_sum {Δ Θ : Type} {Y : characteristic_locus → Δ} {Y' : characteristic_locus → Θ} (h : Indep Y Y') {V Ξ x y : W.M.F}
    (hN : mem_polar_cone_1 V) (hV : bou_100 Y V) (h_loc_23822 : bou_100 Y' Ξ) (hx : bou_100 Y' x) (hy : bou_100 Y' y) :
    weighted_pairing (V ⊞₂ Ξ) x y = weighted_pairing Ξ x y := by
  have hc := fun (t : ℝ≥0) {a b : W.M.F} (ha : bou_100 Y' a) (hb : bou_100 Y' b) =>
    indep_dist_and_assoc h (hN.smul t) ((box_cone_and_is_closed_of_bounded_parameters Y).1.smul t _ hV) ha hb
  have key : ∀ t : ℝ≥0, ∀ z, bou_100 Y' z → z ⊞₂ t • (V ⊞₂ Ξ) = t • V ⊞₂ (z ⊞₂ t • Ξ) :=
    fun t z hz => by
    rw [smul_metric_cone_box, binary_sum_comm z, ← (hc t ((box_cone_and_is_closed_of_bounded_parameters Y').1.smul t _ h_loc_23822) hz).2, binary_sum_comm (t • Ξ)]
  unfold weighted_pairing
  refine iInf_congr fun t => ?_
  rw [key t x hx, key t y hy]
  exact (hc t ((box_cone_and_is_closed_of_bounded_parameters Y').1.box _ hx _ ((box_cone_and_is_closed_of_bounded_parameters Y').1.smul t _ h_loc_23822))
    ((box_cone_and_is_closed_of_bounded_parameters Y').1.box _ hy _ ((box_cone_and_is_closed_of_bounded_parameters Y').1.smul t _ h_loc_23822))).1

end Products

private theorem character_sum_mem_bound {K : Type} [Field K] {M : Fin_101 K} {σ : Type} [Fintype σ]
    {𝒦 : Set M.F} (h : AdditivePairingCone 𝒦) (s : Finset ℕ) {a : σ → ℕ → M.F} {F : ℕ → M.F}
    (ha : ∀ α, ∀ i ∈ s, a α i ∈ 𝒦) (hF : ∀ i ∈ s, F i ∈ 𝒦) (ϱ : ℝ≥0) :
    ((prime_power_fiber_scaling_finset_sum Finset.univ fun α => prime_power_fiber_scaling_finset_sum s (a α)) ⊞₂ ((Fintype.card σ * ϱ : ℝ≥0) • prime_power_fiber_scaling_finset_sum s F)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => prime_power_fiber_scaling_finset_sum s fun i => a α i ⊞₂ ϱ • F i := by
  have hS := h.smul ϱ _ (h.finset_sum_mem_cone hF)
  simp only [h.pair_finset_sum (ha _) fun i hi => h.smul ϱ _ (hF i hi), ← smul_finset_sum_character]
  rw [h.pair_finset_sum (fun α _ => h.finset_sum_mem_cone (ha α)) fun _ _ => hS, sum_character_const, Finset.card_univ,
    mul_smul]

private theorem uniform_residue_lift_estimate {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}
    {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {E : σ → characteristic_locus → ZMod (p ^ (n + 1))}
    (hE : siegel_uniformization_1 fun ω α => E α ω) (a : σ → ZMod (p ^ (n + 1))) {i : ℕ} (hi : i < n + 1)
    {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) {ϱ : ℝ≥0} (h_loc_1054 : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ ≤ ϱ)
    (hu : siegel_uniformization_1 (linear_combination_digit i a E)) :
    D.indicator_transform_at_six γ (admissible_ray_of_local_bounds p i ∘ polynomial_expression_bound_map_of_monomials a E) ⊞₂ ϱ • witt_lift_matrix_condition W (reduce_coordinates i E) =
      D.indicator_transform_at_six γ (linear_combination_digit i a E) ⊞₂ ϱ • witt_lift_matrix_condition W (reduce_coordinates i E) := by
  obtain ⟨κ, hκ⟩ := digit_sum_product hi a
  have e : admissible_ray_of_local_bounds p i ∘ polynomial_expression_bound_map_of_monomials a E = fun ω => linear_combination_digit i a E ω + κ (reduce_coordinates i E ω) :=
    funext fun ω => hκ fun β => E β ω
  have hind : Indep (linear_combination_digit i a E) (reduce_coordinates i E) :=
    indep_coordinate_of_not_mem (siegel_uniformization_digits hE) (fun b => (b.2 : ℕ) = i)
      (fun ω ω' h => Finset.sum_congr rfl fun β _ => congrArg (_ * ·) (h (β, ⟨i, hi⟩) rfl))
      (fun ω ω' h => funext fun β =>
        (admissible_ray_congr hi.le _ _).2 fun k hk => h (β, ⟨k, by omega⟩) (by simp only; omega))
  rw [e]
  exact independent_shift_identity (D.eqv γ hγ) (CommonMeasureFamily.indicator_transform_le_smul D hγ h_loc_1054) hu hind κ

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {σ : Type} [Fintype σ]
  [DecidableEq σ] {n : ℕ}

theorem invariant_form_mem_bounded_cone {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) : mem_polar_cone_1 (invariant_form_matrix W n E) ∧ bou_100 E (invariant_form_matrix W n E) := by
  obtain ⟨D⟩ := exists_indep_uniform_split (W := W)
  obtain ⟨I, hI⟩ := hE.1
  obtain ⟨B, hB, -⟩ := siegel_uniformization_1.periodic_relation_of_coefficients hE (indep_of_disjoint_supports (Z' := fun _ : characteristic_locus => ()) (I' := ∅) hI
    (fun _ _ _ => rfl) (Finset.disjoint_empty_right I))
  exact (compatible_pair_and_cone_bounds (D := D) hE hB).2.1

theorem weighted_pairing_of_parameter_bound {E : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω) {τ : Type} [Fintype τ]
    (i : τ ↪ σ) {x y : W.M.F} (hx : bou_100 (fun ω β => E (i β) ω) x)
    (hy : bou_100 (fun ω β => E (i β) ω) y) :
    weighted_pairing (observable_family_value W n E) x y = weighted_pairing (observable_family_value W n (E ∘ i)) x y := by
  classical
  have hu := (joint_iff_marginals_and_independence.1 hE).1
  obtain ⟨𝒦, h_loc_5357, hm, hN⟩ := exists_pairing_cone_subset_polar (W := W) (joint_iff_marginals_and_independence.1 hE).2 fun α => invariant_form_mem_bounded_cone (hu α)
  set s := Finset.univ.filter fun α => α ∉ Set.range i
  set V := prime_power_fiber_scaling_finset_sum s fun α => invariant_form_matrix W n (E α)
  have hV : V ∈ 𝒦 := h_loc_5357.finset_sum_mem_cone fun α _ => hm α
  have h_loc_23822 : observable_family_value W n (E ∘ i) ∈ 𝒦 := h_loc_5357.finset_sum_mem_cone fun β _ => hm (i β)
  have hsplit : observable_family_value W n E = V ⊞₂ observable_family_value W n (E ∘ i) := by
    have hu : Finset.univ = s ∪ Finset.univ.map i := by
      ext α; by_cases h : α ∈ Set.range i <;> simp_all [s]
    rw [observable_family_value, observable_family_value, hu, h_loc_5357.disjoint_union_character (Finset.disjoint_left.2 fun α (h1 : α ∈ s) h2 =>
      (Finset.mem_filter.1 h1).2 (by simpa using h2))
      fun α _ => hm α, h_loc_5357.sum_character_map i fun β _ => hm (i β)]
    rfl
  let Y := fun ω (α : {α // α ∉ Set.range i}) => E α ω
  rw [hsplit, weighted_pairing_independent_sum (Y := Y) (indep_coordinate_of_not_mem hE (fun α => α ∉ Set.range i)
      (fun ω ω' e => funext fun a => e a a.2) fun ω ω' e => funext fun β => e (i β) (by simp))
      (hN _ hV) ?_ ?_ hx hy]
  · exact (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun α hα =>
      bou_100.mono (invariant_form_mem_bounded_cone (hu α)).2 fun _ _ e => congrFun e ⟨α, (Finset.mem_filter.1 hα).2⟩
  · exact (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun β _ => bou_100.mono (invariant_form_mem_bounded_cone (hu (i β))).2 fun _ _ e => congrFun e β

theorem square_corner_bounds_succ_1 {E : σ → characteristic_locus → ZMod (p ^ (n + 1))} (hE : siegel_uniformization_1 fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0}
    (hγ : ∀ α i, measurable_bounded_on_fundamental_interval p (γ α i)) :
    SquareCornerBounds (observable_family_value W (n + 1) E) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => residue_profile_mem D (n + 1) (γ α) (polynomial_expression_bound_map_of_monomials (g α) E))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => residue_profile_mem D (n + 1) (γ α) (residue_linear_combination (g α) E)) := by
  choose ρ hρ using fun α i => let ⟨b, hb⟩ := (hγ α i).2
    (⟨b, fun μ hμ => hb ⟨μ, hμ, rfl⟩⟩ : ∃ ϱ : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ α i μ ≤ ϱ)
  set ϱ : ℝ≥0 := ∑ x ∈ Finset.univ ×ˢ Finset.range (n + 1), ρ x.1 x.2
  have h_loc_1054 : ∀ α, ∀ i ∈ Finset.range (n + 1), ∀ μ ∈ Set.Ico 1 (p : ℝ), γ α i μ ≤ ϱ :=
    fun α i hi μ hμ => (hρ α i μ hμ).trans
      (Finset.single_le_sum (f := fun x => ρ x.1 x.2) (a := (α, i)) (fun _ _ => zero_le)
        (Finset.mem_product.2 ⟨Finset.mem_univ α, hi⟩))
  have mk : ∀ L : σ → characteristic_locus → ZMod (p ^ (n + 1)), residue_family_compatible_2 E L →
      ((prime_power_fiber_scaling_finset_sum Finset.univ fun α => prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) fun i =>
          D.indicator_transform_at_six (γ α i) (admissible_ray_of_local_bounds p i ∘ L α)) ⊞₂
        ((Fintype.card σ * ϱ : ℝ≥0) • prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) fun i => witt_lift_matrix_condition W (reduce_coordinates i E))) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) fun i =>
        D.indicator_transform_at_six (γ α i) (admissible_ray_of_local_bounds p i ∘ L α) ⊞₂ ϱ • witt_lift_matrix_condition W (reduce_coordinates i E) := fun L hL => by
    obtain ⟨𝒦, h_loc_5357⟩ := exists_common_uniform_family D (residue_family_compatible_2.eventually_norm_sub_fderiv_le_second_variable hL hE)
    exact character_sum_mem_bound h_loc_5357.flat _ (F := fun i => witt_lift_matrix_condition W (reduce_coordinates i E))
      (fun α i hi => h_loc_5357.indicator_transform_at_six (hγ α i) α i (Finset.mem_range.1 hi)) (fun i hi => by
        rw [← hL.reduced_coordinate_matrix_eq (Finset.mem_range.1 hi).le]; exact h_loc_5357.low (Finset.mem_range.1 hi).le) ϱ
  have hu' := siegel_uniformization_digits (residue_family_compatible_2.eventually_norm_sub_fderiv_le_second_variable (residue_compatible_of_unit E hg) hE)
  refine zero_corner_bounds_of_eq (t := (Fintype.card σ * ϱ : ℝ≥0)) ?_
  rw [valuation_matrix_eq_sum_1 hE]
  refine (mk _ (residue_compatible_fraction_generators E hg)).trans ((finset_sum_character_congr_1 fun α _ => finset_sum_character_congr_1 fun i hi => ?_).trans
    (mk _ (residue_compatible_of_unit E hg)).symm)
  have hi' := Finset.mem_range.1 hi
  have hu : siegel_uniformization_1 (linear_combination_digit i (g α) E) := by
    rw [← digit_linear_combination (g α) E hi']; exact (joint_iff_marginals_and_independence.1 hu').1 (α, ⟨i, hi'⟩)
  rw [digit_linear_combination (g α) E hi']
  exact uniform_residue_lift_estimate hE (g α) hi' (hγ α i) (h_loc_1054 α i hi) hu

theorem fundamental_interval_parameter_bound {E : σ → characteristic_locus → ZMod (p ^ (n + 1))} (hE : siegel_uniformization_1 fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0}
    (hγ : ∀ α i, measurable_bounded_on_fundamental_interval p (γ α i)) {x : σ → W.M.F} (hx : ∀ α, bou_100 (polynomial_expression_bound_map_of_monomials (g α) E) (x α))
    (h : ∀ α, SquareCornerBounds (invariant_form_matrix W (n + 1) (polynomial_expression_bound_map_of_monomials (g α) E)) (x α) (residue_profile_mem D (n + 1) (γ α) (polynomial_expression_bound_map_of_monomials (g α) E)))
    (hp : 3 ≤ p) :
    SquareCornerBounds (observable_family_value W (n + 1) E) (prime_power_fiber_scaling_finset_sum Finset.univ x)
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => residue_profile_mem D (n + 1) (γ α) (residue_linear_combination (g α) E)) := by
  have hL : siegel_uniformization_1 fun ω α => polynomial_expression_bound_map_of_monomials (g α) E ω := residue_family_compatible_2.eventually_norm_sub_fderiv_le_second_variable (residue_compatible_fraction_generators E hg) hE
  have h_loc_19496 := (joint_iff_marginals_and_independence.1 hL).1
  have h_loc_10909 := fun α => SquareCornerBounds.admissible_ray_of_local_bounds (h_loc_19496 α) hp (hγ α) (h α)
  have homogeneous_component_eq_self_1 := fun α => SquareCornerBounds.admissible_ray_of_local_bounds (D := D) (h_loc_19496 α) hp (hγ α) (zero_corner_bounds_of_eq (t := 0) rfl)
  have hy : ∀ α, mem_polar_cone_1 (residue_profile_mem D (n + 1) (γ α) (polynomial_expression_bound_map_of_monomials (g α) E)) ∧
      bou_100 (polynomial_expression_bound_map_of_monomials (g α) E) (residue_profile_mem D (n + 1) (γ α) (polynomial_expression_bound_map_of_monomials (g α) E)) := fun α => by
    obtain ⟨𝒦, h_loc_5357⟩ := exists_common_uniform_family D (E := fun (_ : Unit) => polynomial_expression_bound_map_of_monomials (g α) E)
      (FiniteMeasureModels.siegel_uniformization_comp_equiv (h_loc_19496 α) (Equiv.funUnique Unit _).symm)
    have hm := InvariantIndicatorCone.residue_profile_mem h_loc_5357 (hγ α) ()
    exact ⟨h_loc_5357.preserved_under_nonneg_shift _ hm, bou_100.mono (h_loc_5357.fix _ hm) fun _ _ e => funext fun _ => e⟩
  have hA := polar_cone_family_bound (Z := fun α => polynomial_expression_bound_map_of_monomials (g α) E) (x := x)
    (y := fun α => residue_profile_mem D (n + 1) (γ α) (polynomial_expression_bound_map_of_monomials (g α) E))
    (V := fun α => invariant_form_matrix W (n + 1) (polynomial_expression_bound_map_of_monomials (g α) E)) (joint_iff_marginals_and_independence.1 hL).2
    (fun α => ⟨by simpa only [zero_smul', box_zero_eq_top] using (h_loc_10909 α).1 0, hx α⟩) hy
    (fun α => invariant_form_mem_bounded_cone (h_loc_19496 α)) (fun α => by simpa only [one_smul] using (h_loc_10909 α).1 1)
    (fun α => by simpa only [one_smul] using (homogeneous_component_eq_self_1 α).1 1) h
  rw [show (prime_power_fiber_scaling_finset_sum Finset.univ fun α => invariant_form_matrix W (n + 1) (polynomial_expression_bound_map_of_monomials (g α) E)) = observable_family_value W (n + 1) E from
    residue_family_compatible_2.eval_auxiliary_family (residue_compatible_fraction_generators E hg) hE] at hA
  exact hA.trans (square_corner_bounds_succ_1 hE hg hγ)

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
