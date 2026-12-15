module

public import P.DistLeOfRareResidueError_M99724
public import P.ExistsRootReflectionMatrix_M22305

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

section Products
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] {σ : Type} [Fintype σ] {Γ : σ → Type}
  {Z : ∀ α, characteristic_locus → Γ α} {x y V : σ → W.M.F}
theorem sum_character_add_smul (h : joint_observable_condition Z) (hx : ∀ α, mem_polar_cone_1 (x α) ∧ bou_100 (Z α) (x α)) (hV : ∀ α, mem_polar_cone_1 (V α) ∧ bou_100 (Z α) (V α))
    (hs : ∀ α, mem_polar_cone_1 (x α ⊞₂ V α)) (t : ℝ≥0) :
    prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ t • prime_power_fiber_scaling_finset_sum Finset.univ V = prime_power_fiber_scaling_finset_sum Finset.univ fun α => x α ⊞₂ t • V α := by
  obtain ⟨Z', -, ind⟩ := exists_independent_subset_rank_bound Unit (Loc.wei_100 h.1)
  rw [smul_finset_sum_character]
  refine (independent_box_cone_estimate h ind.symm (fun α => (additive_pairing_cone_pair (x α) (V α)).box_cone_generated) ?_ (fun α => ⟨1, 0, by simp⟩)
    (fun α => ⟨0, t, by simp⟩) (box_cone_and_is_closed_of_bounded_parameters Z').1.zero (box_cone_and_is_closed_of_bounded_parameters Z').1.zero).2.2.2
  rintro α _ ⟨a, b, rfl⟩
  exact ⟨polar_cone_smul_add (hx α).1 (hV α).1 (hs α) (fun u hu => ⟨(hx α).1.bilinear_form_eq_zero_of_polar ((hx α).2.parameter_condition_of_loc (h.1 α)) hu,
      (hV α).1.bilinear_form_eq_zero_of_polar ((hV α).2.parameter_condition_of_loc (h.1 α)) hu⟩) a b,
    (box_cone_and_is_closed_of_bounded_parameters _).1.box _ ((box_cone_and_is_closed_of_bounded_parameters _).1.smul a _ (hx α).2) _ ((box_cone_and_is_closed_of_bounded_parameters _).1.smul b _ (hV α).2)⟩

theorem polar_cone_family_bound (h : joint_observable_condition Z) (hx : ∀ α, mem_polar_cone_1 (x α) ∧ bou_100 (Z α) (x α)) (hy : ∀ α, mem_polar_cone_1 (y α) ∧ bou_100 (Z α) (y α))
    (hV : ∀ α, mem_polar_cone_1 (V α) ∧ bou_100 (Z α) (V α)) (variable_degree_and_coeff_le : ∀ α, mem_polar_cone_1 (x α ⊞₂ V α)) (auxiliary_polynomial_substitution_1 : ∀ α, mem_polar_cone_1 (y α ⊞₂ V α))
    (mab_100 : ∀ α, SquareCornerBounds (V α) (x α) (y α)) : SquareCornerBounds (prime_power_fiber_scaling_finset_sum Finset.univ V) (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ y) := by
  refine tendsto_dist_translate_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun t => ?_)
    (by simpa using tendsto_finsetSum Finset.univ fun α _ => tendsto_dist_translate_zero.1 (mab_100 α)))
  rw [sum_character_add_smul h hx hV variable_degree_and_coeff_le, sum_character_add_smul h hy hV auxiliary_polynomial_substitution_1]
  exact dist_finset_sum_le_sum_dist_1 _ _ _

theorem weighted_pairing_independent_sum {Δ Θ : Type} {Y : characteristic_locus → Δ} {Y' : characteristic_locus → Θ} (h : Indep Y Y') {V Ξ x y : W.M.F} (hN : mem_polar_cone_1 V)
    (hV : bou_100 Y V) (h_loc_23822 : bou_100 Y' Ξ) (hx : bou_100 Y' x) (hy : bou_100 Y' y) : weighted_pairing (V ⊞₂ Ξ) x y = weighted_pairing Ξ x y := by
  refine congrArg iInf (funext fun t => ?_)
  have hN := hN.smul t
  have hV := (box_cone_and_is_closed_of_bounded_parameters Y).1.smul t _ hV
  have h_loc_23822 := (box_cone_and_is_closed_of_bounded_parameters Y').1.smul t _ h_loc_23822
  have split : ∀ z : W.M.F, bou_100 Y' z → z ⊞₂ t • (V ⊞₂ Ξ) = t • V ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [smul_metric_cone_box, binary_sum_comm z, binary_sum_comm z, (indep_dist_and_assoc h hN hV h_loc_23822 hz).2]
  rw [split x hx, split y hy, (indep_dist_and_assoc h hN hV ((box_cone_and_is_closed_of_bounded_parameters Y').1.box _ hx _ h_loc_23822) ((box_cone_and_is_closed_of_bounded_parameters Y').1.box _ hy _ h_loc_23822)).1]
end Products

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {σ : Type} [Fintype σ] [DecidableEq σ]
  {n : ℕ}

theorem invariant_form_mem_bounded_cone {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) : mem_polar_cone_1 (invariant_form_matrix W n E) ∧ bou_100 E (invariant_form_matrix W n E) := by
  obtain ⟨E', -, ind⟩ := exists_independent_subset_rank_bound Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.periodic_relation_of_coefficients ind.symm
  obtain ⟨D⟩ := exists_indep_uniform_split (W := W)
  exact (compatible_pair_and_cone_bounds (D := D) hE hB).2.1

theorem weighted_pairing_of_parameter_bound {E : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : bou_100 (fun ω β => E (i β) ω) x) (hy : bou_100 (fun ω β => E (i β) ω) y) :
    weighted_pairing (observable_family_value W n E) x y = weighted_pairing (observable_family_value W n (E ∘ i)) x y := by
  obtain ⟨D⟩ := exists_indep_uniform_split (W := W)
  obtain ⟨𝒦, h⟩ := exists_common_uniform_family D hE
  have hermitian_pairing_eq_twice_norm_sq := fun α => invariant_form_mem_bounded_cone (W := W) ((joint_iff_marginals_and_independence.1 hE).1 α)
  have split : observable_family_value W n E = (prime_power_fiber_scaling_finset_sum (Finset.univ.map i)ᶜ fun α => invariant_form_matrix W n (E α)) ⊞₂ observable_family_value W n (E ∘ i) := by
    rw [observable_family_value, observable_family_value, ← Finset.union_compl (Finset.univ.map i), h.flat.disjoint_union_character disjoint_compl_right fun α _ => h.hermitian_pairing_eq_twice_norm_sq α,
      h.flat.sum_character_map i fun β _ => h.hermitian_pairing_eq_twice_norm_sq _, binary_sum_comm]
    rfl
  have ind : Indep (fun ω (α : ((Finset.univ.map i)ᶜ : Finset σ)) => E α ω) fun ω β => E (i β) ω :=
    indep_coordinate_of_not_mem hE (· ∈ (Finset.univ.map i)ᶜ) (fun _ _ e => funext fun α => e α α.2)
      fun _ _ e => funext fun β => e _ (by simp)
  rw [split]
  exact weighted_pairing_independent_sum ind (h.preserved_under_nonneg_shift _ (h.flat.finset_sum_mem_cone fun α _ => h.hermitian_pairing_eq_twice_norm_sq α))
    ((box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun α hα => (hermitian_pairing_eq_twice_norm_sq α).2.mono fun _ _ e => congrFun e ⟨α, hα⟩)
    ((box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun β _ => (hermitian_pairing_eq_twice_norm_sq (i β)).2.mono fun _ _ e => congrFun e β) hx hy

private theorem filtration_estimate_of_indep {E L : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω) (hL : residue_family_compatible_2 E L)
    {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, measurable_bounded_on_fundamental_interval p (γ α i)) (t : ℝ≥0) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun α => residue_profile_mem D n (γ α) (L α)) ⊞₂ ((Fintype.card σ : ℝ≥0) * t) • observable_family_value W n E =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => prime_power_fiber_scaling_finset_sum (Finset.range n) fun i =>
        D.indicator_transform_at_six (γ α i) (admissible_ray_of_local_bounds p i ∘ L α) ⊞₂ t • witt_lift_matrix_condition W (reduce_coordinates i E) := by
  obtain ⟨𝒦, h⟩ := exists_common_uniform_family D (hL.eventually_norm_sub_fderiv_le_second_variable hE)
  have low : ∀ i ∈ Finset.range n, t • witt_lift_matrix_condition W (reduce_coordinates i E) ∈ 𝒦 := fun i hi =>
    h.flat.smul t _ (hL.reduced_coordinate_matrix_eq (W := W) (Finset.mem_range.1 hi).le ▸ h.low (Finset.mem_range.1 hi).le)
  rw [mul_smul, ← Finset.card_univ, ← sum_character_const, valuation_matrix_eq_sum_1 hE, smul_finset_sum_character,
    ← h.flat.pair_finset_sum (fun α _ => h.residue_profile_mem (hγ α) α) fun _ _ => h.flat.finset_sum_mem_cone low]
  exact finset_sum_character_congr_1 fun α _ => (h.flat.pair_finset_sum (fun i hi => h.indicator_transform_at_six (hγ α i) α i (Finset.mem_range.1 hi)) low).symm

theorem square_corner_bounds_succ_1 {E : σ → characteristic_locus → ZMod (p ^ (n + 1))} (hE : siegel_uniformization_1 fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, measurable_bounded_on_fundamental_interval p (γ α i)) :
    SquareCornerBounds (observable_family_value W (n + 1) E) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => residue_profile_mem D (n + 1) (γ α) (polynomial_expression_bound_map_of_monomials (g α) E))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => residue_profile_mem D (n + 1) (γ α) (residue_linear_combination (g α) E)) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, ∀ α, ∀ i < n + 1, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ α i μ ≤ t := by
    choose b hb using fun a : σ × Fin (n + 1) => (hγ a.1 a.2).2
    obtain ⟨t, ht⟩ := Finite.exists_le b
    exact ⟨t, fun α i hi μ hμ => (hb (α, ⟨i, hi⟩) ⟨μ, hμ, rfl⟩).trans (ht _)⟩
  have sta_101 := residue_compatible_of_unit E hg
  refine zero_corner_bounds_of_eq (t := Fintype.card σ * t) ?_
  rw [filtration_estimate_of_indep hE (residue_compatible_fraction_generators E hg) hγ, filtration_estimate_of_indep hE sta_101 hγ]
  refine finset_sum_character_congr_1 fun α _ => finset_sum_character_congr_1 fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  obtain ⟨κ, hκ⟩ := digit_sum_product hi (g α)
  have ind : Indep (admissible_ray_of_local_bounds p i ∘ residue_linear_combination (g α) E) (reduce_coordinates i E) := (indep_reduced_upper_digits (sta_101.eventually_norm_sub_fderiv_le_second_variable hE) hi.le).symm.mono
    (fun _ _ e => congrFun e ⟨(α, ⟨i, hi⟩), le_rfl⟩) fun ω ω' e => funext ((sta_101 i hi.le ω ω').2 (congrFun e))
  rw [← independent_shift_identity (D.eqv _ (hγ α i)) (D.indicator_transform_le_smul (hγ α i) (ht α i hi))
    ((joint_iff_marginals_and_independence.1 (siegel_uniformization_digits (sta_101.eventually_norm_sub_fderiv_le_second_variable hE))).1 (α, ⟨i, hi⟩)) ind κ, digit_linear_combination _ _ hi]
  exact congrArg (fun e => D.indicator_transform_at_six (γ α i) e ⊞₂ _) (funext fun ω => hκ fun β => E β ω)

theorem fundamental_interval_parameter_bound {E : σ → characteristic_locus → ZMod (p ^ (n + 1))} (hE : siegel_uniformization_1 fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, measurable_bounded_on_fundamental_interval p (γ α i))
    {x : σ → W.M.F} (hx : ∀ α, bou_100 (polynomial_expression_bound_map_of_monomials (g α) E) (x α))
    (h : ∀ α, SquareCornerBounds (invariant_form_matrix W (n + 1) (polynomial_expression_bound_map_of_monomials (g α) E)) (x α) (residue_profile_mem D (n + 1) (γ α) (polynomial_expression_bound_map_of_monomials (g α) E))) (hp : 3 ≤ p) :
    SquareCornerBounds (observable_family_value W (n + 1) E) (prime_power_fiber_scaling_finset_sum Finset.univ x)
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => residue_profile_mem D (n + 1) (γ α) (residue_linear_combination (g α) E)) := by
  obtain ⟨eventually_norm_sub_fderiv_le_second_variable, ind⟩ := joint_iff_marginals_and_independence.1 ((residue_compatible_fraction_generators E hg).eventually_norm_sub_fderiv_le_second_variable hE)
  have mem_succ_of_bounded_iteration := fun α => ((h α).admissible_ray_of_local_bounds (eventually_norm_sub_fderiv_le_second_variable α) hp (hγ α)).1
  have ny := fun α => ((SquareCornerBounds.exists_root_reflection_matrix _ (residue_profile_mem D (n + 1) (γ α) (polynomial_expression_bound_map_of_monomials (g α) E))).admissible_ray_of_local_bounds (eventually_norm_sub_fderiv_le_second_variable α) hp (hγ α)).1
  have := polar_cone_family_bound ind (fun α => ⟨by simpa using mem_succ_of_bounded_iteration α 0, hx α⟩)
    (fun α => ⟨by simpa using ny α 0, (residue_profile_equivariant (hγ α)).eqv.exists_base_coordinates_of_galois_stable_line (eventually_norm_sub_fderiv_le_second_variable α)⟩) (fun α => invariant_form_mem_bounded_cone (eventually_norm_sub_fderiv_le_second_variable α))
    (fun α => by simpa using mem_succ_of_bounded_iteration α 1) (fun α => by simpa using ny α 1) h
  refine SquareCornerBounds.trans ?_ (square_corner_bounds_succ_1 hE hg hγ)
  rwa [← (residue_compatible_fraction_generators E hg).eval_auxiliary_family hE]

end Ari_102.PrimeLocalAnalysis
