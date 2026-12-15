module

public import P.EquivariantFiltrationAssignment_M11052

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.FiniteAverages
open MetricCone Had_100

section Seq
variable {Γ : Type} [Fintype Γ]
def sequence_locus_condition (E : ℕ → characteristic_locus → Γ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ), siegel_uniformization_1 fun ω α => E (i α) ω
variable {E : ℕ → characteristic_locus → Γ} (hE : sequence_locus_condition E)
include hE
theorem sequence_locus_condition.exi_114 {a b : ℕ} (h : a ≠ b) : siegel_uniformization_1 (exi_114 (E a) (E b)) :=
  siegel_uniformization_comp_equiv (hE (Fin 2) ⟨![a, b], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h, h.symm]⟩) (finTwoArrowEquiv Γ)
theorem sequence_locus_condition.exists_residue_stabilizer_sequence : ∃ g, ResidueStabilizerSequence (E 0) (fun i => E (i + 1)) g := by
  choose g hg using fun i : ℕ =>
    exists_disjoint_reindexing (hE.exi_114 (a := 0) (b := 1) (by simp)) (hE.exi_114 (a := 0) (b := i + 1) (by simp))
  refine ⟨g, fun i => congrArg (Prod.fst ∘ ·) (hg i), fun i => congrArg (Prod.snd ∘ ·) (hg i), fun i => ?_⟩
  refine (indep_coordinate_complement (E := fun α : Fin (i + 2) => E α) (hE _ Fin.valEmbedding) (Fin.last _)).mono (fun _ _ e => e)
    fun _ _ e => Prod.ext ?_ (funext fun l => ?_)
  · exact congrFun e ⟨0, (Fin.last_pos).ne⟩
  · exact congrFun e ⟨⟨l + 1, by omega⟩, by simp [Fin.ext_iff]; omega⟩
end Seq

section arithmetic_chart_valuation_condition
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
omit [AddCommGroup Γ] in
theorem sequence_locus_condition.tendsto_reindexed_averages {E : ℕ → characteristic_locus → Γ} (hE : sequence_locus_condition E) {z : (characteristic_locus → Γ) → (characteristic_locus → Γ) → W.M.F}
    (hz : ∀ (g : residue_coordinate_space) L L', siegel_uniformization_1 (PrimeLocalAnalysis.exi_114 L L') → g • z L L' = z (prime_power_lift_condition_reindex g L) (prime_power_lift_condition_reindex g L')) :
    Tendsto (disjoint_average_norm_dist_bounds fun i => z (E 0) (E (i + 1))) atTop (𝓝 (filtration_level_condition_bounded_filtration_map (E 0) (z (E 0) (E 1)))) := by
  obtain ⟨g, hg⟩ := hE.exists_residue_stabilizer_sequence
  have hei_103 := hE.exi_114 (a := 0) (b := 1) (by simp)
  have fix : bou_100 (PrimeLocalAnalysis.exi_114 (E 0) (E (0 + 1))) (z (E 0) (E 1)) := fun g e => by
    rw [hz g _ _ hei_103, show prime_power_lift_condition_reindex g (E 0) = E 0 from congrArg (Prod.fst ∘ ·) e,
      show prime_power_lift_condition_reindex g (E 1) = E 1 from congrArg (Prod.snd ∘ ·) e]
  have := (orbit_average_sq_dist_le hg fix).2
  simp only [hz _ _ _ hei_103, hg.keep] at this
  exact this.congr fun N => local_submodule_congr_eventually_eq fun i _ => congrArg _ (hg.move i)
def local_differential_average (c : ℝ≥0) (y : (characteristic_locus → Γ) → W.M.F) (L L' : characteristic_locus → Γ) : W.M.F := y L' ⊞₂ c • witt_lift_matrix_condition W fun ω => L ω + L' ω
theorem reindex_local_differential_average {y : (characteristic_locus → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) (g : residue_coordinate_space) (L L' : characteristic_locus → Γ) (h : siegel_uniformization_1 (exi_114 L L')) :
    g • local_differential_average c y L L' = local_differential_average c y (prime_power_lift_condition_reindex g L) (prime_power_lift_condition_reindex g L') := by
  rw [local_differential_average, smul_box_add, smul_comm, hy g _ (uniformization_right h), smul_local_observable g (uniformization_right (uniformization_add_left h)).1]
  rfl
theorem sequence_locus_condition.tendsto_differential_average {E : ℕ → characteristic_locus → Γ} (hE : sequence_locus_condition E) {y : (characteristic_locus → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) :
    Tendsto (disjoint_average_norm_dist_bounds fun i => local_differential_average c y (E 0) (E (i + 1))) atTop (𝓝 (bounded_multiplier_of_cell_bounds W c y (E 0))) := by
  rw [equivariant_transport_eq hy c (hE.exi_114 (a := 0) (b := 1) (by simp))]
  exact hE.tendsto_reindexed_averages (reindex_local_differential_average hy c)
end arithmetic_chart_valuation_condition

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {n : ℕ}
theorem local_ray_zero : admissible_ray_of_local_bounds p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by simp [admissible_ray_of_local_bounds]
theorem first_digit_one : admissible_ray_of_local_bounds p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt⟩
  simp [admissible_ray_of_local_bounds, ZMod.val_one]
def weighted_residue_pair_filtration (D : CommonMeasureFamily W) (c : ℝ≥0) (β : ℕ → ℝ → ℝ≥0) (L L' : characteristic_locus → ZMod (p ^ n)) : W.M.F :=
  weighted_residue_element D β (prime_power_digit_equiv_1 p n ∘ L') ⊞₂ weighted_residue_element D (fun _ _ => c) fun ω => prime_power_digit_equiv_1 p n (L ω) + prime_power_digit_equiv_1 p n (L' ω)

variable [W.IsDense] (D : CommonMeasureFamily W) (c : ℝ≥0) {β : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, measurable_bounded_on_fundamental_interval p (β i))
omit [W.IsDense] in
theorem siegel_uniformization_digits {L L' : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 L L')) :
    siegel_uniformization_1 (exi_114 (prime_power_digit_equiv_1 p n ∘ L) (prime_power_digit_equiv_1 p n ∘ L')) := siegel_uniformization_comp_equiv h ((prime_power_digit_equiv_1 p n).prodCongr (prime_power_digit_equiv_1 p n))
omit [W.IsDense] in
theorem weighted_digits_eq_residue_profile (β : ℕ → ℝ → ℝ≥0) (L : characteristic_locus → ZMod (p ^ n)) : weighted_residue_element D β (prime_power_digit_equiv_1 p n ∘ L) = residue_profile_mem D n β L := by
  rw [weighted_residue_element, ← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]
omit [W.IsDense] in
theorem indicator_transform_range_average (β : ℕ → ℝ → ℝ≥0) (L L' : characteristic_locus → ZMod (p ^ n)) : weighted_residue_pair_filtration D c β L L' =
    prime_power_fiber_scaling_finset_sum (Finset.range n) (fun i => D.indicator_transform_at_six (β i) (admissible_ray_of_local_bounds p i ∘ L')) ⊞₂
      prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (fun _ => c) fun ω => admissible_ray_of_local_bounds p i (L ω) + admissible_ray_of_local_bounds p i (L' ω) := by
  rw [weighted_residue_pair_filtration, weighted_digits_eq_residue_profile]
  exact congrArg _ (weighted_residue_eq_character_sum D fun _ => rfl)
include hβ
theorem residue_pair_filtration_reindex (g : residue_coordinate_space) (L L' : characteristic_locus → ZMod (p ^ n)) (h : siegel_uniformization_1 (exi_114 L L')) :
    g • weighted_residue_pair_filtration D c β L L' = weighted_residue_pair_filtration D c β (prime_power_lift_condition_reindex g L) (prime_power_lift_condition_reindex g L') := by
  rw [weighted_residue_pair_filtration, smul_box_add]
  exact congrArg₂ _ ((equivariant_filtration_assignment D hβ).eqv g _ (uniformization_right (siegel_uniformization_digits h)))
    ((equivariant_filtration_assignment D fun _ => measurable_bounded_on_fundamental_interval.const c).eqv g _ (uniformization_right (uniformization_add_left (siegel_uniformization_digits h))))
theorem residue_pair_profile_eq_inf {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_loc_1054 : ∀ i μ, β i μ ≤ ϱ) {L L' : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 L L')) :
    filtration_level_condition_bounded_filtration_map L (weighted_residue_pair_filtration D c β L L') = residue_profile_mem D n ((fun _ _ => c) ⊓ β) L := by
  rw [← weighted_digits_eq_residue_profile, ← weighted_residue_filtration_bound D hβ (fun _ => measurable_bounded_on_fundamental_interval.const c) h0 h_loc_1054 (siegel_uniformization_digits h)]
  exact filtration_map_eq_of_mutual_observability (fun _ _ e => (prime_power_digit_equiv_1 p n).injective e) (fun _ _ e => congrArg (prime_power_digit_equiv_1 p n) e) _

theorem square_corner_bounds_of_uniformization (hp : 3 ≤ p) {x : ReductionCompatible W (n + 1)} (hx : Eqv x)
    (mab_100 : ∀ L, siegel_uniformization_1 L → SquareCornerBounds (invariant_form_matrix W (n + 1) L) (x L) (residue_profile_mem D (n + 1) β L)) {L L' : characteristic_locus → ZMod (p ^ (n + 1))}
    (h : siegel_uniformization_1 (exi_114 L L')) : SquareCornerBounds (observable_family_value W (n + 1) ![L, L']) (local_differential_average c x L L') (weighted_residue_pair_filtration D c β L L') := by
  have hE : siegel_uniformization_1 fun ω α => ![L, L'] α ω := by
    convert siegel_uniformization_comp_equiv h (finTwoArrowEquiv _).symm using 1
    funext ω α
    fin_cases α <;> rfl
  have hS := uniformization_right (uniformization_add_left h)
  have e₀ : polynomial_expression_bound_map_of_monomials (!![0, 1; 1, 1] 0) ![L, L'] = L' := by funext ω; simp [polynomial_expression_bound_map_of_monomials]
  have e₁ : polynomial_expression_bound_map_of_monomials (!![0, 1; 1, 1] 1) ![L, L'] = fun ω => L ω + L' ω := by funext ω; simp [polynomial_expression_bound_map_of_monomials]
  have := exists_chart_for_parameter_fiber (D := D) hE !![0, 1; 1, 1] (by simp [Matrix.isUnit_iff_isUnit_det]) ![β, fun _ _ => c]
    (Fin.forall_fin_two.2 ⟨hβ, fun _ => measurable_bounded_on_fundamental_interval.const c⟩) ![x L', c • witt_lift_matrix_condition W fun ω => L ω + L' ω]
    (Fin.forall_fin_two.2 ⟨e₀.symm ▸ hx.exists_base_coordinates_of_galois_stable_line (uniformization_right h), e₁.symm ▸ (box_cone_and_is_closed_of_bounded_parameters _).1.smul c _ (bounded_parameter_set_of_loc hS.1)⟩)
    (Fin.forall_fin_two.2 ⟨e₀.symm ▸ mab_100 L' (uniformization_right h), e₁.symm ▸ zero_corner_bounds_of_eq (t := 0) ?_⟩) hp
  · rw [sum_eq_pair_add_sum_erase, sum_eq_pair_add_sum_erase] at this
    have d₀ : ∀ i, linear_combination_digit i (!![0, 1; 1, 1] 0) ![L, L'] = admissible_ray_of_local_bounds p i ∘ L' := fun i => by
      funext ω
      simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, local_ray_zero, first_digit_one]
    have d₁ : ∀ i, linear_combination_digit i (!![0, 1; 1, 1] 1) ![L, L'] = fun ω => admissible_ray_of_local_bounds p i (L ω) + admissible_ray_of_local_bounds p i (L' ω) := fun i => by
      funext ω
      simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, first_digit_one]
    simp only [d₀, d₁] at this
    rw [indicator_transform_range_average]
    exact this
  · have const : (fun _ _ => c : ℕ → ℝ → ℝ≥0) = c • fun _ => 1 := by
      funext i μ
      simp
    change (c • witt_lift_matrix_condition W _) ⊞₂ _ = residue_profile_mem D _ (fun _ _ => c) _ ⊞₂ _
    rw [const, (residue_profile_add_smul (γ := fun _ => 1) (fun _ => measurable_bounded_on_fundamental_interval.const 1) hβ c hS).2.1, residue_profile_one hS]

omit [W.IsDense] in
theorem weighted_matrix_of_local_bounds {Ξ h_arg_3910 : W.M.F} (adj_100 : Mri_100.compatible_ring_filtrations Ξ h_arg_3910) {L L' : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 L L'))
    (the_104 : ∀ i < n, ∀ y, bou_100 (exi_114 (admissible_ray_of_local_bounds p i ∘ L) (admissible_ray_of_local_bounds p i ∘ L')) y → Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 y) :
    Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (weighted_residue_pair_filtration D c β L L') := by
  have cone := (weighted_matrix_closed_cone W.mass adj_100).cone
  have eventually_norm_sub_fderiv_le_second_variable : ∀ i < n, siegel_uniformization_1 (exi_114 (admissible_ray_of_local_bounds p i ∘ L) (admissible_ray_of_local_bounds p i ∘ L')) := fun i hi => uniform_pair_iff.2
    ⟨(siegel_uniformization_fst_of_prod_1 h).comp (admissible_ray_prime_power hi), (uniformization_right h).comp (admissible_ray_prime_power hi),
      (indep_of_joint_uniformization h).mono (fun _ _ e => congrArg (admissible_ray_of_local_bounds p i) e) fun _ _ e => congrArg (admissible_ray_of_local_bounds p i) e⟩
  rw [indicator_transform_range_average]
  refine cone.box _ (cone.prime_power_fiber_scaling_finset_sum fun i hi => ?_) _ (cone.prime_power_fiber_scaling_finset_sum fun i hi => ?_) <;> rw [Finset.mem_range] at hi
  · exact the_104 i hi _ (((D.eqv _ (hβ i)).exists_base_coordinates_of_galois_stable_line (uniformization_right (eventually_norm_sub_fderiv_le_second_variable i hi))).mono fun _ _ e => congrArg Prod.snd e)
  · exact the_104 i hi _ (((D.eqv _ (measurable_bounded_on_fundamental_interval.const c)).exists_base_coordinates_of_galois_stable_line (uniformization_right (uniformization_add_left (eventually_norm_sub_fderiv_le_second_variable i hi)))).mono
      fun _ _ e => congrArg (fun z : ZMod p × ZMod p => z.1 + z.2) e)

omit hβ in
include D in
theorem observable_pairing_eq {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω)
    (a : σ) {x y : W.M.F} (hx : bou_100 (E a) x) (hy : bou_100 (E a) y) :
    weighted_pairing (observable_family_value W n E) x y = weighted_pairing (invariant_form_matrix W n (E a)) x y := by
  obtain ⟨eventually_norm_sub_fderiv_le_second_variable, ind⟩ := joint_iff_marginals_and_independence.1 hE
  have basic : ∀ α, mem_polar_cone_1 (invariant_form_matrix W n (E α)) ∧ bou_100 (E α) (invariant_form_matrix W n (E α)) := fun α => by
    obtain ⟨Z, -, int_109⟩ := exists_independent_subset_rank_bound Unit (eventually_norm_sub_fderiv_le_second_variable α).1
    obtain ⟨B, hB, -⟩ := (eventually_norm_sub_fderiv_le_second_variable α).periodic_relation_of_coefficients int_109.symm
    exact (compatible_pair_and_cone_bounds (D := D) (eventually_norm_sub_fderiv_le_second_variable α) hB).2.1
  obtain ⟨𝒦, flat, mem, preserved_under_nonneg_shift⟩ := exists_pairing_cone_subset_polar ind basic
  rw [observable_family_value, ← Finset.insert_erase (Finset.mem_univ a), uniformized_polar_family_bound flat (Finset.notMem_erase a _) fun α _ => mem α]
  refine weighted_pairing_independent_sum (indep_coordinate_complement hE a).symm (preserved_under_nonneg_shift _ ((box_cone_of_additive_pairing flat).prime_power_fiber_scaling_finset_sum fun α _ => mem α))
    ((box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun α hα => (basic α).2.mono fun _ _ e => ?_) (basic a).2 hx hy
  exact congrFun e ⟨α, (Finset.mem_erase.1 hα).1⟩

theorem compare_local_measure_profiles (hp : 3 ≤ p) {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_loc_1054 : ∀ i μ, β i μ ≤ ϱ) {x : ReductionCompatible W (n + 1)} (hx : Eqv x)
    (mab_100 : ∀ L, siegel_uniformization_1 L → SquareCornerBounds (invariant_form_matrix W (n + 1) L) (x L) (residue_profile_mem D (n + 1) β L))
    {E : ℕ → characteristic_locus → ZMod (p ^ (n + 1))} (hE : sequence_locus_condition E) :
    isi_100 (bounded_multiplier_of_cell_bounds W c x (E 0)) ^ 2 +
      weighted_pairing (invariant_form_matrix W (n + 1) (E 0)) (bounded_multiplier_of_cell_bounds W c x (E 0)) (residue_profile_mem D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 ≤
        isi_100 (residue_profile_mem D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 := by
  have hei_103 := hE.exi_114 (a := 0) (b := 1) (by simp)
  have lim := hE.tendsto_reindexed_averages (residue_pair_filtration_reindex D c hβ)
  rw [residue_pair_profile_eq_inf D c hβ h0 h_loc_1054 hei_103] at lim
  refine exists_uniform_filtration_bound (hE.tendsto_differential_average hx c) lim fun N => ?_
  have hN : siegel_uniformization_1 fun ω (α : Fin (N + 2)) => E α ω := hE _ Fin.valEmbedding
  obtain ⟨Z, -, int_109⟩ := exists_independent_subset_rank_bound Unit hN.1
  obtain ⟨B, hB, -⟩ := hN.periodic_relation_of_coefficients int_109.symm
  obtain ⟨h_arg_3910, adj_100, -, -, -, the_104⟩ := observable_family_satisfies_evaluation (W := W) (E := fun α : Fin (N + 2) => E α) hN hB
  refine ⟨_, h_arg_3910, adj_100, fun i hi => ⟨?_, ?_⟩, (observable_pairing_eq D hN 0 ((equiv_bounded_multiplier hx c).exists_base_coordinates_of_galois_stable_line (siegel_uniformization_fst_of_prod_1 hei_103))
    ((residue_profile_equivariant fun i => (measurable_bounded_on_fundamental_interval.const c).min (hβ i).1).eqv.exists_base_coordinates_of_galois_stable_line (siegel_uniformization_fst_of_prod_1 hei_103))).ge⟩
  · exact weighted_matrix_of_local_bounds D c hβ adj_100 (hE.exi_114 (by simp)) fun m hm y hy => the_104 m hm y
      (hy.mono fun _ _ e => Prod.ext (congrFun e 0) (congrFun e ⟨i + 1, by omega⟩))
  · have h := hE.exi_114 (a := 0) (b := i + 1) (by simp)
    let ι : Fin 2 ↪ Fin (N + 2) := ⟨![0, ⟨i + 1, by omega⟩], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff]⟩
    have fix : ∀ z : (characteristic_locus → ZMod (p ^ (n + 1))) → (characteristic_locus → ZMod (p ^ (n + 1))) → W.M.F,
        (∀ (g : residue_coordinate_space) L L', siegel_uniformization_1 (exi_114 L L') → g • z L L' = z (prime_power_lift_condition_reindex g L) (prime_power_lift_condition_reindex g L')) →
        bou_100 (fun ω b => E (ι b) ω) (z (E 0) (E (i + 1))) := fun z hz g e => by
      rw [hz g _ _ h, show prime_power_lift_condition_reindex g (E 0) = E 0 from congrArg (fun f ω => f ω 0) e,
        show prime_power_lift_condition_reindex g (E (i + 1)) = E (i + 1) from congrArg (fun f ω => f ω 1) e]
    refine (observable_square_corner_bounds (E := fun α : Fin (N + 2) => E α) hN ι (fix _ (reindex_local_differential_average hx c)) (fix _ (residue_pair_filtration_reindex D c hβ))).2 ?_
    convert square_corner_bounds_of_uniformization D c hβ hp hx mab_100 h using 2
    funext b
    fin_cases b <;> rfl

end Ari_102.PrimeLocalAnalysis.FiniteAverages
