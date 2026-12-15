module

public import P.MeasurableBoundedOne_M75744

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 PrimeMeasureEstimates_1
variable {p : ℕ} [Fact p.Prime]

structure CommonMeasureFamily (W : prime_measure_space_2 p) where
  indicator_transform_at_six : (ℝ → ℝ≥0) → (characteristic_locus → ZMod p) → W.M.F
  eqv : ∀ γ, measurable_bounded_on_fundamental_interval p γ → Eqv (indicator_transform_at_six γ)
  m : Measure ℝ
  B : (ℕ ↪ ℕ) → NormalizedActionData p W.M
  multiplicity_eq_commutator_entry : ∀ ι, (B ι).m = m
  link : ∀ ι γ d, measurable_bounded_on_fundamental_interval p γ → d ≠ 0 → (B ι).F γ d = indicator_transform_at_six γ (gram_form_eq_quadratic_of_sum p ι d)
  one : ∀ e, siegel_uniformization_1 e → indicator_transform_at_six 1 e = witt_lift_matrix_condition W e
  finite_support_test : ∀ ι φ i, (∀ l, i ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
    (B ι).H 1 φ = witt_lift_matrix_condition W (chart_kernel_coordinates ι i φ) ⊞₂ finite_coordinate_element W (prime_measure_indices p ι i)

private theorem exists_siegel_reindex {Γ : Type} [Fintype Γ] {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (h' : siegel_uniformization_1 E') :
    ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g E = E' := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
private theorem affine_derivative_ne_zero (l : ℕ) : e p l ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero

variable {W : prime_measure_space_2 p}
theorem exists_indep_uniform_split [W.IsDense] : Nonempty (CommonMeasureFamily W) := ⟨{
  indicator_transform_at_six γ := transport_along_observable (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 0)) ((nonempty_fundamental_interval_measure W (.refl ℕ)).F γ (e p 0))
  eqv _ hγ := (equivariant_extension_spec (uniformization_slice (affine_derivative_ne_zero 0)) (bounded_fundamental_parameter_set hγ (affine_derivative_ne_zero 0))).1
  m := (nonempty_fundamental_interval_measure W (.refl ℕ)).m
  B := nonempty_fundamental_interval_measure W
  multiplicity_eq_commutator_entry ι := fundamental_measure_index_eq W ι _
  link ι _ _ hγ hd := gram_form_reindex hγ _ ι hd
  one E hE := by
    obtain ⟨g, rfl⟩ := exists_siegel_reindex (uniformization_slice (ι := .refl ℕ) (affine_derivative_ne_zero 0)) hE
    rw [residue_reindex_eq_smul (bounded_fundamental_parameter_set measurable_bounded_one (affine_derivative_ne_zero 0)), measure_one_eq_gram_valuation (affine_derivative_ne_zero 0), smul_local_observable g (gram_form_local _)]
  finite_support_test _ _ _ h h₀ := homotopy_one_eq_chart_value h₀ (bounded_range_iff_tail_zero.2 h) }⟩

namespace CommonMeasureFamily
variable [W.IsDense] (D : CommonMeasureFamily W) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ')
  {e e' : characteristic_locus → ZMod p}

section AffineRatioCover
variable {ι : ℕ ↪ ℕ}
omit [W.IsDense] in
private theorem move_transform_eq_reindexed_indicator (ι : ℕ ↪ ℕ) (g : residue_coordinate_space) (hγ : measurable_bounded_on_fundamental_interval p γ) {d : finite_coordinate_space p} (hd : d ≠ 0) :
    ((D.B ι).move g).F γ d = D.indicator_transform_at_six γ (prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum p ι d)) := by
  rw [NormalizedActionData.move_map, D.link ι γ d hγ hd, D.eqv γ hγ g _ (uniformization_slice hd)]
omit [W.IsDense] in
private theorem exists_integral_curve_polynomial (he : siegel_uniformization_1 e) : ∃ B : NormalizedActionData p W.M, B.m = D.m ∧ ∀ {γ}, measurable_bounded_on_fundamental_interval p γ →
    D.indicator_transform_at_six γ e = B.F γ (Ari_102.PrimeLocalAnalysis.e p 0) := by
  obtain ⟨g, rfl⟩ := exists_siegel_reindex (uniformization_slice (ι := .refl ℕ) (affine_derivative_ne_zero 0)) he
  exact ⟨(D.B _).move g, D.multiplicity_eq_commutator_entry _, fun hγ => (D.move_transform_eq_reindexed_indicator _ g hγ (affine_derivative_ne_zero 0)).symm⟩
omit [W.IsDense] in
private theorem height_eq_chart_value {φ : CommonFormallyEtaleHypersurfaceChart p} (h₀ : φ ≠ 0) {n : ℕ} (hn : BoundedFiltration (Finset.range n) φ) :
    (D.B ι).H 1 φ = chart_index_value W ι (Finset.range n) φ := D.finite_support_test ι φ n (bounded_range_iff_tail_zero.1 hn) h₀

private theorem independent_of_supported_on_variables {I : Finset prime_measure_index} (hI : ∀ l, sum_sq_norm_inner_matrix_mul_vec_eq p (ι l) ∉ I) {y : W.M.F} (hy : supported_on_variables I y) :
    (D.B ι).independence_condition y := by
  refine (D.B ι).independence_of_nonneg_pairings (fun d hd => ?_) fun φ hφ => ?_
  · rw [D.link ι 1 d measurable_bounded_one hd, D.one _ (uniformization_slice hd), matrix_family_pairing_comm, bilinear_eq_zero_of_disjoint_support (disjoint_weighted_indices fun l _ => hI l)
      (mem_polar_cone_of_local (gram_form_local d)) (supported_of_support_subset subset_rfl) hy]
  · obtain ⟨n, hn⟩ := (eventually_bounded_filtration hφ).exists
    rw [D.height_eq_chart_value hφ.1 hn, matrix_family_pairing_comm,
      bilinear_eq_zero_of_disjoint_support (disjoint_weighted_indices fun l _ => hI l) (chart_index_mem_polar_cone _ φ) (extracted_indices_supported _ φ) hy]
private theorem independence_of_admissible_point (ι : ℕ ↪ ℕ) {y : W.M.F} (hy : admissible_point y) : (D.B ι).independence_condition y :=
  D.independent_of_supported_on_variables (I := ∅) (by simp) fun g _ _ _ => hy g

private def exi_110 {σ : Type} [Fintype σ] (i : σ ↪ ℕ) : (σ → ZMod p) →ₗ[ZMod p] finite_coordinate_space p :=
  Fintype.linearCombination (ZMod p) fun α => Finsupp.single (i α) 1
end AffineRatioCover

private theorem aeval_mem_adjoin_of_coeff_mem : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by
  rw [← D.multiplicity_eq_commutator_entry (.refl ℕ)]
  exact (D.B _).measure_compl_ico_eq_zero

include hγ
theorem equivariant_filtration_assignment_of_approx : EquivariantFiltrationAssignment (D.indicator_transform_at_six γ) := ⟨D.eqv γ hγ, fun E hE => by
  obtain ⟨g, rfl⟩ := exists_siegel_reindex (uniformization_slice (ι := .refl ℕ) (affine_derivative_ne_zero 0)) hE
  rw [← D.move_transform_eq_reindexed_indicator _ g hγ (affine_derivative_ne_zero 0), NormalizedActionData.move_map]
  refine mem_polar_cone_1.g (fun y hy => ?_) g
  rw [matrix_family_pairing_comm, ((D.independence_of_admissible_point _ hy).frame_vanishing_and_independence hγ).1 _ (affine_derivative_ne_zero 0)]⟩
theorem exists_adjoin_coeffs_of_valuation_cover (he : siegel_uniformization_1 e) {c : ZMod p} (hc : c ≠ 0) : D.indicator_transform_at_six γ (fun ω => c * e ω) = D.indicator_transform_at_six γ e := by
  obtain ⟨g, rfl⟩ := exists_siegel_reindex (uniformization_slice (ι := .refl ℕ) (affine_derivative_ne_zero 0)) he
  rw [← D.move_transform_eq_reindexed_indicator _ g hγ (affine_derivative_ne_zero 0), ← NormalizedActionData.invariant_under_nonzero_smul _ hγ hc, D.move_transform_eq_reindexed_indicator _ g hγ (smul_ne_zero hc (affine_derivative_ne_zero 0)), gram_form_smul]
  rfl
theorem smul (he : siegel_uniformization_1 e) (c : ℝ≥0) : D.indicator_transform_at_six (c • γ) e = c • D.indicator_transform_at_six γ e := by
  obtain ⟨B, -, hB⟩ := D.exists_integral_curve_polynomial he
  rw [hB hγ, hB (hγ.smul c), B.map_smul_of_ne_zero hγ c (affine_derivative_ne_zero 0)]
section Two
include hγ'
theorem add (he : siegel_uniformization_1 e) : D.indicator_transform_at_six (γ + γ') e = D.indicator_transform_at_six γ e ⊞₂ D.indicator_transform_at_six γ' e := by
  obtain ⟨B, -, hB⟩ := D.exists_integral_curve_polynomial he
  rw [hB hγ, hB hγ', hB (hγ.add hγ'), B.configuration_add_eq_union hγ hγ' (affine_derivative_ne_zero 0)]
theorem independent_sum_matrix_estimate (he : siegel_uniformization_1 e) : matrix_family_bilinear_form (D.indicator_transform_at_six γ e) (D.indicator_transform_at_six γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  obtain ⟨B, hm, hB⟩ := D.exists_integral_curve_polynomial he
  rw [hB hγ, hB hγ', B.bilinear_form_eq_integral_mul hγ hγ' (affine_derivative_ne_zero 0), hm]
theorem congr (he : siegel_uniformization_1 e) (h : γ =ᵐ[D.m] γ') : D.indicator_transform_at_six γ e = D.indicator_transform_at_six γ' e := by
  obtain ⟨B, hm, hB⟩ := D.exists_integral_curve_polynomial he
  rw [hB hγ, hB hγ', B.functional_congr hγ hγ' (hm ▸ h) (affine_derivative_ne_zero 0)]
omit hγ' in
private theorem self_le_prime_power_window : Le (D.indicator_transform_at_six γ) (D.indicator_transform_at_six γ) := fun E E' hE => by
  obtain ⟨g, hg⟩ := exists_siegel_reindex (uniformization_of_pair_transform (ι := .refl ℕ) linear_independent_pair) hE
  obtain ⟨rfl, rfl⟩ : prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum p (.refl ℕ) (Ari_102.PrimeLocalAnalysis.e p 0)) = E ∧ prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum p (.refl ℕ) (Ari_102.PrimeLocalAnalysis.e p 1)) = E' :=
    ⟨congrArg (Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
  have ne : Ari_102.PrimeLocalAnalysis.e p 0 + Ari_102.PrimeLocalAnalysis.e p 1 ≠ 0 := fun h => by simpa [Ari_102.PrimeLocalAnalysis.e] using DFunLike.congr_fun h 0
  have := ((D.B (.refl ℕ)).move g).add_independent_shear_invariant hγ linear_independent_pair
  rwa [D.move_transform_eq_reindexed_indicator _ g hγ (affine_derivative_ne_zero 0), D.move_transform_eq_reindexed_indicator _ g hγ (affine_derivative_ne_zero 1), D.move_transform_eq_reindexed_indicator _ g hγ ne, form_add_period] at this
private theorem indicator_transform_add_sub (he : siegel_uniformization_1 e) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    D.indicator_transform_at_six γ e ⊞₂ D.indicator_transform_at_six (γ' - γ) e = D.indicator_transform_at_six γ' e := by
  rw [← D.add hγ (hγ'.fg_adjoin_and_is_transcendence_basis hγ.1) he]
  exact D.congr (hγ.add (hγ'.fg_adjoin_and_is_transcendence_basis hγ.1)) hγ' he (D.aeval_mem_adjoin_of_coeff_mem.mono fun μ hμ => add_tsub_cancel_of_le (h μ hμ))
theorem le (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le (D.indicator_transform_at_six γ) (D.indicator_transform_at_six γ') := by
  refine valuation_le_iff_inv_mul_mem_comap.2 (comparison_iff_forall_uniformizations.2 fun E' hle_121 => ?_)
  rw [← D.indicator_transform_add_sub hγ hγ' hle_121 h]
  exact finite_group_approximation_condition.box (D.equivariant_filtration_assignment_of_approx hγ) ((D.eqv γ hγ).exists_base_coordinates_of_galois_stable_line hle_121) ((D.eqv _ (hγ'.fg_adjoin_and_is_transcendence_basis hγ.1)).exists_base_coordinates_of_galois_stable_line hle_121)
    (comparison_iff_forall_uniformizations.1 (valuation_le_iff_inv_mul_mem_comap.1 (D.self_le_prime_power_window hγ)) E' hle_121)
end Two
theorem paired_integrals_eq_diagonal (he : siegel_uniformization_1 e) : matrix_family_bilinear_form (witt_lift_matrix_condition W e) (D.indicator_transform_at_six γ e) = ∫ μ, (γ μ : ℝ) ∂D.m := by
  simpa [D.one e he] using D.independent_sum_matrix_estimate measurable_bounded_one hγ he
omit hγ in
private theorem indicator_transform_const (he : siegel_uniformization_1 e) (ϱ : ℝ≥0) : D.indicator_transform_at_six (fun _ => ϱ) e = ϱ • witt_lift_matrix_condition W e := by
  rw [← D.one e he, ← D.smul measurable_bounded_one he]
  exact congrArg (D.indicator_transform_at_six · e) (funext fun _ => (mul_one ϱ).symm)
theorem indicator_transform_le_smul {ϱ : ℝ≥0} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) : Le (D.indicator_transform_at_six γ) fun e => ϱ • witt_lift_matrix_condition W e := fun E E' hE => by
  beta_reduce
  rw [← D.indicator_transform_const (uniform_pair_iff.1 hE).2.1]
  exact D.le hγ (.const ϱ) h E E' hE
omit hγ
theorem exists_bounded_local_ideal_expansion (he : siegel_uniformization_1 e) : D.indicator_transform_at_six 0 e = 0 := (D.indicator_transform_const he 0).trans (MetricCone.nnreal_zero_smul _)
theorem fundamental_measure_spec : IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 ∧ D.m.real Set.univ = Real.log p := by
  have he := uniformization_slice (ι := .refl ℕ) (affine_derivative_ne_zero (p := p) 0)
  have mass := D.paired_integrals_eq_diagonal measurable_bounded_one he
  rw [D.one _ he, pairing_self_eq_norm_sq, local_value_sq_eq he.1, he.H, ZMod.card] at mass
  exact ⟨D.multiplicity_eq_commutator_entry (.refl ℕ) ▸ inferInstance, D.aeval_mem_adjoin_of_coeff_mem, by simpa using mass.symm⟩

private theorem smul_finset_sum_character {σ : Type} (s : Finset σ) (u : σ → W.M.F) (c : ℝ≥0) :
    c • prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s fun α => c • u α := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => exact MetricCone.smul_zero_1 c
  | cons a l ih => exact (smul_metric_cone_box c (u a) _).trans (congrArg _ ih)
private theorem finset_sum_character_eq_zero {σ : Type} {s : Finset σ} {u : σ → W.M.F} (h : ∀ α ∈ s, u α = 0) : prime_power_fiber_scaling_finset_sum s u = 0 := by
  rw [← MetricCone.nnreal_zero_smul (prime_power_fiber_scaling_finset_sum s u), smul_finset_sum_character, prime_power_fiber_scaling_finset_sum, prime_power_fiber_scaling_finset_sum]
  exact congrArg _ (List.map_congr_left fun α hα => by rw [h α (Finset.mem_toList.1 hα), MetricCone.smul_zero_1])
private theorem sum_character_eq_single {σ : Type} [Fintype σ] [DecidableEq σ] {u : σ → W.M.F} {α : σ} (h : ∀ β ≠ α, u β = 0) :
    prime_power_fiber_scaling_finset_sum Finset.univ u = u α := by
  rw [← Finset.insert_erase (Finset.mem_univ α), uniformized_polar_family_bound (additive_pairing_cone_pair (u α) 0) (Finset.notMem_erase α _),
    finset_sum_character_eq_zero fun β hβ => h β (Finset.ne_of_mem_erase hβ), box_zero_eq_top]
  intro β _
  by_cases hβ : β = α
  · exact ⟨1, 0, by simp [hβ]⟩
  · exact ⟨0, 0, by simp [h β hβ]⟩

private theorem indicator_transform_range (he : siegel_uniformization_1 e) : BoxCone {x | ∃ γ, measurable_bounded_on_fundamental_interval p γ ∧ x = D.indicator_transform_at_six γ e} where
  zero := ⟨0, .const 0, (D.exists_bounded_local_ideal_expansion he).symm⟩
  smul := by
    rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, hγ.smul c, (D.smul hγ he c).symm⟩
  box := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, hγ.add hγ', (D.add hγ hγ' he).symm⟩
private theorem bilinear_transform_identity (he : siegel_uniformization_1 e) {γ₀ γ γ'} (h_loc_18427 : measurable_bounded_on_fundamental_interval p γ₀) (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') :
    matrix_family_bilinear_form (D.indicator_transform_at_six γ₀ e) (D.indicator_transform_at_six (γ + γ') e) = matrix_family_bilinear_form (D.indicator_transform_at_six γ₀ e) (D.indicator_transform_at_six γ e) + matrix_family_bilinear_form (D.indicator_transform_at_six γ₀ e) (D.indicator_transform_at_six γ' e) := by
  obtain ⟨B, -, hB⟩ := D.exists_integral_curve_polynomial he
  obtain ⟨𝒦, flat, mem, -⟩ := B.exists_pairing_cone_of_dual_family (fun _ : Unit => Ari_102.PrimeLocalAnalysis.e p 0) (fun _ => indexed_coordinate_functional p 0)
    (fun _ => (coordinate_functional_bounded 0).etale_of_bounded_filtration fun h => by simpa [indexed_coordinate_functional] using LinearMap.congr_fun h (Finsupp.single 0 1))
    fun _ _ => by simp [Ari_102.PrimeLocalAnalysis.e, indexed_coordinate_functional]
  rw [D.add hγ hγ' he, hB h_loc_18427, hB hγ, hB hγ']
  exact flat.add _ (mem _ () hγ).1 _ (mem _ () hγ').1 _ (mem _ () h_loc_18427).1

theorem flat {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → ZMod p} (hE : siegel_uniformization_1 fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, AdditivePairingCone 𝒦 ∧ (∀ γ α, measurable_bounded_on_fundamental_interval p γ → D.indicator_transform_at_six γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, mem_polar_cone_1 x ∧ bou_100 (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ : σ → ℝ → ℝ≥0, (∀ α, measurable_bounded_on_fundamental_interval p (γ α)) ∧ x = prime_power_fiber_scaling_finset_sum Finset.univ fun α => D.indicator_transform_at_six (γ α) (E α) := by
  obtain ⟨eventually_norm_sub_fderiv_le_second_variable, indep⟩ := joint_iff_marginals_and_independence.1 hE
  obtain ⟨Z, -, int_109⟩ := exists_independent_subset_rank_bound Unit hE.1
  have prod := fun (γ γ' : σ → ℝ → ℝ≥0) (hγ : ∀ α, measurable_bounded_on_fundamental_interval p (γ α)) (hγ' : ∀ α, measurable_bounded_on_fundamental_interval p (γ' α)) =>
    independent_box_cone_estimate indep int_109.symm (fun α => D.indicator_transform_range (eventually_norm_sub_fderiv_le_second_variable α))
      (by rintro α _ ⟨γ, hγ, rfl⟩; exact ⟨(D.equivariant_filtration_assignment_of_approx hγ).preserved_under_nonneg_shift _ (eventually_norm_sub_fderiv_le_second_variable α), (D.eqv γ hγ).exists_base_coordinates_of_galois_stable_line (eventually_norm_sub_fderiv_le_second_variable α)⟩)
      (fun α => ⟨γ α, hγ α, rfl⟩) (fun α => ⟨γ' α, hγ' α, rfl⟩) (box_cone_and_is_closed_of_bounded_parameters Z).1.zero (box_cone_and_is_closed_of_bounded_parameters Z).1.zero
  simp only [box_zero_eq_top, bilinear_form_zero_left, add_zero] at prod
  have box : ∀ γ γ' : σ → ℝ → ℝ≥0, (∀ α, measurable_bounded_on_fundamental_interval p (γ α)) → (∀ α, measurable_bounded_on_fundamental_interval p (γ' α)) →
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => D.indicator_transform_at_six (γ α) (E α)) ⊞₂ (prime_power_fiber_scaling_finset_sum Finset.univ fun α => D.indicator_transform_at_six (γ' α) (E α)) =
        prime_power_fiber_scaling_finset_sum Finset.univ fun α => D.indicator_transform_at_six (γ α + γ' α) (E α) := fun γ γ' hγ hγ' => by
    simp only [(prod γ γ' hγ hγ').2.2.2, D.add (hγ _) (hγ' _) (eventually_norm_sub_fderiv_le_second_variable _)]
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, fun γ α hγ => ?_, ?_, fun _ hx => hx⟩
  · exact ⟨0, fun _ => .const 0, (finset_sum_character_eq_zero fun α _ => D.exists_bounded_local_ideal_expansion (eventually_norm_sub_fderiv_le_second_variable α)).symm⟩
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, fun α => (hγ α).smul c, by simp only [smul_finset_sum_character, D.smul (hγ _) (eventually_norm_sub_fderiv_le_second_variable _)]⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, fun α => (hγ α).add (hγ' α), box γ γ' hγ hγ'⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ _ ⟨γ₀, h_loc_18427, rfl⟩
    rw [box γ γ' hγ hγ', (prod γ₀ _ h_loc_18427 fun α => (hγ α).add (hγ' α)).2.2.1, (prod γ₀ γ h_loc_18427 hγ).2.2.1,
      (prod γ₀ γ' h_loc_18427 hγ').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => D.bilinear_transform_identity (eventually_norm_sub_fderiv_le_second_variable α) (h_loc_18427 α) (hγ α) (hγ' α)
  · refine ⟨Pi.single α γ, fun β => ?_, ?_⟩
    · by_cases hβ : β = α
      · rwa [hβ, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hβ]
        exact .const 0
    · rw [sum_character_eq_single (α := α) fun β hβ => by rw [Pi.single_eq_of_ne hβ, D.exists_bounded_local_ideal_expansion (eventually_norm_sub_fderiv_le_second_variable β)], Pi.single_eq_same]
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨(prod γ γ hγ hγ).1, (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun α _ =>
      ((D.eqv _ (hγ α)).exists_base_coordinates_of_galois_stable_line (eventually_norm_sub_fderiv_le_second_variable α)).mono fun _ _ h => congrFun h α⟩

private theorem bounded_weight_decomposition {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M) {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) {ϱ : ℝ≥0}
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) {d : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hd : φ d = 1) :
    B.H γ φ = ϱ • B.H 1 φ ⊞₂ B.F ((fun _ => ϱ) - γ) d := by
  have com_108 := (measurable_bounded_on_fundamental_interval.const (p := p) ϱ).fg_adjoin_and_is_transcendence_basis hγ.1
  have sum := hγ.add com_108
  have all := (measurable_bounded_one (p := p)).smul ϱ
  have ae : γ + ((fun _ => ϱ) - γ) =ᵐ[B.m] ϱ • 1 :=
    (show ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p from B.measure_compl_ico_eq_zero).mono fun μ hμ =>
      (add_tsub_cancel_of_le (h μ hμ)).trans (mul_one ϱ).symm
  have congr : B.H (ϱ • 1) φ = B.H (γ + ((fun _ => ϱ) - γ)) φ := by
    refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, B.pairing_eq_integral_mul all all hφ, B.pairing_eq_integral_mul sum sum hφ, B.pairing_eq_integral_mul all sum hφ,
      integral_congr_ae (ae.mono fun μ hμ => congrArg₂ (fun a b : ℝ≥0 => (a * b : ℝ)) hμ hμ),
      integral_congr_ae (ae.mono fun μ hμ => congrArg (fun b : ℝ≥0 => ((ϱ • (1 : ℝ → ℝ≥0)) μ * b : ℝ)) hμ)]
    ring
  obtain ⟨𝒦, flat, mem, -⟩ := B.exists_pairing_cone_of_dual_family (fun _ : Unit => d) (fun _ => φ) (fun _ => hφ) fun _ _ => by simp [hd]
  have adj_100 : B.F _ d ⊞₂ B.H _ φ = 0 := B.adj_100 com_108 hφ (hd ▸ one_ne_zero)
  rw [← B.h_smul measurable_bounded_one ϱ hφ, congr, B.chart_measure_add hγ com_108 hφ,
    flat.indep_pair_reassoc (mem _ () hγ).2 (mem _ () com_108).2 (mem _ () com_108).1, binary_sum_comm (B.H _ φ) (B.F _ d), adj_100,
    box_zero_eq_top]

omit [W.IsDense] in
private theorem exists_integral_trace_denominator {n : ℕ} {φ : CommonFormallyEtaleHypersurfaceChart p} (hn : BoundedFiltration (Finset.range n) φ) (h₀ : φ ≠ 0) :
    ∃ d, lattice_atlas_compatible p n d ∧ φ d = 1 := by
  obtain ⟨l, hl⟩ : ∃ l, φ (Finsupp.single l 1) ≠ 0 :=
    not_forall.1 fun h => h₀ (LinearMap.ext fun _ => etale_chart_vanishing fun l _ => h l)
  refine ⟨(φ (Finsupp.single l 1))⁻¹ • Finsupp.single l 1, Finsupp.support_smul.trans
    (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (not_not.1 fun h => hl (hn l h)))), ?_⟩
  rw [φ.map_smul, smul_eq_mul, inv_mul_cancel₀ hl]

omit [W.IsDense] in
private theorem valuation_matrix_reindex_1 {n : ℕ} {E : Fin n → characteristic_locus → ZMod p} (φ : CommonFormallyEtaleHypersurfaceChart p)
    {Z : characteristic_locus → hyp (Finset.range n) φ → ZMod p} (int_109 : ∀ ω d, Z ω d = ∑ α : Fin n, d.1 α * E α ω) : witt_lift_matrix_condition W Z =
      witt_lift_matrix_condition W fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω := by
  have apply : ∀ d, lattice_atlas_compatible p n d → φ d = ∑ α : Fin n, d α * φ (Finsupp.single α 1) := fun d hd => by
    conv_lhs => rw [← d.sum_single, Finsupp.sum_of_support_subset _ hd _ (by simp), Finset.sum_range, map_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [← Finsupp.smul_single_one, φ.map_smul, smul_eq_mul]
  refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun a => ?_
  · rw [int_109, int_109]
    exact congrFun h ⟨fun α => d.1 α, (apply d d.2.1).symm.trans d.2.2⟩
  · have val : ∀ α : Fin n, exi_110 Fin.valEmbedding a.1 α = a.1 α := fun α => by
      simp [exi_110, Fintype.linearCombination_apply, Finsupp.single_apply, Fin.val_inj]
    have h_loc_2618 : lattice_atlas_compatible p n (exi_110 Fin.valEmbedding a.1) := fun l hl => Finset.mem_range.2 (not_le.1 fun h =>
      Finsupp.mem_support_iff.1 hl (by
        simp [exi_110, Fintype.linearCombination_apply, fun α : Fin n => (α.2.trans_le h).ne]))
    simpa only [int_109, val] using congrFun h ⟨_, h_loc_2618, by simpa only [apply _ h_loc_2618, val] using a.2⟩

theorem lattice_atlas_interval_bound {n : ℕ} {B : FilteredNilpotentGenerators} {E : Fin n → characteristic_locus → ZMod p} (hE : siegel_uniformization_1 fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ B' : NormalizedActionData p W.M, B'.m = D.m ∧
      (∀ γ (d : finite_coordinate_space p), measurable_bounded_on_fundamental_interval p γ → d ≠ 0 → lattice_atlas_compatible p n d → B'.F γ d = D.indicator_transform_at_six γ fun ω => ∑ α : Fin n, d α * E α ω) ∧
      (∀ φ : CommonFormallyEtaleHypersurfaceChart p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
        witt_lift_matrix_condition W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
          B.exi_106 W) ∧
      ∀ γ (φ : CommonFormallyEtaleHypersurfaceChart p), measurable_bounded_on_fundamental_interval p γ → (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
        mem_polar_cone_1 (B'.H γ φ) ∧ B.power_series_evaluation_condition (B'.H γ φ) := by
  obtain ⟨g, hg, neg⟩ := exists_commuting_unimodular_pair (W := W) (.refl ℕ) hE hB
  have hF : ∀ γ (d : finite_coordinate_space p), measurable_bounded_on_fundamental_interval p γ → d ≠ 0 → lattice_atlas_compatible p n d →
      ((D.B (.refl ℕ)).move g).F γ d = D.indicator_transform_at_six γ fun ω => ∑ α : Fin n, d α * E α ω := fun γ d hγ hd hn => by
    rw [D.move_transform_eq_reindexed_indicator _ g hγ hd, hg d hn]
  have hH : ∀ φ : CommonFormallyEtaleHypersurfaceChart p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → ((D.B (.refl ℕ)).move g).H 1 φ =
      witt_lift_matrix_condition W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
        B.exi_106 W := fun φ hn h₀ => by
    rw [NormalizedActionData.move_height_eq, D.height_eq_chart_value h₀ (bounded_range_iff_tail_zero.2 hn), chart_coordinate_sum, neg]
    exact congrArg (· ⊞₂ _) (valuation_matrix_reindex_1 φ fun ω d => congrFun (hg d.1 d.2.1) ω)
  refine ⟨(D.B (.refl ℕ)).move g, D.multiplicity_eq_commutator_entry _, hF, hH, fun γ φ hγ hn h₀ => ⟨?_, ?_⟩⟩
  · rw [NormalizedActionData.move_height_eq]
    refine mem_polar_cone_1.g (fun y hy => ?_) g
    rw [matrix_family_pairing_comm, ((D.independence_of_admissible_point _ hy).frame_vanishing_and_independence hγ).2.1 φ ((bounded_range_iff_tail_zero.2 hn).etale_of_bounded_filtration h₀)]
  · obtain ⟨ϱ, h_loc_1054⟩ := hγ.2
    obtain ⟨d, h_loc_2618, hd⟩ := exists_integral_trace_denominator (bounded_range_iff_tail_zero.2 hn) h₀
    have d₀ : d ≠ 0 := fun h => by simp [h] at hd
    have com_108 := (measurable_bounded_on_fundamental_interval.const (p := p) ϱ).fg_adjoin_and_is_transcendence_basis hγ.1
    have on : ∀ {Γ : Type} {Z : characteristic_locus → Γ}, observable_relation Z (fun ω α => E α ω) → B.filtered_generator_condition_1 Z := fun h =>
      hB.ge.trans (ker_le_of_observable_relation h)
    have sum : ∀ {ω ω' : characteristic_locus} (a : Fin n → ZMod p), (fun α => E α ω) = (fun α => E α ω') →
        ∑ α, a α * E α ω = ∑ α, a α * E α ω' := fun a h => by simp only [congrFun h _]
    rw [bounded_weight_decomposition _ hγ (fun μ hμ => h_loc_1054 ⟨μ, hμ, rfl⟩) ((bounded_range_iff_tail_zero.2 hn).etale_of_bounded_filtration h₀) hd, hH φ hn h₀, hF _ d com_108 d₀ h_loc_2618]
    refine (box_cone_and_is_closed B).1.box _ ((box_cone_and_is_closed B).1.smul ϱ _ ((box_cone_and_is_closed B).1.box _ ?_ _ B.power_series_evaluation_conditions.2)) _ ?_
    · exact (bounded_parameter_set_of_loc (hE.1.smooth_curve_pair_function fun _ _ h => funext fun a => sum a.1 h)).on
        (on fun _ _ h => funext fun a => sum a.1 h)
    · exact ((D.eqv _ com_108).exists_base_coordinates_of_galois_stable_line (hg d h_loc_2618 ▸ (uniformization_slice d₀).prime_power_lift_condition_reindex g)).on (on fun _ _ h => sum _ h)

omit [W.IsDense] in
private theorem gram_form_linear_combination (ι : ℕ ↪ ℕ) (d d' : finite_coordinate_space p) (v : OnePoint (ZMod p)) :
    gram_form_eq_quadratic_of_sum p ι (projective_linear_combination_1 p d d' v) = projective_linear_combination (gram_form_eq_quadratic_of_sum p ι d) (gram_form_eq_quadratic_of_sum p ι d') v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => simp only [projective_linear_combination_1, projective_linear_combination, form_add_period, gram_form_smul, ZMod.natCast_zmod_val]
omit [W.IsDense] in
private theorem projective_combination_basis_ne_zero (v : OnePoint (ZMod p)) : projective_linear_combination_1 p (Ari_102.PrimeLocalAnalysis.e p 0) (Ari_102.PrimeLocalAnalysis.e p 1) v ≠ 0 := by
  induction v using OnePoint.rec with
  | infty => exact affine_derivative_ne_zero 1
  | coe s => exact fun h => by simpa [projective_linear_combination_1, Ari_102.PrimeLocalAnalysis.e] using DFunLike.congr_fun h 0
omit [W.IsDense] in
private theorem joint_law_eq_of_uniform_indep {Γ Δ : Type} [Fintype Γ] {E E' : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (hle_121 : siegel_uniformization_1 E')
    (h : Indep E Z) (h' : Indep E' Z) : residue_families_compatible (exi_114 E Z) (exi_114 E' Z) := fun c => by
  simp only [Prod.ext_iff]
  rw [h.2.2, h'.2.2, hE.2, hle_121.2]

theorem bounded_parameter_restriction {Δ : Type} {Z : characteristic_locus → Δ} (he : siegel_uniformization_1 (exi_114 e e')) (int_109 : Indep (exi_114 e e') Z) {γ} (hγ : measurable_bounded_on_fundamental_interval p γ)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, bou_100 Z (y v)) (s) :
    real_place_factor p N (fun v => D.indicator_transform_at_six γ (projective_linear_combination e e' v) ⊞₂ y v) s =
      real_place_factor p N (fun v => D.indicator_transform_at_six γ (projective_linear_combination e e' v)) s ⊞₂ real_place_factor p N y s := by
  obtain ⟨I, hI⟩ := int_109.2.1
  obtain ⟨k, hk⟩ := eventually_atTop.1 (eventually_affine_not_mem_lattice (p := p) (.refl ℕ) I)
  let ι : ℕ ↪ ℕ := addRightEmbedding k
  have nonproportional_of_distinct_unit_residues : ∀ l, sum_sq_norm_inner_matrix_mul_vec_eq p (ι l) ∉ I := fun l => hk _ (Nat.le_add_left k l)
  have eventually_norm_sub_fderiv_le_second_variable := uniformization_of_pair_transform (ι := ι) (linear_independent_pair (p := p))
  have dep : DependsOn (exi_114 (gram_form_eq_quadratic_of_sum p ι (Ari_102.PrimeLocalAnalysis.e p 0)) (gram_form_eq_quadratic_of_sum p ι (Ari_102.PrimeLocalAnalysis.e p 1))) (extract_weighted_indices p ι {0, 1} : Set prime_measure_index) :=
    fun _ _ h => Prod.ext (gram_valuation_weighted_indices (Finsupp.support_single_subset.trans (by simp)) h)
      (gram_valuation_weighted_indices (Finsupp.support_single_subset.trans (by simp)) h)
  obtain ⟨g, hg⟩ := conj' (eventually_norm_sub_fderiv_le_second_variable.1.exi_114 ⟨I, hI⟩) (he.1.exi_114 ⟨I, hI⟩)
    (joint_law_eq_of_uniform_indep eventually_norm_sub_fderiv_le_second_variable he (indep_of_disjoint_supports dep hI (disjoint_weighted_indices fun l _ => nonproportional_of_distinct_unit_residues l)) int_109)
  obtain ⟨rfl, rfl, fix⟩ : prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum p ι (Ari_102.PrimeLocalAnalysis.e p 0)) = e ∧ prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum p ι (Ari_102.PrimeLocalAnalysis.e p 1)) = e' ∧ prime_power_lift_condition_reindex g Z = Z :=
    ⟨congrArg (Prod.fst ∘ Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
  have line : ∀ v, g • (D.B ι).F γ (projective_linear_combination_1 p (Ari_102.PrimeLocalAnalysis.e p 0) (Ari_102.PrimeLocalAnalysis.e p 1) v) =
      D.indicator_transform_at_six γ (projective_linear_combination (prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum p ι (Ari_102.PrimeLocalAnalysis.e p 0))) (prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum p ι (Ari_102.PrimeLocalAnalysis.e p 1))) v) := fun v => by
    rw [← NormalizedActionData.move_map, D.move_transform_eq_reindexed_indicator ι g hγ (projective_combination_basis_ne_zero v), gram_form_linear_combination]
    induction v using OnePoint.rec <;> rfl
  have := congrArg (g • ·) ((D.B ι).bounded_parameter_restriction linear_independent_pair hγ N y (fun v wed_100 => D.independent_of_supported_on_variables nonproportional_of_distinct_unit_residues ((hy v wed_100).supported_on_of_depends_on hI)) s).1
  simp only [smul_box_add, smul_real_place_factor, line] at this
  rwa [real_place_factor_congr_1 N (fun v wed_100 => hy v wed_100 g fix), real_place_factor_congr_1 N fun v wed_100 => congrArg (_ ⊞₂ ·) (hy v wed_100 g fix)] at this
end CommonMeasureFamily

end Ari_102.PrimeLocalAnalysis
