module

public import P.FiltrationEstimateOfIndep_M32113
public import P.RealPlaceFactorCongr_M90316

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense]

section FixedPairDecomposition
variable (D : CommonMeasureFamily W) {e e' : characteristic_locus → ZMod p} {γ γ' : ℝ → ℝ≥0}

omit [W.IsDense] in
private theorem uniformization_slice (ι : ℕ ↪ ℕ) {d : finite_coordinate_space p} (hd : d ≠ 0) : siegel_uniformization_1 (gram_form_eq_quadratic_of_sum p ι d) :=
  (joint_iff_marginals_and_independence.1 (uniformization_of_linear_independent ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))).1 ()

private theorem independence_of_admissible_point (ι : ℕ ↪ ℕ) {u : W.M.F} (hu : admissible_point u) : (D.B ι).independence_condition u := by
  refine (D.B ι).independence_of_nonneg_pairings (fun d hd => ?_) fun φ hφ => ?_
  · have eventually_norm_sub_fderiv_le_second_variable := uniformization_slice ι hd
    rw [D.link ι 1 d (measurable_bounded_on_fundamental_interval.const 1) hd, D.one _ eventually_norm_sub_fderiv_le_second_variable, matrix_family_pairing_comm,
      (mem_polar_cone_of_local eventually_norm_sub_fderiv_le_second_variable.1).bilinear_form_eq_zero_of_polar ((bounded_parameter_set_of_loc eventually_norm_sub_fderiv_le_second_variable.1).parameter_condition_of_loc eventually_norm_sub_fderiv_le_second_variable.1) hu]
  · obtain ⟨i, hi⟩ := eventually_atTop.1 hφ.2
    have dep : DependsOn (chart_kernel_coordinates ι i φ) (prime_measure_indices p ι i : Set prime_measure_index) := fun _ _ e =>
      funext fun d => depends_on_of_support_subset_range ι d.2.1 e
    let B := FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices p ι i)
    have on : B.power_series_evaluation_condition (witt_lift_matrix_condition W (chart_kernel_coordinates ι i φ)) := (bounded_parameter_set_of_loc ⟨_, dep⟩).on (depends_on_iff_kernel_condition.1 dep)
    have neg : B.exi_106 W = finite_coordinate_element W (prime_measure_indices p ι i) := one_smul _ _
    have preserved_under_nonneg_shift := (polar_cone_add_smul_pair B.adj_100 ⟨B.preserved_under_nonneg_shift.1, B.power_series_evaluation_conditions.1.parameter_condition_of_loc⟩ ⟨B.preserved_under_nonneg_shift.2, B.power_series_evaluation_conditions.2.parameter_condition_of_loc⟩ (mem_polar_cone_of_local ⟨_, dep⟩)
      (FilteredNilpotentGenerators.weighted_condition_of_power_series on) 1).2
    rw [one_smul] at preserved_under_nonneg_shift
    rw [D.finite_support_test ι φ i hi hφ.1, ← neg, matrix_family_pairing_comm, preserved_under_nonneg_shift.bilinear_form_eq_zero_of_polar ((box_cone_and_is_closed B).1.box _ on _ B.power_series_evaluation_conditions.2).parameter_condition_of_loc hu]

omit [W.IsDense] in
private theorem linear_independent_single_pair_1 :
    LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : finite_coordinate_space p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  simpa using And.intro (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)

private theorem exists_common_pairing_cone (he : siegel_uniformization_1 (exi_114 e e')) : ∃ (g : residue_coordinate_space) (B : NormalizedActionData p W.M), B.m = D.m ∧
    (∀ u, admissible_point u → B.independence_condition u) ∧ ∀ γ, measurable_bounded_on_fundamental_interval p γ → ∀ C s, real_place_factor p C (fun v => D.indicator_transform_at_six γ (projective_linear_combination e e' v)) s =
      g • real_place_factor p C (fun v => B.F γ (projective_linear_combination_1 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) s := by
  let ι := Function.Embedding.refl ℕ
  have hc : siegel_uniformization_1 (exi_114 (exists_geometric_bound_of_generators p 0) (exists_geometric_bound_of_generators p 1)) := uniformization_pair_of_ne.1 (by
    convert uniformization_row_sum (Fact.out : p.Prime).two_le (Fin.valEmbedding (n := 2)) using 3 with ω α
    fin_cases α <;> rfl)
  obtain ⟨g, hg⟩ := conj' hc.1 he.1 fun c => (hc.2 c).trans (he.2 c).symm
  obtain rfl : prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators p 0) = e := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators p 1) = e' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, D.B ι, D.multiplicity_eq_commutator_entry ι, fun u => independence_of_admissible_point D ι, fun γ hγ C s => ?_⟩
  rw [smul_real_place_factor]
  refine real_place_factor_congr_1 (fun v _ => ?_) s
  have line : gram_form_eq_quadratic_of_sum p ι (projective_linear_combination_1 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) = projective_linear_combination (exists_geometric_bound_of_generators p 0) (exists_geometric_bound_of_generators p 1) v := by
    cases v with
    | infty => exact gram_single_eq ι 1
    | coe s => simp only [projective_linear_combination_1, projective_linear_combination, form_add_period, gram_form_smul, gram_single_eq, ZMod.natCast_zmod_val]; rfl
  have ne : projective_linear_combination_1 p (Finsupp.single 0 1 : finite_coordinate_space p) (Finsupp.single 1 1) v ≠ 0 := by
    cases v with
    | infty => simp [projective_linear_combination_1]
    | coe s => exact fun h => by simpa [projective_linear_combination_1] using DFunLike.congr_fun h 0
  rw [D.link ι γ _ hγ ne, line, D.eqv γ hγ g _ (uniform_pair_iff.1 (uniformization_projective_transform hc v).1).1]
  cases v <;> rfl

variable (he : siegel_uniformization_1 (exi_114 e e')) (hγ : measurable_bounded_on_fundamental_interval p γ) (C : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
include he hγ
theorem integral_square_identity : isi_100 (real_place_factor p C (fun v => D.indicator_transform_at_six γ (projective_linear_combination e e' v)) s) ^ 2 =
    ∫ μ, (exists_integrable_majorant C).choose μ (γ μ) ∂D.m := by
  obtain ⟨g, B, hm, -, h⟩ := exists_common_pairing_cone D he
  rw [h γ hγ, ← pairing_self_eq_norm_sq, bilinear_form_smul_invariant_1, pairing_self_eq_norm_sq, (exists_integrable_majorant C).choose_spec.2.2 _ B _ _ linear_independent_single_pair_1 γ hγ, hm]
theorem real_place_factor_add (hγ' : measurable_bounded_on_fundamental_interval p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    real_place_factor p C (fun v => D.indicator_transform_at_six (γ + γ') (projective_linear_combination e e' v)) s =
      real_place_factor p C (fun v => D.indicator_transform_at_six γ (projective_linear_combination e e' v)) s ⊞₂ real_place_factor p C (fun v => D.indicator_transform_at_six γ' (projective_linear_combination e e' v)) s := by
  obtain ⟨g, B, -, -, h⟩ := exists_common_pairing_cone D he
  rw [h γ hγ, h γ' hγ', h _ (hγ.add hγ'), B.real_place_factor_decomposition linear_independent_single_pair_1 hγ hγ' h0, smul_box_add]
theorem real_place_factor_mem_polar : mem_polar_cone_1 (real_place_factor p C (fun v => D.indicator_transform_at_six γ (projective_linear_combination e e' v)) s) := by
  classical
  obtain ⟨g, B, -, local_derivation_defect_le, h⟩ := exists_common_pairing_cone D he
  rw [h γ hγ]
  refine mem_polar_cone_1.g (fun u hu => ?_) g
  rcases C.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [real_place_factor_empty, bilinear_form_zero_left]
  have := (B.bounded_parameter_restriction linear_independent_single_pair_1 hγ C (fun v => if v = a then u else 0) (fun v _ => by
    split_ifs
    exacts [local_derivation_defect_le u hu, B.admissible_locus_structure.cone.zero]) s).2
  rw [real_place_factor_single_support ha fun v _ wed_100 => ite_eq_right wed_100, ite_eq_left rfl] at this
  exact this.le
omit [W.IsDense] in
theorem bounded_projective_indicator (v : OnePoint (ZMod p)) : bou_100 (exi_114 e e') (D.indicator_transform_at_six γ (projective_linear_combination e e' v)) :=
  ((D.eqv γ hγ).exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 (uniformization_projective_transform he v).1).1).mono fun ω ω' h =>
    congrArg Prod.fst ((uniformization_projective_transform he v).2.1 ω ω' h)
omit [W.IsDense] in
theorem bounded_projective_combination_1 : bou_100 (exi_114 e e') (real_place_factor p C (fun v => D.indicator_transform_at_six γ (projective_linear_combination e e' v)) s) :=
  (closed_fiber_cone_of_bounded _).fib C _ s fun v _ => bounded_projective_indicator D he hγ v
theorem indicator_transform_projective_cases : D.indicator_transform_at_six γ (projective_linear_combination e e' s) ⊞₂ D.indicator_transform_at_six γ (projective_cases e e' s) = D.indicator_transform_at_six γ e ⊞₂ D.indicator_transform_at_six γ e' := by
  cases s with
  | infty => exact binary_sum_comm _ _
  | coe s =>
    simpa only [projective_linear_combination, projective_cases, nsmul_eq_mul] using
      Le.local_data_add_nsmul (D.eqv γ hγ) (D.eqv γ hγ) (D.le hγ hγ fun _ _ => le_rfl) s.val he
end FixedPairDecomposition

section Frames
variable {n : ℕ}
omit [W.IsDense] in
theorem InvariantIndicatorCone.residue_profiles_mem_compact {D : CommonMeasureFamily W} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : InvariantIndicatorCone D ![E₁, E₂] 𝒦)
    {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) : PrimeLocalAnalysis.residue_profile_mem D n γ E₁ ∈ 𝒦 ∧ PrimeLocalAnalysis.residue_profile_mem D n γ E₂ ∈ 𝒦 :=
  ⟨h.residue_profile_mem hγ 0, h.residue_profile_mem hγ 1⟩
def projective_line_representative (R : Type) [CommRing R] : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) R
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, s.val; 0, 1]
def projective_residue_combination (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : characteristic_locus → ZMod (p ^ n) :=
  residue_linear_combination (projective_line_representative _ s 0) ![E₁, E₂]

omit [Fact p.Prime] in
theorem projective_line_representative_is_unit (R : Type) [CommRing R] (s : OnePoint (ZMod p)) : IsUnit (projective_line_representative R s) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  cases s <;> simp [projective_line_representative]
omit [Fact p.Prime] in
theorem projective_representative_eval {R : Type} [CommRing R] (E₁ E₂ : characteristic_locus → R) (s : OnePoint (ZMod p)) :
    polynomial_expression_bound_map_of_monomials (projective_line_representative R s 0) ![E₁, E₂] = projective_linear_combination E₁ E₂ s ∧ polynomial_expression_bound_map_of_monomials (projective_line_representative R s 1) ![E₁, E₂] = projective_cases E₁ E₂ s := by
  cases s <;> constructor <;> funext ω <;> simp [polynomial_expression_bound_map_of_monomials, projective_line_representative, projective_linear_combination, projective_cases]

variable (E₁ E₂ : characteristic_locus → ZMod (p ^ (n + 1))) (s : OnePoint (ZMod p))
private theorem pair_comp_admissible_ray (i : ℕ) (α : Fin 2) :
    linear_combination_digit i (projective_line_representative _ s α) ![E₁, E₂] = polynomial_expression_bound_map_of_monomials (projective_line_representative _ s α) ![admissible_ray_of_local_bounds p i ∘ E₁, admissible_ray_of_local_bounds p i ∘ E₂] := by
  funext ω
  cases s <;> fin_cases α <;> simp [-ZMod.castHom_apply, linear_combination_digit, polynomial_expression_bound_map_of_monomials, projective_line_representative, admissible_ray_zero_eq_cast]
theorem admissible_ray_composition {i : ℕ} (hi : i < n + 1) :
    admissible_ray_of_local_bounds p i ∘ projective_residue_combination E₁ E₂ s = projective_linear_combination (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) s := by
  rw [projective_residue_combination, digit_linear_combination _ _ hi, pair_comp_admissible_ray, (projective_representative_eval _ _ s).1]
omit [Fact p.Prime] in
theorem projective_cases_comp_ray (i : ℕ) : admissible_ray_of_local_bounds p i ∘ projective_cases E₁ E₂ s = projective_cases (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) s := by
  cases s <;> rfl
private theorem pair_transform_eq :
    (fun α => residue_linear_combination (projective_line_representative _ s α) ![E₁, E₂]) = ![projective_residue_combination E₁ E₂ s, projective_cases E₁ E₂ s] := by
  refine funext (Fin.forall_fin_two.2 ⟨rfl, funext fun ω => (residue_digits_bijective _).1 (funext fun i => ?_)⟩)
  have := digit_linear_combination (projective_line_representative _ s 1) ![E₁, E₂] i.2
  rw [pair_comp_admissible_ray, (projective_representative_eval _ _ s).2, ← projective_cases_comp_ray] at this
  exact congrFun this ω
theorem projective_pair_compatible : residue_family_compatible_2 ![E₁, E₂] ![projective_residue_combination E₁ E₂ s, projective_cases E₁ E₂ s] :=
  pair_transform_eq E₁ E₂ s ▸ residue_compatible_of_unit _ (projective_line_representative_is_unit _ s)

variable {E₁ E₂} {D : CommonMeasureFamily W} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
include hE
theorem trace_bound_of_residue_combination : siegel_uniformization_1 (exi_114 (projective_residue_combination E₁ E₂ s) (projective_cases E₁ E₂ s)) :=
  uniformization_pair_of_ne.1 ((projective_pair_compatible E₁ E₂ s).eventually_norm_sub_fderiv_le_second_variable (uniformization_pair_of_ne.2 hE))
theorem uniformization_digit {i : ℕ} (hi : i < n + 1) : siegel_uniformization_1 (exi_114 (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂)) := by
  obtain ⟨h₁, h₂, ind⟩ := uniform_pair_iff.1 hE
  exact uniform_pair_iff.2 ⟨h₁.comp (admissible_ray_prime_power hi), h₂.comp (admissible_ray_prime_power hi),
    ind.mono (fun _ _ => congrArg _) fun _ _ => congrArg _⟩
theorem measurable_corner_bounds (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (hγ' : ∀ i, measurable_bounded_on_fundamental_interval p (γ' i))
    {x y : W.M.F} (hx : bou_100 (projective_linear_combination E₁ E₂ s) x) (hy : bou_100 (projective_cases E₁ E₂ s) y)
    (mem_succ_of_bounded_iteration : SquareCornerBounds (invariant_form_matrix W _ (projective_linear_combination E₁ E₂ s)) x (residue_profile_mem D _ γ (projective_linear_combination E₁ E₂ s)))
    (ny : SquareCornerBounds (invariant_form_matrix W _ (projective_cases E₁ E₂ s)) y (residue_profile_mem D _ γ' (projective_cases E₁ E₂ s))) :
    SquareCornerBounds (observable_family_value W _ ![E₁, E₂]) (x ⊞₂ y) (residue_profile_mem D _ γ (projective_residue_combination E₁ E₂ s) ⊞₂ residue_profile_mem D _ γ' (projective_cases E₁ E₂ s)) := by
  obtain ⟨l₀, l₁⟩ := projective_representative_eval E₁ E₂ s
  have := fundamental_interval_parameter_bound (D := D) (uniformization_pair_of_ne.2 hE) (projective_line_representative_is_unit _ s) (γ := ![γ, γ']) (x := ![x, y])
    (Fin.forall_fin_two.2 ⟨hγ, hγ'⟩) (Fin.forall_fin_two.2 ⟨l₀ ▸ hx, l₁ ▸ hy⟩)
    (Fin.forall_fin_two.2 ⟨l₀ ▸ mem_succ_of_bounded_iteration, l₁ ▸ ny⟩) hp
  rwa [sum_univ_fin_two, sum_univ_fin_two, congrFun (pair_transform_eq E₁ E₂ s) 1] at this
theorem residue_profile_additive {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, measurable_bounded_on_fundamental_interval p (δ i)) :
    residue_profile_mem D _ δ (projective_residue_combination E₁ E₂ s) ⊞₂ residue_profile_mem D _ δ (projective_cases E₁ E₂ s) = residue_profile_mem D _ δ E₁ ⊞₂ residue_profile_mem D _ δ E₂ := by
  have split : ∀ {L₁ L₂ : characteristic_locus → ZMod (p ^ (n + 1))}, siegel_uniformization_1 (exi_114 L₁ L₂) → residue_profile_mem D _ δ L₁ ⊞₂ residue_profile_mem D _ δ L₂ =
      prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) fun i => D.indicator_transform_at_six (δ i) (admissible_ray_of_local_bounds p i ∘ L₁) ⊞₂ D.indicator_transform_at_six (δ i) (admissible_ray_of_local_bounds p i ∘ L₂) := fun hL => by
    obtain ⟨𝒦, h⟩ := exists_common_uniform_family D (uniformization_pair_of_ne.2 hL)
    exact (h.flat.pair_finset_sum (fun i hi => h.indicator_transform_at_six (hδ i) 0 i (Finset.mem_range.1 hi))
      fun i hi => h.indicator_transform_at_six (hδ i) 1 i (Finset.mem_range.1 hi)).symm
  rw [split hE, split (trace_bound_of_residue_combination s hE)]
  refine finset_sum_character_congr_1 fun i hi => ?_
  rw [admissible_ray_composition _ _ _ (Finset.mem_range.1 hi), projective_cases_comp_ray,
    indicator_transform_projective_cases D (uniformization_digit hE (Finset.mem_range.1 hi)) (hδ i)]
end Frames

end Ari_102.PrimeLocalAnalysis
