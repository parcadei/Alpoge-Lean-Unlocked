module
public import P.WeightedIrreducibilityBounds_M30832
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsSimultaneousValuationWitness_M95214
import P.ObservableRelationPrimePowerZeroOne_M31879
import P.LiftedFiltrationMono_M80197
import P.FinitePolynomialSystemEstimate_M26091

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace Ari_102.Pri_101
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}

def com_108 (D : CommonMeasureFamily W) (n : ℕ) : ReductionCompatible W n := residue_profile_mem D n fun _ => 1 - nonnegative_profile p

open Ari_102.PrimeLocalAnalysis.PrimeAverages in
private theorem bilinear_form_residue_invariant [W.IsDense] {n j : ℕ} (hj : j ≤ n) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) {x : W.M.F}
    (hx : bou_100 (dist_le_of_rare_residue_error p j ∘ E) x) : matrix_family_bilinear_form (witt_lift_matrix_condition W E) x = matrix_family_bilinear_form (witt_lift_matrix_condition W (dist_le_of_rare_residue_error p j ∘ E)) x := by
  obtain ⟨B, hB⟩ := hE.exists_filtered_generators
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := residue_coordinate_partition hE hB (Finset.range_subset_range.2 hj)
  obtain ⟨u, u', ind⟩ := uniform_pair_iff.1 (residue_coordinate_trace_bound hE (Finset.range_subset_range.2 hj))
  have fix : bou_100 (residue_coordinate_family_1 p (Finset.range j) E) x :=
    hx.mono (observable_residue_family fun _ _ e => (reduction_eq_iff_digits_eq hj).2 (by simpa using e))
  rw [← hB.top, split.level_seven_fiber_relations.1, h₁.top, h₂.top, binary_sum_comm,
    pairing_add_of_indep ind.symm (mem_polar_cone_of_local u'.1) (bounded_parameter_set_of_loc u'.1) (bounded_parameter_set_of_loc u.1) fix, ← residue_error_valuation_eq hj]

namespace DerivationEmbeddingInvariance
variable (S : DerivationEmbeddingInvariance D)

def exists_finite_bihomogeneous_relations (n : ℕ) (E : characteristic_locus → ZMod (p ^ n)) : Set W.M.F :=
  {x | (∃ γ j, InseparableResidueComparison p γ ∧ j ≤ n ∧ x = S.G γ n j E) ∨ x = com_108 D n E ∨ x = witt_lift_matrix_condition W E}

def co (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (n : ℕ) : ReductionCompatible W n := fun E =>
  S.Z (lam • nonnegative_profile p - γ) n E ⊞₂ lam • com_108 D n E

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n j j' : ℕ} {E : characteristic_locus → ZMod (p ^ n)} {lam : ℝ≥0}

theorem diagonal_eq_partition (γ : ℝ → ℝ≥0) (n : ℕ) : S.G γ n n = S.Z γ n :=
  funext fun _ => congrArg (S.Z γ n) (funext fun _ => residue_comp_self _)
theorem filtration_up_trans (h : j ≤ j') (h' : j' ≤ n) : (S.G γ j' j).up n = S.G γ n j := weighted_witt_coordinate_set_inclusion.local_section_transport h h' _
theorem residue_sum_zero_index (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 E) : S.G γ n 0 E = 0 := S.zero γ _ hγ (weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power n.zero_le hE)
theorem equivariant_filtration_of_le (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) : EquivariantFiltrationAssignment (S.G γ n j) := weighted_witt_coordinate_set_inclusion.equivariant_filtration_assignment_up hj (S.equivariant_filtration_assignment_of_approx γ j hγ)
theorem residue_error_compatibility (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) (hE : siegel_uniformization_1 E) : bou_100 (dist_le_of_rare_residue_error p j ∘ E) (S.G γ n j E) :=
  (S.equivariant_filtration_assignment_of_approx γ j hγ).eqv.exists_base_coordinates_of_galois_stable_line (weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power hj hE)
theorem unit_mul_invariant (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) (β : (ZMod (p ^ n))ˣ) (hE : siegel_uniformization_1 E) :
    S.G γ n j (fun ω => β * E ω) = S.G γ n j E := weighted_witt_coordinate_set_inclusion.lift_unit_invariant hj (fun β' E' => S.unit γ j β' E' hγ) β hE
theorem square_corner_bounds_of_inseparable (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    SquareCornerBounds (invariant_form_matrix W n E) (S.G γ n j E) (residue_profile_mem D n (fun i => if i < j then γ else 0) E) := by
  have low := weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power hj hE
  rw [← residue_profile_up hj (fun _ => hγ.1) hE]
  exact square_corner_bounds_of_form hj hE (S.residue_error_compatibility hγ hj hE) ((residue_profile_equivariant fun _ => hγ.1).eqv.exists_base_coordinates_of_galois_stable_line low) (S.mab_100 γ j _ hγ low)
theorem pairing_eq_index_mul (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) (hE : siegel_uniformization_1 E) : matrix_family_bilinear_form (witt_lift_matrix_condition W E) (S.G γ n j E) = j * prime_profile_value p γ :=
  (bilinear_form_residue_invariant hj hE (S.residue_error_compatibility hγ hj hE)).trans (S.mass γ j _ hγ (weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power hj hE))

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem measurable_bounded_low (hγ : InseparableResidueComparison p γ) (j i : ℕ) : measurable_bounded_on_fundamental_interval p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, PrimeResidueMeasures.measurable_bounded_zero]
omit [W.IsDense] in
private theorem complement_profile_measurable_bound : measurable_bounded_on_fundamental_interval p (1 - nonnegative_profile p) := PrimeResidueMeasures.measurable_bounded_one.fg_adjoin_and_is_transcendence_basis (inseparable_residue_comparison (p := p)).1.1
omit [W.IsDense] in
private theorem profile_mul_complement_eq_zero (hγ : InseparableResidueComparison p γ) (μ : ℝ) : (γ μ * (1 - nonnegative_profile p : ℝ → ℝ≥0) μ : ℝ) = 0 := by
  by_cases hμ : μ ∈ ima_100 p
  · simp [nonnegative_profile, hμ]
  · simp [hγ.2 μ hμ]
omit [W.IsDense] [Fact p.Prime] in
private theorem profile_add_complement : nonnegative_profile p + (1 - nonnegative_profile p) = 1 := funext fun μ => by
  by_cases hμ : μ ∈ ima_100 p <;> simp [nonnegative_profile, hμ]
omit [W.IsDense] in
private theorem valuation_exponent_le_top (hγ : InseparableResidueComparison p γ) (le : ∀ μ, γ μ ≤ lam) : γ ≤ lam • nonnegative_profile p := fun μ => by
  by_cases hμ : μ ∈ ima_100 p
  · simpa [nonnegative_profile, hμ] using le μ
  · simp [hγ.2 μ hμ]
omit [W.IsDense] in
private theorem residue_comparison_smul_sub (hγ : InseparableResidueComparison p γ) (lam : ℝ≥0) : InseparableResidueComparison p (lam • nonnegative_profile p - γ) := (inseparable_residue_comparison.smul lam).fg_adjoin_and_is_transcendence_basis hγ.1.1

theorem equivariant_filtration_comap (n : ℕ) : EquivariantFiltrationAssignment (com_108 D n) := residue_profile_equivariant fun _ => complement_profile_measurable_bound

include S in
private theorem window_pairing_eq_sum_integrals (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) (hE : siegel_uniformization_1 E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, measurable_bounded_on_fundamental_interval p (δ i)) :
    matrix_family_bilinear_form (residue_profile_mem D n (low γ j) E) (residue_profile_mem D n δ E) = ∑ i ∈ Finset.range j, pri_101 p γ (δ i) := by
  rw [(residue_profile_add_smul (measurable_bounded_low hγ j) hδ 1 hE).2.2, D.measure_eq_real_line (by have := S.meromorphic_data; omega),
    ← Finset.sum_subset (Finset.range_mono hj) fun i _ hi => by simp [low, Finset.mem_range.not.1 hi]]
  exact Finset.sum_congr rfl fun i hi => by rw [low, ite_eq_left (Finset.mem_range.1 hi), pri_101]
include S in
private theorem distinct_residue_profiles_orthogonal (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form (residue_profile_mem D n (low γ j) E) (residue_profile_mem D n (low γ' j') E) = (min j j' : ℕ) * pri_101 p γ γ' := by
  rw [S.window_pairing_eq_sum_integrals hγ hj hE (measurable_bounded_low hγ' j'), ← Finset.sum_subset (Finset.range_mono (min_le_left j j'))
    fun i hi hi' => by
      have : ¬i < j' := fun h => hi' (Finset.mem_range.2 (lt_min (Finset.mem_range.1 hi) h))
      simp [low, this, pri_101],
    Finset.sum_congr rfl fun i hi => by rw [low, ite_eq_left ((Finset.mem_range.1 hi).trans_le (min_le_right _ _))]]
  simp
include S in
private theorem cutoff_pairing_zero (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form (residue_profile_mem D n (low γ j) E) (com_108 D n E) = 0 := by
  rw [com_108, S.window_pairing_eq_sum_integrals hγ hj hE fun _ => complement_profile_measurable_bound]
  simp only [pri_101, profile_mul_complement_eq_zero hγ, MeasureTheory.integral_zero, Finset.sum_const_zero]
include S in
private theorem valuation_pairing_eq_scaled_coeff (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form (residue_profile_mem D n (low γ j) E) (witt_lift_matrix_condition W E) = j * prime_profile_value p γ := by
  rw [← residue_profile_one (D := D) hE, S.window_pairing_eq_sum_integrals hγ hj hE fun _ => PrimeResidueMeasures.measurable_bounded_one]
  simp [pri_101, prime_profile_value]

private inductive GeneralPosition_1 (S : DerivationEmbeddingInvariance D) (n : ℕ) (E : characteristic_locus → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | exists_glued_residue_data {γ : ℝ → ℝ≥0} {j : ℕ} (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) : GeneralPosition_1 S n E (S.G γ n j E) (residue_profile_mem D n (low γ j) E)
  | com_108 : GeneralPosition_1 S n E (com_108 D n E) (com_108 D n E)
  | top : GeneralPosition_1 S n E (witt_lift_matrix_condition W E) (witt_lift_matrix_condition W E)

omit [W.IsDense] in
private theorem cone_iff_exists_span {x : W.M.F} : Cone (S.exists_finite_bihomogeneous_relations n E) x ↔ ∃ y, Span (GeneralPosition_1 S n E) x y := by
  constructor
  · intro h
    induction h with
    | gen h =>
      obtain ⟨γ, j, hγ, hj, rfl⟩ | rfl | rfl := h
      exacts [⟨_, .gen (.exists_glued_residue_data hγ hj)⟩, ⟨_, .gen .com_108⟩, ⟨_, .gen .top⟩]
    | zero => exact ⟨_, .zero⟩
    | box _ _ ih ih' => exact ⟨_, ih.choose_spec.box ih'.choose_spec⟩
    | smul c _ ih => exact ⟨_, ih.choose_spec.smul c⟩
  · rintro ⟨y, h⟩
    induction h with
    | gen h =>
      cases h with
      | exists_glued_residue_data hγ hj => exact .gen (.inl ⟨_, _, hγ, hj, rfl⟩)
      | com_108 => exact .gen (.inr (.inl rfl))
      | top => exact .gen (.inr (.inr rfl))
    | zero => exact .zero
    | smul c _ ih => exact ih.smul c
    | box _ _ ih ih' => exact ih.box ih'

omit [W.IsDense] in
private theorem residue_comparison_mono (hγ : InseparableResidueComparison p γ) (hj : j ≤ j') (hj' : j' ≤ n) : Le (S.G γ n j) (S.G γ n j') :=
  PrimeResidueMeasures.monomial_circuit_one_iff_le.1 (by simpa using S.sh γ n j j' 0 hγ (hj.trans hj') hj' hj)

private theorem GeneralPosition_1.exists_base_coordinates_of_galois_stable_line {S : DerivationEmbeddingInvariance D} (hE : siegel_uniformization_1 E) {x y : W.M.F} (h : GeneralPosition_1 S n E x y) : bou_100 E x := by
  cases h with
  | exists_glued_residue_data hγ hj => exact (S.equivariant_filtration_of_le hγ hj).eqv.exists_base_coordinates_of_galois_stable_line hE
  | com_108 => exact (equivariant_filtration_comap n).eqv.exists_base_coordinates_of_galois_stable_line hE
  | top => exact bounded_parameter_set_of_loc hE.1

private theorem residue_form_le_original (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) (hE : siegel_uniformization_1 E) {x y : W.M.F} (hx : GeneralPosition_1 S n E x y) :
    matrix_family_bilinear_form (residue_profile_mem D n (low γ j) E) y ≤ matrix_family_bilinear_form (S.G γ n j E) x := by
  have fix := hx.exists_base_coordinates_of_galois_stable_line hE
  cases hx with
  | exists_glued_residue_data hγ' hj' => exact ((S.distinct_residue_profiles_orthogonal hγ hγ' hj hE).trans (S.gram _ _ n _ _ E hγ hγ' hj hj' hE).symm).le
  | com_108 =>
    exact (S.cutoff_pairing_zero hγ hj hE).trans_le (bilinear_form_nonneg_of_equivariant (S.equivariant_filtration_of_le hγ hj) (S.residue_comparison_mono hγ le_rfl hj) hE (fix.parameter_condition_of_local hE.1))
  | top => rw [S.valuation_pairing_eq_scaled_coeff hγ hj hE, matrix_family_pairing_comm, S.pairing_eq_index_mul hγ hj hE]

private theorem pairing_mono (hE : siegel_uniformization_1 E) {x y x' y' : W.M.F} (hx : GeneralPosition_1 S n E x y) (hx' : GeneralPosition_1 S n E x' y') :
    matrix_family_bilinear_form y y' ≤ matrix_family_bilinear_form x x' := by
  cases hx with
  | exists_glued_residue_data hγ hj => exact S.residue_form_le_original hγ hj hE hx'
  | com_108 =>
    cases hx' with
    | exists_glued_residue_data hγ hj => rw [matrix_family_pairing_comm, matrix_family_pairing_comm (com_108 D n E)]; exact S.residue_form_le_original hγ hj hE .com_108
    | com_108 => exact le_rfl
    | top => exact le_rfl
  | top =>
    cases hx' with
    | exists_glued_residue_data hγ hj => rw [matrix_family_pairing_comm, matrix_family_pairing_comm (witt_lift_matrix_condition W E)]; exact S.residue_form_le_original hγ hj hE .top
    | com_108 => exact le_rfl
    | top => exact le_rfl

private theorem projective_ideal_of_chart_generators (hE : siegel_uniformization_1 E) : ∃ h_arg_3910, CompatiblePairingCone (invariant_form_matrix W n E) h_arg_3910 (PrimeResidueMeasures.residue_lift_set D E) (GeneralPosition_1 S n E) := by
  obtain ⟨B, hB⟩ := hE.exists_filtered_generators
  obtain ⟨adj_100, -, -, the_104, -⟩ := compatible_pair_and_cone_bounds (D := D) hE hB
  refine ⟨filtered_generator_reduction W n B E, adj_100, PrimeResidueMeasures.residue_lift_pairing_cone hE, ?_, fun x y hx => ?_, fun x y hx => ?_,
    fun _ _ _ _ => S.pairing_mono hE⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact the_104 γ hγ
  · cases hx with
    | exists_glued_residue_data hγ hj => exact ⟨_, measurable_bounded_low hγ _, rfl⟩
    | com_108 => exact ⟨_, fun _ => complement_profile_measurable_bound, rfl⟩
    | top => exact ⟨_, fun _ => PrimeResidueMeasures.measurable_bounded_one, (residue_profile_one hE).symm⟩
  · cases hx with
    | exists_glued_residue_data hγ hj => exact S.square_corner_bounds_of_inseparable hγ hj hE
    | com_108 => exact SquareCornerBounds.exists_root_reflection_matrix _ _
    | top => exact SquareCornerBounds.exists_root_reflection_matrix _ _

theorem cone_additive_and_bounded (hE : siegel_uniformization_1 E) : AdditivePairingCone {x | Cone (S.exists_finite_bihomogeneous_relations n E) x} ∧
    ∀ x, Cone (S.exists_finite_bihomogeneous_relations n E) x → mem_polar_cone_1 x ∧ bou_100 E x := by
  obtain ⟨_, G⟩ := S.projective_ideal_of_chart_generators hE
  simp only [S.cone_iff_exists_span]
  refine ⟨G.span_domain_additive_cone, fun x ⟨y, hx⟩ => ⟨?_, hx.polynomial_relations_of_system_labels (box_cone_and_is_closed_of_bounded_parameters E).1 fun _ _ h => h.exists_base_coordinates_of_galois_stable_line hE⟩⟩
  obtain ⟨γ, hγ, rfl⟩ := G.matrix_image_mem hx
  simpa using ((G.corner_bounds_of_span hx).admissible_ray_of_local_bounds hE (by have := S.meromorphic_data; omega) hγ).1 0

theorem translate_eq_phase_mul (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    S.G (γ + γ') n j E = S.G γ n j E ⊞₂ S.G γ' n j E := by
  obtain ⟨_, G⟩ := S.projective_ideal_of_chart_generators hE
  refine G.span_left_unique (.gen (.exists_glued_residue_data (hγ.add hγ') hj)) ?_
  rw [show low (γ + γ') j = low γ j + low γ' j from funext fun i => by by_cases h : i < j <;> simp [low, h],
    (residue_profile_add_smul (measurable_bounded_low hγ j) (measurable_bounded_low hγ' j) 1 hE).1]
  exact .box (.gen (.exists_glued_residue_data hγ hj)) (.gen (.exists_glued_residue_data hγ' hj))
theorem eisenstein_series_scale (hγ : InseparableResidueComparison p γ) (c : ℝ≥0) (hj : j ≤ n) (hE : siegel_uniformization_1 E) : S.G (c • γ) n j E = c • S.G γ n j E := by
  obtain ⟨_, G⟩ := S.projective_ideal_of_chart_generators hE
  refine G.span_left_unique (.gen (.exists_glued_residue_data (hγ.smul c) hj)) ?_
  rw [show low (c • γ) j = c • low γ j from funext fun i => by by_cases h : i < j <;> simp [low, h],
    PrimeResidueMeasures.residue_profile_smul hE (measurable_bounded_low hγ j)]
  exact .smul c (.gen (.exists_glued_residue_data hγ hj))
omit [W.IsDense] in
private theorem cone_of_inseparable_residue_comparison (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) : Cone (S.exists_finite_bihomogeneous_relations n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)
theorem character_map_sum {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ s, InseparableResidueComparison p (f i)) (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    S.G (∑ i ∈ s, f i) n j E = prime_power_fiber_scaling_finset_sum s fun i => S.G (f i) n j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using S.eisenstein_series_scale InseparableResidueComparison.exists_bounded_local_ideal_expansion 0 hj hE
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, InseparableResidueComparison p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [uniformized_polar_family_bound (S.cone_additive_and_bounded hE).1 ha fun i hi => S.cone_of_inseparable_residue_comparison (hf i hi) hj, Finset.sum_insert ha,
      S.translate_eq_phase_mul (hf a (Finset.mem_insert_self a s)) (InseparableResidueComparison.pol_100 hs) hj hE, ih hs]
theorem profile_sum_eq_valuation_matrix (hE : siegel_uniformization_1 E) : S.G (nonnegative_profile p) n n E ⊞₂ com_108 D n E = witt_lift_matrix_condition W E := by
  obtain ⟨_, G⟩ := S.projective_ideal_of_chart_generators hE
  refine G.span_left_unique ?_ (.gen .top)
  have compatibility_condition_11 : residue_profile_mem D n (low (nonnegative_profile p) n) E ⊞₂ com_108 D n E = witt_lift_matrix_condition W E := by
    rw [com_108, ← (residue_profile_add_smul (measurable_bounded_low inseparable_residue_comparison n) (fun _ => complement_profile_measurable_bound) 1 hE).1, ← residue_profile_one (D := D) hE]
    exact PrimeResidueMeasures.residue_profile_congr (fun i hi => by rw [Pi.add_apply, low, ite_eq_left hi, profile_add_complement]) E
  rw [← compatibility_condition_11]
  exact .box (.gen (.exists_glued_residue_data inseparable_residue_comparison le_rfl)) (.gen .com_108)

private theorem le_exp_neg_pos_log {x y y' z : ReductionCompatible W n} (hx : EquivariantFiltrationAssignment x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y)
    (hz : ∀ E, siegel_uniformization_1 E → y E ⊞₂ y' E = z E) : Le x z :=
  valuation_le_iff_inv_mul_mem_comap.2 (comparison_iff_forall_uniformizations.2 fun E hE => hz E hE ▸ finite_group_approximation_condition.box hx (hy.exists_base_coordinates_of_galois_stable_line hE) (hy'.exists_base_coordinates_of_galois_stable_line hE) (comparison_iff_forall_uniformizations.1 (valuation_le_iff_inv_mul_mem_comap.1 h) E hE))

theorem g_mono_of_inseparable_residue_comparison (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (le : γ ≤ γ') (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ' n j') := by
  have diff := hγ'.fg_adjoin_and_is_transcendence_basis hγ.1.1
  refine le_exp_neg_pos_log (S.equivariant_filtration_of_le hγ (hj.trans hj')) (S.equivariant_filtration_of_le hγ hj').eqv (S.equivariant_filtration_of_le diff hj').eqv (S.residue_comparison_mono hγ hj hj')
    fun E hE => ?_
  rw [← S.translate_eq_phase_mul hγ diff hj' hE, add_tsub_cancel_of_le le]

private theorem scaled_comap_sum (lam : ℝ≥0) (hE : siegel_uniformization_1 E) :
    S.G (lam • nonnegative_profile p) n n E ⊞₂ lam • com_108 D n E = lam • witt_lift_matrix_condition W E := by
  rw [S.eisenstein_series_scale inseparable_residue_comparison lam le_rfl hE, ← smul_metric_cone_box, S.profile_sum_eq_valuation_matrix hE]

theorem le_smul_of_weight_le (hγ : InseparableResidueComparison p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) : Le (S.G γ n j) fun E => lam • witt_lift_matrix_condition W E :=
  le_exp_neg_pos_log (S.equivariant_filtration_of_le hγ hj) (S.equivariant_filtration_of_le (inseparable_residue_comparison.smul lam) le_rfl).eqv ((equivariant_filtration_comap n).eqv.smul lam)
    (S.g_mono_of_inseparable_residue_comparison hγ (inseparable_residue_comparison.smul lam) (valuation_exponent_le_top hγ le) hj le_rfl) fun _ => S.scaled_comap_sum lam

private theorem rat_linear_map_mem_lie_subalgebra (hγ : InseparableResidueComparison p γ) (lam : ℝ≥0) : Cone (S.exists_finite_bihomogeneous_relations n E) (S.co γ lam n E) := by
  rw [co, ← S.diagonal_eq_partition]
  exact (S.cone_of_inseparable_residue_comparison (residue_comparison_smul_sub hγ lam) le_rfl).box (.smul lam (.gen (.inr (.inl rfl))))
theorem equivariant_filtration_co (hγ : InseparableResidueComparison p γ) (lam : ℝ≥0) (n : ℕ) : EquivariantFiltrationAssignment (S.co γ lam n) :=
  ⟨(S.equivariant_filtration_assignment_of_approx _ n (residue_comparison_smul_sub hγ lam)).eqv.box ((equivariant_filtration_comap n).eqv.smul lam),
    fun _ hE => ((S.cone_additive_and_bounded hE).2 _ (S.rat_linear_map_mem_lie_subalgebra hγ lam)).1⟩
theorem add_complement_eq_smul (hγ : InseparableResidueComparison p γ) (le : ∀ μ, γ μ ≤ lam) (hE : siegel_uniformization_1 E) :
    S.G γ n n E ⊞₂ S.co γ lam n E = lam • witt_lift_matrix_condition W E := by
  rw [co, ← S.diagonal_eq_partition, ← (S.cone_additive_and_bounded hE).1.indep_pair_reassoc (S.cone_of_inseparable_residue_comparison hγ le_rfl) (S.cone_of_inseparable_residue_comparison (residue_comparison_smul_sub hγ lam) le_rfl)
    (Cone.smul lam (.gen (.inr (.inl rfl)))), ← S.translate_eq_phase_mul hγ (residue_comparison_smul_sub hγ lam) le_rfl hE,
    add_tsub_cancel_of_le (valuation_exponent_le_top hγ le), S.scaled_comap_sum lam hE]
theorem profile_coefficient_eq_scaled_difference (hγ : InseparableResidueComparison p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form (S.G γ n j E) (S.co γ lam n E) = j * (lam * prime_profile_value p γ - pri_101 p γ γ) := by
  have add := (S.cone_additive_and_bounded hE).1.add _ (S.cone_of_inseparable_residue_comparison hγ le_rfl) _ (S.rat_linear_map_mem_lie_subalgebra hγ lam) _ (S.cone_of_inseparable_residue_comparison hγ hj)
  rw [S.add_complement_eq_smul hγ le hE, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm, S.pairing_eq_index_mul hγ hj hE, S.gram γ γ n j n E hγ hγ hj le_rfl hE,
    min_eq_left hj] at add
  linarith

theorem exists_additive_pairing_cone_2 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 fun ω α => E α ω) : ∃ ℒ : Set W.M.F, AdditivePairingCone ℒ ∧ (∀ α x, Cone (S.exists_finite_bihomogeneous_relations n (E α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, mem_polar_cone_1 x ∧ bou_100 (fun ω α => E α ω) x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.exists_finite_bihomogeneous_relations n (E α)) x → Cone (S.exists_finite_bihomogeneous_relations n (E α')) x' → matrix_family_bilinear_form x x' = 0 := by
  obtain ⟨eventually_norm_sub_fderiv_le_second_variable, ind⟩ := joint_iff_marginals_and_independence.1 hE
  have one := fun α => S.cone_additive_and_bounded (eventually_norm_sub_fderiv_le_second_variable α)
  obtain ⟨ℒ, flat, sub, hN, -⟩ := bounded_polar_family_criterion ind (fun α => (one α).1) fun α => (one α).2
  exact ⟨ℒ, flat, fun α x hx => sub α hx, hN, fun α α' x x' e hx hx' =>
    bilinear_form_eq_zero_of_indep (uniform_pair_iff.1 (PrimeResidueMeasures.uniformization_pair_of_ne hE e)).2.2 ((one α).2 x hx).1 ((one α).2 x hx).2 ((one α').2 x' hx').2⟩

end DerivationEmbeddingInvariance
end Ari_102.Pri_101
