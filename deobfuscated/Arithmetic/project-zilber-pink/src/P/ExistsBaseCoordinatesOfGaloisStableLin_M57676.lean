module
public import P.WeightedIrreducibilityBounds_M47776
public import P.DerivationEmbeddingInvariance_M08891
public import P.ExistsSimultaneousValuationWitness_M47222
import P.ObservableRelationPrimePowerZeroOne_M31879
import P.LiftedFiltrationMono_M08120
import P.FinitePolynomialSystemEstimate_M25480

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101
open _root_.Ari_102
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}

def com_108 (D : CommonMeasureFamily W) (n : ℕ) : ReductionCompatible W n := residue_profile_mem D n fun _ => 1 - nonnegative_profile p

open _root_.Ari_102.PrimeLocalAnalysis.PrimeAverages in
open Ari_102.PrimeLocalAnalysis.PrimeAverages in
private theorem bilinear_form_residue_invariant [W.IsDense] {n j : ℕ} (hj : j ≤ n) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E)
    {x : W.M.F} (hx : bou_100 (dist_le_of_rare_residue_error p j ∘ E) x) : matrix_family_bilinear_form (witt_lift_matrix_condition W E) x = matrix_family_bilinear_form (witt_lift_matrix_condition W (dist_le_of_rare_residue_error p j ∘ E)) x := by
  have hs : Finset.range j ⊆ Finset.range n := Finset.range_mono hj
  have hu := residue_coordinate_trace_bound hE hs
  have hi : Indep (residue_coordinate_family_1 p (Finset.range n \ Finset.range j) E) (residue_coordinate_family_1 p (Finset.range j) E) :=
    independent_disjoint_residue_coordinates hE Finset.sdiff_subset hs Finset.sdiff_disjoint
  have e : witt_lift_matrix_condition W E =
      witt_lift_matrix_condition W (residue_coordinate_family_1 p (Finset.range n \ Finset.range j) E) ⊞₂ witt_lift_matrix_condition W (residue_coordinate_family_1 p (Finset.range j) E) := by
    rw [binary_sum_comm, ← (independent_sum_and_orthogonality hi.symm).1, valuation_condition_residue_invariant (j := n)]
    refine valuation_matrix_eq_of_same_fibers ((local_ray_eq_of_agree).2 fun ω ω' e i hi' => ?_) (observable_residue_family fun ω ω' e =>
      Prod.ext (funext fun i => e i (hs i.2)) (funext fun i => e i (Finset.sdiff_subset i.2)))
    by_cases h : i < j
    · exact congrFun (congrArg Prod.fst e) ⟨i, Finset.mem_range.2 h⟩
    · exact congrFun (congrArg Prod.snd e) ⟨i, Finset.mem_sdiff.2 ⟨hi', by simpa using h⟩⟩
  have hx' : bou_100 (residue_coordinate_family_1 p (Finset.range j) E) x :=
    hx.mono (observable_residue_family fun ω ω' e => (reduction_eq_iff_digits_eq hj).2 fun l hl => e l (Finset.mem_range.2 hl))
  rw [e, residue_error_valuation_eq hj]
  exact pairing_add_of_indep hi (mem_polar_cone_of_local hu.snd.1) (bounded_parameter_set_of_loc hu.snd.1) (bounded_parameter_set_of_loc hu.exists_level_three_translate.1) hx'

namespace DerivationEmbeddingInvariance
variable (S : DerivationEmbeddingInvariance D)

def exists_finite_bihomogeneous_relations (n : ℕ) (E : characteristic_locus → ZMod (p ^ n)) : Set W.M.F :=
  {x | (∃ γ j, InseparableResidueComparison p γ ∧ j ≤ n ∧ x = S.G γ n j E) ∨ x = com_108 D n E ∨ x = witt_lift_matrix_condition W E}

def co (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (n : ℕ) : ReductionCompatible W n := fun E =>
  S.Z (lam • nonnegative_profile p - γ) n E ⊞₂ lam • com_108 D n E

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n j j' : ℕ} {E : characteristic_locus → ZMod (p ^ n)} {lam : ℝ≥0}

theorem diagonal_eq_partition (γ : ℝ → ℝ≥0) (n : ℕ) : S.G γ n n = S.Z γ n :=
  funext fun _ => congrArg (S.Z γ n) (funext fun _ => residue_comp_self _)

theorem filtration_up_trans (h : j ≤ j') (h' : j' ≤ n) : (S.G γ j' j).up n = S.G γ n j :=
  weighted_witt_coordinate_set_inclusion.local_section_transport h h' _

theorem residue_sum_zero_index (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 E) : S.G γ n 0 E = 0 :=
  S.zero γ _ hγ (weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power (Nat.zero_le n) hE)

theorem equivariant_filtration_of_le (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) : EquivariantFiltrationAssignment (S.G γ n j) :=
  weighted_witt_coordinate_set_inclusion.equivariant_filtration_assignment_up hj (S.equivariant_filtration_assignment_of_approx γ j hγ)

theorem residue_error_compatibility (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) (hE : siegel_uniformization_1 E) : bou_100 (dist_le_of_rare_residue_error p j ∘ E) (S.G γ n j E) :=
  (S.equivariant_filtration_assignment_of_approx γ j hγ).eqv.exists_base_coordinates_of_galois_stable_line (weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power hj hE)

theorem unit_mul_invariant (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) (β : (ZMod (p ^ n))ˣ) (hE : siegel_uniformization_1 E) :
    S.G γ n j (fun ω => β * E ω) = S.G γ n j E :=
  weighted_witt_coordinate_set_inclusion.lift_unit_invariant hj (fun β E hE => S.unit γ j β E hγ hE) β hE

theorem square_corner_bounds_of_inseparable (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    SquareCornerBounds (invariant_form_matrix W n E) (S.G γ n j E) (residue_profile_mem D n (fun i => if i < j then γ else 0) E) := by
  have hr := weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power hj hE
  have h := square_corner_bounds_of_form hj hE (S.residue_error_compatibility hγ hj hE) ((residue_profile_equivariant (D := D) fun _ => hγ.1).eqv.exists_base_coordinates_of_galois_stable_line hr)
    (S.mab_100 γ j _ hγ hr)
  convert h using 1
  exact (residue_profile_up hj (fun _ => hγ.1) hE).symm

theorem pairing_eq_index_mul (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W E) (S.G γ n j E) = j * prime_profile_value p γ := by
  rw [bilinear_form_residue_invariant hj hE (S.residue_error_compatibility hγ hj hE)]
  exact S.mass γ j _ hγ (weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power hj hE)

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem measurable_bounded_low (hγ : InseparableResidueComparison p γ) (j i : ℕ) : measurable_bounded_on_fundamental_interval p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, PrimeResidueMeasures.measurable_bounded_zero]

omit [W.IsDense] in
private theorem complement_profile_measurable_bound : measurable_bounded_on_fundamental_interval p (1 - nonnegative_profile p) := PrimeResidueMeasures.measurable_bounded_one.fg_adjoin_and_is_transcendence_basis inseparable_residue_comparison.1.1

omit [W.IsDense] in
private theorem profile_mul_complement_eq_zero (hγ : InseparableResidueComparison p γ) (μ : ℝ) : (γ μ * (1 - nonnegative_profile p : ℝ → ℝ≥0) μ : ℝ) = 0 := by
  by_cases h : μ ∈ ima_100 p
  · simp [nonnegative_profile, h]
  · simp [hγ.2 μ h]

omit [W.IsDense] [Fact p.Prime] in
private theorem profile_add_complement : nonnegative_profile p + (1 - nonnegative_profile p) = 1 := by
  ext μ
  by_cases h : μ ∈ ima_100 p <;> simp [nonnegative_profile, h]

omit [W.IsDense] in
private theorem valuation_exponent_le_top (hγ : InseparableResidueComparison p γ) (le : ∀ μ, γ μ ≤ lam) : γ ≤ lam • nonnegative_profile p := fun μ => by
  by_cases h : μ ∈ ima_100 p
  · simpa [nonnegative_profile, h] using le μ
  · simp [hγ.2 μ h]

omit [W.IsDense] in
private theorem residue_comparison_smul_sub (hγ : InseparableResidueComparison p γ) (lam : ℝ≥0) : InseparableResidueComparison p (lam • nonnegative_profile p - γ) :=
  (inseparable_residue_comparison.smul lam).fg_adjoin_and_is_transcendence_basis hγ.1.1

theorem equivariant_filtration_comap (n : ℕ) : EquivariantFiltrationAssignment (com_108 D n) := residue_profile_equivariant fun _ => complement_profile_measurable_bound

include S in
private theorem window_pairing_eq_sum_integrals (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) (hE : siegel_uniformization_1 E) {δ : ℕ → ℝ → ℝ≥0}
    (hδ : ∀ i, measurable_bounded_on_fundamental_interval p (δ i)) :
    matrix_family_bilinear_form (residue_profile_mem D n (low γ j) E) (residue_profile_mem D n δ E) = ∑ i ∈ Finset.range j, pri_101 p γ (δ i) := by
  rw [(residue_profile_add_smul (measurable_bounded_low hγ j) hδ 1 hE).2.2, D.measure_eq_real_line (by have := S.meromorphic_data; omega)]
  have e : ∀ i, ∫ μ, (low γ j i μ * δ i μ : ℝ) ∂rea_101 p = if i < j then pri_101 p γ (δ i) else 0 :=
    fun i => by by_cases h : i < j <;> simp [low, h, pri_101]
  simp only [e]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

include S in
private theorem distinct_residue_profiles_orthogonal (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form (residue_profile_mem D n (low γ j) E) (residue_profile_mem D n (low γ' j') E) = (min j j' : ℕ) * pri_101 p γ γ' := by
  rw [S.window_pairing_eq_sum_integrals hγ hj hE (measurable_bounded_low hγ' j')]
  have e : ∀ i, pri_101 p γ (low γ' j' i) = if i < j' then pri_101 p γ γ' else 0 := fun i => by
    by_cases h : i < j' <;> simp [low, h, pri_101]
  have r : (Finset.range j).filter (· < j') = Finset.range (min j j') := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [e, ← Finset.sum_filter, r, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

include S in
private theorem cutoff_pairing_zero (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form (residue_profile_mem D n (low γ j) E) (com_108 D n E) = 0 := by
  rw [com_108, S.window_pairing_eq_sum_integrals hγ hj hE fun _ => complement_profile_measurable_bound]
  simp only [pri_101, profile_mul_complement_eq_zero hγ, MeasureTheory.integral_zero, Finset.sum_const_zero]

include S in
private theorem valuation_pairing_eq_scaled_coeff (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form (residue_profile_mem D n (low γ j) E) (witt_lift_matrix_condition W E) = j * prime_profile_value p γ := by
  rw [← residue_profile_one hE, S.window_pairing_eq_sum_integrals hγ hj hE fun _ => PrimeResidueMeasures.measurable_bounded_one]
  simp [pri_101, prime_profile_value]

private inductive GeneralPosition_1 (S : DerivationEmbeddingInvariance D) (n : ℕ) (E : characteristic_locus → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | exists_glued_residue_data {γ : ℝ → ℝ≥0} {j : ℕ} (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) :
      GeneralPosition_1 S n E (S.G γ n j E) (residue_profile_mem D n (low γ j) E)
  | com_108 : GeneralPosition_1 S n E (com_108 D n E) (com_108 D n E)
  | top : GeneralPosition_1 S n E (witt_lift_matrix_condition W E) (witt_lift_matrix_condition W E)

omit [W.IsDense] in
private theorem cone_iff_exists_span {x : W.M.F} : Cone (S.exists_finite_bihomogeneous_relations n E) x ↔ ∃ y, Span (GeneralPosition_1 S n E) x y := by
  constructor
  · intro h
    induction h with
    | gen hx =>
      rcases hx with ⟨γ, j, hγ, hj, rfl⟩ | rfl | rfl
      exacts [⟨_, .gen (.exists_glued_residue_data hγ hj)⟩, ⟨_, .gen .com_108⟩, ⟨_, .gen .top⟩]
    | zero => exact ⟨0, .zero⟩
    | box _ _ ih ih' => exact ih.elim fun _ hy => ih'.elim fun _ hy' => ⟨_, .box hy hy'⟩
    | smul c _ ih => exact ih.elim fun _ hy => ⟨_, .smul c hy⟩
  · rintro ⟨y, h⟩
    induction h with
    | gen hg =>
      cases hg with
      | exists_glued_residue_data hγ hj => exact .gen (Or.inl ⟨_, _, hγ, hj, rfl⟩)
      | com_108 => exact .gen (Or.inr (Or.inl rfl))
      | top => exact .gen (Or.inr (Or.inr rfl))
    | zero => exact .zero
    | smul c _ ih => exact .smul c ih
    | box _ _ ih ih' => exact .box ih ih'

omit [W.IsDense] in
private theorem residue_comparison_mono (hγ : InseparableResidueComparison p γ) (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ n j') :=
  PrimeResidueMeasures.monomial_circuit_one_iff_le.1 (by simpa using S.sh γ n j j' 0 hγ (hj.trans hj') hj' (by simpa using hj))

private theorem GeneralPosition_1.exists_base_coordinates_of_galois_stable_line {S : DerivationEmbeddingInvariance D} (hE : siegel_uniformization_1 E) {x y : W.M.F} (h : GeneralPosition_1 S n E x y) : bou_100 E x := by
  cases h with
  | exists_glued_residue_data hγ hj => exact (S.residue_error_compatibility hγ hj hE).mono (PrimeAverages.observable_relation_comp_1 _ _)
  | com_108 => exact (equivariant_filtration_comap n).eqv.exists_base_coordinates_of_galois_stable_line hE
  | top => exact bounded_parameter_set_of_loc hE.1

private theorem residue_form_le_original (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) (hE : siegel_uniformization_1 E) {x y : W.M.F}
    (hx : GeneralPosition_1 S n E x y) : matrix_family_bilinear_form (residue_profile_mem D n (low γ j) E) y ≤ matrix_family_bilinear_form (S.G γ n j E) x := by
  cases hx with
  | exists_glued_residue_data hγ' hj' =>
    rw [S.distinct_residue_profiles_orthogonal hγ hγ' hj hE, S.gram γ _ n j _ E hγ hγ' hj hj' hE]
  | com_108 =>
    rw [S.cutoff_pairing_zero hγ hj hE]
    exact bilinear_form_nonneg_of_equivariant (S.equivariant_filtration_of_le hγ hj) (S.residue_comparison_mono hγ le_rfl hj) hE
      (((equivariant_filtration_comap n).eqv.exists_base_coordinates_of_galois_stable_line hE).parameter_condition_of_local hE.1)
  | top => rw [S.valuation_pairing_eq_scaled_coeff hγ hj hE, matrix_family_pairing_comm, S.pairing_eq_index_mul hγ hj hE]

private theorem pairing_mono (hE : siegel_uniformization_1 E) {x y x' y' : W.M.F} (hx : GeneralPosition_1 S n E x y)
    (hx' : GeneralPosition_1 S n E x' y') : matrix_family_bilinear_form y y' ≤ matrix_family_bilinear_form x x' := by
  cases hx with
  | exists_glued_residue_data hγ hj => exact S.residue_form_le_original hγ hj hE hx'
  | _ =>
    cases hx' with
    | exists_glued_residue_data hγ hj =>
      rw [matrix_family_pairing_comm, matrix_family_pairing_comm _ (S.G _ _ _ _)]
      exact S.residue_form_le_original hγ hj hE (by constructor)
    | _ => exact le_rfl

private theorem projective_ideal_of_chart_generators (hE : siegel_uniformization_1 E) :
    ∃ h_arg_3910, CompatiblePairingCone (invariant_form_matrix W n E) h_arg_3910 (PrimeResidueMeasures.residue_lift_set D E) (GeneralPosition_1 S n E) := by
  obtain ⟨B, hB⟩ := hE.exists_filtered_generators
  obtain ⟨adj_100, -, -, the_104, -⟩ := compatible_pair_and_cone_bounds (D := D) hE hB
  refine ⟨_, adj_100, PrimeResidueMeasures.residue_lift_pairing_cone hE, ?_, ?_, ?_, fun x y x' y' => S.pairing_mono hE⟩
  · rintro y ⟨δ, hδ, rfl⟩
    exact the_104 δ hδ
  · intro x y h
    cases h with
    | exists_glued_residue_data hγ hj => exact ⟨_, measurable_bounded_low hγ _, rfl⟩
    | com_108 => exact ⟨_, fun _ => complement_profile_measurable_bound, rfl⟩
    | top => exact ⟨_, fun _ => PrimeResidueMeasures.measurable_bounded_one, (residue_profile_one hE).symm⟩
  · intro x y h
    cases h with
    | exists_glued_residue_data hγ hj => exact S.square_corner_bounds_of_inseparable hγ hj hE
    | _ => exact zero_corner_bounds_of_eq (t := 0) rfl

theorem cone_additive_and_bounded (hE : siegel_uniformization_1 E) : AdditivePairingCone {x | Cone (S.exists_finite_bihomogeneous_relations n E) x} ∧
    ∀ x, Cone (S.exists_finite_bihomogeneous_relations n E) x → mem_polar_cone_1 x ∧ bou_100 E x := by
  obtain ⟨h_arg_3910, G⟩ := S.projective_ideal_of_chart_generators hE
  refine ⟨?_, fun x hx => ?_⟩
  · convert G.span_domain_additive_cone using 1
    exact Set.ext fun _ => S.cone_iff_exists_span
  obtain ⟨y, h⟩ := S.cone_iff_exists_span.1 hx
  obtain ⟨δ, hδ, rfl⟩ := G.matrix_image_mem h
  refine ⟨by simpa using (SquareCornerBounds.admissible_ray_of_local_bounds hE (by have := S.meromorphic_data; omega) hδ (G.corner_bounds_of_span h)).1 0, ?_⟩
  exact h.polynomial_relations_of_system_labels (box_cone_and_is_closed_of_bounded_parameters E).1 fun _ _ => GeneralPosition_1.exists_base_coordinates_of_galois_stable_line hE

theorem translate_eq_phase_mul (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    S.G (γ + γ') n j E = S.G γ n j E ⊞₂ S.G γ' n j E := by
  obtain ⟨h_arg_3910, G⟩ := S.projective_ideal_of_chart_generators hE
  refine G.span_left_unique (.gen (.exists_glued_residue_data (hγ.add hγ') hj)) ?_
  have e : low (γ + γ') j = low γ j + low γ' j := by
    ext i μ
    by_cases h : i < j <;> simp [low, h]
  rw [e, (residue_profile_add_smul (measurable_bounded_low hγ j) (measurable_bounded_low hγ' j) 1 hE).1]
  exact .box (.gen (.exists_glued_residue_data hγ hj)) (.gen (.exists_glued_residue_data hγ' hj))

theorem eisenstein_series_scale (hγ : InseparableResidueComparison p γ) (c : ℝ≥0) (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    S.G (c • γ) n j E = c • S.G γ n j E := by
  obtain ⟨h_arg_3910, G⟩ := S.projective_ideal_of_chart_generators hE
  refine G.span_left_unique (.gen (.exists_glued_residue_data (hγ.smul c) hj)) ?_
  have e : low (c • γ) j = c • low γ j := by
    ext i μ
    by_cases h : i < j <;> simp [low, h]
  rw [e, (residue_profile_add_smul (measurable_bounded_low hγ j) (measurable_bounded_low hγ j) c hE).2.1]
  exact .smul c (.gen (.exists_glued_residue_data hγ hj))

omit [W.IsDense] in
private theorem cone_of_inseparable_residue_comparison (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) : Cone (S.exists_finite_bihomogeneous_relations n E) (S.G γ n j E) :=
  .gen (Or.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem character_map_sum {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ s, InseparableResidueComparison p (f i))
    (hj : j ≤ n) (hE : siegel_uniformization_1 E) : S.G (∑ i ∈ s, f i) n j E = prime_power_fiber_scaling_finset_sum s fun i => S.G (f i) n j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [prime_power_fiber_scaling_finset_sum] using S.eisenstein_series_scale InseparableResidueComparison.exists_bounded_local_ideal_expansion 0 hj hE
  | insert a s ha ih =>
    have h := fun i (hi : i ∈ s) => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, S.translate_eq_phase_mul (hf a (Finset.mem_insert_self a s)) (InseparableResidueComparison.pol_100 h) hj hE, ih h,
      uniformized_polar_family_bound (S.cone_additive_and_bounded hE).1 ha fun i hi => S.cone_of_inseparable_residue_comparison (hf i hi) hj]

theorem profile_sum_eq_valuation_matrix (hE : siegel_uniformization_1 E) : S.G (nonnegative_profile p) n n E ⊞₂ com_108 D n E = witt_lift_matrix_condition W E := by
  obtain ⟨h_arg_3910, G⟩ := S.projective_ideal_of_chart_generators hE
  refine G.span_left_unique (.box (.gen (.exists_glued_residue_data inseparable_residue_comparison le_rfl)) (.gen .com_108)) ?_
  rw [com_108, ← (residue_profile_add_smul (measurable_bounded_low inseparable_residue_comparison n) (fun _ => complement_profile_measurable_bound) 1 hE).1,
    PrimeResidueMeasures.residue_profile_congr (γ' := fun _ => 1) (fun i hi => by simp [low, hi, profile_add_complement]) E,
    residue_profile_one hE]
  exact .gen .top

theorem g_mono_of_inseparable_residue_comparison (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (le : γ ≤ γ') (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ' n j') := by
  have hd : InseparableResidueComparison p (γ' - γ) := hγ'.fg_adjoin_and_is_transcendence_basis hγ.1.1
  refine PrimeAverages.le_congr_on_uniformizations_1 (PrimeAverages.le_exp_neg_pos_log (S.equivariant_filtration_of_le hγ (hj.trans hj'))
    (S.equivariant_filtration_of_le hγ hj').eqv (S.equivariant_filtration_of_le hd hj').eqv (S.residue_comparison_mono hγ hj hj')) (fun _ _ => rfl)
    fun E hE => ?_
  rw [← S.translate_eq_phase_mul hγ hd hj' hE, add_tsub_cancel_of_le le]

private theorem scaled_comap_sum (lam : ℝ≥0) (hE : siegel_uniformization_1 E) :
    S.G (lam • nonnegative_profile p) n n E ⊞₂ lam • com_108 D n E = lam • witt_lift_matrix_condition W E := by
  rw [S.eisenstein_series_scale inseparable_residue_comparison lam le_rfl hE, ← MetricCone.smul_metric_cone_box, S.profile_sum_eq_valuation_matrix hE]

theorem le_smul_of_weight_le (hγ : InseparableResidueComparison p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) :
    Le (S.G γ n j) fun E => lam • witt_lift_matrix_condition W E :=
  PrimeAverages.le_congr_on_uniformizations_1 (PrimeAverages.le_exp_neg_pos_log (S.equivariant_filtration_of_le hγ hj)
    (S.equivariant_filtration_of_le (inseparable_residue_comparison.smul lam) le_rfl).eqv ((equivariant_filtration_comap n).eqv.smul lam)
    (S.g_mono_of_inseparable_residue_comparison hγ (inseparable_residue_comparison.smul lam) (DerivationEmbeddingInvariance.valuation_exponent_le_top hγ le) hj le_rfl)) (fun _ _ => rfl)
    fun _ hE => S.scaled_comap_sum lam hE

private theorem rat_linear_map_mem_lie_subalgebra (hγ : InseparableResidueComparison p γ) (lam : ℝ≥0) : Cone (S.exists_finite_bihomogeneous_relations n E) (S.co γ lam n E) := by
  refine .box ?_ (.smul lam (.gen (Or.inr (Or.inl rfl))))
  rw [← S.diagonal_eq_partition]
  exact S.cone_of_inseparable_residue_comparison (residue_comparison_smul_sub hγ lam) le_rfl

theorem equivariant_filtration_co (hγ : InseparableResidueComparison p γ) (lam : ℝ≥0) (n : ℕ) : EquivariantFiltrationAssignment (S.co γ lam n) :=
  ⟨(S.equivariant_filtration_assignment_of_approx _ n (residue_comparison_smul_sub hγ lam)).eqv.box ((equivariant_filtration_comap n).eqv.smul lam), fun _ hE =>
    ((S.cone_additive_and_bounded hE).2 _ (S.rat_linear_map_mem_lie_subalgebra hγ lam)).1⟩

theorem add_complement_eq_smul (hγ : InseparableResidueComparison p γ) (le : ∀ μ, γ μ ≤ lam) (hE : siegel_uniformization_1 E) :
    S.G γ n n E ⊞₂ S.co γ lam n E = lam • witt_lift_matrix_condition W E := by
  have hK := (S.cone_additive_and_bounded hE).1
  have hd := residue_comparison_smul_sub hγ lam
  simp only [co]
  rw [← S.diagonal_eq_partition, ← hK.indep_pair_reassoc (S.cone_of_inseparable_residue_comparison hγ le_rfl) (S.cone_of_inseparable_residue_comparison hd le_rfl)
    (hK.smul lam _ (.gen (Or.inr (Or.inl rfl)))), ← S.translate_eq_phase_mul hγ hd le_rfl hE,
    add_tsub_cancel_of_le (DerivationEmbeddingInvariance.valuation_exponent_le_top hγ le), S.scaled_comap_sum lam hE]

theorem profile_coefficient_eq_scaled_difference (hγ : InseparableResidueComparison p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form (S.G γ n j E) (S.co γ lam n E) = j * (lam * prime_profile_value p γ - pri_101 p γ γ) := by
  have h := (S.cone_additive_and_bounded hE).1.add _ (S.cone_of_inseparable_residue_comparison hγ le_rfl) _ (S.rat_linear_map_mem_lie_subalgebra hγ lam) _ (S.cone_of_inseparable_residue_comparison hγ hj)
  rw [S.add_complement_eq_smul hγ le hE, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm, S.pairing_eq_index_mul hγ hj hE,
    S.gram γ γ n j n E hγ hγ hj le_rfl hE, min_eq_left hj] at h
  linear_combination -h

theorem exists_additive_pairing_cone_2 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 fun ω α => E α ω) :
    ∃ ℒ : Set W.M.F, AdditivePairingCone ℒ ∧ (∀ α x, Cone (S.exists_finite_bihomogeneous_relations n (E α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, mem_polar_cone_1 x ∧ bou_100 (fun ω α => E α ω) x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.exists_finite_bihomogeneous_relations n (E α)) x → Cone (S.exists_finite_bihomogeneous_relations n (E α')) x' →
        matrix_family_bilinear_form x x' = 0 := by
  obtain ⟨hu, hi⟩ := joint_iff_marginals_and_independence.1 hE
  obtain ⟨ℒ, h_arg_13434, sub, hN, -⟩ :=
    bounded_polar_family_criterion hi (fun α => (S.cone_additive_and_bounded (hu α)).1) fun α x hx => (S.cone_additive_and_bounded (hu α)).2 x hx
  refine ⟨ℒ, h_arg_13434, fun α x hx => sub α hx, hN, fun α α' x x' e hx hx' => ?_⟩
  have h2 : siegel_uniformization_1 (exi_114 (E α) (E α')) := hE.comp (prime_condition_of_surjective
    ((Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) α).prod (Pi.evalAddMonoidHom _ α'))
    fun y => ⟨Pi.single α y.1 + Pi.single α' y.2, by simp [e, e.symm]⟩)
  have h1 := (S.cone_additive_and_bounded (hu α)).2 x hx
  have h := PrimeAverages.pairing_add_of_indep h2.alg_100 h1.1 h1.2 (box_cone_and_is_closed_of_bounded_parameters _).1.zero
    ((S.cone_additive_and_bounded (hu α')).2 x' hx').2
  rwa [box_zero_eq_top, bilinear_form_zero_left] at h

end DerivationEmbeddingInvariance
end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101
