module

public import P.Core_M98568
import P.MulVolumeBallLeLintegralOfCircleAverag_M97326
import P.SmulFixesTranslatedPoint_M98928
import P.FrameMatrixCongr_M64917

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X]
structure BoxCone (𝒦 : Set X) : Prop where
  zero : (0 : X) ∈ 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦
def large_parameter_bound_add (u : ℕ → X) : ℕ → X
  | 0 => 0
  | i + 1 => large_parameter_bound_add u i ⊞₂ u i
def finite_sequence_average (u : ℕ → X) (N : ℕ) : X := (N : ℝ≥0)⁻¹ • large_parameter_bound_add u N
def prime_power_fiber_scaling_finset_sum {σ : Type} (s : Finset σ) (u : σ → X) : X := (s.toList.map u).foldr (· ⊞₂ ·) 0
def disjoint_average_norm_dist_bounds (u : ℕ → X) (N : ℕ) : X := weighted_barycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u
def norm_kronecker_eq_mul (n n' : X) (α : ℝ) : X := α.toNNReal • n ⊞₂ (-α).toNNReal • n'

private theorem large_parameter_bound_add_eq (u : ℕ → X) (N : ℕ) : large_parameter_bound_add u N = MetricCone.large_parameter_bound_add u N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [large_parameter_bound_add, MetricCone.large_parameter_bound_add, ih]
private theorem finite_average_succ_eq_inductive_mean (u : ℕ → X) (n : ℕ) : finite_sequence_average u (n + 1) = inductive_mean u n := by
  rw [finite_sequence_average, large_parameter_bound_add_eq, inductive_mean_eq_scaled_sum, Nat.cast_succ]

theorem BoxCone.clo_100 {𝒦 : Set X} (h : BoxCone 𝒦) (hc : IsClosed 𝒦) : NonemptyClosedConvexSet 𝒦 :=
  ⟨hc, admissible_of_smul_and_midpoint h.smul h.box, 0, h.zero⟩
theorem BoxCone.exists_seq_lift_with_algebraic_extension {𝒦 : Set X} (h : BoxCone 𝒦) : BoxCone (closure 𝒦) :=
  ⟨subset_closure h.zero,
    fun c _ hx => map_mem_closure (MetricCone.continuous_smul_apply.comp (.prodMk_right c)) hx (h.smul c),
    fun _ hx _ hy => map_mem_closure₂ continuous_pair_add hx hy h.box⟩
theorem nonneg_bilinear_cone_closed (u : X) : BoxCone {x | 0 ≤ matrix_family_bilinear_form u x} ∧ IsClosed {x | 0 ≤ matrix_family_bilinear_form u x} :=
  ⟨⟨(bilinear_form_zero_right u).ge, fun c x hx => (mul_nonneg c.2 hx).trans (matrix_family_bilinear_form_smul_right c u x).ge,
    fun x hx y hy => (add_nonneg hx hy).trans (pairing_box_add_of_opposite u x y)⟩,
    isClosed_le continuous_const (continuous_bilinear_form_1.comp (.prodMk_right u))⟩
theorem closed_cone_projection_spec {𝒦 : Set X} (h : BoxCone 𝒦) (hc : IsClosed 𝒦) (z : X) :
    proj 𝒦 z ∈ 𝒦 ∧ matrix_family_bilinear_form z (proj 𝒦 z) = isi_100 (proj 𝒦 z) ^ 2 ∧ (∀ u ∈ 𝒦, matrix_family_bilinear_form z u ≤ matrix_family_bilinear_form (proj 𝒦 z) u) ∧
    (∀ u ∈ 𝒦, matrix_family_bilinear_form z u - isi_100 u ^ 2 / 2 ≤ isi_100 (proj 𝒦 z) ^ 2 / 2) ∧
    ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ isi_100 (proj 𝒦 z) ^ 2 - (2 * matrix_family_bilinear_form z u - isi_100 u ^ 2) := by
  obtain ⟨self, le⟩ := projection_pairing_bounds (h.clo_100 hc) h.smul z
  have last : ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ isi_100 (proj 𝒦 z) ^ 2 - (2 * matrix_family_bilinear_form z u - isi_100 u ^ 2) := fun u hu => by
    rw [dist_sq_eq_symm_integral, matrix_family_pairing_comm u]
    linarith [le u hu]
  exact ⟨proj_mem (h.clo_100 hc) z, self, le, fun u hu => by linarith [last u hu, sq_nonneg (dist u (proj 𝒦 z))], last⟩
theorem projection_eq_of_pairings_eq {𝒦 : Set X} (h : BoxCone 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, matrix_family_bilinear_form z u = matrix_family_bilinear_form z' u) :
    proj 𝒦 z = proj 𝒦 z' := by
  obtain ⟨mem, self, -, -, mab_100⟩ := closed_cone_projection_spec h hc z
  obtain ⟨mem', self', -, -, valuation_aeval_lt_one_iff_specialize⟩ := closed_cone_projection_spec h hc z'
  have h₁ := mab_100 _ mem'
  have h₂ := valuation_aeval_lt_one_iff_specialize _ mem
  rw [e _ mem', self', dist_comm] at h₁
  rw [← e _ mem, self] at h₂
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))
theorem average_pairing_and_variance (u : ℕ → X) (N : ℕ) :
    (∀ z, (∑ i ∈ Finset.range (N + 1), matrix_family_bilinear_form (u i) z) / (N + 1) ≤ matrix_family_bilinear_form (disjoint_average_norm_dist_bounds u N) z) ∧
    (∑ i ∈ Finset.range (N + 1), dist (disjoint_average_norm_dist_bounds u N) (u i) ^ 2) / (N + 1) =
      (∑ i ∈ Finset.range (N + 1), isi_100 (u i) ^ 2) / (N + 1) - isi_100 (disjoint_average_norm_dist_bounds u N) ^ 2 ∧
    (∀ u' : ℕ → X, dist (disjoint_average_norm_dist_bounds u N) (disjoint_average_norm_dist_bounds u' N) ≤ (∑ i ∈ Finset.range (N + 1), dist (u i) (u' i)) / (N + 1)) ∧
    ∀ 𝒦 : Set X, NonemptyClosedConvexSet 𝒦 → (∀ i ≤ N, u i ∈ 𝒦) → disjoint_average_norm_dist_bounds u N ∈ 𝒦 := by
  have w₀ : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have w₁ : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  have mean : ∀ f : ℕ → ℝ, (∑ i ∈ Finset.range (N + 1), f i) / (N + 1) =
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * f i := fun f => by rw [← Finset.mul_sum]; ring
  obtain ⟨low, self⟩ := weighted_barycenter_pairing _ _ u w₀ w₁
  refine ⟨fun z => mean _ ▸ low z, ?_, fun u' => mean _ ▸ dist_weighted_barycenter_le _ _ _ w₀ w₁ u',
    fun 𝒦 hK hu => weighted_barycenter_mem _ _ _ w₀ w₁ hK fun i hi => hu i (by simpa [Nat.lt_succ_iff] using hi)⟩
  have expand : ∀ i, 1 / (N + 1 : ℝ) * dist (disjoint_average_norm_dist_bounds u N) (u i) ^ 2 = 1 / (N + 1 : ℝ) * isi_100 (disjoint_average_norm_dist_bounds u N) ^ 2 +
      1 / (N + 1 : ℝ) * isi_100 (u i) ^ 2 - 2 * (1 / (N + 1 : ℝ) * matrix_family_bilinear_form (u i) (disjoint_average_norm_dist_bounds u N)) := fun i => by
    rw [dist_sq_eq_symm_integral, matrix_family_pairing_comm]; ring
  rw [mean, mean, Finset.sum_congr rfl fun i _ => expand i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, w₁, ← Finset.mul_sum _ _ 2]
  change _ = isi_100 (disjoint_average_norm_dist_bounds u N) ^ 2 at self
  change 1 * _ + _ - 2 * (∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * matrix_family_bilinear_form (u i) (weighted_barycenter _ _ u)) = _
  rw [self]; ring
theorem sum_pairing_le_pairing_sum (z : X) (u : ℕ → X) (N : ℕ) : ∑ i ∈ Finset.range N, matrix_family_bilinear_form z (u i) ≤ matrix_family_bilinear_form z (large_parameter_bound_add u N) :=
  large_parameter_bound_add_eq u N ▸ MetricCone.sum_pairing_le_pairing_sum z u N
theorem sum_bilinear_form_le {σ : Type} (z : X) (s : Finset σ) (u : σ → X) : ∑ i ∈ s, matrix_family_bilinear_form z (u i) ≤ matrix_family_bilinear_form z (prime_power_fiber_scaling_finset_sum s u) := by
  rw [← Finset.sum_map_toList, prime_power_fiber_scaling_finset_sum]
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using (add_le_add_right ih _).trans (pairing_box_add_of_opposite z _ _)
theorem dist_average_le (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
    dist (finite_sequence_average u N) (finite_sequence_average u' N) ≤ δ := by
  cases N with
  | zero => simpa [finite_sequence_average, large_parameter_bound_add] using h0
  | succ n =>
    rw [finite_average_succ_eq_inductive_mean, finite_average_succ_eq_inductive_mean]
    exact dist_inductive_mean_le n fun i hi => h i (Nat.lt_succ_of_le hi)
theorem BoxCone.prime_power_fiber_scaling_finset_sum {𝒦 : Set X} (h : BoxCone 𝒦) {σ : Type} {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum s u ∈ 𝒦 := FiniteSetMeasure.fold_box_mem h.zero h.box fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)
theorem dist_finset_sum_le_sum_dist_1 {σ : Type} (s : Finset σ) (u u' : σ → X) :
    dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  rw [← Finset.sum_map_toList, prime_power_fiber_scaling_finset_sum, prime_power_fiber_scaling_finset_sum]
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using (dist_translate_scaled_sum _ _ _ _).trans (add_le_add_right ih _)
theorem uniformized_polar_family_bound {𝒦 : Set X} (h : AdditivePairingCone 𝒦) {σ : Type} [DecidableEq σ] {s : Finset σ} {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : prime_power_fiber_scaling_finset_sum (insert a s) u = u a ⊞₂ prime_power_fiber_scaling_finset_sum s u :=
  FiniteSetMeasure.permutation_invariant_fold h ((Finset.toList_insert ha).map u) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)
theorem exists_rescaled_parameter_bounds {h_arg_13431 h_arg_14634 h_arg_10305 : Set X} (h₀ : BoxCone h_arg_13431) (c₀ : IsClosed h_arg_13431) (h₁ : BoxCone h_arg_14634) (c₁ : IsClosed h_arg_14634)
    (h₂ : BoxCone h_arg_10305) (c₂ : IsClosed h_arg_10305) (h : ∀ y ∈ h_arg_10305, proj h_arg_14634 y ∈ h_arg_13431) (u : X) :
    isi_100 (proj h_arg_14634 u) ^ 2 + isi_100 (proj h_arg_10305 u) ^ 2 ≤ isi_100 u ^ 2 + isi_100 (proj h_arg_13431 u) ^ 2 := by
  have four := dist_proj_sq_le_1 (h₁.clo_100 c₁) u (proj h_arg_10305 u)
  have mab_100 := pow_le_pow_left₀ dist_nonneg (dist_proj_le (h₀.clo_100 c₀) u (h _ (proj_mem (h₂.clo_100 c₂) u))) 2
  rw [FiniteSetMeasure.projection_residual_norm_sq (h₁.clo_100 c₁) h₁.smul, FiniteSetMeasure.projection_residual_norm_sq (h₂.clo_100 c₂) h₂.smul] at four
  rw [FiniteSetMeasure.projection_residual_norm_sq (h₀.clo_100 c₀) h₀.smul] at mab_100
  linarith
end Cone

section G
variable {X : Type} [MulAction residue_coordinate_space X] {Γ Δ Θ : Type}
def bou_100 (Z : characteristic_locus → Γ) (y : X) : Prop := ∀ g : residue_coordinate_space, prime_power_lift_condition_reindex g Z = Z → g • y = y
def admissible_point (y : X) : Prop := ∀ g : residue_coordinate_space, g • y = y
def supported_on_variables (I : Finset prime_measure_index) (y : X) : Prop :=
  ∀ (g : residue_coordinate_space) (I' : Finset prime_measure_index), Renaming g.1 I' → Disjoint I I' → g • y = y
def FilteredNilpotentGenerators.power_series_evaluation_condition (B : FilteredNilpotentGenerators) (y : X) : Prop := supported_on_variables B.I (B.g⁻¹ • y)
def is_admissible_point (y : X) : Prop := ∃ I, supported_on_variables I y
def admissible_parameter (y : X) : Prop := ∃ I, bou_100 (fin_110 I) y
def Eqv [Fintype Γ] (x : (characteristic_locus → Γ) → X) : Prop := ∀ (g : residue_coordinate_space) (E : characteristic_locus → Γ), siegel_uniformization_1 E → g • x E = x (prime_power_lift_condition_reindex g E)
open Classical in
def transport_along_observable (E₀ : characteristic_locus → Γ) (y : X) (E : characteristic_locus → Γ) : X := if h : ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g E₀ = E then h.choose • y else y

private theorem affine_ratio_cover_compatibility (B : FilteredNilpotentGenerators) (y : X) : B.power_series_evaluation_condition y ↔ ∀ g : residue_coordinate_space, FiniteSetMeasure.relation_at_residue B.exists_complex_lattice_realization B.local_orbit_comparison g → g • y = y := by
  constructor
  · intro h g hg
    obtain ⟨I', hI', hd⟩ := FiniteSetMeasure.disjoint_renaming_iff.1 ((FiniteSetMeasure.move_iff_conjugate B.g g).1 hg)
    simpa using FiniteSetMeasure.smul_fixes_translated_point (h _ I' hI' hd)
  · intro h g I' hg hd
    refine FiniteSetMeasure.smul_fixes_translated_point (h _ ((FiniteSetMeasure.move_iff_conjugate B.g _).2 (FiniteSetMeasure.disjoint_renaming_iff.2 ⟨I', ?_, hd⟩)))
    simpa [mul_assoc] using hg

theorem bou_100.mono {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {y : X} (h : bou_100 Z y) (int_109 : observable_relation Z Z') : bou_100 Z' y :=
  fun g hg => h g (FiniteSetMeasure.reindex_fixed_of_fixed int_109 hg)
theorem bou_100.smul {Z : characteristic_locus → Γ} {y : X} (h : bou_100 Z y) (g : residue_coordinate_space) : bou_100 (prime_power_lift_condition_reindex g Z) (g • y) :=
  fun k hk => FiniteSetMeasure.smul_fixes_translated_point (h _ (by rw [FiniteSetMeasure.reindex_mul, FiniteSetMeasure.reindex_mul, hk, FiniteSetMeasure.reindex_inv_reindex_1]))
theorem admissible_point.exists_base_coordinates_of_galois_stable_line {y : X} (h : admissible_point y) (Z : characteristic_locus → Γ) : bou_100 Z y := fun g _ => h g
theorem bou_100.parameter_condition_of_local {Z : characteristic_locus → Γ} {y : X} (h : bou_100 Z y) (int_109 : Loc Z) : admissible_parameter y :=
  int_109.imp fun _ hI => h.mono (FiniteSetMeasure.trace_bound_observable_of_projection hI)
theorem bou_100.supported_on_of_depends_on {Z : characteristic_locus → Γ} {y : X} (h : bou_100 Z y) {I : Finset prime_measure_index} (int_109 : DependsOn Z (I : Set prime_measure_index)) :
    supported_on_variables I y := fun g _ hg hd => h g (Renaming.reindex_eq_self_of_depends_on hg hd.symm int_109)
theorem bou_100.on {Z : characteristic_locus → Γ} {y : X} (h : bou_100 Z y) {B : FilteredNilpotentGenerators} (int_109 : B.filtered_generator_condition_1 Z) : B.power_series_evaluation_condition y :=
  (affine_ratio_cover_compatibility B y).2 fun g hg => h g (reindex_eq_self_iff_mem_stabilizer.2 fun ω => int_109 (hg.1 ω))
theorem supported_on_variables.mono {I J : Finset prime_measure_index} {y : X} (h : supported_on_variables I y) (blo_104 : I ⊆ J) : supported_on_variables J y :=
  fun g I' hg hd => h g I' hg (hd.mono_left blo_104)
theorem supported_on_variables.exists_coordinate_basis_extension {I I₁ I₂ : Finset prime_measure_index} {y : X} (h : supported_on_variables (I ∪ I₁) y) {g : residue_coordinate_space} (hg : residue_index_sets_compatible g I₁ I₂)
    (hd : Disjoint I (I₁ ∪ I₂)) : supported_on_variables (I ∪ I₂) (g • y) := fun k I' hk hI' => by
  obtain ⟨I'', hk', h₁, h₂⟩ := FiniteSetMeasure.exists_conjugate_renaming hg hk
  rw [Finset.disjoint_union_left] at hI'
  exact FiniteSetMeasure.smul_fixes_translated_point (h _ I'' hk' (Finset.disjoint_union_left.2 ⟨h₂ I hd hI'.1, (h₁ hI'.2.symm).symm⟩))
theorem supported_on_variables.renaming {I : Finset prime_measure_index} {y : X} (h : supported_on_variables I y) {g : residue_coordinate_space} (hg : Renaming g.1 I) :
    supported_on_variables I (g • y) := fun k I' hk hd => by
  rw [← mul_smul, ← FiniteSetMeasure.disjoint_renamings_commute hg hk hd, mul_smul, h k I' hk hd]
theorem FilteredNilpotentGenerators.power_series_evaluation_condition.parameter_condition_of_loc {B : FilteredNilpotentGenerators} {y : X} (h : B.power_series_evaluation_condition y) : is_admissible_point y := by
  obtain ⟨J, blo_104⟩ := B.g.2
  have := (supported_on_variables.mono h (Finset.subset_union_left (s₂ := J))).renaming (blo_104.mono Finset.subset_union_right)
  exact ⟨_, smul_inv_smul B.g y ▸ this⟩
theorem bou_100.parameter_condition_of_loc {Z : characteristic_locus → Γ} {y : X} (h : bou_100 Z y) (int_109 : Loc Z) : is_admissible_point y := int_109.imp fun _ hI => h.supported_on_of_depends_on hI
theorem FilteredNilpotentGenerators.relation_congr {B B' : FilteredNilpotentGenerators} (h : B.exists_complex_lattice_realization = B'.exists_complex_lattice_realization) (h' : B.local_orbit_comparison = B'.local_orbit_comparison) (y : X) : B.power_series_evaluation_condition y ↔ B'.power_series_evaluation_condition y := by
  rw [affine_ratio_cover_compatibility, affine_ratio_cover_compatibility, h, h']
theorem Eqv.exists_base_coordinates_of_galois_stable_line [Fintype Γ] {x : (characteristic_locus → Γ) → X} (h : Eqv x) {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) : bou_100 E (x E) :=
  fun g hg => by rw [h g E hE, hg]
theorem Eqv.comp [Fintype Γ] [Fintype Δ] {x : (characteristic_locus → Δ) → X} (h : Eqv x) {f : Γ → Δ} (hf : padic_coefficient_condition f) :
    Eqv fun E : characteristic_locus → Γ => x (f ∘ E) := fun g E hE => h g (f ∘ E) (hE.comp hf)
theorem residue_reindex_eq_smul {E₀ : characteristic_locus → Γ} {y : X} (h : bou_100 E₀ y) (g : residue_coordinate_space) : transport_along_observable E₀ y (prime_power_lift_condition_reindex g E₀) = g • y := by
  have ex : ∃ k : residue_coordinate_space, prime_power_lift_condition_reindex k E₀ = prime_power_lift_condition_reindex g E₀ := ⟨g, rfl⟩
  have keep : prime_power_lift_condition_reindex (g⁻¹ * ex.choose) E₀ = E₀ := by rw [FiniteSetMeasure.reindex_mul, ex.choose_spec, FiniteSetMeasure.reindex_inv_reindex_1]
  rw [transport_along_observable, dite_eq_left ex, ← mul_inv_cancel_left g ex.choose, mul_smul, h _ keep]
theorem equivariant_extension_spec [Fintype Γ] {E₀ : characteristic_locus → Γ} {y : X} (h₀ : siegel_uniformization_1 E₀) (h : bou_100 E₀ y) :
    Eqv (transport_along_observable E₀ y) ∧ transport_along_observable E₀ y E₀ = y := by
  refine ⟨fun g E hE => ?_, (residue_reindex_eq_smul h 1).trans (one_smul _ y)⟩
  obtain ⟨k, rfl⟩ := conj' h₀.1 hE.1 fun c => (h₀.2 c).trans (hE.2 c).symm
  rw [← FiniteSetMeasure.reindex_mul, residue_reindex_eq_smul h, residue_reindex_eq_smul h, mul_smul]

variable [MetricSpace X] [MetricCone X] [Had_100 X]
def filtration_level_condition_bounded_filtration_map (Z : characteristic_locus → Γ) (u : X) : X := proj {y | bou_100 Z y} u
def exi_148 (u : X) : X := proj {y | admissible_point y} u
def prime_block_transform (I : Finset prime_measure_index) (u : X) : X := proj {y | supported_on_variables I y} u
def mem_polar_cone_1 (x : X) : Prop := ∀ p : X, admissible_point p → matrix_family_bilinear_form x p ≤ 0

variable [IsIsometricSMul residue_coordinate_space X] [SMulCommClass residue_coordinate_space ℝ≥0 X]
theorem pri_109 (g : residue_coordinate_space) : g • (0 : X) = 0 := by
  rw [← MetricCone.nnreal_zero_smul (0 : X), smul_comm, MetricCone.nnreal_zero_smul, MetricCone.nnreal_zero_smul]
theorem smul_box_add (g : residue_coordinate_space) (x y : X) : g • (x ⊞₂ y) = g • x ⊞₂ g • y :=
  map_cone_add_of_dist_eq (isometry_smul X g).lipschitzWith (fun a x => smul_comm g a x) (dist_smul g x y)
theorem bilinear_form_smul_invariant_1 (g : residue_coordinate_space) (x y : X) : matrix_family_bilinear_form (g • x) (g • y) = matrix_family_bilinear_form x y :=
  pairing_preserved (isometry_smul X g) (pri_109 g) x y
theorem smul_finset_sum_character_1 (g : residue_coordinate_space) {σ : Type} (s : Finset σ) (u : σ → X) : g • prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s fun i => g • u i := by
  rw [prime_power_fiber_scaling_finset_sum, prime_power_fiber_scaling_finset_sum]
  induction s.toList with
  | nil => exact pri_109 g
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, smul_box_add, ih]
theorem smul_proj_eq_proj_image (g : residue_coordinate_space) {𝒦 : Set X} (h : NonemptyClosedConvexSet 𝒦) (u : X) : g • proj 𝒦 u = proj ((g • ·) '' 𝒦) (g • u) :=
  isometry_proj (isometry_smul X g) h u
theorem fixed_points_box_cone_is_closed (S : Set residue_coordinate_space) : BoxCone {y : X | ∀ g ∈ S, g • y = y} ∧ IsClosed {y : X | ∀ g ∈ S, g • y = y} := by
  refine ⟨⟨fun g _ => pri_109 g, fun c x hx g hg => by rw [smul_comm, hx g hg],
    fun x hx y hy g hg => by rw [smul_box_add, hx g hg, hy g hg]⟩, ?_⟩
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_eq (isometry_smul X g).continuous continuous_id
theorem box_cone_and_is_closed_of_bounded_parameters (Z : characteristic_locus → Γ) : BoxCone {y : X | bou_100 Z y} ∧ IsClosed {y : X | bou_100 Z y} := fixed_points_box_cone_is_closed {g | prime_power_lift_condition_reindex g Z = Z}
theorem isc_100 : BoxCone {y : X | admissible_point y} ∧ IsClosed {y : X | admissible_point y} := by
  simpa [admissible_point] using fixed_points_box_cone_is_closed (X := X) Set.univ
theorem supported_box_cone_and_closed (I : Finset prime_measure_index) : BoxCone {y : X | supported_on_variables I y} ∧ IsClosed {y : X | supported_on_variables I y} := by
  have e : {y : X | supported_on_variables I y} = {y | ∀ g ∈ {g : residue_coordinate_space | ∃ I', Renaming g.1 I' ∧ Disjoint I I'}, g • y = y} :=
    Set.ext fun y => ⟨fun h g ⟨I', hg, hd⟩ => h g I' hg hd, fun h g I' hg hd => h g ⟨I', hg, hd⟩⟩
  exact e ▸ fixed_points_box_cone_is_closed _
theorem box_cone_and_is_closed (B : FilteredNilpotentGenerators) : BoxCone {y : X | B.power_series_evaluation_condition y} ∧ IsClosed {y : X | B.power_series_evaluation_condition y} := by
  simp only [affine_ratio_cover_compatibility]
  exact fixed_points_box_cone_is_closed {g | FiniteSetMeasure.relation_at_residue B.exists_complex_lattice_realization B.local_orbit_comparison g}
private theorem fixed_points_subgroup_nonempty_closed_convex (Z : characteristic_locus → Γ) : NonemptyClosedConvexSet {y : X | bou_100 Z y} := (box_cone_and_is_closed_of_bounded_parameters Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2
private theorem range_eq_supported_vectors (I : Finset prime_measure_index) : NonemptyClosedConvexSet {y : X | supported_on_variables I y} :=
  (supported_box_cone_and_closed I).1.clo_100 (supported_box_cone_and_closed I).2
private theorem invariant_smul (g : residue_coordinate_space) (x : X) : isi_100 (g • x) = isi_100 x := by rw [isi_100, isi_100, ← dist_smul g x 0, pri_109]
private theorem smul_proj_eq_proj_smul {g : residue_coordinate_space} {𝒦 : Set X} (h : NonemptyClosedConvexSet 𝒦) (hg : ∀ y ∈ 𝒦, g • y ∈ 𝒦)
    (hg' : ∀ y ∈ 𝒦, g⁻¹ • y ∈ 𝒦) (u : X) : g • proj 𝒦 u = proj 𝒦 (g • u) := by
  refine (smul_proj_eq_proj_image g h u).trans (congrArg (proj · (g • u)) (Set.ext fun y => ⟨?_, fun hy => ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    exact hg x hx
  · exact ⟨_, hg' y hy, smul_inv_smul g y⟩
private theorem projection_smul_of_fixed {g : residue_coordinate_space} {𝒦 : Set X} (h : NonemptyClosedConvexSet 𝒦) (hg : ∀ y ∈ 𝒦, g • y = y) (u : X) :
    proj 𝒦 (g • u) = proj 𝒦 u := by
  rw [← smul_proj_eq_proj_smul h (fun y hy => (hg y hy).symm ▸ hy)
    (fun y hy => (inv_smul_eq_iff.2 (hg y hy).symm).symm ▸ hy), hg _ (proj_mem h u)]
theorem smul_bounded_filtration_map (g : residue_coordinate_space) (Z : characteristic_locus → Γ) (u : X) : g • filtration_level_condition_bounded_filtration_map Z u = filtration_level_condition_bounded_filtration_map (prime_power_lift_condition_reindex g Z) (g • u) := by
  refine (smul_proj_eq_proj_image g (fixed_points_subgroup_nonempty_closed_convex Z) u).trans (congrArg (proj · (g • u)) (Set.ext fun y => ⟨?_, fun hy => ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    exact bou_100.smul hx g
  · exact ⟨g⁻¹ • y, FiniteSetMeasure.reindex_inv_reindex_1 g Z ▸ bou_100.smul hy g⁻¹, smul_inv_smul g y⟩
theorem kernel_projector_smul (g : residue_coordinate_space) (u : X) : exi_148 (g • u) = exi_148 u ∧ g • exi_148 u = exi_148 u :=
  have cc := (isc_100 (X := X)).1.clo_100 isc_100.2
  ⟨projection_smul_of_fixed cc (fun _ hy => hy g) u, proj_mem cc u g⟩
theorem filtration_map_eq_of_mutual_observability {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : observable_relation Z Z') (h' : observable_relation Z' Z) (u : X) : filtration_level_condition_bounded_filtration_map Z u = filtration_level_condition_bounded_filtration_map Z' u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy => bou_100.mono hy h, fun hy => bou_100.mono hy h'⟩)
theorem bounded_filtration_map_const (c : Γ) (u : X) : filtration_level_condition_bounded_filtration_map (fun _ => c) u = exi_148 u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy g => hy g rfl, fun hy => admissible_point.exists_base_coordinates_of_galois_stable_line hy _⟩)
theorem mem_polar_cone_iff_pairing_eq_zero (x : X) : mem_polar_cone_1 x ↔ exi_148 x = 0 := by
  obtain ⟨mem, self, le, -⟩ := closed_cone_projection_spec (isc_100 (X := X)).1 isc_100.2 x
  refine ⟨fun h => ?_, fun h p hp => by simpa [show proj {y | admissible_point y} x = 0 from h] using le p hp⟩
  exact gauge_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (self ▸ h _ mem) (sq_nonneg _)))
theorem mem_polar_cone_1.g {x : X} (h : mem_polar_cone_1 x) (g : residue_coordinate_space) : mem_polar_cone_1 (g • x) :=
  fun p hp => by rw [← hp g, bilinear_form_smul_invariant_1]; exact h p hp
theorem mem_polar_cone_1.smul {x : X} (h : mem_polar_cone_1 x) (c : ℝ≥0) : mem_polar_cone_1 (c • x) :=
  fun p hp => (bilinear_form_smul_left c x p).trans_le (mul_nonpos_of_nonneg_of_nonpos c.2 (h p hp))
theorem is_closed_polar_cone : IsClosed {x : X | mem_polar_cone_1 x} := by
  simp only [mem_polar_cone_1, Set.ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_le (continuous_bilinear_form_1.comp (.prodMk_left p)) continuous_const

structure DisjointIndexBlocks (I I₁ : Finset prime_measure_index) (σ : ℕ → residue_coordinate_space) (J : ℕ → Finset prime_measure_index) : Prop where
  disjoint_left_1 : Disjoint I I₁
  exists_coordinate_basis_extension : ∀ i, residue_index_sets_compatible (σ i) I₁ (J i)
  scaled_box_comparison : ∀ i, Disjoint (J i) (I ∪ I₁)
  disjoint_span_image_1 : Pairwise fun i i' => Disjoint (J i) (J i')
theorem exists_flat_measure_of_even_prime_power {I I₁ : Finset prime_measure_index} (h : Disjoint I I₁) (I₀ : Finset prime_measure_index) :
    ∃ σ J, DisjointIndexBlocks I I₁ σ J ∧ ∀ i, Disjoint (J i) I₀ := by
  obtain ⟨σ, J, exists_coordinate_basis_extension, scaled_box_comparison, disjoint_span_image_1⟩ := FiniteSetMeasure.exists_pairwise_disjoint_renamings I₁ (I ∪ I₀)
  simp only [Finset.disjoint_union_right] at scaled_box_comparison
  exact ⟨σ, J, ⟨h, exists_coordinate_basis_extension, fun i => Finset.disjoint_union_right.2 ⟨(scaled_box_comparison i).2.1, (scaled_box_comparison i).1⟩, disjoint_span_image_1⟩,
    fun i => (scaled_box_comparison i).2.2⟩
private theorem smul_prime_block_transform {g : residue_coordinate_space} {I : Finset prime_measure_index} (hg : Renaming g.1 I) (u : X) :
    g • prime_block_transform I u = prime_block_transform I (g • u) :=
  smul_proj_eq_proj_smul (range_eq_supported_vectors I) (fun _ hy => supported_on_variables.renaming hy hg)
    (fun _ hy => supported_on_variables.renaming (g := g⁻¹) hy hg.exi_104) u
private theorem prime_block_transform_smul {g : residue_coordinate_space} {I I' : Finset prime_measure_index} (hg : Renaming g.1 I') (hd : Disjoint I I') (u : X) :
    prime_block_transform I (g • u) = prime_block_transform I u := projection_smul_of_fixed (range_eq_supported_vectors I) (fun _ hy => hy g I' hg hd) u
private theorem prime_block_transform_union {I I₁ I₂ : Finset prime_measure_index} {u : X} (hu : supported_on_variables (I ∪ I₁) u)
    (h : Disjoint I₁ (I ∪ I₂)) : prime_block_transform (I ∪ I₂) u = prime_block_transform I u := by
  have der_100 : FiniteSetMeasure.stable_under_disjoint_renaming (fun _ I' => Disjoint I I') (I ∪ I₁) :=
    fun _ _ _ _ _ _ _ hB => hB I Finset.subset_union_left
  have set : ∀ J, {y : X | supported_on_variables (I ∪ J) y} = FiniteSetMeasure.action_constraint_set X (fun _ I' => Disjoint I I') (J \ I) := fun J => by
    rw [← Finset.union_sdiff_self_eq_union]
    exact Set.ext fun y => ⟨fun hy g I' h₁ hg h₂ => hy g I' hg (Finset.disjoint_union_left.2 ⟨h₁, h₂.symm⟩),
      fun hy g I' hg hd => hy g I' (hd.mono_left Finset.subset_union_left) hg
        (hd.mono_left Finset.subset_union_right).symm⟩
  have off : Disjoint (I₂ \ I) (I ∪ I₁) := Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint,
    (h.mono_right (Finset.sdiff_subset.trans Finset.subset_union_right)).symm⟩
  have := set ∅
  rw [Finset.union_empty, Finset.empty_sdiff] at this
  rw [prime_block_transform, prime_block_transform, set, this, FiniteSetMeasure.fixed_by_disjoint_renaming pri_109 der_100 hu off]
private theorem DisjointIndexBlocks.exists_uniform_weight_relation {I I₁ σ J} (h : DisjointIndexBlocks I I₁ σ J) {u : X} (hu : supported_on_variables (I ∪ I₁) u) :
    FiniteSetMeasure.quadruple_pair_condition (fun i => σ i • u) (prime_block_transform I u) := fun N i => by
  have scaled_box_comparison := fun j => Finset.disjoint_union_right.1 (h.scaled_box_comparison j)
  have off : ∀ j, Disjoint I (I₁ ∪ J j) := fun j => Finset.disjoint_union_right.2 ⟨h.disjoint_left_1, (scaled_box_comparison j).1.symm⟩
  have support_condition : ∀ j, supported_on_variables (I ∪ J j) (σ j • u) := fun j => hu.exists_coordinate_basis_extension (h.exists_coordinate_basis_extension j) (off j)
  let com_108 := ((Finset.range (N + 1)).erase i).biUnion J
  refine ⟨_, range_eq_supported_vectors (I ∪ com_108), (supported_box_cone_and_closed _).1.smul, fun j hj hji => (support_condition j).mono
    (Finset.union_subset_union le_rfl (Finset.subset_biUnion_of_mem J (by simp [hji, hj]))), ?_⟩
  refine (prime_block_transform_union (support_condition i) (Finset.disjoint_union_right.2 ⟨(scaled_box_comparison i).1, ?_⟩)).trans
    (prime_block_transform_smul (h.exists_coordinate_basis_extension i).renaming.1 (off i) u)
  exact (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => h.disjoint_span_image_1 (Finset.ne_of_mem_erase hj).symm
private theorem average_dist_sq_le {x : ℕ → X} {p : X} {r : ℝ} (h : FiniteSetMeasure.quadruple_pair_condition x p) (hr : ∀ i, isi_100 (x i) ≤ r) {N : ℕ}
    (hN : 0 < N) : dist (finite_sequence_average x N) p ^ 2 ≤ r ^ 2 / N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [finite_average_succ_eq_inductive_mean, Nat.cast_succ]
  exact h.mul_volume_ball_le_lintegral_of_circle_average hr n
theorem prime_block_transform_compatibility {I I₁ : Finset prime_measure_index} (hd : Disjoint I I₁) {Z : characteristic_locus → Γ} {Z₁ : characteristic_locus → Δ}
    (int_109 : DependsOn Z (I : Set prime_measure_index)) (h_loc_16244 : DependsOn Z₁ (I₁ : Set prime_measure_index)) {u : X} (hu : bou_100 (exi_114 Z Z₁) u) :
    prime_block_transform I u = filtration_level_condition_bounded_filtration_map Z u := by
  refine (projection_eq_of_subset (fixed_points_subgroup_nonempty_closed_convex Z) (range_eq_supported_vectors I) (fun _ hy => bou_100.supported_on_of_depends_on hy int_109) fun g hg => ?_).symm
  obtain ⟨J, blo_104⟩ := g.2
  obtain ⟨σ, I₁', scaled_box_comparison, hσ⟩ := exists_disjoint_translate I₁ (I ∪ J)
  simp only [Finset.disjoint_union_right] at scaled_box_comparison
  have off : Disjoint I (I₁ ∪ I₁') := Finset.disjoint_union_right.2 ⟨hd, scaled_box_comparison.2.1.symm⟩
  have exists_full_root_presentation : DependsOn (prime_power_lift_condition_reindex σ Z₁) (I₁' : Set prime_measure_index) := by
    simpa using hσ.depends_on_residue_reindex (Finset.disjoint_empty_left _) (Z := Z₁) (by simpa using h_loc_16244)
  have fixed : g • σ • u = σ • u := hu.smul σ g (by
    rw [FiniteSetMeasure.even_coordinate_pair_identity σ Z, FiniteSetMeasure.even_coordinate_pair_identity g (prime_power_lift_condition_reindex σ Z), Renaming.reindex_eq_self_of_depends_on hσ.renaming.1 off.symm int_109, hg,
      Renaming.reindex_eq_self_of_depends_on blo_104 scaled_box_comparison.2.2.symm exists_full_root_presentation])
  have support_condition : supported_on_variables (I ∪ I₁') (σ • u) := (hu.supported_on_of_depends_on (FiniteSetMeasure.depends_on_pair_union int_109 h_loc_16244)).exists_coordinate_basis_extension hσ off
  have e : prime_block_transform I u = prime_block_transform (I ∪ J) (σ • u) := by
    rw [prime_block_transform_union support_condition (Finset.disjoint_union_right.2 scaled_box_comparison.2), prime_block_transform_smul hσ.renaming.1 off]
  change g • prime_block_transform I u = prime_block_transform I u
  rw [e, smul_prime_block_transform (blo_104.mono Finset.subset_union_right), fixed]
theorem prime_block_empty {I₁ : Finset prime_measure_index} {u : X} (hu : supported_on_variables I₁ u) : prime_block_transform ∅ u = exi_148 u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy g => g.2.elim fun I hI => hy g I hI (Finset.disjoint_empty_left I),
    fun hy g _ _ _ => hy g⟩)
theorem adjoint_commutator_estimate {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {E : characteristic_locus → Θ} (h : characteristic_locus_compatibility_1 Z Z' E) (hE : observable_relation E Z) {u : X}
    (hu : bou_100 Z' u) : filtration_level_condition_bounded_filtration_map Z u = filtration_level_condition_bounded_filtration_map E u := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨g, I₁, hd, keep, fn⟩ := h.exists_disjoint_reindexing hE hI
  have h_loc_19461 : bou_100 (exi_114 E (fin_110 I₁)) (g • u) := (hu.smul g).mono fn
  have h_loc_18455 : bou_100 (exi_114 Z (fin_110 I₁)) (g • u) :=
    h_loc_19461.mono fun _ _ e => Prod.ext (hE _ _ (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  refine smul_left_cancel g ?_
  rw [smul_bounded_filtration_map, smul_bounded_filtration_map, keep, FiniteSetMeasure.reindex_fixed_of_fixed hE keep, ← prime_block_transform_compatibility hd hI (FiniteSetMeasure.finite_coordinate_projection_depends_on I₁) h_loc_18455,
    prime_block_transform_compatibility hd (FiniteSetMeasure.depends_on_of_relation hE hI) (FiniteSetMeasure.finite_coordinate_projection_depends_on I₁) h_loc_19461]
theorem bounded_filtration_map_projection {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') {u : X} (hu : bou_100 Z' u) : filtration_level_condition_bounded_filtration_map Z u = exi_148 u :=
  (adjoint_commutator_estimate (FiniteSetMeasure.independent_given_unit h) (fun _ _ _ => rfl) hu).trans (bounded_filtration_map_const () u)
theorem renaming_of_reindex_eq {I I₀ : Finset prime_measure_index} (hd : Disjoint I I₀) {Z : characteristic_locus → Γ} (int_109 : DependsOn Z (I : Set prime_measure_index)) {u : X}
    (hu : supported_on_variables I u) :
    proj {y : X | ∀ (g : residue_coordinate_space) (I' : Finset prime_measure_index), prime_power_lift_condition_reindex g Z = Z → Renaming g.1 I' → Disjoint I' I₀ → g • y = y} u =
      filtration_level_condition_bounded_filtration_map Z u := by
  have der_100 : FiniteSetMeasure.stable_under_disjoint_renaming (fun g _ => prime_power_lift_condition_reindex g Z = Z) I := fun σ g S _ _ hσ hS _ hg => by
    have keep := Renaming.reindex_eq_self_of_depends_on hσ hS.symm int_109
    change prime_power_lift_condition_reindex σ⁻¹ (prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex σ Z)) = Z
    rw [keep, show prime_power_lift_condition_reindex g Z = prime_power_lift_condition_reindex σ Z from hg.trans keep.symm, FiniteSetMeasure.reindex_inv_reindex_1]
  refine (FiniteSetMeasure.fixed_by_disjoint_renaming pri_109 der_100 hu hd.symm).trans (congrArg (proj · u) (Set.ext fun y => ?_))
  exact ⟨fun hy g hg => g.2.elim fun I' hI' => hy g I' hg hI' (Finset.disjoint_empty_right I'),
    fun hy g _ hg _ _ => hy g hg⟩
theorem bounded_filtration_map_supported {I : Finset prime_measure_index} {Z : characteristic_locus → Γ} (int_109 : DependsOn Z (I : Set prime_measure_index)) (u : X) :
    supported_on_variables I (filtration_level_condition_bounded_filtration_map Z u) := (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2 u).1.supported_on_of_depends_on int_109
theorem prime_block_error_sq_le {I I₁ σ J} (h : DisjointIndexBlocks I I₁ σ J) {u : X} (hu : supported_on_variables (I ∪ I₁) u) {N : ℕ} (hN : 0 < N) :
    dist (finite_sequence_average (fun i => σ i • u) N) (prime_block_transform I u) ^ 2 ≤ isi_100 u ^ 2 / N :=
  average_dist_sq_le (h.exists_uniform_weight_relation hu) (fun i => (invariant_smul (σ i) u).le) hN
structure ResidueStabilizerSequence (Z : characteristic_locus → Γ) (matrix_pair_compatible_1 : ℕ → characteristic_locus → Δ) (g : ℕ → residue_coordinate_space) : Prop where
  keep : ∀ i, prime_power_lift_condition_reindex (g i) Z = Z
  move : ∀ i, prime_power_lift_condition_reindex (g i) (matrix_pair_compatible_1 0) = matrix_pair_compatible_1 i
  ind : ∀ i, Indep (matrix_pair_compatible_1 i) (exi_114 Z fun ω (l : Fin i) => matrix_pair_compatible_1 l ω)
theorem orbit_average_sq_dist_le {Z : characteristic_locus → Γ} {matrix_pair_compatible_1 : ℕ → characteristic_locus → Δ} {g} (h : ResidueStabilizerSequence Z matrix_pair_compatible_1 g) {u : X} (hu : bou_100 (exi_114 Z (matrix_pair_compatible_1 0)) u) :
    (∀ N : ℕ, 0 < N → dist (finite_sequence_average (fun i => g i • u) N) (filtration_level_condition_bounded_filtration_map Z u) ^ 2 ≤ isi_100 u ^ 2 / N) ∧
    Tendsto (disjoint_average_norm_dist_bounds fun i => g i • u) atTop (𝓝 (filtration_level_condition_bounded_filtration_map Z u)) := by
  have exists_uniform_weight_relation : FiniteSetMeasure.quadruple_pair_condition (fun i => g i • u) (filtration_level_condition_bounded_filtration_map Z u) := fun N i => by
    have fix : ∀ j, bou_100 (exi_114 Z (matrix_pair_compatible_1 j)) (g j • u) := fun j => by
      simpa only [FiniteSetMeasure.even_coordinate_pair_identity, h.keep, h.move] using hu.smul (g j)
    have fn : observable_relation Z (FiniteSetMeasure.omit_coordinate Z matrix_pair_compatible_1 i (N + 1)) := fun _ _ e => congrArg Prod.fst e
    refine ⟨_, fixed_points_subgroup_nonempty_closed_convex (FiniteSetMeasure.omit_coordinate Z matrix_pair_compatible_1 i (N + 1)), (box_cone_and_is_closed_of_bounded_parameters _).1.smul,
      fun j hj hji => (fix j).mono (FiniteSetMeasure.observable_of_ne_omitted (Nat.lt_succ_of_le hj) hji), ?_⟩
    refine (adjoint_commutator_estimate (FiniteSetMeasure.conditional_independence_of_observable (FiniteSetMeasure.indep_residue_coordinate_family h.ind i (N + 1)) fn) fn (fix i)).trans ?_
    exact projection_smul_of_fixed (fixed_points_subgroup_nonempty_closed_convex Z) (fun _ hy => hy _ (h.keep i)) u
  exact ⟨fun N hN => average_dist_sq_le exists_uniform_weight_relation (fun i => (invariant_smul (g i) u).le) hN,
    exists_uniform_weight_relation.tendsto_uniform_barycenter fun i => (invariant_smul (g i) u).le⟩
theorem mean_sq_dist_projection_bound (S : Subgroup residue_coordinate_space) [Fintype S] (u : X) {N : ℕ} (hN : 0 < N) :
    (∑ g : Fin N → S, dist (finite_sequence_average (fun i => if h : i < N then (g ⟨i, h⟩).1 • u else u) N)
      (proj {y : X | ∀ s ∈ S, s • y = y} u) ^ 2) / (Fintype.card S : ℝ) ^ N ≤ isi_100 u ^ 2 / N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have : IsIsometricSMul S X := ⟨fun s => isometry_smul X s.1⟩
  have e : {y : X | ∀ s ∈ S, s • y = y} = MulAction.fixedPoints S X :=
    Set.ext fun y => ⟨fun h s => h s.1 s.2, fun h s hs => h ⟨s, hs⟩⟩
  have cone := fixed_points_box_cone_is_closed (X := X) (S : Set residue_coordinate_space)
  have mab_100 := dist_proj_le (cone.1.clo_100 cone.2) u cone.1.zero
  simp only [finite_average_succ_eq_inductive_mean, e]
  refine (dist_mean_fixed_projection (G := S) u n).trans ?_
  rw [Nat.cast_succ, ← e]
  gcongr
  exact mab_100
theorem dist_projection_filtration_le {Z : characteristic_locus → Γ} (int_109 : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) (I₀ : Finset prime_measure_index) :
    ∃ I ⊇ I₀, ∀ I' ⊇ I, dist (proj {y : X | ∀ g : residue_coordinate_space, prime_power_lift_condition_reindex g Z = Z → Renaming g.1 I' → g • y = y} u) (filtration_level_condition_bounded_filtration_map Z u) ≤ ε := by
  have cc : ∀ I : Finset prime_measure_index, NonemptyClosedConvexSet {y : X | ∀ g : residue_coordinate_space, prime_power_lift_condition_reindex g Z = Z → Renaming g.1 I → g • y = y} := fun I => by
    have cone := fixed_points_box_cone_is_closed (X := X) {g | prime_power_lift_condition_reindex g Z = Z ∧ Renaming g.1 I}
    simpa only [Set.mem_ofPred_eq, and_imp] using cone.1.clo_100 cone.2
  have e : ⋂ I : Finset prime_measure_index, {y : X | ∀ g : residue_coordinate_space, prime_power_lift_condition_reindex g Z = Z → Renaming g.1 I → g • y = y} = {y | bou_100 Z y} :=
    Set.ext fun y => Set.mem_iInter.trans ⟨fun h g hg => g.2.elim fun I hI => h I g hg hI, fun h _ g hg _ => h g hg⟩
  have lim := tendsto_proj_antitone cc (fun _ _ hI _ hy g hg hr => hy g hg (hr.mono hI)) (e ▸ (fixed_points_subgroup_nonempty_closed_convex Z).ne) u
  rw [e] at lim
  obtain ⟨I, hI⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 lim ε hε)
  exact ⟨I ∪ I₀, Finset.subset_union_right, fun I' hI' => (hI I' (Finset.subset_union_left.trans hI')).le⟩
end G

end Ari_102.PrimeLocalAnalysis
