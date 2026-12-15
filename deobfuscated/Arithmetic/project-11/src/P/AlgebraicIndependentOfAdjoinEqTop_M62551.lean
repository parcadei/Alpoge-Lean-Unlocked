module

public import P.AdjointRelationOfTraceSqEq_M88747
public import P.SquareCornerBounds_M41576
import P.BoundedRatioOfSubspaceCondition_M65132

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ Δ Θ : Type}

theorem mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average {x : W.M.F} (h : mem_polar_cone_1 x) : x.mul_volume_ball_le_lintegral_of_circle_average = 0 := polar_projection_eq_zero h
theorem mem_polar_cone_of_eventual_residue_model {x : configuration_space prime_measure_index} (h : x.EventualResidueModel) : mem_polar_cone_1 (W.F x) := polar_of_residue_model h
theorem mem_polar_cone_of_local {Z : characteristic_locus → Γ} (h : Loc Z) : mem_polar_cone_1 (witt_lift_matrix_condition W Z) := mem_polar_cone_of_eventual_residue_model (eventual_residue_model_of_local h)
theorem FilteredNilpotentGenerators.preserved_under_nonneg_shift (B : FilteredNilpotentGenerators) : mem_polar_cone_1 (B.top W) ∧ mem_polar_cone_1 (B.exi_106 W) := by
  refine ⟨mem_polar_cone_of_eventual_residue_model ?_, (mem_polar_cone_of_eventual_residue_model ⟨B.I, configuration_space.finite_filtration_of_relation le_top⟩).g B.g⟩
  rw [FilteredNilpotentGenerators.exists_complex_lattice_realization, ← configuration_space.move_map]
  exact configuration_space.EventualResidueModel.move ⟨B.I, configuration_space.filtration_of_evaluation_condition le_rfl⟩ B.g.2
set_option linter.unusedVariables false in
theorem polar_cone_smul_add {x x' : W.M.F} (h : mem_polar_cone_1 x) (h' : mem_polar_cone_1 x') (h'' : mem_polar_cone_1 (x ⊞₂ x'))
    (h0 : ∀ p : W.M.F, admissible_point p → matrix_family_bilinear_form x p = 0 ∧ matrix_family_bilinear_form x' p = 0) (a b : ℝ≥0) : mem_polar_cone_1 (a • x ⊞₂ b • x') := fun p hp => by
  have := h'' p hp
  rw [matrix_family_pairing_comm] at this ⊢
  exact (bilinear_form_combination_eq_zero ((matrix_family_pairing_comm _ _).trans (h0 p hp).1) ((matrix_family_pairing_comm _ _).trans (h0 p hp).2) this a b).le

private theorem elimination_data_of_compatible_pair {a a' x : W.M.F} (h : Mri_100.compatible_ring_filtrations a a') (hx : Mri_100.weighted_witt_matrix_condition a a' x) : HomogeneousEliminationData a a' x :=
  (h.filtration_split_iff x).1 hx
private theorem bilinear_form_add_smul {a a' x p : W.M.F} (h : Mri_100.compatible_ring_filtrations a a') (hx : HomogeneousEliminationData a a' x) (hp : HomogeneousEliminationData a a' p) (c : ℝ≥0) :
    matrix_family_bilinear_form (x ⊞₂ c • a) p = matrix_family_bilinear_form x p + c * matrix_family_bilinear_form a p := by
  rw [matrix_family_pairing_comm, HomogeneousEliminationData.pairing_box_add_of_opposite (compatible_pair_smul_1 h c) (hx.bilinear_rat_smul_left c) (hp.bilinear_rat_smul_left c), matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm p, matrix_family_pairing_comm p]
theorem SquareCornerBounds.preserved_under_nonneg_shift {Ξ h_arg_3910 x y : W.M.F} (h_loc_23822 : Mri_100.compatible_ring_filtrations Ξ h_arg_3910) (hy : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 y) (h : SquareCornerBounds Ξ x y) (hN : mem_polar_cone_1 y)
    (hk : ∀ p : W.M.F, admissible_point p → Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 p ∧ matrix_family_bilinear_form Ξ p = 0) (t : ℝ≥0) : mem_polar_cone_1 (x ⊞₂ t • Ξ) := fun p hp => by
  have filtered_coefficient_height_estimate := elimination_data_of_compatible_pair h_loc_23822 hy
  have local_derivation_defect_le : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (y ⊞₂ t • Ξ) := (h_loc_23822.filtration_split_iff _).2 (HomogeneousEliminationData.box h_loc_23822 filtered_coefficient_height_estimate ((elimination_data_of_sum_eq_zero h_loc_23822).smul t))
  have mab_100 : weighted_pairing Ξ (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) = 0 := by
    have lim := (tendsto_dist_weighted_pairing Ξ x y).comp (tendsto_atTop_mono (fun s => le_add_self (a := s) (b := t)) tendsto_id)
    rw [h] at lim
    refine tendsto_nhds_unique (tendsto_dist_weighted_pairing Ξ _ _) ?_
    simpa only [add_smul_add_smul_same, Function.comp_def] using lim
  have := bilinear_pairing_le_of_weighted (x := x ⊞₂ t • Ξ) h_loc_23822 local_derivation_defect_le (hk p hp).1
  rw [mab_100, zero_mul, add_zero, bilinear_form_add_smul h_loc_23822 filtered_coefficient_height_estimate (elimination_data_of_compatible_pair h_loc_23822 (hk p hp).1), (hk p hp).2, mul_zero,
    add_zero] at this
  exact this.trans (hN p hp)

variable [W.IsDense]
theorem algebraic_independent_of_adjoin_eq_top {I : Finset prime_measure_index} {U : W.M.Sub Unit} (hU : U ∈ configuration_subspaces configuration_space.EventualResidueModel W.F I) {ι : Type} [Fintype ι]
    {S : W.M.Sub ι} (hS : finite_prime_integrability_condition W I S) :
    Fin_101.eta_100 (M := W.M) (S ⊓ int_102.Sub.pow ι U) = Fin_101.eta_100 S * Fin_101.eta_100 U := bounded_ratio_of_subspace_condition hU hS
theorem bilinear_form_eq_zero_of_polar_1 {B : FilteredNilpotentGenerators} {x y : W.M.F} (hN : mem_polar_cone_1 x) (hx : B.power_series_evaluation_condition x) (hy : B.uniform_polynomial_criterion W y) : matrix_family_bilinear_form x y = 0 := by
  rw [← bilinear_form_smul_invariant_1 B.g⁻¹, bilinear_form_eq_zero_of_support (hN.g _) hx hy]
theorem bilinear_eq_zero_of_disjoint_support {I I' : Finset prime_measure_index} (hd : Disjoint I I') {x y : W.M.F} (hN : mem_polar_cone_1 x) (hx : supported_on_variables I x)
    (hy : supported_on_variables I' y) : matrix_family_bilinear_form x y = 0 := bilinear_form_eq_zero_of_support hN hx (hy.exists_common_exceptional_integer hd)
theorem bilinear_form_eq_zero_of_indep {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : mem_polar_cone_1 x) (hx : bou_100 Z x)
    (hy : bou_100 Z' y) : matrix_family_bilinear_form x y = 0 :=
  let ⟨_, hB, hB'⟩ := h.periodic_relation_of_coefficients
  bilinear_form_eq_zero_of_polar_1 hN (hx.on hB) (hy.exists_common_exceptional_integer hB')
omit [W.IsDense] in
private theorem admissible_point.supported_on_of_depends_on {p : W.M.F} (hp : admissible_point p) : supported_on_variables ∅ p := fun g _ _ _ => hp g
private theorem admissible_point.exists_common_exceptional_integer {p : W.M.F} (hp : admissible_point p) (B : FilteredNilpotentGenerators) : B.uniform_polynomial_criterion W p := by
  rw [FilteredNilpotentGenerators.uniform_polynomial_criterion, hp]
  exact hp.supported_on_of_depends_on.exists_common_exceptional_integer (Finset.disjoint_empty_right _)
theorem mem_polar_cone_1.bilinear_form_eq_zero_of_polar {x p : W.M.F} (hN : mem_polar_cone_1 x) (hx : is_admissible_point x) (hp : admissible_point p) : matrix_family_bilinear_form x p = 0 :=
  let ⟨I, hI⟩ := hx
  bilinear_eq_zero_of_disjoint_support (Finset.disjoint_empty_right I) hN hI hp.supported_on_of_depends_on
omit [W.IsDense] in
private theorem cone_nonnegative_ray (x : W.M.F) : BoxCone (Set.range fun c : ℝ≥0 => c • x) where
  zero := ⟨0, MetricCone.nnreal_zero_smul x⟩
  smul := by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩
  box := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (smul_add_smul_same a b x).symm⟩
private theorem orthogonal_dist_sq_add {B : FilteredNilpotentGenerators} {x y y' : W.M.F} (hN : mem_polar_cone_1 x) (hx : B.power_series_evaluation_condition x) (hy : B.uniform_polynomial_criterion W y) (hy' : B.uniform_polynomial_criterion W y')
    (a b : ℝ≥0) : dist (a • x ⊞₂ y) (b • x ⊞₂ y') ^ 2 = dist (a • x) (b • x) ^ 2 + dist y y' ^ 2 ∧
    matrix_family_bilinear_form (a • x ⊞₂ y) (b • x ⊞₂ y') = matrix_family_bilinear_form (a • x) (b • x) + matrix_family_bilinear_form y y' ∧
    (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a • x ⊞₂ b • x) ⊞₂ (y ⊞₂ y') :=
  dist_add_le_on_compact (cone_nonnegative_ray x) B.polynomial_criterion_closed_box_cone.1
    (by rintro _ ⟨c, rfl⟩ z hz; rw [bilinear_form_smul_left, bilinear_form_eq_zero_of_polar_1 hN hx hz, mul_zero]) ⟨a, rfl⟩ ⟨b, rfl⟩ hy hy'
private theorem pairing_add_of_polar {B : FilteredNilpotentGenerators} {x y u : W.M.F} (hN : mem_polar_cone_1 x) (hx : B.power_series_evaluation_condition x) (hy : B.uniform_polynomial_criterion W y) (hu : B.uniform_polynomial_criterion W u) :
    matrix_family_bilinear_form (x ⊞₂ y) u = matrix_family_bilinear_form y u := by simpa using (orthogonal_dist_sq_add hN hx hy hu 1 0).2.1
theorem dist_translate_and_assoc {B : FilteredNilpotentGenerators} {x y y' : W.M.F} (hN : mem_polar_cone_1 x) (hx : B.power_series_evaluation_condition x) (hy : B.uniform_polynomial_criterion W y) (hy' : B.uniform_polynomial_criterion W y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by simpa using (orthogonal_dist_sq_add hN hx hy hy' 1 1).1),
    by simpa using (orthogonal_dist_sq_add hN hx hy hy' 1 0).2.2.symm⟩
theorem indep_dist_and_assoc {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') {x y y' : W.M.F} (hN : mem_polar_cone_1 x) (hx : bou_100 Z x)
    (hy : bou_100 Z' y) (hy' : bou_100 Z' y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  let ⟨_, hB, hB'⟩ := h.periodic_relation_of_coefficients
  dist_translate_and_assoc hN (hx.on hB) (hy.exists_common_exceptional_integer hB') (hy'.exists_common_exceptional_integer hB')
theorem polar_add_1 {B : FilteredNilpotentGenerators} {x y : W.M.F} (hN : mem_polar_cone_1 x) (hx : B.power_series_evaluation_condition x) (hy : B.uniform_polynomial_criterion W y) (hN' : mem_polar_cone_1 y) :
    mem_polar_cone_1 (x ⊞₂ y) := fun p hp => (pairing_add_of_polar hN hx hy (hp.exists_common_exceptional_integer B)).trans_le (hN' p hp)
theorem indep_sum_polar_properties {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : mem_polar_cone_1 x) (hx : bou_100 Z x)
    (hy : bou_100 Z' y) : exi_148 (x ⊞₂ y) = exi_148 y ∧ (mem_polar_cone_1 y → mem_polar_cone_1 (x ⊞₂ y)) :=
  let ⟨B, hB, hB'⟩ := h.periodic_relation_of_coefficients
  ⟨projection_eq_of_pairings_eq isc_100.1 isc_100.2 fun _ hp => pairing_add_of_polar hN (hx.on hB) (hy.exists_common_exceptional_integer hB') (admissible_point.exists_common_exceptional_integer hp B),
    polar_add_1 hN (hx.on hB) (hy.exists_common_exceptional_integer hB')⟩
theorem dist_sum_sq_eq_of_box_cone {B : FilteredNilpotentGenerators} {𝒦 : Set W.M.F} (h_loc_5357 : BoxCone 𝒦) (hN : ∀ x ∈ 𝒦, mem_polar_cone_1 x ∧ B.power_series_evaluation_condition x) {x x' y y' : W.M.F}
    (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : B.uniform_polynomial_criterion W y) (hy' : B.uniform_polynomial_criterion W y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    matrix_family_bilinear_form (x ⊞₂ y) (x' ⊞₂ y') = matrix_family_bilinear_form x x' + matrix_family_bilinear_form y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  dist_add_le_on_compact h_loc_5357 B.polynomial_criterion_closed_box_cone.1 (fun x hx _ hy => bilinear_form_eq_zero_of_polar_1 (hN x hx).1 (hN x hx).2 hy) hx hx' hy hy'
theorem polar_cone_of_indep {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') {x x' y y' : W.M.F} (hN : mem_polar_cone_1 x) (hN' : mem_polar_cone_1 x')
    (h_loc_21775 : mem_polar_cone_1 (x ⊞₂ x')) (hx : bou_100 Z x) (hx' : bou_100 Z x') (hy : bou_100 Z' y) (hy' : bou_100 Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    matrix_family_bilinear_form (x ⊞₂ y) (x' ⊞₂ y') = matrix_family_bilinear_form x x' + matrix_family_bilinear_form y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  obtain ⟨B, hB, hB'⟩ := h.periodic_relation_of_coefficients
  have flat := additive_pairing_cone_pair x x'
  refine dist_sum_sq_eq_of_box_cone (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ ⟨1, 0, by simp⟩ ⟨0, 1, by simp⟩ (hy.exists_common_exceptional_integer hB')
    (hy'.exists_common_exceptional_integer hB')
  rintro _ ⟨a, b, rfl⟩
  exact ⟨polar_cone_smul_add hN hN' h_loc_21775 (fun p hp => ⟨hN.bilinear_form_eq_zero_of_polar (hx.parameter_condition_of_loc h.1) hp, hN'.bilinear_form_eq_zero_of_polar (hx'.parameter_condition_of_loc h.1) hp⟩) a b,
    (box_cone_and_is_closed B).1.box _ ((box_cone_and_is_closed B).1.smul a _ (hx.on hB)) _ ((box_cone_and_is_closed B).1.smul b _ (hx'.on hB))⟩

omit [W.IsDense] in
private theorem exists_disjoint_parameter_support {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α} (h : joint_observable_condition Z) :
    ∃ B : σ → FilteredNilpotentGenerators, ∀ α, (∀ x : W.M.F, bou_100 (Z α) x → (B α).power_series_evaluation_condition x) ∧
      ∀ β ≠ α, ∀ x : W.M.F, bou_100 (Z β) x → ∃ J, Disjoint (B α).I J ∧ supported_on_variables J ((B α).g⁻¹ • x) := by
  obtain ⟨g, I, hI, dep⟩ := h.exists_reindex_disjoint_dependencies
  have on : ∀ α (x : W.M.F), bou_100 (Z α) x → supported_on_variables (I α) (g⁻¹⁻¹ • x) := fun α x hx => by
    rw [inv_inv]; exact (hx.smul g).supported_on_of_depends_on (dep α)
  exact ⟨fun α => ⟨g⁻¹, I α⟩, fun α => ⟨on α, fun β hβ x hx => ⟨I β, hI hβ.symm, on β x hx⟩⟩⟩

private def combine_list {σ : Type} (l : List σ) (u : σ → W.M.F) : W.M.F := (l.map u).foldr (· ⊞₂ ·) 0

omit [W.IsDense] in
private theorem smul_combine_list {σ : Type} (l : List σ) (u : σ → W.M.F) (c : ℝ≥0) :
    c • combine_list l u = combine_list l fun α => c • u α := by
  induction l with
  | nil => exact MetricCone.smul_zero_1 c
  | cons a l ih => exact (smul_metric_cone_box c (u a) (combine_list l u)).trans (congrArg _ ih)

omit [W.IsDense] in
private theorem combine_list_mem {σ : Type} {𝒦 : Set W.M.F} (h : BoxCone 𝒦) {l : List σ} {u : σ → W.M.F}
    (hu : ∀ α ∈ l, u α ∈ 𝒦) : combine_list l u ∈ 𝒦 := by
  induction l with
  | nil => exact h.zero
  | cons a l ih => exact h.box _ (hu a List.mem_cons_self) _ (ih fun α hα => hu α (List.mem_cons_of_mem a hα))

omit [W.IsDense] in
private theorem combine_list_single_support {σ : Type} {l : List σ} (hl : l.Nodup) {u : σ → W.M.F} {a : σ}
    (hu : ∀ β ≠ a, u β = 0) : (a ∈ l → combine_list l u = u a) ∧ (a ∉ l → combine_list l u = 0) := by
  induction l with
  | nil => exact ⟨by simp, fun _ => rfl⟩
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
    have e : combine_list (b :: l) u = u b ⊞₂ combine_list l u := rfl
    rcases eq_or_ne b a with rfl | eva_108
    · exact ⟨fun _ => by rw [e, (ih hl).2 hb, box_zero_eq_top], by simp⟩
    · simpa [e, hu b eva_108, eva_108.symm] using ih hl

private theorem independent_configuration_comparison {σ : Type} {B : σ → FilteredNilpotentGenerators} {𝒦 : σ → Set W.M.F} (h_loc_5357 : ∀ α, BoxCone (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, mem_polar_cone_1 x ∧ (B α).power_series_evaluation_condition x) (off : ∀ α β, β ≠ α → ∀ x ∈ 𝒦 β, (B α).uniform_polynomial_criterion W x)
    {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) {l : List σ} (hl : l.Nodup) :
    mem_polar_cone_1 (combine_list l x) ∧ dist (combine_list l x) (combine_list l x') ^ 2 = (l.map fun α => dist (x α) (x' α) ^ 2).sum ∧
      matrix_family_bilinear_form (combine_list l x) (combine_list l x') = (l.map fun α => matrix_family_bilinear_form (x α) (x' α)).sum ∧
      combine_list l x ⊞₂ combine_list l x' = combine_list l fun α => x α ⊞₂ x' α := by
  induction l with
  | nil => exact ⟨fun p _ => (bilinear_form_zero_left p).le, by simp [combine_list], bilinear_form_zero_left _, box_zero_eq_top _⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨i₁, i₂, i₃, i₄⟩ := ih hl
    have com_108 : ∀ u : σ → W.M.F, (∀ α, u α ∈ 𝒦 α) → (B a).uniform_polynomial_criterion W (combine_list l u) := fun u hu =>
      combine_list_mem (B a).polynomial_criterion_closed_box_cone.1 fun β hβ => off a β (fun e => ha (e ▸ hβ)) _ (hu β)
    obtain ⟨p₁, p₂, p₃⟩ := dist_sum_sq_eq_of_box_cone (h_loc_5357 a) (hN a) (hx a) (hx' a) (com_108 x hx) (com_108 x' hx')
    rw [i₂] at p₁
    rw [i₃] at p₂
    rw [i₄] at p₃
    exact ⟨polar_add_1 (hN a _ (hx a)).1 (hN a _ (hx a)).2 (com_108 x hx) i₁, p₁, p₂, p₃⟩

private theorem polar_cone_family_comparison {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α} (h : joint_observable_condition Z)
    {𝒦 : σ → Set W.M.F} (h_loc_5357 : ∀ α, BoxCone (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, mem_polar_cone_1 x ∧ bou_100 (Z α) x)
    {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) :
    mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum Finset.univ x) ∧ dist (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ x') = ∑ α, matrix_family_bilinear_form (x α) (x' α) ∧
      prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ x' = prime_power_fiber_scaling_finset_sum Finset.univ fun α => x α ⊞₂ x' α := by
  obtain ⟨B, hB⟩ := exists_disjoint_parameter_support (W := W) h
  simp only [← Finset.sum_map_toList]
  exact independent_configuration_comparison h_loc_5357 (fun α y hy => ⟨(hN α y hy).1, (hB α).1 y (hN α y hy).2⟩)
    (fun α β hβ y hy => let ⟨_, hd, blo_104⟩ := (hB α).2 β hβ y (hN β y hy).2; blo_104.exists_common_exceptional_integer hd) hx hx'
    (Finset.nodup_toList _)

private theorem box_cone_of_bounded_parameters {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α} (h : joint_observable_condition Z)
    {𝒦 : σ → Set W.M.F} (h_loc_5357 : ∀ α, BoxCone (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, mem_polar_cone_1 x ∧ bou_100 (Z α) x) :
    BoxCone {y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = prime_power_fiber_scaling_finset_sum Finset.univ x} := by
  have smul : ∀ (c : ℝ≥0) (x : σ → W.M.F), c • prime_power_fiber_scaling_finset_sum Finset.univ x = prime_power_fiber_scaling_finset_sum Finset.univ fun α => c • x α :=
    fun c x => smul_combine_list _ x c
  refine ⟨⟨fun _ => 0, fun α => (h_loc_5357 α).zero, by simpa using smul 0 fun _ => 0⟩, ?_, ?_⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (h_loc_5357 α).smul c _ (hx α), smul c x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (h_loc_5357 α).box _ (hx α) _ (hx' α), (polar_cone_family_comparison h h_loc_5357 hN hx hx').2.2.2⟩

theorem independent_box_cone_estimate {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α} {Z' : characteristic_locus → Δ} (h : joint_observable_condition Z)
    (h' : Indep (fun ω α => Z α ω) Z') {𝒦 : σ → Set W.M.F} (h_loc_5357 : ∀ α, BoxCone (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, mem_polar_cone_1 x ∧ bou_100 (Z α) x) {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α)
    {y y' : W.M.F} (hy : bou_100 Z' y) (hy' : bou_100 Z' y') :
    mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum Finset.univ x) ∧
    dist (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ y) (prime_power_fiber_scaling_finset_sum Finset.univ x' ⊞₂ y') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 + dist y y' ^ 2 ∧
    matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ y) (prime_power_fiber_scaling_finset_sum Finset.univ x' ⊞₂ y') = ∑ α, matrix_family_bilinear_form (x α) (x' α) + matrix_family_bilinear_form y y' ∧
    prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ x' = prime_power_fiber_scaling_finset_sum Finset.univ fun α => x α ⊞₂ x' α := by
  obtain ⟨B, hB, hB'⟩ := h'.periodic_relation_of_coefficients
  obtain ⟨i₁, i₂, i₃, i₄⟩ := polar_cone_family_comparison h h_loc_5357 hN hx hx'
  have on : ∀ z ∈ {y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = prime_power_fiber_scaling_finset_sum Finset.univ x}, mem_polar_cone_1 z ∧ B.power_series_evaluation_condition z := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(polar_cone_family_comparison h h_loc_5357 hN hu hu).1, (box_cone_and_is_closed B).1.prime_power_fiber_scaling_finset_sum fun α _ =>
      ((hN α _ (hu α)).2.mono (Z' := fun ω α => Z α ω) fun _ _ e => congrFun e α).on hB⟩
  obtain ⟨p₁, p₂, -⟩ := dist_sum_sq_eq_of_box_cone (box_cone_of_bounded_parameters h h_loc_5357 hN) on ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩ (hy.exists_common_exceptional_integer hB') (hy'.exists_common_exceptional_integer hB')
  exact ⟨i₁, i₂ ▸ p₁, i₃ ▸ p₂, i₄⟩
theorem exists_pairing_cone_subset_polar {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α} (h : joint_observable_condition Z) {x : σ → W.M.F}
    (hx : ∀ α, mem_polar_cone_1 (x α) ∧ bou_100 (Z α) (x α)) : ∃ 𝒦 : Set W.M.F, AdditivePairingCone 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ y ∈ 𝒦, mem_polar_cone_1 y := by
  classical
  have hN : ∀ α, ∀ y ∈ Set.range fun c : ℝ≥0 => c • x α, mem_polar_cone_1 y ∧ bou_100 (Z α) y := by
    rintro α _ ⟨c, rfl⟩
    exact ⟨(hx α).1.smul c, (box_cone_and_is_closed_of_bounded_parameters (Z α)).1.smul c _ (hx α).2⟩
  have difference_eq_sum_self_pairings := fun α => cone_nonnegative_ray (x α)
  have cone := box_cone_of_bounded_parameters h difference_eq_sum_self_pairings hN
  refine ⟨_, ⟨cone.zero, cone.smul, cone.box, ?_⟩, fun α => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, wed_100, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [(polar_cone_family_comparison h difference_eq_sum_self_pairings hN hu wed_100).2.2.2, (polar_cone_family_comparison h difference_eq_sum_self_pairings hN hw fun α => (difference_eq_sum_self_pairings α).box _ (hu α) _ (wed_100 α)).2.2.1,
      (polar_cone_family_comparison h difference_eq_sum_self_pairings hN hw hu).2.2.1, (polar_cone_family_comparison h difference_eq_sum_self_pairings hN hw wed_100).2.2.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    obtain ⟨a, ha⟩ := hu α
    obtain ⟨b, hb⟩ := wed_100 α
    rw [← ha, ← hb, smul_add_smul_same, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, NNReal.coe_add, add_mul]
  · refine ⟨fun β => if β = α then x β else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs
      exacts [⟨1, one_smul _ _⟩, (difference_eq_sum_self_pairings β).zero]
    · exact (((combine_list_single_support (Finset.nodup_toList _) fun β hβ => ite_eq_right hβ).1 (by simp)).trans
        (ite_eq_left rfl)).symm
  · rintro _ ⟨u, hu, rfl⟩
    exact (polar_cone_family_comparison h difference_eq_sum_self_pairings hN hu hu).1
theorem pair_vanishing_of_compatible {B : FilteredNilpotentGenerators} {a a' y : W.M.F} (h : Mri_100.compatible_ring_filtrations a a') (ha : mem_polar_cone_1 a ∧ B.power_series_evaluation_condition a) (ha' : mem_polar_cone_1 a' ∧ B.power_series_evaluation_condition a')
    (hy : B.uniform_polynomial_criterion W y) : Mri_100.weighted_witt_matrix_condition a a' y ∧ matrix_family_bilinear_form a y = 0 ∧ matrix_family_bilinear_form a' y = 0 := by
  have e := bilinear_form_eq_zero_of_polar_1 ha.1 ha.2 hy
  have e' := bilinear_form_eq_zero_of_polar_1 ha'.1 ha'.2 hy
  exact ⟨(h.filtration_split_iff y).2 (by rw [matrix_family_pairing_comm y, matrix_family_pairing_comm y, e, e', add_zero]), e, e'⟩
theorem exists_common_orthogonal_point {a a' p : W.M.F} (h : Mri_100.compatible_ring_filtrations a a') (ha : mem_polar_cone_1 a ∧ is_admissible_point a) (ha' : mem_polar_cone_1 a' ∧ is_admissible_point a')
    (hp : admissible_point p) : Mri_100.weighted_witt_matrix_condition a a' p ∧ matrix_family_bilinear_form a p = 0 ∧ matrix_family_bilinear_form a' p = 0 := by
  have e := ha.1.bilinear_form_eq_zero_of_polar ha.2 hp
  have e' := ha'.1.bilinear_form_eq_zero_of_polar ha'.2 hp
  exact ⟨(h.filtration_split_iff p).2 (by rw [matrix_family_pairing_comm p, matrix_family_pairing_comm p, e, e', add_zero]), e, e'⟩
theorem polar_cone_add_smul_pair {a a' x : W.M.F} (h : Mri_100.compatible_ring_filtrations a a') (ha : mem_polar_cone_1 a ∧ is_admissible_point a) (ha' : mem_polar_cone_1 a' ∧ is_admissible_point a')
    (hx : mem_polar_cone_1 x) (hk : Mri_100.weighted_witt_matrix_condition a a' x) (c : ℝ≥0) : mem_polar_cone_1 (x ⊞₂ c • a) ∧ mem_polar_cone_1 (x ⊞₂ c • a') := by
  have h' : Mri_100.compatible_ring_filtrations a' a := (binary_sum_comm a' a).trans h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> obtain ⟨k, e, e'⟩ := exists_common_orthogonal_point h ha ha' hp
  · rw [bilinear_form_add_smul h (elimination_data_of_compatible_pair h hk) (elimination_data_of_compatible_pair h k), e, mul_zero, add_zero]
    exact hx p hp
  · rw [bilinear_form_add_smul h' (elimination_data_of_compatible_pair h hk).symm (elimination_data_of_compatible_pair h k).symm, e', mul_zero, add_zero]
    exact hx p hp
theorem power_series_map_of_derivations {B : FilteredNilpotentGenerators} {x definable_exists_of_reindexing : W.M.F} (hx : mem_polar_cone_1 x ∧ B.power_series_evaluation_condition x) (hxc : mem_polar_cone_1 definable_exists_of_reindexing ∧ B.power_series_evaluation_condition definable_exists_of_reindexing) (h : x ⊞₂ definable_exists_of_reindexing = B.top W) :
    Mri_100.compatible_ring_filtrations x (definable_exists_of_reindexing ⊞₂ B.exi_106 W) ∧ mem_polar_cone_1 (definable_exists_of_reindexing ⊞₂ B.exi_106 W) ∧ B.power_series_evaluation_condition (definable_exists_of_reindexing ⊞₂ B.exi_106 W) ∧
    ∀ u, B.power_series_evaluation_condition u → (Mri_100.weighted_witt_matrix_condition x (definable_exists_of_reindexing ⊞₂ B.exi_106 W) u ↔ matrix_family_bilinear_form u (B.top W) ≤ matrix_family_bilinear_form u x + matrix_family_bilinear_form u definable_exists_of_reindexing) := by
  have adj_100 : B.exi_106 W ⊞₂ B.top W = 0 := (binary_sum_comm _ _).trans B.adj_100
  have par : ∀ u : W.M.F, B.power_series_evaluation_condition u → HomogeneousEliminationData (B.exi_106 W) (B.top W) u := fun u hu =>
    (elimination_data_of_compatible_pair B.adj_100 (FilteredNilpotentGenerators.weighted_condition_of_power_series hu)).symm
  have compatible_pair_of_eval_ne_zero : Mri_100.compatible_ring_filtrations x (definable_exists_of_reindexing ⊞₂ B.exi_106 W) := by
    rw [Mri_100.compatible_ring_filtrations, ← HomogeneousEliminationData.indep_pair_reassoc adj_100 (par x hx.2) (par definable_exists_of_reindexing hxc.2), h]
    exact B.adj_100
  refine ⟨compatible_pair_of_eval_ne_zero, ?_, (box_cone_and_is_closed B).1.box _ hxc.2 _ B.power_series_evaluation_conditions.2, fun u hu => ?_⟩
  · simpa using (polar_cone_add_smul_pair B.adj_100 ⟨B.preserved_under_nonneg_shift.1, B.power_series_evaluation_conditions.1.parameter_condition_of_loc⟩ ⟨B.preserved_under_nonneg_shift.2, B.power_series_evaluation_conditions.2.parameter_condition_of_loc⟩ hxc.1
      (FilteredNilpotentGenerators.weighted_condition_of_power_series hxc.2) 1).2
  · have h₁ := pairing_box_add_of_opposite u x definable_exists_of_reindexing
    have h₂ : matrix_family_bilinear_form u (B.exi_106 W) + matrix_family_bilinear_form u (B.top W) = 0 := par u hu
    rw [h] at h₁
    rw [compatible_pair_of_eval_ne_zero.filtration_split_iff, HomogeneousEliminationData.pairing_box_add_of_opposite adj_100 (par definable_exists_of_reindexing hxc.2) (par u hu)]
    constructor <;> intro <;> linarith

theorem mem_polar_cone_of_eq_zero (h : configuration_measure_condition_1 configuration_space.EventualResidueModel W.F) {x : W.M.F} (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) : mem_polar_cone_1 x := fun p hp => by
  have dense : ∀ S : W.M.Sub Unit, S ∈ W.M.SubspaceDivisorData W.arithmetic_bounds_of_common_scale Unit := fun S =>
    NormalizedMeasureAction.IsDense.dense (W := W) Unit ▸ Set.mem_univ S
  have e : p = p.exists_maximal_ideal_of_valuation.represents_ultralimit_scalar_action p.mul_volume_ball_le_lintegral_of_circle_average := by rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.shift_shift_1, neg_add_cancel, Mri_100.scalar_action_zero]
  rw [e, W.fixed_point_component_zero h dense p hp, Mri_100.pairing_translate_right, hx, bilinear_form_zero_right, mul_zero, add_zero]

end Ari_102.PrimeLocalAnalysis
