module

public import P.ScaledSumEqIntervalIntegral_M79838
public import P.SquareCornerBounds_M41576
public import P.DistLeOfRareResidueError_M07926
import P.ExistsUniformTraceBound_M43580
import P.ExistsLipschitzRemainder_M86689
import P.Cone_M58667

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable (p : ℕ) [Fact p.Prime]

abbrev padic_matrix_set_transform : Type := AlgebraicClosure (ZMod p)

def measurable_bounded_on_fundamental_interval (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)

def rea_101 : Measure ℝ := (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity fun μ =>
    ENNReal.ofReal μ⁻¹

def real_place_factor {M : Fin_101.{0} (padic_matrix_set_transform p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : M.F :=
  finite_point_modification p (N.map (exists_intermediate_field_with_indep_generators p)) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) (exists_intermediate_field_with_indep_generators p s)

def lattice_atlas_compatible (i : ℕ) (d : finite_coordinate_space p) : Prop := d.support ⊆ Finset.range i

def etale_chart_condition_1 (i : ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) : Prop := ∀ l < i, φ (Finsupp.single l 1) = 0

def projective_linear_combination_1 (d d' : finite_coordinate_space p) : OnePoint (ZMod p) → finite_coordinate_space p
  | OnePoint.infty => d'
  | (s : ZMod p) => d + s • d'

structure NormalizedActionData (M : Fin_101.{0} (padic_matrix_set_transform p)) where
  M₀ : Fin_101.{0} (padic_matrix_set_transform p)
  mass : M₀.paired_integrals_eq_diagonal = 1
  a : AdmissibleSubobjectAction (residue_linear_subgroup p) M₀
  X : EquivariantVectorCovectorFamily a
  B : FundamentalIntervalMeasure X
  φ : M₀.toint_102.Hom M.toint_102
  eta_100 : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), Fin_101.eta_100 (M := M) (φ.app ι S) = Fin_101.eta_100 S

variable {p} {M M' : Fin_101.{0} (padic_matrix_set_transform p)}

structure ClosedFiberCone (𝒦 : Set M.F) : Prop where
  cone : BoxCone 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z s, (∀ v ∈ N, z v ∈ 𝒦) → real_place_factor p N z s ∈ 𝒦

structure ClosedPairedBoxCone (𝒦 : Set (M.F × M'.F)) : Prop where
  zero : (0, 0) ∈ 𝒦
  smul : ∀ (c : ℝ≥0) x x', (x, x') ∈ 𝒦 → (c • x, c • x') ∈ 𝒦
  box : ∀ x x' y y', (x, x') ∈ 𝒦 → (y, y') ∈ 𝒦 → (x ⊞₂ y, x' ⊞₂ y') ∈ 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z z' s, (∀ v ∈ N, (z v, z' v) ∈ 𝒦) → (real_place_factor p N z s, real_place_factor p N z' s) ∈ 𝒦

set_option linter.unusedVariables false in
theorem nonneg_bilinear_closed_fiber_cone (hM : M.paired_integrals_eq_diagonal = 1) (u : M.F) : ClosedFiberCone {x | 0 ≤ matrix_family_bilinear_form u x} := by
  refine ⟨(nonneg_bilinear_cone_closed u).1, (nonneg_bilinear_cone_closed u).2, fun N z s hz => ?_⟩
  show 0 ≤ matrix_family_bilinear_form u (finite_point_modification p _ _ _)
  rw [matrix_family_pairing_comm]
  refine le_trans (Finset.sum_nonneg fun v wed_100 => ?_) (sum_pairing_le_modified_pairing p _ _ _ u)
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 wed_100
  rw [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective w, matrix_family_pairing_comm]
  exact hz w hw

set_option linter.unusedVariables false in
theorem weighted_matrix_closed_cone (hM : M.paired_integrals_eq_diagonal = 1) {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') :
    ClosedFiberCone {x | Mri_100.weighted_witt_matrix_condition n n' x} := by
  refine ⟨⟨h.weighted_condition_iff_elimination.2 (vanishes_iff_of_homogeneous_elimination n n'),
    fun c _ hx => h.weighted_condition_iff_elimination.2 ((h.weighted_condition_iff_elimination.1 hx).smul c),
    fun _ hx _ hy => h.weighted_condition_iff_elimination.2 (HomogeneousEliminationData.box h (h.weighted_condition_iff_elimination.1 hx) (h.weighted_condition_iff_elimination.1 hy))⟩,
    h.exists_common_compatible_element.closed, fun N z s hz => weighted_condition_finite_modification p _ _ _ h fun v wed_100 => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 wed_100
  simpa only [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective w, Set.mem_setOf_eq] using hz w hw

private theorem measurable_bounded_of_le {γ δ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hδ : Measurable δ)
    (hle : ∀ x, δ x ≤ γ x) :
    measurable_bounded_on_fundamental_interval p δ := by
  obtain ⟨b, hb⟩ := hγ.2
  exact ⟨hδ, b, by rintro _ ⟨x, hx, rfl⟩; exact (hle x).trans (hb ⟨x, hx, rfl⟩)⟩

private theorem exists_lipschitz_remainder {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) :
    ∃ b, ∀ x ∈ Set.Ico (1 : ℝ) p, γ x ≤ b :=
  hγ.2.imp fun _ hb x hx => hb ⟨x, hx, rfl⟩

section h_arg_5907

set_option linter.unusedSectionVars false

theorem measurable_bounded_on_fundamental_interval.const (c : ℝ≥0) : measurable_bounded_on_fundamental_interval p fun _ => c :=
  ⟨measurable_const, c, by rintro _ ⟨x, -, rfl⟩; exact le_rfl⟩

theorem measurable_bounded_on_fundamental_interval.add {γ γ' : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ') : measurable_bounded_on_fundamental_interval p (γ + γ') := by
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := And.intro (exists_lipschitz_remainder h) (exists_lipschitz_remainder h')
  exact ⟨h.1.add h'.1, b + b', by rintro _ ⟨x, hx, rfl⟩; exact add_le_add (hb x hx) (hb' x hx)⟩

theorem measurable_bounded_on_fundamental_interval.mul {γ γ' : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ') : measurable_bounded_on_fundamental_interval p (γ * γ') := by
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := And.intro (exists_lipschitz_remainder h) (exists_lipschitz_remainder h')
  exact ⟨h.1.mul h'.1, b * b', by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul' (hb x hx) (hb' x hx)⟩

theorem measurable_bounded_on_fundamental_interval.smul {γ : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (c : ℝ≥0) : measurable_bounded_on_fundamental_interval p (c • γ) := by
  obtain ⟨b, hb⟩ := exists_lipschitz_remainder h
  exact ⟨h.1.const_smul c, c * b, by
    rintro _ ⟨x, hx, rfl⟩; simpa using mul_le_mul_of_nonneg_left (hb x hx) (zero_le (a := c))⟩

theorem measurable_bounded_on_fundamental_interval.fg_adjoin_and_is_transcendence_basis {γ γ' : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (h' : Measurable γ') : measurable_bounded_on_fundamental_interval p (γ - γ') :=
  measurable_bounded_of_le h (h.1.sub h') fun _ => tsub_le_self

theorem measurable_bounded_on_fundamental_interval.min {γ γ' : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (h' : Measurable γ') : measurable_bounded_on_fundamental_interval p (γ ⊓ γ') :=
  measurable_bounded_of_le h (h.1.inf h') fun _ => inf_le_left

theorem measurable_bounded_on_fundamental_interval.ind_100 {γ : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) {I : Set ℝ} (hI : MeasurableSet I) :
    measurable_bounded_on_fundamental_interval p (I.indicator γ) :=
  measurable_bounded_of_le h (h.1.indicator hI) fun x => Set.indicator_le_self _ _ x

theorem measurable_bounded_on_fundamental_interval.analytic_at_matrix_of : measurable_bounded_on_fundamental_interval p Real.toNNReal := by
  refine ⟨measurable_real_toNNReal, Real.toNNReal p, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact Real.toNNReal_le_toNNReal hx.2.le

private def measurable_bounded_on_fundamental_interval.galois_weight_of_measurable {γ : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) : galois_weight_type (p := p) := ⟨γ, h⟩

end h_arg_5907

namespace NormalizedActionData

variable (B : NormalizedActionData p M)

open Classical in
def F (γ : ℝ → ℝ≥0) (d : finite_coordinate_space p) : M.F :=
  if h : measurable_bounded_on_fundamental_interval p γ then Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit) ((B.B.frame_vanishing_and_independence ⟨γ, h⟩).F d) else 0

open Classical in
def H (γ : ℝ → ℝ≥0) (φ : CommonFormallyEtaleHypersurfaceChart p) : M.F :=
  if h : measurable_bounded_on_fundamental_interval p γ then Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit) ((B.B.frame_vanishing_and_independence ⟨γ, h⟩).H φ) else 0

def m : Measure ℝ := B.B.m

instance : IsFiniteMeasure B.m := B.B.fin

private theorem normalized_action_eq_map_1 (B : NormalizedActionData p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (d : finite_coordinate_space p) :
    B.F γ d = Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit) ((B.B.frame_vanishing_and_independence hγ.galois_weight_of_measurable).F d) :=
  dif_pos hγ

private theorem normalized_action_eq_map (B : NormalizedActionData p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (φ : CommonFormallyEtaleHypersurfaceChart p) :
    B.H γ φ = Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit) ((B.B.frame_vanishing_and_independence hγ.galois_weight_of_measurable).H φ) :=
  dif_pos hγ

private theorem measurable_bounded_one : measurable_bounded_on_fundamental_interval p (1 : ℝ → ℝ≥0) := (galois_weight_type.const (p := p) 1).2

private theorem frame_independence_add (B : NormalizedActionData p M) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') :
    EquivariantVectorCovectorFamily.ScalarRetractionFamily (B.B.frame_vanishing_and_independence hγ.galois_weight_of_measurable) (B.B.frame_vanishing_and_independence hγ'.galois_weight_of_measurable) (B.B.frame_vanishing_and_independence (hγ.add hγ').galois_weight_of_measurable) :=
  B.B.add _ _ _ fun _ => rfl

private theorem frame_smul_equiv (B : NormalizedActionData p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (c : ℝ≥0) :
    EquivariantVectorCovectorFamily.Eqv (B.B.frame_vanishing_and_independence (hγ.smul c).galois_weight_of_measurable) (c • B.B.frame_vanishing_and_independence ⟨γ, hγ⟩) :=
  B.B.smul c _ _ fun _ => rfl

private theorem span_pair_add_left_1 (d d' : finite_coordinate_space p) :
    Submodule.span (ZMod p) {d + d', d'} = Submodule.span (ZMod p) {d, d'} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro x (rfl | rfl | _)
  · exact add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (by simp)
  · simpa using sub_mem (Submodule.subset_span (by simp) : x + d' ∈ Submodule.span
      (ZMod p) {x + d', d'})
      (Submodule.subset_span (by simp) : d' ∈ Submodule.span (ZMod p) {x + d', d'})
  · exact Submodule.subset_span (by simp)

private theorem linear_independent_pair_add_left {d d' : finite_coordinate_space p}
    (h : LinearIndependent (ZMod p) ![d, d']) : LinearIndependent (ZMod p) ![d + d', d'] :=
  LinearIndependent.pair_iff.2 fun s t hst => by
    have := LinearIndependent.pair_iff.1 h s (s + t) (by rw [← hst]; module)
    exact ⟨this.1, by simpa [this.1] using this.2⟩

private theorem closed_pairing_of_closed_paired_box {M M' : Fin_101.{0} (padic_matrix_set_transform p)} {𝒦 : Set (M.F × M'.F)}
    (h : ClosedPairedBoxCone 𝒦) : ClosedPairingCone p 𝒦 where
  closed := h.closed
  smul c x hx := h.smul c x.1 x.2 hx
  box x hx y hy := h.box x.1 x.2 y.1 y.2 hx hy
  fib z z' s hz := h.fib Finset.univ z z' s fun v _ => hz v

private theorem closed_pairing_cone_fst {M : Fin_101.{0} (padic_matrix_set_transform p)} {𝒦 : Set M.F} (h : ClosedFiberCone 𝒦) :
    ClosedPairingCone p {x : M.F × M.F | x.1 ∈ 𝒦} where
  closed := h.closed.preimage continuous_fst
  smul c x hx := h.cone.smul c x.1 hx
  box x hx y hy := h.cone.box x.1 hx y.1 hy
  fib z _ s hz := h.fib Finset.univ z s fun v _ => hz v

private abbrev constant_frame_interval_measure {M : Fin_101.{0} (padic_matrix_set_transform p)} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {X : EquivariantVectorCovectorFamily a}
    (B : FundamentalIntervalMeasure X) : FundamentalIntervalMeasure (B.frame_vanishing_and_independence (galois_weight_type.const 1)) :=
  { B with one := ⟨rfl, rfl⟩ }

private theorem weighted_matrix_of_vector_alternative (B : NormalizedActionData p M) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ')
    {d v : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hd : φ d ≠ 0) (wed_100 : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) :
    Mri_100.weighted_witt_matrix_condition (B.F γ d) (B.H γ φ) (B.F γ' v) := by
  simp only [NormalizedActionData.F, NormalizedActionData.H, hγ, hγ', dite_true]
  exact (map_weighted_matrix_condition B.φ (B.eta_100 Unit)).2 ((B.B.local_sections_of_radial_contraction hγ'.galois_weight_of_measurable hγ.galois_weight_of_measurable).weighted_condition_of_kernel_or_span hφ hd wed_100 hf)

private theorem weighted_matrix_of_functional_alternative (B : NormalizedActionData p M) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ')
    {d : finite_coordinate_space p} {φ ψ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hd : φ d ≠ 0) (hψ : etale_chart_condition p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) :
    Mri_100.weighted_witt_matrix_condition (B.F γ d) (B.H γ φ) (B.H γ' ψ) := by
  simp only [NormalizedActionData.F, NormalizedActionData.H, hγ, hγ', dite_true]
  exact (map_weighted_matrix_condition B.φ (B.eta_100 Unit)).2 ((B.B.local_sections_of_radial_contraction hγ'.galois_weight_of_measurable hγ.galois_weight_of_measurable).weighted_matrix_of_theta_law hφ hd hψ hf)

theorem measure_compl_ico_eq_zero : B.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := B.B.supp

include B in
theorem weight_integral_eq_double_sum : M.paired_integrals_eq_diagonal = 1 := by
  have h := B.eta_100 Unit ⊤
  rw [int_102.Hom.app_top] at h
  exact h.trans B.mass

theorem valuation_matrix_projection_eq {d} (hd : d ≠ 0) : B.F 1 d = Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit) (B.X.F d) := by
  rw [NormalizedActionData.F, dite_eq_left_of_eq_true (eq_true measurable_bounded_one)]
  exact congrArg _ (B.B.one.F hd)

theorem height_eq_chart_value {φ} (hφ : etale_chart_condition p φ) : B.H 1 φ = Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit) (B.X.H φ) := by
  rw [NormalizedActionData.H, dite_eq_left_of_eq_true (eq_true measurable_bounded_one)]
  exact congrArg _ (B.B.one.H hφ)

variable {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ')

include hγ

theorem invariant_under_nonzero_smul {c : ZMod p} (hc : c ≠ 0) (d) : B.F γ (c • d) = B.F γ d := by
  rw [normalized_action_eq_map_1 B hγ, normalized_action_eq_map_1 B hγ, (B.B.frame_vanishing_and_independence _).map_smul_of_ne_zero c d hc]

theorem map_smul_of_ne_zero (c : ℝ≥0) {d} (hd : d ≠ 0) : B.F (c • γ) d = c • B.F γ d := by
  rw [normalized_action_eq_map_1 B (hγ.smul c), normalized_action_eq_map_1 B hγ, (frame_smul_equiv B hγ c).F hd, ← map_cone_smul]
  rfl

theorem h_smul (c : ℝ≥0) {φ} (hφ : etale_chart_condition p φ) : B.H (c • γ) φ = c • B.H γ φ := by
  rw [normalized_action_eq_map B (hγ.smul c), normalized_action_eq_map B hγ, (frame_smul_equiv B hγ c).H hφ, ← map_cone_smul]
  rfl

theorem adj_100 {d φ} (hφ : etale_chart_condition p φ) (h : φ d ≠ 0) : Mri_100.compatible_ring_filtrations (B.F γ d) (B.H γ φ) := by
  rw [normalized_action_eq_map_1 B hγ, normalized_action_eq_map B hγ, compatible_pair_map_iff]
  exact (B.B.frame_vanishing_and_independence _).compatible_pair_of_eval_ne_zero hφ h

theorem add_independent_shear_invariant {d d'} (h : LinearIndependent (ZMod p) ![d, d']) :
    B.F γ (d + d') ⊞₂ B.F γ d' = B.F γ d ⊞₂ B.F γ d' := by
  rw [normalized_action_eq_map_1 B hγ, normalized_action_eq_map_1 B hγ, normalized_action_eq_map_1 B hγ, ← map_binary_sum, ← map_binary_sum,
    (B.B.frame_vanishing_and_independence _).pair_sum_eq_of_span_eq (linear_independent_pair_add_left h) (span_pair_add_left_1 d d')]

include hγ'

theorem configuration_add_eq_union {d} (hd : d ≠ 0) : B.F (γ + γ') d = B.F γ d ⊞₂ B.F γ' d := by
  rw [normalized_action_eq_map_1 B (hγ.add hγ'), normalized_action_eq_map_1 B hγ, normalized_action_eq_map_1 B hγ', (frame_independence_add B hγ hγ').F hd, map_binary_sum]

theorem chart_measure_add {φ} (hφ : etale_chart_condition p φ) : B.H (γ + γ') φ = B.H γ φ ⊞₂ B.H γ' φ := by
  rw [normalized_action_eq_map B (hγ.add hγ'), normalized_action_eq_map B hγ, normalized_action_eq_map B hγ', (frame_independence_add B hγ hγ').H hφ, map_binary_sum]

theorem bilinear_form_eq_integral_mul {d} (hd : d ≠ 0) : matrix_family_bilinear_form (B.F γ d) (B.F γ' d) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [normalized_action_eq_map_1 B hγ, normalized_action_eq_map_1 B hγ', map_preserves_bilinear_form_1, (B.B.local_sections_of_radial_contraction _ _).bilinear_form_eq_integral_mul hd, B.B.independent_sum_matrix_estimate]; rfl

theorem bilinear_eq_zero_of_linear_independent {d d'} (h : LinearIndependent (ZMod p) ![d, d']) : matrix_family_bilinear_form (B.F γ d) (B.F γ' d') = 0 := by
  rw [normalized_action_eq_map_1 B hγ, normalized_action_eq_map_1 B hγ', map_preserves_bilinear_form_1, (B.B.local_sections_of_radial_contraction _ _).pairing_eq_zero_of_independent h]

theorem theta_pairing_eq_ite {d φ} (hφ : etale_chart_condition p φ) (h : φ d ≠ 0) :
    matrix_family_bilinear_form (B.F γ d) (B.H γ' φ) = -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have hd : d ≠ 0 := by rintro rfl; exact h (map_zero φ)
  rw [normalized_action_eq_map_1 B hγ, normalized_action_eq_map B hγ', map_preserves_bilinear_form_1, (B.B.local_sections_of_radial_contraction _ _).theta_pairing_eq_ite hφ hd, ite_eq_right h, B.B.independent_sum_matrix_estimate]; rfl

theorem pairing_zero_of_chart_vanishes {d φ} (hφ : etale_chart_condition p φ) (hd : d ≠ 0) (h : φ d = 0) :
    matrix_family_bilinear_form (B.F γ d) (B.H γ' φ) = 0 := by
  rw [normalized_action_eq_map_1 B hγ, normalized_action_eq_map B hγ', map_preserves_bilinear_form_1, (B.B.local_sections_of_radial_contraction _ _).theta_pairing_eq_ite hφ hd, ite_eq_left h]

theorem pairing_eq_integral_mul {φ} (hφ : etale_chart_condition p φ) : matrix_family_bilinear_form (B.H γ φ) (B.H γ' φ) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [normalized_action_eq_map B hγ, normalized_action_eq_map B hγ', map_preserves_bilinear_form_1, (B.B.local_sections_of_radial_contraction _ _).pairing_eq_integral_mul hφ, B.B.independent_sum_matrix_estimate]; rfl

theorem bilinear_form_eq_zero_of_independent {φ φ'} (hφ : etale_chart_condition p φ) (hφ' : etale_chart_condition p φ')
    (h : LinearIndependent (ZMod p) ![φ, φ']) :
    matrix_family_bilinear_form (B.H γ φ) (B.H γ' φ') = 0 := by
  rw [normalized_action_eq_map B hγ, normalized_action_eq_map B hγ', map_preserves_bilinear_form_1, (B.B.local_sections_of_radial_contraction _ _).pairing_eq_zero_of_linear_independent hφ hφ' h]

theorem functional_congr (h : γ =ᵐ[B.m] γ') {d} (hd : d ≠ 0) : B.F γ d = B.F γ' d := by
  rw [normalized_action_eq_map_1 B hγ, normalized_action_eq_map_1 B hγ', (B.B.frame_pair_estimate (γ := measurable_bounded_on_fundamental_interval.galois_weight_of_measurable hγ)
      (γ' := measurable_bounded_on_fundamental_interval.galois_weight_of_measurable hγ') h).F hd]

omit hγ hγ'

theorem exists_pairing_cone_of_dual_family {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ → finite_coordinate_space p) (φ : σ → CommonFormallyEtaleHypersurfaceChart p)
    (hφ : ∀ α, etale_chart_condition p (φ α)) (h : ∀ α β, φ α (d β) = if α = β then 1 else 0) :
    ∃ 𝒦 : Set M.F, AdditivePairingCone 𝒦 ∧
      (∀ γ α, measurable_bounded_on_fundamental_interval p γ → B.F γ (d α) ∈ 𝒦 ∧ B.H γ (φ α) ∈ 𝒦) ∧
      ∀ γ α, measurable_bounded_on_fundamental_interval p γ → ∀ x ∈ 𝒦, Mri_100.weighted_witt_matrix_condition (B.F γ (d α)) (B.H γ (φ α)) x := by
  have one : ∀ α, φ α (d α) ≠ 0 := fun α => by simp [h]
  have comm : Mri_100.Pai_100 (J := {γ : ℝ → ℝ≥0 // measurable_bounded_on_fundamental_interval p γ} × σ) (fun j => B.F j.1.1 (d j.2))
      (fun j => B.H j.1.1 (φ j.2)) := by
    refine ⟨fun j => B.adj_100 j.1.2 (hφ j.2) (one j.2), fun i j => ?_⟩
    have wed_100 : d j.2 ≠ 0 := fun h0 => one j.2 (by simp [h0])
    rcases eq_or_ne i.2 j.2 with hij | hij
    · rw [hij]
      exact ⟨weighted_matrix_of_vector_alternative B i.1.2 j.1.2 (hφ _) (one _) wed_100 (.inr ⟨1, (one_smul _ _).symm⟩),
        weighted_matrix_of_functional_alternative B i.1.2 j.1.2 (hφ _) (one _) (hφ _) (.inr ⟨1, (one_smul _ _).symm⟩)⟩
    exact ⟨weighted_matrix_of_vector_alternative B i.1.2 j.1.2 (hφ i.2) (one i.2) wed_100 (.inl (by simp [h, hij])),
      weighted_matrix_of_functional_alternative B i.1.2 j.1.2 (hφ i.2) (one i.2) (hφ j.2) (.inl (by simp [h, Ne.symm hij]))⟩
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := comm.exists_weighted_matrix_pairs
  exact ⟨𝒦, h₁, fun γ α hγ => h₂ (⟨γ, hγ⟩, α), fun γ α hγ => h₃ (⟨γ, hγ⟩, α)⟩

theorem con_100 {𝒦 : Set M.F} (h_loc_5357 : ClosedFiberCone 𝒦) (i : ℕ) (hF : ∀ d, ¬ lattice_atlas_compatible p i d → B.F 1 d ∈ 𝒦)
    (hH : ∀ φ, etale_chart_condition p φ → etale_chart_condition_1 p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) :
    (∀ d, d ≠ 0 → B.F γ d ∈ 𝒦) ∧ ∀ φ, etale_chart_condition p φ → etale_chart_condition_1 p i φ → B.H γ φ ∈ 𝒦 := by
  have hS := ClosedPairingCone.exi_108 (closed_pairing_cone_fst h_loc_5357) B.φ (B.eta_100 Unit) B.φ
    (B.eta_100 Unit)
  have key := ClosedPairingCone.all hS B.mass B.mass (constant_frame_interval_measure B.B) (constant_frame_interval_measure B.B) (i := i)
    (fun φ hφ h_loc_2392 => by have := hH φ hφ h_loc_2392; rwa [normalized_action_eq_map B measurable_bounded_one] at this)
    (fun d hd => by have := hF d hd; rwa [normalized_action_eq_map_1 B measurable_bounded_one] at this) hγ.galois_weight_of_measurable
  exact ⟨fun d hd => normalized_action_eq_map_1 B hγ d ▸ key.1 d hd, fun φ hφ h_loc_2392 => normalized_action_eq_map B hγ φ ▸ key.2 φ hφ h_loc_2392⟩

theorem etale_chart_induction {𝒦 : Set M.F} (h_loc_5357 : ClosedFiberCone 𝒦) (i : ℕ) (d₀ : finite_coordinate_space p) (h₀ : d₀ ≠ 0)
    (hi : lattice_atlas_compatible p i d₀)
    (hF : ∀ (c : ZMod p) (d : finite_coordinate_space p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → B.F 1 (c • d₀ + d) ∈ 𝒦)
    (hH : ∀ φ, etale_chart_condition p φ → etale_chart_condition_1 p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) : B.F γ d₀ ∈ 𝒦 := by
  have hS := ClosedPairingCone.exi_108 (closed_pairing_cone_fst h_loc_5357) B.φ (B.eta_100 Unit) B.φ
    (B.eta_100 Unit)
  rw [normalized_action_eq_map_1 B hγ]
  exact ClosedPairingCone.exists_branched_fibers_and_pullback hS B.mass B.mass (constant_frame_interval_measure B.B) (constant_frame_interval_measure B.B) (i := i)
    (fun φ hφ h_loc_2392 => by have := hH φ hφ h_loc_2392; rwa [normalized_action_eq_map B measurable_bounded_one] at this) h₀ hi
    (fun c d hd hdi => by have := hF c d hd hdi; rwa [normalized_action_eq_map_1 B measurable_bounded_one] at this) hγ.galois_weight_of_measurable

theorem normalized_action_pair_condition (B' : NormalizedActionData p M') {𝒦 : Set (M.F × M'.F)} (h_loc_5357 : ClosedPairedBoxCone 𝒦) (g : residue_linear_subgroup p) (i : ℕ)
    (hF : ∀ d, ¬ lattice_atlas_compatible p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, etale_chart_condition p φ → etale_chart_condition_1 p i φ → (B.H 1 φ, B'.H 1 (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦) {γ}
        (hγ : measurable_bounded_on_fundamental_interval p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, etale_chart_condition p φ → etale_chart_condition_1 p i φ → (B.H γ φ, B'.H γ (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦 := by
  have hS := ClosedPairingCone.arithmeticAction_1 (a := B.a) (b := B'.a)
    (ClosedPairingCone.exi_108 (closed_pairing_of_closed_paired_box h_loc_5357) B.φ (B.eta_100 Unit) B'.φ
      (B'.eta_100 Unit)) 1 g
  have key := ClosedPairingCone.all hS B.mass B'.mass (constant_frame_interval_measure B.B) (constant_frame_interval_measure B'.B)
    (i := i) (fun φ hφ h_loc_2392 => by
      have := hH φ hφ h_loc_2392
      rw [normalized_action_eq_map B measurable_bounded_one, normalized_action_eq_map B' measurable_bounded_one] at this
      show (_, _) ∈ 𝒦
      rwa [AdmissibleSubobjectAction.unit_action_apply, EquivariantVectorCovectorFamily.dual_equivariant _ g φ hφ])
    (fun d hd => by
      have has_matrix_derivative_at_ratio : d ≠ 0 := by rintro rfl; exact hd (by simp)
      have := hF d hd
      rw [normalized_action_eq_map_1 B measurable_bounded_one, normalized_action_eq_map_1 B' measurable_bounded_one] at this
      show (_, _) ∈ 𝒦
      rwa [AdmissibleSubobjectAction.unit_action_apply, EquivariantVectorCovectorFamily.equivariant_on_nonzero _ g d has_matrix_derivative_at_ratio]) hγ.galois_weight_of_measurable
  exact ⟨fun d hd => by
      rw [normalized_action_eq_map_1 B hγ, normalized_action_eq_map_1 B' hγ]; simpa only [Set.mem_setOf_eq, AdmissibleSubobjectAction.unit_action_apply, EquivariantVectorCovectorFamily.equivariant_on_nonzero _ g d hd] using key.1 d hd,
    fun φ hφ h_loc_2392 => by
      rw [normalized_action_eq_map B hγ, normalized_action_eq_map B' hγ]; simpa only [Set.mem_setOf_eq, AdmissibleSubobjectAction.unit_action_apply, EquivariantVectorCovectorFamily.dual_equivariant _ g φ hφ] using key.2 φ hφ h_loc_2392⟩

def independence_condition (y : M.F) : Prop := ∀ d φ, etale_chart_condition p φ → φ d ≠ 0 → Mri_100.weighted_witt_matrix_condition (B.F 1 d) (B.H 1 φ) y

private theorem etale_chart_coordinate_sum {n : ℕ} (hn : n ≠ 0) : etale_chart_condition p (indexed_coordinate_functional p 0 + indexed_coordinate_functional p n) := by
  refine ⟨fun h => ?_, Filter.eventually_atTop.2 ⟨n + 1, fun m hm => ?_⟩⟩
  · have := LinearMap.congr_fun h (e p 0)
    simp [coordinate_functional_apply_basis, hn] at this
  · simp [coordinate_functional_apply_basis, show (0 : ℕ) ≠ m by omega, show n ≠ m by omega]

private theorem pairing_orthogonality_criterion {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {x z : ℕ → X}
    {y : X} {t c : ℝ} (ht : ∀ i, matrix_family_bilinear_form y (x i) = t) (hc : ∀ k, isi_100 (x k) ^ 2 ≤ c)
    (pri_108 : ∀ k w, matrix_family_bilinear_form w (x k) + matrix_family_bilinear_form w (z k) ≤ 0) (ho : ∀ i k, i < k → matrix_family_bilinear_form (x i) (z k) = 0) :
    t ≤ 0 := by
  have hx : ∀ k, matrix_family_bilinear_form (MetricCone.large_parameter_bound_add x k) (x k) ≤ 0 := fun k => by
    have := MetricCone.sum_pairing_le_pairing_sum (z k) x k
    rw [Finset.sum_eq_zero fun i hi => by rw [matrix_family_pairing_comm, ho i k (Finset.mem_range.1 hi)], matrix_family_pairing_comm] at this
    linarith [pri_108 k (MetricCone.large_parameter_bound_add x k)]
  replace hc : ∀ n : ℕ, isi_100 (MetricCone.large_parameter_bound_add x n) ^ 2 ≤ n * c := fun n => by
    induction n with
    | zero => simp [MetricCone.large_parameter_bound_add]
    | succ n ih => rw [MetricCone.large_parameter_bound_add, norm_add_sq_1]; push_cast; linarith [hc n, hx n]
  exact lower_bound_nonpos (C := c) (ξ := y) (fun n => by rw [partial_sum_eq_add_bound, mul_comm]; exact hc n)
    fun i => (ht i).ge.trans_eq (matrix_family_pairing_comm _ _)

private theorem pairing_zero_of_chart_condition (B : NormalizedActionData p M) {y : M.F} (hy : B.independence_condition y) :
    (∀ d : finite_coordinate_space p, d ≠ 0 → matrix_family_bilinear_form y (B.F 1 d) = 0) ∧
      (∀ φ : CommonFormallyEtaleHypersurfaceChart p, etale_chart_condition p φ → matrix_family_bilinear_form y (B.H 1 φ) = 0) := by
  have hsum : ∀ (d : finite_coordinate_space p) (φ : CommonFormallyEtaleHypersurfaceChart p), etale_chart_condition p φ → φ d ≠ 0 →
      matrix_family_bilinear_form y (B.F 1 d) + matrix_family_bilinear_form y (B.H 1 φ) = 0 := fun d φ hφ hd =>
    ((NormalizedActionData.adj_100 B measurable_bounded_one hφ hd).filtration_split_iff y).1 (hy d φ hφ hd)
  set t := matrix_family_bilinear_form y (B.F 1 (e p 0))
  have hF : ∀ n, matrix_family_bilinear_form y (B.F 1 (e p n)) = t := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    linarith [hsum (e p 0) _ (etale_chart_coordinate_sum hn.ne') (by simp [coordinate_functional_apply_basis, hn.ne']),
      hsum (e p n) _ (etale_chart_coordinate_sum hn.ne') (by simp [coordinate_functional_apply_basis, hn.ne])]
  have hH : ∀ n, matrix_family_bilinear_form y (B.H 1 (indexed_coordinate_functional p n)) = -t := fun n => by
    linarith [hsum (e p n) _ (coordinate_functional_condition n) (by simp [coordinate_functional_apply_basis]), hF n]
  have hFH : ∀ i k, i ≠ k → matrix_family_bilinear_form (B.F 1 (e p i)) (B.H 1 (indexed_coordinate_functional p k)) = 0 := fun i k hik =>
    NormalizedActionData.pairing_zero_of_chart_vanishes B measurable_bounded_one measurable_bounded_one (coordinate_functional_condition k) (exponent_ne_zero_1 i)
      (by simp [coordinate_functional_apply_basis, hik.symm])
  have h_loc_12245 : ∀ k, isi_100 (B.F 1 (e p k)) ^ 2 = isi_100 (B.F 1 (e p 0)) ^ 2 := fun k => by
    simp only [← pairing_self_eq_norm_sq, B.bilinear_form_eq_integral_mul measurable_bounded_one measurable_bounded_one (exponent_ne_zero_1 _)]
  have h_le_2403 : ∀ k, isi_100 (B.H 1 (indexed_coordinate_functional p k)) ^ 2 = isi_100 (B.H 1 (indexed_coordinate_functional p 0)) ^ 2 := fun k => by
    simp only [← pairing_self_eq_norm_sq, B.pairing_eq_integral_mul measurable_bounded_one measurable_bounded_one (coordinate_functional_condition _)]
  have h_loc_8599 : ∀ k, Mri_100.compatible_ring_filtrations (B.F 1 (e p k)) (B.H 1 (indexed_coordinate_functional p k)) := fun k =>
    NormalizedActionData.adj_100 B measurable_bounded_one (coordinate_functional_condition k) (by simp [coordinate_functional_apply_basis])
  have htF := pairing_orthogonality_criterion hF (fun k => (h_loc_12245 k).le) (fun k => (h_loc_8599 k).bilinear_le_adjoint_transform)
    fun i k h => hFH i k h.ne
  have h_le_1525 := pairing_orthogonality_criterion (z := fun k => B.F 1 (e p k)) hH (fun k => (h_le_2403 k).le)
    (fun k w => by linarith [(h_loc_8599 k).bilinear_le_adjoint_transform w])
    fun i k h => by rw [matrix_family_pairing_comm]; exact hFH k i h.ne'
  have ht : t = 0 := le_antisymm htF (by linarith)
  refine ⟨fun d hd => ?_, fun φ hφ => ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
    have := hsum d _ (coordinate_functional_condition l) (by simpa [indexed_coordinate_functional] using hl)
    linarith [hH l]
  · obtain ⟨l, hl⟩ := etale_chart_condition.exists_ltwo_coordinate hφ
    linarith [hsum (e p l) φ hφ hl, hF l]

private theorem exists_orthogonal_weighted_pair {n n' y : M.F} (h : Mri_100.compatible_ring_filtrations n n') (hn : 0 ≤ matrix_family_bilinear_form y n)
    (hn' : 0 ≤ matrix_family_bilinear_form y n') : matrix_family_bilinear_form y n = 0 ∧ matrix_family_bilinear_form y n' = 0 ∧ Mri_100.weighted_witt_matrix_condition n n' y := by
  have := h.bilinear_le_adjoint_transform y
  exact ⟨by linarith, by linarith, (h.filtration_split_iff y).2 (by linarith)⟩

theorem independence_condition.frame_vanishing_and_independence {B : NormalizedActionData p M} {y : M.F} (h : B.independence_condition y) {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) :
    (∀ d, d ≠ 0 → matrix_family_bilinear_form y (B.F γ d) = 0) ∧ (∀ φ, etale_chart_condition p φ → matrix_family_bilinear_form y (B.H γ φ) = 0) ∧
      ∀ d φ, etale_chart_condition p φ → φ d ≠ 0 → Mri_100.weighted_witt_matrix_condition (B.F γ d) (B.H γ φ) y := by
  obtain ⟨h_loc_18094, h_loc_9798⟩ := pairing_zero_of_chart_condition B h
  obtain ⟨hF, hH⟩ := NormalizedActionData.con_100 B (nonneg_bilinear_closed_fiber_cone (NormalizedActionData.weight_integral_eq_double_sum B) y) 0
    (fun d hd => (h_loc_18094 d fun h0 => hd (by simp [h0, lattice_atlas_compatible])).ge) (fun φ hφ _ => (h_loc_9798 φ hφ).ge) hγ
  have h_loc_7251 : ∀ (d : finite_coordinate_space p) (φ : CommonFormallyEtaleHypersurfaceChart p), etale_chart_condition p φ → φ d ≠ 0 →
      matrix_family_bilinear_form y (B.F γ d) = 0 ∧ matrix_family_bilinear_form y (B.H γ φ) = 0 ∧ Mri_100.weighted_witt_matrix_condition (B.F γ d) (B.H γ φ) y :=
    fun d φ hφ hd => exists_orthogonal_weighted_pair (NormalizedActionData.adj_100 B hγ hφ hd)
      (hF d fun h0 => hd (by simp [h0])) (hH φ hφ fun l hl => absurd hl (Nat.not_lt_zero l))
  refine ⟨fun d hd => ?_, fun φ hφ => ?_, fun d φ hφ hd => (h_loc_7251 d φ hφ hd).2.2⟩
  · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
    exact (h_loc_7251 d _ (coordinate_functional_condition l) (by simpa [indexed_coordinate_functional] using hl)).1
  · obtain ⟨l, hl⟩ := etale_chart_condition.exists_ltwo_coordinate hφ
    exact (h_loc_7251 _ φ hφ hl).2.1

theorem independence_of_nonneg_pairings {y : M.F} (hF : ∀ d, d ≠ 0 → 0 ≤ matrix_family_bilinear_form y (B.F 1 d))
    (hH : ∀ φ, etale_chart_condition p φ → 0 ≤ matrix_family_bilinear_form y (B.H 1 φ)) :
    B.independence_condition y :=
  fun d φ hφ hd => (exists_orthogonal_weighted_pair (NormalizedActionData.adj_100 B measurable_bounded_one hφ hd)
    (hF d fun h => hd (by simp [h])) (hH φ hφ)).2.2

theorem admissible_locus_structure : ClosedFiberCone {y | B.independence_condition y} := by
  have hK : ∀ (d : finite_coordinate_space p) (φ : CommonFormallyEtaleHypersurfaceChart p) (hφ : etale_chart_condition p φ) (hd : φ d ≠ 0),
      ClosedFiberCone {x | Mri_100.weighted_witt_matrix_condition (B.F 1 d) (B.H 1 φ) x} := fun d φ hφ hd =>
    weighted_matrix_closed_cone (NormalizedActionData.weight_integral_eq_double_sum B) (NormalizedActionData.adj_100 B measurable_bounded_one hφ hd)
  refine ⟨⟨fun d φ hφ hd => (hK d φ hφ hd).cone.zero,
    fun c x hx d φ hφ hd => (hK d φ hφ hd).cone.smul c x (hx d φ hφ hd),
    fun x hx x' hx' d φ hφ hd => (hK d φ hφ hd).cone.box x (hx d φ hφ hd) x' (hx' d φ hφ hd)⟩,
    ?_, fun N z s hz d φ hφ hd => (hK d φ hφ hd).fib N z s fun v wed_100 => hz v wed_100 d φ hφ hd⟩
  simp only [NormalizedActionData.independence_condition, Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun φ => isClosed_iInter fun hφ =>
    isClosed_iInter fun hd => (hK d φ hφ hd).closed

def nonnegative_scale (l : ℝ≥0) : ℝ :=
  isi_100 (real_place_factor p Finset.univ (fun v => l • B.F 1 (projective_linear_combination_1 p (Finsupp.single 0 1) (Finsupp.single 1 1) v))
          OnePoint.infty) ^ 2

private theorem standard_basis_projective_vector (v : OnePoint (ZMod p)) :
    projective_linear_combination_1 p (Finsupp.single 0 1) (Finsupp.single 1 1) v = projective_line_vector_1 v := by
  cases v <;> rfl

private theorem nonnegative_scale_eq (B : NormalizedActionData p M) (l : ℝ≥0) : B.nonnegative_scale l = (l • B.X).exists_aeval_compatible_specialization := by
  have h1 : ∀ v, l • B.F 1 (projective_linear_combination_1 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) =
      Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit) ((l • B.X).F (projective_line_vector_1 v)) := by
    intro v
    rw [standard_basis_projective_vector, B.valuation_matrix_projection_eq (basis_add_smul_ne_zero v)]
    exact (Mri_100.transfer_scale _ _ _ l _).symm
  rw [NormalizedActionData.nonnegative_scale, funext h1, EquivariantVectorCovectorFamily.exists_aeval_compatible_specialization, EquivariantVectorCovectorFamily.equivariant_pairing_2, projective_residue_value_3, real_place_factor, measure_hom_of_singleton_bounds, Fin_101.map_mem_cone_of_maps_generators,
    (Mri_100.pairing_le_and_norm_eq _ _ _ _ 0).2]
  rfl

private theorem norm_sq_eq_measure_univ (B : NormalizedActionData p M) : MetricCone.isi_100 (B.X.f 0) ^ 2 = B.m.real Set.univ := by
  have h := B.B.independent_sum_matrix_estimate (galois_weight_type.const 1) (galois_weight_type.const 1)
  rw [EquivariantVectorCovectorFamily.has_line_deriv_at_pairing, B.B.one.1, MetricCone.pairing_self_eq_norm_sq] at h
  rw [h]
  simp [galois_weight_type.const, NormalizedActionData.m]

theorem quadratic_integral_identity {l : ℝ≥0} (hl : 0 < l) : B.nonnegative_scale l =
    (p + 1) ^ 2 * l ^ 2 / 2 * B.m.real Set.univ +
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [nonnegative_scale_eq, EquivariantVectorCovectorFamily.derivation_lift_identity B.mass, ← EquivariantVectorCovectorFamily.star_size_eq_smul B.mass B.X l OnePoint.infty,
    B.B.constant_distance_sq_eq_integral B.mass l hl]
  have hf : (l • B.X).f 0 = l • B.X.f 0 := rfl
  rw [hf, MetricCone.gauss_valuation_smul, mul_pow, norm_sq_eq_measure_univ]
  simp only [NormalizedActionData.m]; ring

theorem measure_eq_of_scale_le (B' : NormalizedActionData p M') (hm : B.m Set.univ = B'.m Set.univ)
    (h : ∀ l, B.nonnegative_scale l ≤ B'.nonnegative_scale l) :
    B.m = B'.m := by
  refine measure_comparison_of_integrals B.B.supp B'.B.supp hm fun l hl => ?_
  have h_loc_17422 : B.m.real Set.univ = B'.m.real Set.univ := by
    simp only [measureReal_def, hm]
  have := h l
  rw [quadratic_integral_identity B hl, quadratic_integral_identity B' hl, h_loc_17422] at this
  exact (add_le_add_iff_left _).1 this

end NormalizedActionData

end Ari_102.PrimeLocalAnalysis
