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
def rea_101 : Measure ℝ := (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity fun μ => ENNReal.ofReal μ⁻¹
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
theorem nonneg_bilinear_closed_fiber_cone (hM : M.paired_integrals_eq_diagonal = 1) (u : M.F) : ClosedFiberCone {x | 0 ≤ matrix_family_bilinear_form u x} where
  cone := (nonneg_bilinear_cone_closed u).1
  closed := (nonneg_bilinear_cone_closed u).2
  fib N z s hz := by
    refine le_trans ?_ ((sum_pairing_le_modified_pairing p _ _ _ u).trans_eq (matrix_family_pairing_comm _ _))
    refine Finset.sum_nonneg fun v wed_100 => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 wed_100
    rw [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective, matrix_family_pairing_comm]
    exact hz w hw
set_option linter.unusedVariables false in
theorem weighted_matrix_closed_cone (hM : M.paired_integrals_eq_diagonal = 1) {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') : ClosedFiberCone {x | Mri_100.weighted_witt_matrix_condition n n' x} where
  cone := ⟨(h.filtration_split_iff _).2 (vanishes_iff_of_homogeneous_elimination n n'), fun c x hx => (h.filtration_split_iff _).2 (HomogeneousEliminationData.smul ((h.filtration_split_iff x).1 hx) c),
    fun x hx y hy => (h.filtration_split_iff _).2 (HomogeneousEliminationData.box h ((h.filtration_split_iff x).1 hx) ((h.filtration_split_iff y).1 hy))⟩
  closed := (exists_common_compatible_element h).closed
  fib N z s hz := weighted_condition_finite_modification p _ _ _ h fun v wed_100 => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 wed_100
    rw [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective]
    exact hz w hw
private theorem ClosedFiberCone.exists_level_three_translate {𝒦 : Set M.F} (h : ClosedFiberCone 𝒦) : ClosedPairedBoxCone {x : M.F × M'.F | x.1 ∈ 𝒦} :=
  ⟨h.cone.zero, fun c x _ => h.cone.smul c x, fun _ _ _ _ hx hy => h.cone.box _ hx _ hy,
    h.closed.preimage continuous_fst, fun N z _ s => h.fib N z s⟩
private theorem ClosedPairedBoxCone.closed_pairing_cone_of_box {𝒦 : Set (M.F × M'.F)} (h : ClosedPairedBoxCone 𝒦) : ClosedPairingCone p 𝒦 :=
  ⟨h.closed, fun c x => h.smul c x.1 x.2, fun _ hx _ hy => h.box _ _ _ _ hx hy,
    fun z z' s hz => h.fib Finset.univ z z' s fun v _ => hz v⟩

section h_arg_5907
set_option linter.unusedSectionVars false
theorem measurable_bounded_on_fundamental_interval.const (c : ℝ≥0) : measurable_bounded_on_fundamental_interval p fun _ => c := galois_weight_type.measurable_const_and_bdd_above c
theorem measurable_bounded_on_fundamental_interval.add {γ γ' : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ') : measurable_bounded_on_fundamental_interval p (γ + γ') :=
  galois_weight_type.galois_weight_add_measurable_and_bdd_above ⟨γ, h⟩ ⟨γ', h'⟩
theorem measurable_bounded_on_fundamental_interval.mul {γ γ' : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ') : measurable_bounded_on_fundamental_interval p (γ * γ') := by
  obtain ⟨C, hC⟩ := h.2
  obtain ⟨C', hC'⟩ := h'.2
  refine ⟨h.1.mul h'.1, C * C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact mul_le_mul' (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)
theorem measurable_bounded_on_fundamental_interval.smul {γ : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (c : ℝ≥0) : measurable_bounded_on_fundamental_interval p (c • γ) := galois_weight_type.scale_root_estimate c ⟨γ, h⟩
omit [Fact p.Prime] in
private theorem measurable_bounded_on_fundamental_interval.hei_100 {γ γ' : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (h' : Measurable γ') (le : ∀ μ, γ' μ ≤ γ μ) :
    measurable_bounded_on_fundamental_interval p γ' := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨h', C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (le μ).trans (hC ⟨μ, hμ, rfl⟩)
theorem measurable_bounded_on_fundamental_interval.fg_adjoin_and_is_transcendence_basis {γ γ' : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (h' : Measurable γ') : measurable_bounded_on_fundamental_interval p (γ - γ') :=
  h.hei_100 (h.1.sub h') fun _ => tsub_le_self
theorem measurable_bounded_on_fundamental_interval.min {γ γ' : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (h' : Measurable γ') : measurable_bounded_on_fundamental_interval p (γ ⊓ γ') :=
  h.hei_100 (h.1.inf h') fun _ => inf_le_left
theorem measurable_bounded_on_fundamental_interval.ind_100 {γ : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) {I : Set ℝ} (hI : MeasurableSet I) :
    measurable_bounded_on_fundamental_interval p (I.indicator γ) := h.hei_100 (h.1.indicator hI) (Set.indicator_le_self I γ)
theorem measurable_bounded_on_fundamental_interval.analytic_at_matrix_of : measurable_bounded_on_fundamental_interval p Real.toNNReal := by
  refine ⟨measurable_real_toNNReal, Real.toNNReal p, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_toNNReal hμ.2.le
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
theorem measure_compl_ico_eq_zero : B.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := B.B.supp
include B in
theorem weight_integral_eq_double_sum : M.paired_integrals_eq_diagonal = 1 := by
  rw [← B.mass, Fin_101.paired_integrals_eq_diagonal, Fin_101.paired_integrals_eq_diagonal, ← B.eta_100 Unit ⊤]
  exact congrArg Fin_101.eta_100 (B.φ.app Unit).map_top'.symm
private theorem eq_piecewise_filtration {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) (d) :
    B.F γ d = Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit) ((B.B.frame_vanishing_and_independence hγ.galois_weight_of_measurable).F d) := dite_eq_left hγ
private theorem bounded_weight_decomposition {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) (φ) :
    B.H γ φ = Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit) ((B.B.frame_vanishing_and_independence hγ.galois_weight_of_measurable).H φ) := dite_eq_left hγ
theorem valuation_matrix_projection_eq {d} (hd : d ≠ 0) : B.F 1 d = Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit) (B.X.F d) :=
  (B.eq_piecewise_filtration (measurable_bounded_on_fundamental_interval.const 1) d).trans (congrArg _ (B.B.one.F hd))
theorem height_eq_chart_value {φ} (hφ : etale_chart_condition p φ) : B.H 1 φ = Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit) (B.X.H φ) :=
  (B.bounded_weight_decomposition (measurable_bounded_on_fundamental_interval.const 1) φ).trans (congrArg _ (B.B.one.H hφ))
variable {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ')
include hγ
theorem invariant_under_nonzero_smul {c : ZMod p} (hc : c ≠ 0) (d) : B.F γ (c • d) = B.F γ d := by
  rw [B.eq_piecewise_filtration hγ, B.eq_piecewise_filtration hγ, EquivariantVectorCovectorFamily.map_smul_of_ne_zero _ c d hc]
theorem map_smul_of_ne_zero (c : ℝ≥0) {d} (hd : d ≠ 0) : B.F (c • γ) d = c • B.F γ d := by
  rw [B.eq_piecewise_filtration (hγ.smul c), B.eq_piecewise_filtration hγ, (B.B.smul c hγ.galois_weight_of_measurable (hγ.smul c).galois_weight_of_measurable fun _ => rfl).F hd,
    EquivariantVectorCovectorFamily.smul_family_apply, map_cone_smul]
theorem h_smul (c : ℝ≥0) {φ} (hφ : etale_chart_condition p φ) : B.H (c • γ) φ = c • B.H γ φ := by
  rw [B.bounded_weight_decomposition (hγ.smul c), B.bounded_weight_decomposition hγ, (B.B.smul c hγ.galois_weight_of_measurable (hγ.smul c).galois_weight_of_measurable fun _ => rfl).H hφ,
    EquivariantVectorCovectorFamily.covector_eval_smul, map_cone_smul]
theorem adj_100 {d φ} (hφ : etale_chart_condition p φ) (h : φ d ≠ 0) : Mri_100.compatible_ring_filtrations (B.F γ d) (B.H γ φ) := by
  rw [B.eq_piecewise_filtration hγ, B.bounded_weight_decomposition hγ, compatible_pair_map_iff]
  exact EquivariantVectorCovectorFamily.compatible_pair_of_eval_ne_zero _ hφ h
theorem add_independent_shear_invariant {d d'} (h : LinearIndependent (ZMod p) ![d, d']) :
    B.F γ (d + d') ⊞₂ B.F γ d' = B.F γ d ⊞₂ B.F γ d' := by
  simp only [B.eq_piecewise_filtration hγ, ← map_binary_sum, EquivariantVectorCovectorFamily.add_character_of_linear_independent _ h]
include hγ'
theorem configuration_add_eq_union {d} (hd : d ≠ 0) : B.F (γ + γ') d = B.F γ d ⊞₂ B.F γ' d := by
  rw [B.eq_piecewise_filtration (hγ.add hγ'), B.eq_piecewise_filtration hγ, B.eq_piecewise_filtration hγ', ← map_binary_sum,
    (B.B.add hγ.galois_weight_of_measurable hγ'.galois_weight_of_measurable (hγ.add hγ').galois_weight_of_measurable fun _ => rfl).F hd]
theorem chart_measure_add {φ} (hφ : etale_chart_condition p φ) : B.H (γ + γ') φ = B.H γ φ ⊞₂ B.H γ' φ := by
  rw [B.bounded_weight_decomposition (hγ.add hγ'), B.bounded_weight_decomposition hγ, B.bounded_weight_decomposition hγ', ← map_binary_sum,
    (B.B.add hγ.galois_weight_of_measurable hγ'.galois_weight_of_measurable (hγ.add hγ').galois_weight_of_measurable fun _ => rfl).H hφ]
theorem bilinear_form_eq_integral_mul {d} (hd : d ≠ 0) : matrix_family_bilinear_form (B.F γ d) (B.F γ' d) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [B.eq_piecewise_filtration hγ, B.eq_piecewise_filtration hγ', map_preserves_bilinear_form_1, (B.B.local_sections_of_radial_contraction _ _).bilinear_form_eq_integral_mul hd, B.B.independent_sum_matrix_estimate]
  rfl
theorem bilinear_eq_zero_of_linear_independent {d d'} (h : LinearIndependent (ZMod p) ![d, d']) : matrix_family_bilinear_form (B.F γ d) (B.F γ' d') = 0 := by
  rw [B.eq_piecewise_filtration hγ, B.eq_piecewise_filtration hγ', map_preserves_bilinear_form_1, (B.B.local_sections_of_radial_contraction _ _).pairing_eq_zero_of_independent h]
theorem theta_pairing_eq_ite {d φ} (hφ : etale_chart_condition p φ) (h : φ d ≠ 0) :
    matrix_family_bilinear_form (B.F γ d) (B.H γ' φ) = -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have hd : d ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  rw [B.eq_piecewise_filtration hγ, B.bounded_weight_decomposition hγ', map_preserves_bilinear_form_1, (B.B.local_sections_of_radial_contraction _ _).theta_pairing_eq_ite hφ hd, ite_eq_right h, B.B.independent_sum_matrix_estimate]
  rfl
theorem pairing_zero_of_chart_vanishes {d φ} (hφ : etale_chart_condition p φ) (hd : d ≠ 0) (h : φ d = 0) : matrix_family_bilinear_form (B.F γ d) (B.H γ' φ) = 0 := by
  rw [B.eq_piecewise_filtration hγ, B.bounded_weight_decomposition hγ', map_preserves_bilinear_form_1, (B.B.local_sections_of_radial_contraction _ _).theta_pairing_eq_ite hφ hd, ite_eq_left h]
theorem pairing_eq_integral_mul {φ} (hφ : etale_chart_condition p φ) : matrix_family_bilinear_form (B.H γ φ) (B.H γ' φ) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [B.bounded_weight_decomposition hγ, B.bounded_weight_decomposition hγ', map_preserves_bilinear_form_1, (B.B.local_sections_of_radial_contraction _ _).pairing_eq_integral_mul hφ, B.B.independent_sum_matrix_estimate]
  rfl
theorem bilinear_form_eq_zero_of_independent {φ φ'} (hφ : etale_chart_condition p φ) (hφ' : etale_chart_condition p φ') (h : LinearIndependent (ZMod p) ![φ, φ']) :
    matrix_family_bilinear_form (B.H γ φ) (B.H γ' φ') = 0 := by
  rw [B.bounded_weight_decomposition hγ, B.bounded_weight_decomposition hγ', map_preserves_bilinear_form_1, (B.B.local_sections_of_radial_contraction _ _).pairing_eq_zero_of_linear_independent hφ hφ' h]
theorem functional_congr (h : γ =ᵐ[B.m] γ') {d} (hd : d ≠ 0) : B.F γ d = B.F γ' d := by
  rw [B.eq_piecewise_filtration hγ, B.eq_piecewise_filtration hγ', (B.B.frame_pair_estimate (γ := hγ.galois_weight_of_measurable) (γ' := hγ'.galois_weight_of_measurable) h).F hd]
omit hγ hγ'
theorem exists_pairing_cone_of_dual_family {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ → finite_coordinate_space p) (φ : σ → CommonFormallyEtaleHypersurfaceChart p)
    (hφ : ∀ α, etale_chart_condition p (φ α)) (h : ∀ α β, φ α (d β) = if α = β then 1 else 0) : ∃ 𝒦 : Set M.F, AdditivePairingCone 𝒦 ∧
      (∀ γ α, measurable_bounded_on_fundamental_interval p γ → B.F γ (d α) ∈ 𝒦 ∧ B.H γ (φ α) ∈ 𝒦) ∧
      ∀ γ α, measurable_bounded_on_fundamental_interval p γ → ∀ x ∈ 𝒦, Mri_100.weighted_witt_matrix_condition (B.F γ (d α)) (B.H γ (φ α)) x := by
  have hd : ∀ α, φ α (d α) ≠ 0 := fun α => by simp [h]
  have comm : Mri_100.Pai_100 (fun q : galois_weight_type (p := p) × σ => B.F q.1.1 (d q.2)) fun q => B.H q.1.1 (φ q.2) := by
    refine ⟨fun q => B.adj_100 q.1.2 (hφ _) (hd _), fun ⟨γ, α⟩ ⟨γ', β⟩ => ?_⟩
    simp only [B.eq_piecewise_filtration γ.2, B.eq_piecewise_filtration γ'.2, B.bounded_weight_decomposition γ.2, B.bounded_weight_decomposition γ'.2, map_weighted_matrix_condition]
    refine ⟨(B.B.local_sections_of_radial_contraction _ _).weighted_condition_of_kernel_or_span (hφ α) (hd α) (fun h0 => hd β (by rw [h0, map_zero])) ?_,
      (B.B.local_sections_of_radial_contraction _ _).weighted_matrix_of_theta_law (hφ α) (hd α) (hφ β) ?_⟩
    all_goals obtain rfl | eva_108 := eq_or_ne α β
    · exact .inr ⟨1, (one_smul _ _).symm⟩
    · exact .inl (by simp [h, eva_108])
    · exact .inr ⟨1, (one_smul _ _).symm⟩
    · exact .inl (by simp [h, eva_108.symm])
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := comm.exists_weighted_matrix_pairs
  exact ⟨𝒦, h₁, fun γ α hγ => h₂ (⟨γ, hγ⟩, α), fun γ α hγ => h₃ (⟨γ, hγ⟩, α)⟩
private def pull (B' : NormalizedActionData p M') (𝒦 : Set (M.F × M'.F)) (g : residue_linear_subgroup p) : Set (B.M₀.F × B'.M₀.F) :=
  {x | (Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit) (B.a.adjoint_sub_eq_smul_imaginary_unit 1 x.1), Fin_101.map_mem_cone_of_maps_generators B'.φ (B'.eta_100 Unit) (B'.a.adjoint_sub_eq_smul_imaginary_unit g x.2)) ∈ 𝒦}
private theorem closed_pairing_cone_pull (B' : NormalizedActionData p M') {𝒦 : Set (M.F × M'.F)} (h_loc_5357 : ClosedPairedBoxCone 𝒦) (g : residue_linear_subgroup p) :
    ClosedPairingCone p (B.pull B' 𝒦 g) := (h_loc_5357.closed_pairing_cone_of_box.exi_108 B.φ (B.eta_100 Unit) B'.φ (B'.eta_100 Unit)).arithmeticAction_1 1 g
private theorem mem_pull_iff_2 (B' : NormalizedActionData p M') {𝒦 : Set (M.F × M'.F)} (g : residue_linear_subgroup p) {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) {d}
    (hd : d ≠ 0) : ((B.B.frame_vanishing_and_independence hγ.galois_weight_of_measurable).F d, (B'.B.frame_vanishing_and_independence hγ.galois_weight_of_measurable).F d) ∈ B.pull B' 𝒦 g ↔
      (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦 := by
  simp only [pull, Set.mem_ofPred_eq, AdmissibleSubobjectAction.unit_action_apply, EquivariantVectorCovectorFamily.equivariant_on_nonzero _ g d hd, eq_piecewise_filtration _ hγ]
private theorem chart_pair_mem_pull_iff (B' : NormalizedActionData p M') {𝒦 : Set (M.F × M'.F)} (g : residue_linear_subgroup p) {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) {φ}
    (hφ : etale_chart_condition p φ) : ((B.B.frame_vanishing_and_independence hγ.galois_weight_of_measurable).H φ, (B'.B.frame_vanishing_and_independence hγ.galois_weight_of_measurable).H φ) ∈ B.pull B' 𝒦 g ↔
      (B.H γ φ, B'.H γ (chart_action_reindex g φ)) ∈ 𝒦 := by
  simp only [pull, Set.mem_ofPred_eq, AdmissibleSubobjectAction.unit_action_apply, EquivariantVectorCovectorFamily.dual_equivariant _ g φ hφ, bounded_weight_decomposition _ hγ]
private theorem frequency_pair_mem_pull (B' : NormalizedActionData p M') {𝒦 : Set (M.F × M'.F)} (g : residue_linear_subgroup p) {d} (hd : d ≠ 0)
    (h : (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦) : (B.X.F d, B'.X.F d) ∈ B.pull B' 𝒦 g := by
  rw [← B.B.one.F hd, ← B'.B.one.F hd]
  exact (B.mem_pull_iff_2 B' g (measurable_bounded_on_fundamental_interval.const 1) hd).2 h
private theorem chart_pair_mem_pull (B' : NormalizedActionData p M') {𝒦 : Set (M.F × M'.F)} (g : residue_linear_subgroup p) {φ} (hφ : etale_chart_condition p φ)
    (h : (B.H 1 φ, B'.H 1 (chart_action_reindex g φ)) ∈ 𝒦) : (B.X.H φ, B'.X.H φ) ∈ B.pull B' 𝒦 g := by
  rw [← B.B.one.H hφ, ← B'.B.one.H hφ]
  exact (B.chart_pair_mem_pull_iff B' g (measurable_bounded_on_fundamental_interval.const 1) hφ).2 h
private theorem etale_chart_pair_compatibility (B' : NormalizedActionData p M') {𝒦 : Set (M.F × M'.F)} (h_loc_5357 : ClosedPairedBoxCone 𝒦) (g : residue_linear_subgroup p) (i : ℕ)
    (hF : ∀ d, ¬ lattice_atlas_compatible p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, etale_chart_condition p φ → etale_chart_condition_1 p i φ → (B.H 1 φ, B'.H 1 (chart_action_reindex g φ)) ∈ 𝒦) {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, etale_chart_condition p φ → etale_chart_condition_1 p i φ → (B.H γ φ, B'.H γ (chart_action_reindex g φ)) ∈ 𝒦 := by
  obtain ⟨h₁, h₂⟩ := (B.closed_pairing_cone_pull B' h_loc_5357 g).all B.mass B'.mass B.B B'.B (i := i)
    (fun φ hφ hi => B.chart_pair_mem_pull B' g hφ (hH φ hφ hi))
    (fun d hd => B.frequency_pair_mem_pull B' g (fun h0 => hd (by simp [h0])) (hF d hd)) hγ.galois_weight_of_measurable
  exact ⟨fun d hd => (B.mem_pull_iff_2 B' g hγ hd).1 (h₁ d hd), fun φ hφ hi => (B.chart_pair_mem_pull_iff B' g hγ hφ).1 (h₂ φ hφ hi)⟩
theorem con_100 {𝒦 : Set M.F} (h_loc_5357 : ClosedFiberCone 𝒦) (i : ℕ) (hF : ∀ d, ¬ lattice_atlas_compatible p i d → B.F 1 d ∈ 𝒦)
    (hH : ∀ φ, etale_chart_condition p φ → etale_chart_condition_1 p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) :
    (∀ d, d ≠ 0 → B.F γ d ∈ 𝒦) ∧ ∀ φ, etale_chart_condition p φ → etale_chart_condition_1 p i φ → B.H γ φ ∈ 𝒦 :=
  B.etale_chart_pair_compatibility B h_loc_5357.exists_level_three_translate 1 i hF hH hγ
theorem etale_chart_induction {𝒦 : Set M.F} (h_loc_5357 : ClosedFiberCone 𝒦) (i : ℕ) (d₀ : finite_coordinate_space p) (h₀ : d₀ ≠ 0) (hi : lattice_atlas_compatible p i d₀)
    (hF : ∀ (c : ZMod p) (d : finite_coordinate_space p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → B.F 1 (c • d₀ + d) ∈ 𝒦)
    (hH : ∀ φ, etale_chart_condition p φ → etale_chart_condition_1 p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) : B.F γ d₀ ∈ 𝒦 := by
  refine (B.mem_pull_iff_2 B (𝒦 := {x | x.1 ∈ 𝒦}) 1 hγ h₀).1 ?_
  refine (B.closed_pairing_cone_pull B h_loc_5357.exists_level_three_translate 1).exists_branched_fibers_and_pullback B.mass B.mass B.B B.B (i := i)
    (fun φ hφ hi => B.chart_pair_mem_pull B 1 hφ (hH φ hφ hi)) h₀ hi
    (fun c d hd hd' => B.frequency_pair_mem_pull B 1 (fun h0 => ?_) (hF c d hd hd')) hγ.galois_weight_of_measurable
  obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
  have hl₀ : d₀ l = 0 := by
    by_contra h
    exact (Finset.mem_range.1 (hi (Finsupp.mem_support_iff.2 h))).not_ge (hd' l hl)
  exact Finsupp.mem_support_iff.1 hl (by simpa [hl₀] using DFunLike.congr_fun h0 l)
theorem normalized_action_pair_condition (B' : NormalizedActionData p M') {𝒦 : Set (M.F × M'.F)} (h_loc_5357 : ClosedPairedBoxCone 𝒦) (g : residue_linear_subgroup p) (i : ℕ)
    (hF : ∀ d, ¬ lattice_atlas_compatible p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, etale_chart_condition p φ → etale_chart_condition_1 p i φ → (B.H 1 φ, B'.H 1 (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦) {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, etale_chart_condition p φ → etale_chart_condition_1 p i φ → (B.H γ φ, B'.H γ (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦 :=
  B.etale_chart_pair_compatibility B' h_loc_5357 g i hF hH hγ
def independence_condition (y : M.F) : Prop := ∀ d φ, etale_chart_condition p φ → φ d ≠ 0 → Mri_100.weighted_witt_matrix_condition (B.F 1 d) (B.H 1 φ) y
private theorem partial_sum_transform (x : ℕ → B.M₀.F) (n : ℕ) :
    partial_sum (fun i => Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit) (x i)) n = Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit) (partial_sum x n) := by
  induction n with
  | zero => exact (cone_map_zero _ _).symm
  | succ n ih => rw [partial_sum, partial_sum, ih, map_binary_sum]
private theorem independence_condition.tendsto_of_flat_valuation_transfer {B : NormalizedActionData p M} {y : M.F} (h : B.independence_condition y) :
    (∀ d, d ≠ 0 → matrix_family_bilinear_form y (B.F 1 d) = 0) ∧ ∀ φ, etale_chart_condition p φ → matrix_family_bilinear_form y (B.H 1 φ) = 0 := by
  have sum : ∀ d φ, etale_chart_condition p φ → φ d ≠ 0 → matrix_family_bilinear_form y (B.F 1 d) + matrix_family_bilinear_form y (B.H 1 φ) = 0 := fun d φ hφ hd =>
    ((B.adj_100 (measurable_bounded_on_fundamental_interval.const 1) hφ hd).filtration_split_iff y).1 (h d φ hφ hd)
  have diag : ∀ n, matrix_family_bilinear_form y (B.F 1 (e p n)) + matrix_family_bilinear_form y (B.H 1 (indexed_coordinate_functional p n)) = 0 := fun n =>
    sum _ _ (coordinate_functional_condition n) (by simp)
  have sta_101 : ∀ n, matrix_family_bilinear_form y (B.F 1 (e p n)) = matrix_family_bilinear_form y (B.F 1 (e p 0)) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    have h₀ : (indexed_coordinate_functional p 0 + indexed_coordinate_functional p n) (e p 0) ≠ 0 := by simp [hn]
    have hφ : etale_chart_condition p (indexed_coordinate_functional p 0 + indexed_coordinate_functional p n) := ⟨fun h0 => h₀ (by simp [h0]), by
      filter_upwards [eventually_gt_atTop n] with m hm
      simp [hm.ne, (Nat.zero_lt_of_lt hm).ne]⟩
    linarith [sum _ _ hφ h₀, sum (e p n) _ hφ (by simp [hn.symm])]
  have padic_norm_level_eq := B.X.partial_sum_sq_eq_sq_mul_count (Function.Embedding.refl ℕ)
  have le : matrix_family_bilinear_form y (B.F 1 (e p 0)) ≤ 0 := by
    refine lower_bound_nonpos (x := fun i => B.F 1 (e p i)) (ξ := y) (C := isi_100 (B.X.f 0) ^ 2) (fun n => ?_)
      fun i => by rw [matrix_family_pairing_comm _ y, sta_101 i]
    simp only [B.valuation_matrix_projection_eq (exponent_ne_zero_1 _), B.partial_sum_transform, map_preserves_integral_test]
    exact (padic_norm_level_eq n).1.le
  have ge : -matrix_family_bilinear_form y (B.F 1 (e p 0)) ≤ 0 := by
    refine lower_bound_nonpos (x := fun i => B.H 1 (indexed_coordinate_functional p i)) (ξ := y) (C := isi_100 (B.X.f 0) ^ 2) (fun n => ?_)
      fun i => by rw [matrix_family_pairing_comm _ y]; linarith [sta_101 i, diag i]
    simp only [B.height_eq_chart_value (coordinate_functional_condition _), B.partial_sum_transform, map_preserves_integral_test]
    exact (padic_norm_level_eq n).2.le
  refine ⟨fun d hd => ?_, fun φ hφ => ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
    linarith [sum d _ (coordinate_functional_condition l) (Finsupp.mem_support_iff.1 hl), diag l, sta_101 l]
  · obtain ⟨l, hl⟩ := hφ.exists_ltwo_coordinate
    linarith [sum _ φ hφ hl, sta_101 l]
theorem independence_condition.frame_vanishing_and_independence {B : NormalizedActionData p M} {y : M.F} (h : B.independence_condition y) {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) :
    (∀ d, d ≠ 0 → matrix_family_bilinear_form y (B.F γ d) = 0) ∧ (∀ φ, etale_chart_condition p φ → matrix_family_bilinear_form y (B.H γ φ) = 0) ∧
      ∀ d φ, etale_chart_condition p φ → φ d ≠ 0 → Mri_100.weighted_witt_matrix_condition (B.F γ d) (B.H γ φ) y := by
  obtain ⟨h₁, h₂⟩ := B.con_100 (nonneg_bilinear_closed_fiber_cone B.weight_integral_eq_double_sum y) 0 (fun d hd => (h.tendsto_of_flat_valuation_transfer.1 d fun h0 => hd (by simp [lattice_atlas_compatible, h0])).ge)
    (fun φ hφ _ => (h.tendsto_of_flat_valuation_transfer.2 φ hφ).ge) hγ
  have zero : ∀ d φ, etale_chart_condition p φ → φ d ≠ 0 → matrix_family_bilinear_form y (B.F γ d) = 0 ∧ matrix_family_bilinear_form y (B.H γ φ) = 0 := fun d φ hφ hd => by
    have hF : 0 ≤ matrix_family_bilinear_form y (B.F γ d) := h₁ d fun h0 => hd (by rw [h0, map_zero])
    have hH : 0 ≤ matrix_family_bilinear_form y (B.H γ φ) := h₂ φ hφ fun l hl => absurd hl l.not_lt_zero
    constructor <;> linarith [(B.adj_100 hγ hφ hd).bilinear_le_adjoint_transform y]
  refine ⟨fun d hd => ?_, fun φ hφ => ?_, fun d φ hφ hd => ((B.adj_100 hγ hφ hd).filtration_split_iff y).2 ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
    exact (zero d _ (coordinate_functional_condition l) (Finsupp.mem_support_iff.1 hl)).1
  · obtain ⟨l, hl⟩ := hφ.exists_ltwo_coordinate
    exact (zero _ φ hφ hl).2
  · rw [(zero d φ hφ hd).1, (zero d φ hφ hd).2, add_zero]
theorem independence_of_nonneg_pairings {y : M.F} (hF : ∀ d, d ≠ 0 → 0 ≤ matrix_family_bilinear_form y (B.F 1 d)) (hH : ∀ φ, etale_chart_condition p φ → 0 ≤ matrix_family_bilinear_form y (B.H 1 φ)) :
    B.independence_condition y := fun d φ hφ hd => by
  have adj_100 := B.adj_100 (measurable_bounded_on_fundamental_interval.const 1) hφ hd
  exact (adj_100.filtration_split_iff y).2 (le_antisymm (adj_100.bilinear_le_adjoint_transform y)
    (add_nonneg (hF d fun h0 => hd (by rw [h0, map_zero])) (hH φ hφ)))
theorem admissible_locus_structure : ClosedFiberCone {y | B.independence_condition y} := by
  have h : ∀ d φ, etale_chart_condition p φ → φ d ≠ 0 → ClosedFiberCone {y | Mri_100.weighted_witt_matrix_condition (B.F 1 d) (B.H 1 φ) y} := fun d φ hφ hd =>
    weighted_matrix_closed_cone B.weight_integral_eq_double_sum (B.adj_100 (measurable_bounded_on_fundamental_interval.const 1) hφ hd)
  refine ⟨⟨fun d φ hφ hd => (h d φ hφ hd).cone.zero,
    fun c x hx d φ hφ hd => (h d φ hφ hd).cone.smul c x (hx d φ hφ hd),
    fun x hx y hy d φ hφ hd => (h d φ hφ hd).cone.box x (hx d φ hφ hd) y (hy d φ hφ hd)⟩, ?_,
    fun N z s hz d φ hφ hd => (h d φ hφ hd).fib N z s fun v wed_100 => hz v wed_100 d φ hφ hd⟩
  simp only [independence_condition, Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun hd =>
    (h d φ hφ hd).closed
def nonnegative_scale (l : ℝ≥0) : ℝ :=
  isi_100 (real_place_factor p Finset.univ (fun v => l • B.F 1 (projective_linear_combination_1 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) OnePoint.infty) ^ 2
private theorem nonnegative_scale_eq (l : ℝ≥0) : B.nonnegative_scale l = (l • B.X).exists_aeval_compatible_specialization := by
  have line : ∀ v, projective_linear_combination_1 p (Finsupp.single 0 1) (Finsupp.single 1 1) v = projective_line_vector_1 v := fun v => by
    induction v using OnePoint.rec <;> rfl
  rw [EquivariantVectorCovectorFamily.exists_aeval_compatible_specialization, EquivariantVectorCovectorFamily.equivariant_pairing_2, ← map_preserves_integral_test B.φ (B.eta_100 Unit), ← measure_hom_of_singleton_bound]
  simp only [nonnegative_scale, line, B.valuation_matrix_projection_eq (basis_add_smul_ne_zero _), EquivariantVectorCovectorFamily.smul_family_apply, map_cone_smul]
  rfl
theorem quadratic_integral_identity {l : ℝ≥0} (hl : 0 < l) : B.nonnegative_scale l = (p + 1) ^ 2 * l ^ 2 / 2 * B.m.real Set.univ +
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  have mass : isi_100 (B.X.f 0) ^ 2 = B.m.real Set.univ := by
    rw [← B.B.one.1, ← pairing_self_eq_norm_sq]
    simpa [galois_weight_type.const, m] using B.B.independent_sum_matrix_estimate (.const 1) (.const 1)
  rw [nonnegative_scale_eq, EquivariantVectorCovectorFamily.derivation_lift_identity B.mass, ← EquivariantVectorCovectorFamily.star_size_eq_smul B.mass B.X l OnePoint.infty,
    B.B.constant_distance_sq_eq_integral B.mass l hl, EquivariantVectorCovectorFamily.f, EquivariantVectorCovectorFamily.smul_family_apply, gauss_valuation_smul, mul_pow, mass, m]
  ring
theorem measure_eq_of_scale_le (B' : NormalizedActionData p M') (hm : B.m Set.univ = B'.m Set.univ) (h : ∀ l, B.nonnegative_scale l ≤ B'.nonnegative_scale l) :
    B.m = B'.m := by
  refine measure_comparison_of_integrals B.measure_compl_ico_eq_zero B'.measure_compl_ico_eq_zero hm fun l hl => ?_
  have le := h l
  rwa [B.quadratic_integral_identity hl, B'.quadratic_integral_identity hl, Measure.real, Measure.real, hm, add_le_add_iff_left] at le
end NormalizedActionData

end Ari_102.PrimeLocalAnalysis
