module

public import P.ThetaCompatibilityOfEvenLevel_M09226
public import P.CoreHypotheses_M23456

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.MeasureWeights
open MetricCone Had_100
variable {K : Type} [Field K] {M N : Fin_101.{0} K} (c : weighted_atlas_transform.CoreHypotheses M)

theorem section_weighted_matrix_condition (x : M.F) : Mri_100.weighted_witt_matrix_condition c.z c.z' (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) := fun _ => c.filtration_pair_compatibility _
theorem comparison_map_fixes_point {x : M.F} (h : Mri_100.weighted_witt_matrix_condition c.z c.z' x) : c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x = x :=
  Mri_100.ext (funext fun a => c.compatible_submodule_fixed (h a))

theorem weighted_matrix_of_large_shift {x : M.F} {B : ℝ} (hx : Mri_100.BoundedFiltration x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0) (hΛ : 2 * B ≤ Λ) :
    Mri_100.weighted_witt_matrix_condition c.z c.z' (x ⊞₂ Λ • c.z) := fun s => by
  have pos : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  obtain ⟨low, high⟩ := step_add_bounds hx (Λ • c.z) s
  rw [Mri_100.smul_step_bounds h₀] at low high
  refine filtration_pair_compatible_of_step c.adj_100 fun a => ?_
  rw [c.int.1 a]
  rcases le_or_gt ⌈a⌉ ⌈(s - B) / Λ⌉ with le | lt
  · rw [c.int.1] at high
    exact .inl (high.trans (c.z.anti (Int.cast_le.2 le)))
  · refine .inr ((c.z.anti ?_).trans low)
    have h₁ : ((⌈(s - B) / Λ⌉ + 1 : ℤ) : ℝ) ≤ ⌈a⌉ := Int.cast_le.2 lt
    have h₂ := Int.le_ceil ((s - B) / Λ)
    have h₃ : (s + B) / Λ ≤ (s - B) / Λ + 1 := by
      rw [div_add_one pos.ne']
      exact div_le_div_of_nonneg_right (by linarith) pos.le
    push_cast at h₁
    linarith

theorem adjoint_shift_eq {x : M.F} {B : ℝ} (hx : Mri_100.BoundedFiltration x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0) (hΛ : 2 * B ≤ Λ) :
    c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ Λ • c.z = x ⊞₂ Λ • c.z := by
  have fix : c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (Λ • c.z) = Λ • c.z := by rw [c.siegel_value_le_of_polynomial_map.action_smul, comparison_map_fixes_point c c.adj_100.weighted_matrix_condition_self]
  rw [← comparison_map_fixes_point c (weighted_matrix_of_large_shift c hx h₀ hΛ), c.siegel_value_le_of_polynomial_map.shadow_map_add_pair, fix]
  rw [fix, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, c.bilinear_form_preserved]

theorem weighted_matrix_transfer (d : Fin_101.MeasurePreservingSubmoduleMap M N) (hd : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit c.z) (d.adjoint_sub_eq_smul_imaginary_unit c.z')) {x : M.F} {B : ℝ≥0}
    (hx : Mri_100.BoundedFiltration x B) (hip : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit c.z) = matrix_family_bilinear_form x c.z)
    (hk : Mri_100.weighted_witt_matrix_condition (d.adjoint_sub_eq_smul_imaginary_unit c.z) (d.adjoint_sub_eq_smul_imaginary_unit c.z') (d.adjoint_sub_eq_smul_imaginary_unit x)) : d.adjoint_sub_eq_smul_imaginary_unit (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) = d.adjoint_sub_eq_smul_imaginary_unit x := by
  obtain ⟨local_derivation_defect_le, h_loc_20412, -⟩ := transport_weighted_condition_and_pairings d hd (section_weighted_matrix_condition c x)
  have box : ∀ (Λ : ℝ≥0) {y}, matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit y) (d.adjoint_sub_eq_smul_imaginary_unit c.z) = matrix_family_bilinear_form y c.z →
      d.adjoint_sub_eq_smul_imaginary_unit (y ⊞₂ Λ • c.z) = d.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ Λ • d.adjoint_sub_eq_smul_imaginary_unit c.z := fun Λ y hy => by
    rw [d.shadow_map_add_pair, d.action_smul]
    rw [d.action_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, hy]
  refine (hd.smul (2 * B + 1)).presentation_support_restriction (hd.weighted_matrix_condition_smul_1 local_derivation_defect_le _) (hd.weighted_matrix_condition_smul_1 hk _) ?_
  rw [← box _ hip, ← box _ h_loc_20412, adjoint_shift_eq c hx (by positivity) (by push_cast; linarith)]

theorem adjoint_pair_identity (d : Fin_101.MeasurePreservingSubmoduleMap M N) (hd : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit c.z) (d.adjoint_sub_eq_smul_imaginary_unit c.z')) {x : M.F}
    (hip : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit c.z) ≤ matrix_family_bilinear_form x c.z) (hk : Mri_100.weighted_witt_matrix_condition (d.adjoint_sub_eq_smul_imaginary_unit c.z) (d.adjoint_sub_eq_smul_imaginary_unit c.z') (d.adjoint_sub_eq_smul_imaginary_unit x)) :
    d.adjoint_sub_eq_smul_imaginary_unit (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) = d.adjoint_sub_eq_smul_imaginary_unit x := by
  have clip : ∀ A : ℝ≥0, d.adjoint_sub_eq_smul_imaginary_unit (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (x.prime_weight_bound_of_uniform_estimate A)) = d.adjoint_sub_eq_smul_imaginary_unit (x.prime_weight_bound_of_uniform_estimate A) := fun A => by
    refine weighted_matrix_transfer c d hd (Mri_100.bounded_filtration_truncate x A) ?_ (((prime_weight_bound_comparison A x).siegel_value_le_of_polynomial_map d).the_104 hd hk)
    rw [matrix_family_pairing_comm, matrix_family_pairing_comm (x.prime_weight_bound_of_uniform_estimate A)]
    exact (prime_weight_bound_comparison A x).bilinear_form_preserved d (by rwa [matrix_family_pairing_comm, matrix_family_pairing_comm c.z])
  have lim := Mri_100.tendsto_filtration_approx x
  exact tendsto_nhds_unique ((((d.action_map_lipschitz.continuous.comp c.siegel_value_le_of_polynomial_map.action_map_lipschitz.continuous).tendsto x).comp lim).congr clip)
    ((d.action_map_lipschitz.continuous.tendsto x).comp lim)

theorem action_commutes_with_coordinates {G : Type} [Group G] (a : AdmissibleSubobjectAction G M) (g : G) (h : a.adjoint_sub_eq_smul_imaginary_unit g c.z = c.z) (h' : a.adjoint_sub_eq_smul_imaginary_unit g c.z' = c.z')
    (ι : Type) [Fintype ι] (S : M.Sub ι) :
    c.siegel_value_le_of_polynomial_map.transfer_invariant_valuation_predicate ι ((a.hom g).app ι S) = (a.hom g).app ι (c.siegel_value_le_of_polynomial_map.transfer_invariant_valuation_predicate ι S) := by
  have sum : ∀ {y : M.F}, a.adjoint_sub_eq_smul_imaginary_unit g y = y → ∀ t,
      (a.hom g).app ι (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun _ => y.step t) = weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun _ => y.step t := fun {y} hy t => by
    have step : (a.hom g).app Unit (y.step t) = y.step t := congrArg (fun w : M.F => w.step t) hy
    refine (OrderIso.map_iInf (α := M.Sub ι) (β := M.Sub ι) (a.toAdmissibleSubobjectAction.galois_submodule_order_iso g ι) _).trans (iInf_congr fun j => ?_)
    exact ((a.hom g).matrix_identity_2 _ _).trans (congrArg _ step)
  refine Eq.trans (iSup_congr fun m => ?_)
    (OrderIso.map_iSup (α := M.Sub ι) (β := M.Sub ι) (a.toAdmissibleSubobjectAction.galois_submodule_order_iso g ι) _).symm
  rw [int_102.AdmissibleSubobjectAction.action_eq_hom_app, (a.hom g).app_inf, (a.hom g).app_sup, (a.hom g).app_inf, sum h, sum h, sum h']

structure CellTailIdentities (b b' : M.F) (k : ℕ) (c : weighted_atlas_transform.CoreHypotheses M) : Prop where
  z : c.z = weighted_atlas_transform.filtration_eq_self_of_bounded (k * k) ((k : ℝ≥0) • b)
  the_104 : ∀ x, Mri_100.weighted_witt_matrix_condition b b' x → Mri_100.weighted_witt_matrix_condition c.z c.z' x

theorem exists_cell_tail_identities {b b' : M.F} (h : Mri_100.compatible_ring_filtrations b b') {k : ℕ} (hk : k ≠ 0) : ∃ c, CellTailIdentities b b' k c := by
  obtain ⟨c, -, hz, the_104⟩ := weighted_atlas_transform.exists_cell_measure_of_steps h (δ := (k : ℝ≥0)⁻¹) (by positivity) 0 (k * k)
  rw [inv_inv, Mri_100.scalar_action_zero] at hz
  exact ⟨c, hz, fun x hx a => the_104 _ (hx a)⟩

theorem filtration_adjoint_bound (d : Fin_101.MeasurePreservingSubmoduleMap M N) (R : ℕ) (x : M.F) : d.adjoint_sub_eq_smul_imaginary_unit (weighted_atlas_transform.filtration_eq_self_of_bounded R x) = weighted_atlas_transform.filtration_eq_self_of_bounded R (d.adjoint_sub_eq_smul_imaginary_unit x) :=
  congrArg (Mri_100.modular_transition 1 0 one_pos) (Mri_100.transfer_smul_1 _ _ _ R x)

namespace CellTailIdentities
variable {c} {b b' : M.F} {k : ℕ} (hc : CellTailIdentities b b' k c) (h : Mri_100.compatible_ring_filtrations b b') (hk : k ≠ 0)
include hc hk

theorem configuration_submodules : filtration_relation c.z b := fun a => by
  rw [hc.z, weighted_atlas_transform.filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step, Mri_100.smul_step_bounds (Nat.cast_ne_zero.2 hk)]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]

theorem dist_le_of_approx_minimizers : dist ((k : ℝ≥0)⁻¹ • c.z) b ≤ √M.paired_integrals_eq_diagonal / k + dist b (b.prime_weight_bound_of_uniform_estimate k) := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  have round : dist ((k : ℝ≥0)⁻¹ • c.z) (b.prime_weight_bound_of_uniform_estimate k) ≤ √M.paired_integrals_eq_diagonal / k := by
    have := Mri_100.dist_discretization_le (θ := 0) one_pos ((k : ℝ≥0) • b.prime_weight_bound_of_uniform_estimate k)
    conv_lhs => rw [← inv_smul_smul₀ hk' (b.prime_weight_bound_of_uniform_estimate k)]
    rw [MetricCone.dist_smul_smul, hc.z, weighted_atlas_transform.filtration_eq_self_of_bounded, Nat.cast_mul, prime_weight_mul hk', dist_comm, div_eq_inv_mul]
    rw [one_mul] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  linarith [dist_triangle_right ((k : ℝ≥0)⁻¹ • c.z) b (b.prime_weight_bound_of_uniform_estimate k)]

omit hk in
include h in
theorem local_derivation_defect_le : Mri_100.weighted_witt_matrix_condition b b' c.z ∧ Mri_100.weighted_witt_matrix_condition b b' c.z' :=
  exists_common_matrix_levels h c.adj_100 (hc.the_104 b h.weighted_matrix_condition_self) (hc.the_104 b' h.weighted_matrix_self)

omit hk in
include h in
theorem dist_le' : dist ((k : ℝ≥0)⁻¹ • c.z') b' = dist ((k : ℝ≥0)⁻¹ • c.z) b :=
  dist_eq_of_weighted_compatibility h (c.adj_100.smul _) (h.weighted_matrix_condition_smul_2 (hc.local_derivation_defect_le h).2 _) (c.adj_100.weighted_matrix_condition_smul_1 (hc.the_104 b h.weighted_matrix_condition_self) _)

theorem siegel_value_le_of_polynomial_map (d : Fin_101.MeasurePreservingSubmoduleMap M N) (hd : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit b) (d.adjoint_sub_eq_smul_imaginary_unit b')) :
    ∃ e, CellTailIdentities (d.adjoint_sub_eq_smul_imaginary_unit b) (d.adjoint_sub_eq_smul_imaginary_unit b') k e ∧ e.z = d.adjoint_sub_eq_smul_imaginary_unit c.z ∧ e.z' = d.adjoint_sub_eq_smul_imaginary_unit c.z' := by
  obtain ⟨e, he⟩ := exists_cell_tail_identities hd hk
  have hz : e.z = d.adjoint_sub_eq_smul_imaginary_unit c.z := by rw [he.z, hc.z, filtration_adjoint_bound, d.action_smul]
  obtain ⟨local_derivation_defect_le, hip, -⟩ := transport_weighted_condition_and_pairings d hd (hc.local_derivation_defect_le (compatible_of_image d hd)).2
  have adj_100 : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit c.z') (d.adjoint_sub_eq_smul_imaginary_unit c.z) :=
    adjoint_pair_comparison d c.adj_100.symm ((hc.configuration_submodules hk).bilinear_form_preserved d hip.le).le
  exact ⟨e, he, hz, (eq_of_compatible_weighted_pair_1 e.adj_100 (hz ▸ adj_100.symm) (he.the_104 _ local_derivation_defect_le)).symm⟩

theorem adjoint_pair_identity (d : Fin_101.MeasurePreservingSubmoduleMap M N) (hd : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit b) (d.adjoint_sub_eq_smul_imaginary_unit b')) {x : M.F}
    (hip : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit b) ≤ matrix_family_bilinear_form x b) (hx : Mri_100.weighted_witt_matrix_condition (d.adjoint_sub_eq_smul_imaginary_unit b) (d.adjoint_sub_eq_smul_imaginary_unit b') (d.adjoint_sub_eq_smul_imaginary_unit x)) :
    d.adjoint_sub_eq_smul_imaginary_unit (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) = d.adjoint_sub_eq_smul_imaginary_unit x := by
  obtain ⟨e, he, hz, hz'⟩ := hc.siegel_value_le_of_polynomial_map hk d hd
  exact MeasureWeights.adjoint_pair_identity c d (hz ▸ hz' ▸ e.adj_100) ((hc.configuration_submodules hk).bilinear_form_preserved d hip).le (hz ▸ hz' ▸ he.the_104 _ hx)

omit hk in
include h in
theorem nor_100 {G : Type} [Group G] (a : AdmissibleSubobjectAction G M) (g : G) (hb : a.adjoint_sub_eq_smul_imaginary_unit g b = b) (hb' : a.adjoint_sub_eq_smul_imaginary_unit g b' = b') :
    a.adjoint_sub_eq_smul_imaginary_unit g c.z = c.z ∧ a.adjoint_sub_eq_smul_imaginary_unit g c.z' = c.z' := by
  have hz : a.adjoint_sub_eq_smul_imaginary_unit g c.z = c.z := by
    conv_rhs => rw [hc.z, ← hb]
    rw [hc.z]
    exact congrArg (Mri_100.modular_transition 1 0 one_pos) ((map_prime_weight _ _ _ _).trans (congrArg _ (map_cone_smul _ _ _ _)))
  have adj_100 : Mri_100.compatible_ring_filtrations (a.adjoint_sub_eq_smul_imaginary_unit g c.z) (a.adjoint_sub_eq_smul_imaginary_unit g c.z') := (compatible_pair_map_iff _ _).2 c.adj_100
  have local_derivation_defect_le : Mri_100.weighted_witt_matrix_condition (a.adjoint_sub_eq_smul_imaginary_unit g b) (a.adjoint_sub_eq_smul_imaginary_unit g b') (a.adjoint_sub_eq_smul_imaginary_unit g c.z') := (map_weighted_matrix_condition _ _).2 (hc.local_derivation_defect_le h).2
  rw [hz] at adj_100
  rw [hb, hb'] at local_derivation_defect_le
  exact ⟨hz, eq_of_compatible_weighted_pair_1 c.adj_100 adj_100 (hc.the_104 _ local_derivation_defect_le)⟩
end CellTailIdentities

end Ari_102.PrimeLocalAnalysis.MeasureWeights
