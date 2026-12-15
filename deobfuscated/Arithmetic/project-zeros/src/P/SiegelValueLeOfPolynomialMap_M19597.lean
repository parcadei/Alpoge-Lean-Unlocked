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

theorem section_weighted_matrix_condition (x : M.F) : Mri_100.weighted_witt_matrix_condition c.z c.z' (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) := fun a => c.filtration_pair_compatibility (x.step a)

theorem comparison_map_fixes_point {x : M.F} (h : Mri_100.weighted_witt_matrix_condition c.z c.z' x) : c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x = x :=
  Mri_100.ext (funext fun a => c.compatible_submodule_fixed (h a))

theorem weighted_matrix_of_large_shift {x : M.F} {B : ℝ} (hx : Mri_100.BoundedFiltration x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0)
    (hΛ : 2 * B ≤ Λ) : Mri_100.weighted_witt_matrix_condition c.z c.z' (x ⊞₂ Λ • c.z) := fun s => by
  have pos : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  obtain ⟨lo, hi⟩ := step_add_bounds hx (Λ • c.z) s
  rw [Mri_100.smul_step_bounds h₀] at lo hi
  have field_tower_derivation_property_of_uniformity : (s + B) / Λ ≤ (s - B) / Λ + 1 := by
    rw [div_add_one pos.ne', div_le_div_iff_of_pos_right pos]; linarith
  refine filtration_pair_compatible_of_step c.adj_100 fun a => ?_
  rcases le_or_gt a ⌈(s - B) / Λ⌉ with le | gt
  · exact .inl (hi.trans ((c.int.1 _).le.trans (c.z.anti le)))
  · have : ((⌈(s - B) / Λ⌉ : ℤ) : ℝ) + 1 ≤ ⌈a⌉ := by exact_mod_cast Int.lt_ceil.2 gt
    refine .inr ((c.int.1 a).le.trans ((c.z.anti ?_).trans lo))
    linarith [Int.le_ceil ((s - B) / Λ)]

theorem adjoint_shift_eq {x : M.F} {B : ℝ} (hx : Mri_100.BoundedFiltration x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0)
    (hΛ : 2 * B ≤ Λ) : c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ Λ • c.z = x ⊞₂ Λ • c.z := by
  have hz := comparison_map_fixes_point c c.adj_100.weighted_matrix_condition_self
  rw [← comparison_map_fixes_point c (weighted_matrix_of_large_shift c hx h₀ hΛ), map_sum_of_pairing_le, adjoint_map_nnreal_smul, hz]
  rw [adjoint_map_nnreal_smul, hz, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, c.bilinear_form_preserved]

theorem weighted_matrix_transfer (d : Fin_101.MeasurePreservingSubmoduleMap M N) (hd : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit c.z) (d.adjoint_sub_eq_smul_imaginary_unit c.z'))
    {x : M.F} {B : ℝ≥0} (hx : Mri_100.BoundedFiltration x B) (hip : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit c.z) = matrix_family_bilinear_form x c.z)
    (hk : Mri_100.weighted_witt_matrix_condition (d.adjoint_sub_eq_smul_imaginary_unit c.z) (d.adjoint_sub_eq_smul_imaginary_unit c.z') (d.adjoint_sub_eq_smul_imaginary_unit x)) : d.adjoint_sub_eq_smul_imaginary_unit (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) = d.adjoint_sub_eq_smul_imaginary_unit x := by
  set Λ : ℝ≥0 := 2 * B + 1
  have kin := transport_weighted_condition_and_pairings d hd (section_weighted_matrix_condition c x)
  have e := congrArg d.adjoint_sub_eq_smul_imaginary_unit (adjoint_shift_eq c hx (Λ := Λ) (by positivity) (by simp [Λ]))
  rw [map_sum_of_pairing_le d (by rw [adjoint_map_nnreal_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, kin.2.1]),
    map_sum_of_pairing_le d (by rw [adjoint_map_nnreal_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, hip]), adjoint_map_nnreal_smul] at e
  exact (hd.smul Λ).presentation_support_restriction (hd.weighted_matrix_condition_smul_1 kin.1 Λ) (hd.weighted_matrix_condition_smul_1 hk Λ) e

theorem adjoint_pair_identity (d : Fin_101.MeasurePreservingSubmoduleMap M N) (hd : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit c.z) (d.adjoint_sub_eq_smul_imaginary_unit c.z')) {x : M.F}
    (hip : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit c.z) ≤ matrix_family_bilinear_form x c.z)
    (hk : Mri_100.weighted_witt_matrix_condition (d.adjoint_sub_eq_smul_imaginary_unit c.z) (d.adjoint_sub_eq_smul_imaginary_unit c.z') (d.adjoint_sub_eq_smul_imaginary_unit x)) : d.adjoint_sub_eq_smul_imaginary_unit (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) = d.adjoint_sub_eq_smul_imaginary_unit x := by
  have lim : Tendsto (fun n : ℕ => x.prime_weight_bound_of_uniform_estimate n) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_comm] using Mri_100.tendsto_dist_approx_zero x)
  have e (n : ℕ) : d.adjoint_sub_eq_smul_imaginary_unit (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (x.prime_weight_bound_of_uniform_estimate n)) = d.adjoint_sub_eq_smul_imaginary_unit (x.prime_weight_bound_of_uniform_estimate n) := by
    have hs := prime_weight_bound_comparison (n : ℝ≥0) x
    refine weighted_matrix_transfer c d hd (Mri_100.bounded_filtration_truncate x n) ?_ ((hs.siegel_value_le_of_polynomial_map d).the_104 hd hk)
    rw [matrix_family_pairing_comm, hs.bilinear_form_preserved d (by rwa [matrix_family_pairing_comm, matrix_family_pairing_comm c.z]), matrix_family_pairing_comm]
  have l₁ := (((adjoint_nonexpansive d).continuous.comp (adjoint_nonexpansive c.siegel_value_le_of_polynomial_map).continuous).tendsto x).comp lim
  exact tendsto_nhds_unique (l₁.congr e) (((adjoint_nonexpansive d).continuous.tendsto x).comp lim)

theorem action_commutes_with_coordinates {G : Type} [Group G] (a : AdmissibleSubobjectAction G M) (g : G) (h : a.adjoint_sub_eq_smul_imaginary_unit g c.z = c.z)
    (h' : a.adjoint_sub_eq_smul_imaginary_unit g c.z' = c.z') (ι : Type) [Fintype ι] (S : M.Sub ι) :
    c.siegel_value_le_of_polynomial_map.transfer_invariant_valuation_predicate ι ((a.hom g).app ι S) = (a.hom g).app ι (c.siegel_value_le_of_polynomial_map.transfer_invariant_valuation_predicate ι S) := by
  have derivative_transformed_section (A : M.Sub Unit) : (a.hom g).app ι (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun _ : ι => A) =
      weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun _ => (a.hom g).app Unit A := by
    rw [weighted_atlas_transform.deriv_eq_sum_of_weighted_sum, weighted_atlas_transform.deriv_eq_sum_of_weighted_sum, ← int_102.AdmissibleSubobjectAction.action_eq_hom_app, OrderIso.map_iInf]
    exact iInf_congr fun j => (a.hom g).matrix_identity_2 _ _
  have hz (m : ℝ) : (a.hom g).app Unit (c.z.step m) = c.z.step m := congrArg (Mri_100.step · m) h
  have hz' (m : ℝ) : (a.hom g).app Unit (c.z'.step m) = c.z'.step m := congrArg (Mri_100.step · m) h'
  show c.submodule_value_eq_limit ι _ = a.toAdmissibleSubobjectAction.galois_submodule_order_iso g ι (c.submodule_value_eq_limit ι S)
  simp only [weighted_atlas_transform.CoreHypotheses.submodule_value_eq_limit, OrderIso.map_iSup, OrderIso.map_inf, OrderIso.map_sup,
    int_102.AdmissibleSubobjectAction.action_eq_hom_app, derivative_transformed_section, hz, hz']

structure CellTailIdentities (b b' : M.F) (k : ℕ) (c : weighted_atlas_transform.CoreHypotheses M) : Prop where
  z : c.z = weighted_atlas_transform.filtration_eq_self_of_bounded (k * k) ((k : ℝ≥0) • b)
  the_104 : ∀ x, Mri_100.weighted_witt_matrix_condition b b' x → Mri_100.weighted_witt_matrix_condition c.z c.z' x

theorem exists_cell_tail_identities {b b' : M.F} (h : Mri_100.compatible_ring_filtrations b b') {k : ℕ} (hk : k ≠ 0) :
    ∃ c, CellTailIdentities b b' k c := by
  obtain ⟨c, -, hz, hk'⟩ := weighted_atlas_transform.exists_cell_measure_of_steps h (inv_ne_zero (Nat.cast_ne_zero.2 hk)) 0 (k * k)
  exact ⟨c, by rw [hz, inv_inv, Mri_100.scalar_action_zero], fun x hx a => hk' _ (hx a)⟩

private theorem filtration_step_map {x : M.F} {y : N.F} (f : M.Sub Unit → N.Sub Unit) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (h : ∀ a, y.step a = f (x.step a)) (R : ℕ) (a : ℝ) :
    (weighted_atlas_transform.filtration_eq_self_of_bounded R y).step a = f ((weighted_atlas_transform.filtration_eq_self_of_bounded R x).step a) := by
  simp only [weighted_atlas_transform.filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step, h]
  split_ifs <;> simp [ht, hb]

theorem filtration_adjoint_bound (d : Fin_101.MeasurePreservingSubmoduleMap M N) (R : ℕ) (x : M.F) :
    d.adjoint_sub_eq_smul_imaginary_unit (weighted_atlas_transform.filtration_eq_self_of_bounded R x) = weighted_atlas_transform.filtration_eq_self_of_bounded R (d.adjoint_sub_eq_smul_imaginary_unit x) :=
  Mri_100.ext (funext fun a => (filtration_step_map _ (d.top_valuation_decomposition Unit) d.valuation_transfer_bot (fun _ => rfl) R a).symm)

namespace CellTailIdentities
variable {c} {b b' : M.F} {k : ℕ} (hc : CellTailIdentities b b' k c) (h : Mri_100.compatible_ring_filtrations b b') (hk : k ≠ 0)
include hc hk

theorem configuration_submodules : filtration_relation c.z b := fun a => by
  rw [hc.z]
  simp only [weighted_atlas_transform.filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, Mri_100.smul_step_bounds (Nat.cast_ne_zero.2 hk) b _⟩), .inr (.inl rfl)]

theorem dist_le_of_approx_minimizers : dist ((k : ℝ≥0)⁻¹ • c.z) b ≤ √M.paired_integrals_eq_diagonal / k + dist b (b.prime_weight_bound_of_uniform_estimate k) := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  have mab_100 : dist ((k : ℝ≥0)⁻¹ • c.z) (b.prime_weight_bound_of_uniform_estimate k) ≤ √M.paired_integrals_eq_diagonal / k := by
    rw [← inv_smul_smul₀ hk' (b.prime_weight_bound_of_uniform_estimate k), MetricCone.dist_smul_smul, hc.z, weighted_atlas_transform.filtration_eq_self_of_bounded, Nat.cast_mul,
      prime_weight_mul hk', dist_comm, div_eq_inv_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left ((Mri_100.dist_discretization_le one_pos _).trans_eq (one_mul _))
      (by positivity)
  linarith [dist_triangle ((k : ℝ≥0)⁻¹ • c.z) (b.prime_weight_bound_of_uniform_estimate k) b, dist_comm b (b.prime_weight_bound_of_uniform_estimate k)]

omit hk in
include h in
theorem local_derivation_defect_le : Mri_100.weighted_witt_matrix_condition b b' c.z ∧ Mri_100.weighted_witt_matrix_condition b b' c.z' :=
  exists_common_matrix_levels h c.adj_100 (hc.the_104 b h.weighted_matrix_condition_self) (hc.the_104 b' h.weighted_matrix_self)

omit hk in
include h in
theorem dist_le' : dist ((k : ℝ≥0)⁻¹ • c.z') b' = dist ((k : ℝ≥0)⁻¹ • c.z) b :=
  dist_eq_of_weighted_compatibility h (c.adj_100.smul _) (h.weighted_matrix_condition_smul_2 (hc.local_derivation_defect_le h).2 _)
    (c.adj_100.weighted_matrix_condition_smul_1 (hc.the_104 b h.weighted_matrix_condition_self) _)

theorem siegel_value_le_of_polynomial_map (d : Fin_101.MeasurePreservingSubmoduleMap M N) (hd : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit b) (d.adjoint_sub_eq_smul_imaginary_unit b')) :
    ∃ e, CellTailIdentities (d.adjoint_sub_eq_smul_imaginary_unit b) (d.adjoint_sub_eq_smul_imaginary_unit b') k e ∧ e.z = d.adjoint_sub_eq_smul_imaginary_unit c.z ∧ e.z' = d.adjoint_sub_eq_smul_imaginary_unit c.z' := by
  have exists_unimodular_congr_lower_bound_of_diag := transport_weighted_condition_and_pairings d hd (hc.local_derivation_defect_le (compatible_of_image d hd)).2
  obtain ⟨e, he⟩ := exists_cell_tail_identities hd hk
  have specialize_integer_variables : e.z = d.adjoint_sub_eq_smul_imaginary_unit c.z := by rw [he.z, hc.z, filtration_adjoint_bound, adjoint_map_nnreal_smul]
  refine ⟨e, he, specialize_integer_variables, (eq_of_compatible_weighted_pair_1 e.adj_100 ?_ (he.the_104 _ exists_unimodular_congr_lower_bound_of_diag.1)).symm⟩
  rw [specialize_integer_variables]
  exact adjoint_pair_comparison d c.adj_100 (by rw [matrix_family_pairing_comm, (hc.configuration_submodules hk).bilinear_form_preserved d exists_unimodular_congr_lower_bound_of_diag.2.1.le, matrix_family_pairing_comm])

theorem adjoint_pair_identity (d : Fin_101.MeasurePreservingSubmoduleMap M N) (hd : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit b) (d.adjoint_sub_eq_smul_imaginary_unit b')) {x : M.F}
    (hip : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit b) ≤ matrix_family_bilinear_form x b) (hx : Mri_100.weighted_witt_matrix_condition (d.adjoint_sub_eq_smul_imaginary_unit b) (d.adjoint_sub_eq_smul_imaginary_unit b') (d.adjoint_sub_eq_smul_imaginary_unit x)) :
    d.adjoint_sub_eq_smul_imaginary_unit (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) = d.adjoint_sub_eq_smul_imaginary_unit x := by
  obtain ⟨e, he, specialize_integer_variables, h_loc_5276⟩ := hc.siegel_value_le_of_polynomial_map hk d hd
  have ho := e.adj_100
  have hk' := he.the_104 _ hx
  rw [specialize_integer_variables, h_loc_5276] at ho hk'
  exact MeasureWeights.adjoint_pair_identity c d ho ((hc.configuration_submodules hk).bilinear_form_preserved d hip).le hk'

omit hk in
include h in
theorem nor_100 {G : Type} [Group G] (a : AdmissibleSubobjectAction G M) (g : G) (hb : a.adjoint_sub_eq_smul_imaginary_unit g b = b)
    (hb' : a.adjoint_sub_eq_smul_imaginary_unit g b' = b') : a.adjoint_sub_eq_smul_imaginary_unit g c.z = c.z ∧ a.adjoint_sub_eq_smul_imaginary_unit g c.z' = c.z' := by
  have analytic_growth_bound_of_local_estimates : a.adjoint_sub_eq_smul_imaginary_unit g ((k : ℝ≥0) • b) = (k : ℝ≥0) • b := by
    rw [AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_cone_smul, ← AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, hb]
  have hz : a.adjoint_sub_eq_smul_imaginary_unit g c.z = c.z := by
    rw [hc.z]
    exact Mri_100.ext (funext fun s => (filtration_step_map _ (int_102.Hom.app_top _) (int_102.Hom.app_bot _)
      (fun t => (congrArg (Mri_100.step · t) analytic_growth_bound_of_local_estimates).symm) _ s).symm)
  have hw := (map_weighted_matrix_condition (a.hom g) (a.eta_100 g Unit)).2 (hc.local_derivation_defect_le h).2
  rw [← AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, ← AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, ← AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, hb, hb'] at hw
  refine ⟨hz, eq_of_compatible_weighted_pair_1 c.adj_100 ?_ (hc.the_104 _ hw)⟩
  rw [← hz]
  exact (compatible_pair_map_iff (a.hom g) (a.eta_100 g Unit)).2 c.adj_100

end CellTailIdentities

end Ari_102.PrimeLocalAnalysis.MeasureWeights
