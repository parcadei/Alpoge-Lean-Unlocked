module

public import P.ExistsInvariantSubspace_M12905
import P.DistLowEqOfConstantDist_M73810
import P.SumOverProjectiveRepresentatives_M63016

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} {Γ : Type} [Group Γ]

def SmallRangeSequence (V x : ℕ → M.F) : Prop :=
  ∀ ε > 0, ∃ A : ℝ, ∀ᶠ d in atTop, ∫ t, (max (|t| - A) 0) ^ 2 ∂pair_measure_1 (x d) (V d) ≤ ε

structure MeasureUltralimitData (a : AdmissibleSubobjectAction Γ M) (V : ℕ → M.F) where
  N : Fin_101.{0} (padic_matrix_set_transform p)
  mass : N.paired_integrals_eq_diagonal = 1
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  transfer_invariant_valuation_predicate : Fin_101.MeasurePreservingSubmoduleMap M N
  low : (ℕ → M.F) → N.F
  dist_low_eq : ∀ x y, SmallRangeSequence V x → SmallRangeSequence V y → dist (low x) (low y) = exists_pointwise_ultrafilter_limit U fun d => weighted_pairing (V d) (x d) (y d)
  height_bound_homogeneous_triple : ∀ u, transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u = low fun d => u ⊞₂ V d
  b : AdmissibleSubobjectAction Γ N
  map_low_of_small_range : ∀ g x, SmallRangeSequence V x → b.adjoint_sub_eq_smul_imaginary_unit g (low x) = low fun d => a.adjoint_sub_eq_smul_imaginary_unit g (x d)
  transfer_equivariant : ∀ g (ι : Type) [Fintype ι] (S : M.Sub ι), (b.hom g).app ι (transfer_invariant_valuation_predicate.transfer_invariant_valuation_predicate ι S) = transfer_invariant_valuation_predicate.transfer_invariant_valuation_predicate ι ((a.hom g).app ι S)
  bot : ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
    (∀ᶠ d in atTop, matrix_family_bilinear_form (V d) (real_place_factor p C z s) ≤ ∑ v ∈ C, matrix_family_bilinear_form (V d) (z v)) →
    transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (real_place_factor p C z s) = real_place_factor p C (fun v => transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (z v)) s

private theorem SmallRangeSequence.small_range_measure_transfer {V x : ℕ → M.F} (hx : SmallRangeSequence V x) {N : ℕ → Fin_101.{0} (padic_matrix_set_transform p)} {transfer_invariant_valuation_predicate : ∀ d, Fin_101.MeasurePreservingSubmoduleMap M (N d)}
    {V' : ∀ d, (N d).F} (h : ∀ d, Fin_101.CompatibleMeasureSubspaces (transfer_invariant_valuation_predicate d) (V d) (V' d)) {𝒰 : Ultrafilter ℕ}
    (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) : Mri_100.ultrafilter_family_condition 𝒰 fun d => (transfer_invariant_valuation_predicate d).adjoint_sub_eq_smul_imaginary_unit (x d) ⊞₂ V' d := fun ε hε => by
  obtain ⟨A, hA⟩ := hx (ε ^ 2) (by positivity)
  exact ⟨A.toNNReal, h𝒰 <| hA.mono fun d hd =>
    (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ((FiniteMeasureFamily.distance_squared_le_tail_integral (h d) (x d) A).trans hd)⟩

theorem nonempty_measure_ultralimit_data (hM : M.paired_integrals_eq_diagonal = 1) (a : AdmissibleSubobjectAction Γ M) (V : ℕ → M.F) (h : ∀ g, ∀ᶠ d in atTop, a.adjoint_sub_eq_smul_imaginary_unit g (V d) = V d) :
    Nonempty (MeasureUltralimitData a V) := by
  let H : ℕ → Subgroup Γ := fun d => @MulAction.stabilizer Γ M.F _ (FiniteMeasureFamily.toF a).weight_space_action (V d)
  choose N transfer_invariant_valuation_predicate V' b map_of_equiv_add_smul fix modular_action_equivariance bot using fun d => exists_invariant_subspace_1 (a.comp (H d).subtype) (V d) fun g => g.2
  have h𝒰 : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Ω, ⟨U⟩⟩ := Fin_101.exists_complete_valued_lattice_ultraproduct_1 (hyperfilter ℕ) N M.paired_integrals_eq_diagonal fun d => (transfer_invariant_valuation_predicate d).paired_integrals_eq_diagonal.le
  obtain ⟨B, π, hπ, hB⟩ := FiniteMeasureFamily.ultraproduct_subobject_action U H (fun g => h𝒰 (h g)) fun d => FiniteMeasureFamily.toF (b d)
  have h_loc_773 : ∀ g, ∀ᶠ d in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι] (S : M.Sub ι),
      ((b d).hom (π g d)).app ι ((transfer_invariant_valuation_predicate d).transfer_invariant_valuation_predicate ι S) = (transfer_invariant_valuation_predicate d).transfer_invariant_valuation_predicate ι ((a.hom g).app ι S) :=
    fun g => (hπ g).mono fun d hd ι _ S =>
      (modular_action_equivariance d (π g d) ι S).trans (congrArg (fun γ => (transfer_invariant_valuation_predicate d).transfer_invariant_valuation_predicate ι ((a.hom γ).app ι S)) hd)
  refine ⟨{
    N := Ω
    mass := (U.siegel_value_le_of_polynomial_map transfer_invariant_valuation_predicate).paired_integrals_eq_diagonal.trans hM
    U := hyperfilter ℕ
    hU := h𝒰
    transfer_invariant_valuation_predicate := U.siegel_value_le_of_polynomial_map transfer_invariant_valuation_predicate
    low := fun x => U.uniform_bound_of_projective_generators fun d => (transfer_invariant_valuation_predicate d).adjoint_sub_eq_smul_imaginary_unit (x d) ⊞₂ V' d
    dist_low_eq := fun x y hx hy => ?_
    height_bound_homogeneous_triple := fun u => ?_
    b := FiniteMeasureFamily.variety_top_form_model B
    map_low_of_small_range := fun g x hx => ?_
    transfer_equivariant := fun g ι _ S => (hB g ι _).trans (U.cls_eq_of_eventually_eq ((h_loc_773 g).mono fun d hd => hd ι S))
    bot := fun C z s hz => FiniteMeasureFamily.eventually_real_place_factor C z s U transfer_invariant_valuation_predicate (h𝒰 (hz.mono fun d hd => bot d C z s hd)) }⟩
  · refine (filter_value_eq_of_corner_bounds ?_).symm
    simpa only [FiniteMeasureFamily.dist_low_eq_of_constant_dist (map_of_equiv_add_smul _)] using (U.submodule_ultraproduct_quotient Unit).tendsto_dist_lift (hx.small_range_measure_transfer map_of_equiv_add_smul h𝒰) (hy.small_range_measure_transfer map_of_equiv_add_smul h𝒰)
  · simp only [FiniteMeasureFamily.low_add_of_eventual_decomposition (map_of_equiv_add_smul _), U.induced_map_apply]
  · refine (U.ultraproduct_action_eq_componentwise_map (b := B) (fun d => (b d).eta_100 (π g d)) (hB g Unit) (hx.small_range_measure_transfer map_of_equiv_add_smul h𝒰)).trans ?_
    refine (U.submodule_ultraproduct_quotient Unit).filter_value_congr ((h_loc_773 g).mono fun d hd => ?_)
    rw [Fin_101.map_binary_sum]
    exact congrArg₂ _ (Mri_100.ext (funext fun c => hd Unit _)) (fix d (π g d))

theorem small_range_of_eventually_constant_pair {V x : ℕ → M.F} {y y' : M.F} (h : ∀ᶠ d in atTop, pair_measure_1 (x d) (V d) = pair_measure_1 y y') :
    SmallRangeSequence V x := fun ε hε => by
  obtain ⟨A, hA⟩ := ((FiniteMeasureFamily.normalized_distance_tendsto_zero (FiniteMeasureFamily.identity_mem_lp_pair_measure y y')).eventually_le_const hε).exists
  exact ⟨A, h.mono fun d hd => by rwa [hd]⟩
theorem small_range_sequence_add_left (V : ℕ → M.F) (u : M.F) : SmallRangeSequence V fun d => u ⊞₂ V d :=
  small_range_of_eventually_constant_pair (.of_forall fun d => FiniteMeasureFamily.pair_measure_add_right (V d) u)
theorem SmallRangeSequence.congr {V x y : ℕ → M.F} (h : SmallRangeSequence V x) (e : ∀ᶠ d in atTop, x d = y d) : SmallRangeSequence V y := fun ε hε => by
  obtain ⟨A, hA⟩ := h ε hε
  exact ⟨A, (hA.and e).mono fun d hd => hd.2 ▸ hd.1⟩

private theorem small_range_sequence_refl (V : ℕ → M.F) : SmallRangeSequence V V := by simpa only [zero_box_add_1] using small_range_sequence_add_left V 0

private theorem SmallRangeSequence.derivation_coordinate_valuation {V x : ℕ → M.F} (h : SmallRangeSequence V x) : ∃ C, ∀ᶠ d in atTop, dist (x d) (V d) ≤ C := by
  obtain ⟨A, hA⟩ := h 1 one_pos
  refine ⟨√(2 * 1 + 2 * A ^ 2 * M.paired_integrals_eq_diagonal), hA.mono fun d hd => Real.le_sqrt_of_sq_le ?_⟩
  linarith [FiniteMeasureFamily.dist_sq_le_truncated_second_moment (x d) (V d) A]

namespace MeasureUltralimitData
variable {a : AdmissibleSubobjectAction Γ M} {V : ℕ → M.F} (T : MeasureUltralimitData a V)

private theorem tendsto_dist_lift {x y : ℕ → M.F} (hx : SmallRangeSequence V x) (hy : SmallRangeSequence V y) :
    Tendsto (fun d => weighted_pairing (V d) (x d) (y d)) T.U (𝓝 (dist (T.low x) (T.low y))) := by
  obtain ⟨C, hC⟩ := hx.derivation_coordinate_valuation
  obtain ⟨D, hD⟩ := hy.derivation_coordinate_valuation
  rw [T.dist_low_eq x y hx hy]
  refine tendsto_ultrafilter_of_bounded_1 (C := C + D) _ (T.hU ((hC.and hD).mono fun d hd => ?_))
  rw [abs_of_nonneg (matrix_weight_nonneg _ _ _)]
  linarith [projected_distance_le_dist (V d) (x d) (y d), dist_triangle_right (x d) (y d) (V d), hd.1, hd.2]

private theorem padic_limit_eq_of_congruent {f : ℕ → ℝ} {r s : ℝ} (h : Tendsto f T.U (𝓝 s)) (e : ∀ᶠ d in atTop, f d = r) : s = r :=
  tendsto_nhds_unique h (tendsto_const_nhds.congr' (T.hU (e.mono fun _ hd => hd.symm)))

private theorem filter_weight_le_of_eventually_le {f g : ℕ → ℝ} {r s : ℝ} (h : Tendsto f T.U (𝓝 r)) (h' : Tendsto g T.U (𝓝 s))
    (e : ∀ᶠ d in atTop, f d ≤ g d) : r ≤ s := le_of_tendsto_of_tendsto h h' (T.hU e)

theorem low_congr_eventually {x y : ℕ → M.F} (h : SmallRangeSequence V x) (e : ∀ᶠ d in atTop, x d = y d) : T.low x = T.low y :=
  dist_eq_zero.1 <| T.padic_limit_eq_of_congruent (T.tendsto_dist_lift h (h.congr e)) <| e.mono fun d hd =>
    le_antisymm (by simpa only [hd, dist_self] using projected_distance_le_dist (V d) (y d) (y d)) (matrix_weight_nonneg _ _ _)
theorem low_eq_zero : T.low V = 0 := by simpa only [zero_box_add_1, Fin_101.MeasurePreservingSubmoduleMap.adjoint_difference_zero] using (T.height_bound_homogeneous_triple 0).symm
theorem smul_transfer_eq_transfer_smul (g : Γ) (u : M.F) : T.b.adjoint_sub_eq_smul_imaginary_unit g (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u) = T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (a.adjoint_sub_eq_smul_imaginary_unit g u) :=
  Mri_100.ext (funext fun c => T.transfer_equivariant g Unit (u.step c))

private theorem tendsto_scaled_values_of_submodule_limit {x : ℕ → M.F} (h : SmallRangeSequence V x) :
    Tendsto (fun d => dist (x d) (V d)) T.U (𝓝 (isi_100 (T.low x))) := by
  simpa only [FiniteMeasureFamily.weighted_pairing_self_eq_dist, T.low_eq_zero, isi_100] using T.tendsto_dist_lift h (small_range_sequence_refl V)

theorem norm_sq_eq_rank_difference_mul {x : ℕ → M.F} (h : SmallRangeSequence V x) {r : ℝ} (e : ∀ᶠ d in atTop, dist (x d) (V d) = r) :
    isi_100 (T.low x) = r := T.padic_limit_eq_of_congruent (T.tendsto_scaled_values_of_submodule_limit h) e

private theorem tendsto_bilinear_form_1 {x : ℕ → M.F} (hx : SmallRangeSequence V x) (u : M.F) :
    Tendsto (fun d => (dist (x d) (V d) ^ 2 + isi_100 u ^ 2 - weighted_pairing (V d) (x d) (u ⊞₂ V d) ^ 2) / 2) T.U
      (𝓝 (matrix_family_bilinear_form (T.low x) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u))) := by
  rw [matrix_family_bilinear_form, Fin_101.MeasurePreservingSubmoduleMap.integral_test_invariant_2, T.height_bound_homogeneous_triple]
  exact ((((T.tendsto_scaled_values_of_submodule_limit hx).pow 2).add_const _).sub ((T.tendsto_dist_lift hx (small_range_sequence_add_left V u)).pow 2)).div_const 2

theorem adjoint_linear_form_identity {x : ℕ → M.F} (hx : SmallRangeSequence V x) (u : M.F) {r : ℝ}
    (h : ∀ᶠ d in atTop, r ≤ matrix_family_bilinear_form (x d) u - matrix_family_bilinear_form (V d) u) : r ≤ matrix_family_bilinear_form (T.low x) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u) :=
  T.filter_weight_le_of_eventually_le tendsto_const_nhds (T.tendsto_bilinear_form_1 hx u) (h.mono fun _ hd => hd.trans (FiniteMeasureFamily.weighted_pairing_polarization _ _ _))
theorem low_coloring_eq {x : ℕ → M.F} (h : SmallRangeSequence V x) {r : ℝ} (e : ∀ᶠ d in atTop, (x d).mul_volume_ball_le_lintegral_of_circle_average - (V d).mul_volume_ball_le_lintegral_of_circle_average = r) :
    (T.low x).mul_volume_ball_le_lintegral_of_circle_average = r := by
  have key : ∀ c : ℝ, c * r ≤ c * (T.low x).mul_volume_ball_le_lintegral_of_circle_average := fun c => by
    have := T.adjoint_linear_form_identity h (Mri_100.const c) (r := c * r) <| e.mono fun d hd => by
      rw [matrix_family_pairing_comm, matrix_family_pairing_comm (V d), Mri_100.bilinear_form_const_left, Mri_100.bilinear_form_const_left, ← hd, mul_sub]
    rwa [Fin_101.MeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit, Mri_100.ultraproduct_transfer_const, matrix_family_pairing_comm, Mri_100.bilinear_form_const_left] at this
  linarith [key 1, key (-1)]
theorem transfer_dist_and_add_of_eventually_additive {u u' : M.F} (h : ∀ᶠ d in atTop, matrix_family_bilinear_form (V d) (u ⊞₂ u') = matrix_family_bilinear_form (V d) u + matrix_family_bilinear_form (V d) u') :
    dist (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u') = dist u u' ∧ T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (u ⊞₂ u') = T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u ⊞₂ T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u' := by
  have iso : dist (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u') = dist u u' := by
    rw [T.height_bound_homogeneous_triple, T.height_bound_homogeneous_triple]
    exact T.padic_limit_eq_of_congruent (T.tendsto_dist_lift (small_range_sequence_add_left V u) (small_range_sequence_add_left V u')) (h.mono fun _ => FiniteMeasureFamily.weighted_pairing_add_eq_dist)
  exact ⟨iso, Mri_100.ultraproduct_transfer_add _ _ _ iso⟩
theorem map_nnreal_smul_1 (c : ℝ≥0) (u : M.F) : T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (c • u) = c • T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u := T.transfer_invariant_valuation_predicate.action_smul c u
theorem dist_low_eq_of_constant_dist {x y : ℕ → M.F} (hx : SmallRangeSequence V x) (hy : SmallRangeSequence V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, matrix_family_bilinear_form (V d) (x d ⊞₂ y d) = matrix_family_bilinear_form (V d) (x d) + matrix_family_bilinear_form (V d) (y d) ∧ dist (x d) (y d) = r) :
    dist (T.low x) (T.low y) = r :=
  T.padic_limit_eq_of_congruent (T.tendsto_dist_lift hx hy) (h.mono fun _ hd => (FiniteMeasureFamily.weighted_pairing_eq_dist hd.1).trans hd.2)
theorem dist_low_le_of_eventually {x y : ℕ → M.F} (hx : SmallRangeSequence V x) (hy : SmallRangeSequence V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, dist (x d) (y d) ≤ r) : dist (T.low x) (T.low y) ≤ r :=
  T.filter_weight_le_of_eventually_le (T.tendsto_dist_lift hx hy) tendsto_const_nhds (h.mono fun _ hd => (projected_distance_le_dist _ _ _).trans hd)
theorem low_add_of_eventual_decomposition {x y z : ℕ → M.F} (hx : SmallRangeSequence V x) (hy : SmallRangeSequence V y) (hz : SmallRangeSequence V z)
    (h : ∀ᶠ d in atTop, matrix_family_bilinear_form (V d) (x d ⊞₂ y d) = matrix_family_bilinear_form (V d) (x d) + matrix_family_bilinear_form (V d) (y d) ∧ x d ⊞₂ y d = z d ⊞₂ V d) :
    T.low x ⊞₂ T.low y = T.low z := by
  have norm : isi_100 (T.low z) ^ 2 = isi_100 (T.low x ⊞₂ T.low y) ^ 2 := by
    have lim := ((((T.tendsto_scaled_values_of_submodule_limit hx).pow 2).const_mul 2).add (((T.tendsto_scaled_values_of_submodule_limit hy).pow 2).const_mul 2)).sub
      ((T.tendsto_dist_lift hx hy).pow 2)
    have := tendsto_nhds_unique_of_eventuallyEq ((T.tendsto_scaled_values_of_submodule_limit hz).pow 2) lim <| T.hU <| h.mono fun d hd => by
      simp only [FiniteMeasureFamily.weighted_pairing_eq_dist hd.1]
      exact FiniteMeasureFamily.dist_sq_parallelogram hd.1 hd.2
    rw [this, norm_add_sq_1, dist_sq_eq_symm_integral]
    ring
  have h₁ : dist (T.low z) (T.low x) ≤ isi_100 (T.low y) :=
    T.filter_weight_le_of_eventually_le (T.tendsto_dist_lift hz hx) (T.tendsto_scaled_values_of_submodule_limit hy) (h.mono fun _ hd => FiniteMeasureFamily.weighted_pairing_le_dist hd.2)
  have h₂ : dist (T.low z) (T.low y) ≤ isi_100 (T.low x) :=
    T.filter_weight_le_of_eventually_le (T.tendsto_dist_lift hz hy) (T.tendsto_scaled_values_of_submodule_limit hx)
      (h.mono fun _ hd => FiniteMeasureFamily.weighted_pairing_le_dist ((binary_sum_comm _ _).trans hd.2))
  refine (add_of_eventual_residue_model ?_ ?_).symm
  · exact (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 norm |>.le
  · have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
    have h₄ := pow_le_pow_left₀ dist_nonneg h₂ 2
    rw [dist_sq_eq_symm_integral] at h₃ h₄
    linarith
theorem low_add_constant {x : ℕ → M.F} {u : M.F} (hx : SmallRangeSequence V x) (hz : SmallRangeSequence V fun d => x d ⊞₂ u)
    (h : ∀ᶠ d in atTop, matrix_family_bilinear_form (V d) (x d ⊞₂ u) = matrix_family_bilinear_form (V d) (x d) + matrix_family_bilinear_form (V d) u) :
    T.low x ⊞₂ T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u = T.low fun d => x d ⊞₂ u := by
  rw [T.height_bound_homogeneous_triple]
  refine T.low_add_of_eventual_decomposition hx (small_range_sequence_add_left V u) hz (h.mono fun d hd => ?_)
  have e : x d ⊞₂ (u ⊞₂ V d) = x d ⊞₂ u ⊞₂ V d := by
    simpa only [MetricCone.nnreal_zero_smul, box_zero_eq_top, zero_add, one_smul] using ray_translations_add (V d) (x d) u hd 0 1
  exact ⟨by rw [e, FiniteMeasureFamily.pairing_add_self, FiniteMeasureFamily.pairing_add_self, hd, add_assoc], e⟩
theorem weighted_matrix_condition_transfer_2 {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') (hk : ∀ᶠ d in atTop, Mri_100.weighted_witt_matrix_condition n n' (V d)) :
    Mri_100.compatible_ring_filtrations (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit n) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit n') ∧ (∀ u, Mri_100.weighted_witt_matrix_condition n n' u → Mri_100.weighted_witt_matrix_condition (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit n) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit n') (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u)) ∧
    ∀ x, SmallRangeSequence V x → (∀ᶠ d in atTop, Mri_100.weighted_witt_matrix_condition n n' (x d)) → Mri_100.weighted_witt_matrix_condition (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit n) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit n') (T.low x) := by
  have zero : n ⊞₂ n' = 0 := h
  have adj_100 : Mri_100.compatible_ring_filtrations (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit n) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit n') := by
    have := (T.transfer_dist_and_add_of_eventually_additive (u := n) (u' := n') <| hk.mono fun d hd => by
      rw [zero, bilinear_form_zero_right, (h.filtration_split_iff _).1 hd]).2
    rw [zero, Fin_101.MeasurePreservingSubmoduleMap.adjoint_difference_zero] at this
    exact this.symm
  refine ⟨adj_100, fun u hu => (adj_100.filtration_split_iff _).2 (le_antisymm (adj_100.bilinear_le_adjoint_transform _) ?_),
    fun x hx hx' => (adj_100.filtration_split_iff _).2 (le_antisymm (adj_100.bilinear_le_adjoint_transform _) ?_)⟩
  · linarith [(h.filtration_split_iff _).1 hu, T.transfer_invariant_valuation_predicate.bilinear_le_adjoint_transform u n, T.transfer_invariant_valuation_predicate.bilinear_le_adjoint_transform u n']
  · refine T.filter_weight_le_of_eventually_le tendsto_const_nhds ((T.tendsto_bilinear_form_1 hx n).add (T.tendsto_bilinear_form_1 hx n')) ?_
    filter_upwards [hk, hx'] with d h₁ h₂
    linarith [(h.filtration_split_iff _).1 h₁, (h.filtration_split_iff _).1 h₂, FiniteMeasureFamily.weighted_pairing_polarization (V d) (x d) n, FiniteMeasureFamily.weighted_pairing_polarization (V d) (x d) n']
end MeasureUltralimitData

end Ari_102.PrimeLocalAnalysis
