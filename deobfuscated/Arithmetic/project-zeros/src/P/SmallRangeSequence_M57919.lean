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
  dist_low_eq : ∀ x y, SmallRangeSequence V x → SmallRangeSequence V y →
    dist (low x) (low y) = exists_pointwise_ultrafilter_limit U fun d => weighted_pairing (V d) (x d) (y d)
  height_bound_homogeneous_triple : ∀ u, transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u = low fun d => u ⊞₂ V d
  b : AdmissibleSubobjectAction Γ N
  map_low_of_small_range : ∀ g x, SmallRangeSequence V x → b.adjoint_sub_eq_smul_imaginary_unit g (low x) = low fun d => a.adjoint_sub_eq_smul_imaginary_unit g (x d)
  transfer_equivariant : ∀ g (ι : Type) [Fintype ι] (S : M.Sub ι),
    (b.hom g).app ι (transfer_invariant_valuation_predicate.transfer_invariant_valuation_predicate ι S) = transfer_invariant_valuation_predicate.transfer_invariant_valuation_predicate ι ((a.hom g).app ι S)
  bot : ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
    (∀ᶠ d in atTop, matrix_family_bilinear_form (V d) (real_place_factor p C z s) ≤ ∑ v ∈ C, matrix_family_bilinear_form (V d) (z v)) →
    transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (real_place_factor p C z s) = real_place_factor p C (fun v => transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (z v)) s

theorem nonempty_measure_ultralimit_data (hM : M.paired_integrals_eq_diagonal = 1) (a : AdmissibleSubobjectAction Γ M) (V : ℕ → M.F)
    (h : ∀ g, ∀ᶠ d in atTop, a.adjoint_sub_eq_smul_imaginary_unit g (V d) = V d) : Nonempty (MeasureUltralimitData a V) := by
  let H : ℕ → Subgroup Γ := fun d =>
    @MulAction.stabilizer Γ M.F _ (FiniteMeasureFamily.toF a).weight_space_action (V d)
  choose N transfer_invariant_valuation_predicate V' b map_of_equiv_add_smul fix modular_action_equivariance bot using fun d =>
    exists_invariant_subspace_1 (a.comp (H d).subtype) (V d) fun g => g.2
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Ω, ⟨U⟩⟩ := Fin_101.exists_complete_valued_lattice_ultraproduct_1 𝒰 N M.paired_integrals_eq_diagonal fun d => (transfer_invariant_valuation_predicate d).paired_integrals_eq_diagonal.le
  obtain ⟨B, π, hπ, hB⟩ :=
    FiniteMeasureFamily.ultraproduct_subobject_action U H (fun g => h𝒰 (h g)) fun d => FiniteMeasureFamily.toF (b d)
  have small_range_measure_transfer : ∀ x, SmallRangeSequence V x → Mri_100.ultrafilter_family_condition 𝒰 fun d => (transfer_invariant_valuation_predicate d).adjoint_sub_eq_smul_imaginary_unit (x d) ⊞₂ V' d := fun x hx ε hε => by
    obtain ⟨A, hA⟩ := hx (ε ^ 2) (by positivity)
    refine ⟨A.toNNReal,
      h𝒰 (hA.mono fun d hd => (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_)⟩
    rw [Mri_100.dist_truncate_sq, FiniteMeasureFamily.filtration_measure_eq_pair_measure (map_of_equiv_add_smul d)]
    exact (integral_mono (FiniteMeasureFamily.integrable_sq_positive_tail (FiniteMeasureFamily.identity_mem_lp_pair_measure _ _) _)
      (FiniteMeasureFamily.integrable_sq_positive_tail (FiniteMeasureFamily.identity_mem_lp_pair_measure _ _) A) fun t =>
        pow_le_pow_left₀ (le_max_right _ _)
          (max_le_max (by linarith [Real.le_coe_toNNReal A]) le_rfl) 2).trans hd
  refine ⟨{ N := Ω
            mass := tendsto_nhds_unique U.tendsto_scaled_residue_pairing
              (tendsto_const_nhds.congr fun d => ((transfer_invariant_valuation_predicate d).paired_integrals_eq_diagonal.trans hM).symm)
            U := 𝒰, hU := h𝒰, transfer_invariant_valuation_predicate := U.siegel_value_le_of_polynomial_map transfer_invariant_valuation_predicate
            low := fun x => U.uniform_bound_of_projective_generators fun d => (transfer_invariant_valuation_predicate d).adjoint_sub_eq_smul_imaginary_unit (x d) ⊞₂ V' d
            dist_low_eq := fun x y hx hy => ((((U.submodule_ultraproduct_quotient Unit).tendsto_dist_lift (small_range_measure_transfer x hx) (small_range_measure_transfer y hy)).congr
              fun d => FiniteMeasureFamily.dist_low_eq_of_constant_dist (map_of_equiv_add_smul d) (x d) (y d)).limUnder_eq).symm
            height_bound_homogeneous_triple := fun u => (U.induced_map_apply transfer_invariant_valuation_predicate u).trans
              (congrArg U.uniform_bound_of_projective_generators (funext fun d => (FiniteMeasureFamily.low_add_of_eventual_decomposition (map_of_equiv_add_smul d) u).symm))
            b := ⟨B.toAdmissibleSubobjectAction, B.eta_100⟩
            map_low_of_small_range := fun g x hx => ?_
            transfer_equivariant := fun g ι _ S => ?_
            bot := fun C z s hV => FiniteMeasureFamily.eventually_real_place_factor C z s U transfer_invariant_valuation_predicate
              (h𝒰 (hV.mono fun d hd => bot d C z s hd)) }⟩
  · refine (U.ultraproduct_action_eq_componentwise_map (b := B) (φ := fun d => (b d).hom (π g d)) (fun d => (b d).eta_100 _)
      (hB g Unit) (small_range_measure_transfer x hx)).trans
        ((U.submodule_ultraproduct_quotient Unit).filter_value_congr ((hπ g).mono fun d hd => ?_))
    generalize π g d = k at hd ⊢; subst hd
    rw [Fin_101.map_binary_sum]
    exact congrArg₂ (· ⊞₂ ·) (Mri_100.ext (funext fun c => modular_action_equivariance d k Unit _)) (fix d k)
  · rw [U.transfer_product_apply, U.transfer_product_apply]
    refine (hB g ι _).trans (U.cls_eq_of_eventually_eq ((hπ g).mono fun d hd => ?_))
    generalize π g d = k at hd ⊢; subst hd
    exact modular_action_equivariance d k ι S

theorem small_range_of_eventually_constant_pair {V x : ℕ → M.F} {y y' : M.F}
    (h : ∀ᶠ d in atTop, pair_measure_1 (x d) (V d) = pair_measure_1 y y') : SmallRangeSequence V x := fun ε hε => by
  obtain ⟨A, hA⟩ := ((FiniteMeasureFamily.normalized_distance_tendsto_zero (FiniteMeasureFamily.identity_mem_lp_pair_measure y y')).eventually
    (ge_mem_nhds hε)).exists
  exact ⟨A, h.mono fun d hd => hd ▸ hA⟩

theorem small_range_sequence_add_left (V : ℕ → M.F) (u : M.F) : SmallRangeSequence V fun d => u ⊞₂ V d :=
  small_range_of_eventually_constant_pair (Eventually.of_forall fun d => FiniteMeasureFamily.pair_measure_add_right (V d) u)

theorem SmallRangeSequence.congr {V x y : ℕ → M.F} (h : SmallRangeSequence V x) (e : ∀ᶠ d in atTop, x d = y d) : SmallRangeSequence V y :=
  fun ε hε => (h ε hε).imp fun _ hA => (hA.and e).mono fun _ ⟨hd, hxy⟩ => hxy ▸ hd

namespace MeasureUltralimitData

variable {a : AdmissibleSubobjectAction Γ M} {V : ℕ → M.F} (T : MeasureUltralimitData a V)

private theorem small_range_eventually_bounded {x : ℕ → M.F} (hx : SmallRangeSequence V x) :
    ∃ C : ℝ, ∀ᶠ d in atTop, dist (x d) (V d) ≤ C := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨3 + 2 * A ^ 2 * M.paired_integrals_eq_diagonal, hA.mono fun d hd => ?_⟩
  nlinarith [FiniteMeasureFamily.dist_sq_le_truncated_second_moment (x d) (V d) A, sq_nonneg (dist (x d) (V d) - 1)]

private theorem tendsto_weighted_pairing {x y : ℕ → M.F} (hx : SmallRangeSequence V x) (hy : SmallRangeSequence V y) :
    Tendsto (fun d => weighted_pairing (V d) (x d) (y d)) T.U (𝓝 (dist (T.low x) (T.low y))) := by
  obtain ⟨C, hC⟩ := small_range_eventually_bounded hx
  obtain ⟨C', hC'⟩ := small_range_eventually_bounded hy
  rw [T.dist_low_eq x y hx hy]
  refine tendsto_ultrafilter_of_bounded_1 T.U (C := C + C') (T.hU ((hC.and hC').mono fun d hd => ?_))
  rw [abs_of_nonneg (matrix_weight_nonneg _ _ _)]
  exact (weighted_dist_triangle _ _ _ _).trans (add_le_add ((projected_distance_le_dist _ _ _).trans hd.1)
    ((projected_distance_le_dist _ _ _).trans (by rw [dist_comm]; exact hd.2)))

theorem low_eq_zero : T.low V = 0 := by
  simpa only [zero_box_add_1, Fin_101.MeasurePreservingSubmoduleMap.adjoint_difference_zero] using (T.height_bound_homogeneous_triple 0).symm

private theorem tendsto_dist_to_limit_norm {x : ℕ → M.F} (hx : SmallRangeSequence V x) :
    Tendsto (fun d => dist (x d) (V d)) T.U (𝓝 (isi_100 (T.low x))) := by
  have e := tendsto_weighted_pairing T hx
    ((small_range_sequence_add_left V 0).congr (.of_forall fun d => zero_box_add_1 (V d)))
  rw [T.low_eq_zero] at e
  simpa only [FiniteMeasureFamily.weighted_pairing_eq_dist (FiniteMeasureFamily.pairing_add_self _ _), isi_100] using e

private theorem small_range_sequence_transfer {x : ℕ → M.F} (hx : SmallRangeSequence V x) (u : M.F) :
    Tendsto (fun d => (dist (x d) (V d) ^ 2 + isi_100 u ^ 2 - weighted_pairing (V d) (x d) (u ⊞₂ V d) ^ 2) / 2)
      T.U (𝓝 (matrix_family_bilinear_form (T.low x) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u))) := by
  rw [matrix_family_bilinear_form, Fin_101.MeasurePreservingSubmoduleMap.integral_test_invariant_2, T.height_bound_homogeneous_triple u]
  exact ((((tendsto_dist_to_limit_norm T hx).pow 2).add_const _).sub
    ((tendsto_weighted_pairing T hx (small_range_sequence_add_left V u)).pow 2)).div_const 2

theorem smul_transfer_eq_transfer_smul (g : Γ) (u : M.F) : T.b.adjoint_sub_eq_smul_imaginary_unit g (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u) = T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (a.adjoint_sub_eq_smul_imaginary_unit g u) :=
  Mri_100.ext (funext fun t => T.transfer_equivariant g Unit (u.step t))

theorem norm_sq_eq_rank_difference_mul {x : ℕ → M.F} (h : SmallRangeSequence V x) {r : ℝ} (e : ∀ᶠ d in atTop, dist (x d) (V d) = r) :
    isi_100 (T.low x) = r :=
  tendsto_nhds_unique (tendsto_dist_to_limit_norm T h)
    (tendsto_const_nhds.congr' ((e.filter_mono T.hU).mono fun _ hd => hd.symm))

theorem adjoint_linear_form_identity {x : ℕ → M.F} (hx : SmallRangeSequence V x) (u : M.F) {r : ℝ}
    (h : ∀ᶠ d in atTop, r ≤ matrix_family_bilinear_form (x d) u - matrix_family_bilinear_form (V d) u) : r ≤ matrix_family_bilinear_form (T.low x) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u) :=
  ge_of_tendsto (small_range_sequence_transfer T hx u)
    ((h.filter_mono T.hU).mono fun d hd => hd.trans (FiniteMeasureFamily.weighted_pairing_polarization (V d) (x d) u))

theorem low_coloring_eq {x : ℕ → M.F} (h : SmallRangeSequence V x) {r : ℝ}
    (e : ∀ᶠ d in atTop, (x d).mul_volume_ball_le_lintegral_of_circle_average - (V d).mul_volume_ball_le_lintegral_of_circle_average = r) : (T.low x).mul_volume_ball_le_lintegral_of_circle_average = r := by
  have k : ∀ c : ℝ, T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (Mri_100.const c) = Mri_100.const c := fun c => Mri_100.ultraproduct_transfer_const _ _ _ c
  have cont_diff_at_pairing : ∀ (z : M.F) (c : ℝ), matrix_family_bilinear_form z (Mri_100.const c) = c * z.mul_volume_ball_le_lintegral_of_circle_average := fun z c => by
    rw [matrix_family_pairing_comm, Mri_100.bilinear_form_const_left]
  have a1 := T.adjoint_linear_form_identity h (Mri_100.const 1) (r := r) (e.mono fun d hd => by rw [cont_diff_at_pairing, cont_diff_at_pairing]; linarith)
  have a2 :=
    T.adjoint_linear_form_identity h (Mri_100.const (-1)) (r := -r) (e.mono fun d hd => by rw [cont_diff_at_pairing, cont_diff_at_pairing]; linarith)
  rw [k, matrix_family_pairing_comm, Mri_100.bilinear_form_const_left] at a1 a2
  linarith

theorem transfer_dist_and_add_of_eventually_additive {u u' : M.F} (h : ∀ᶠ d in atTop, matrix_family_bilinear_form (V d) (u ⊞₂ u') = matrix_family_bilinear_form (V d) u + matrix_family_bilinear_form (V d) u') :
    dist (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u') = dist u u' ∧
      T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (u ⊞₂ u') = T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u ⊞₂ T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u' := by
  have d1 : dist (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u') = dist u u' := by
    rw [T.height_bound_homogeneous_triple u, T.height_bound_homogeneous_triple u']
    exact tendsto_nhds_unique (tendsto_weighted_pairing T (small_range_sequence_add_left V u) (small_range_sequence_add_left V u'))
      (tendsto_const_nhds.congr'
        ((h.filter_mono T.hU).mono fun d hd => (FiniteMeasureFamily.weighted_pairing_add_eq_dist hd).symm))
  exact ⟨d1, T.transfer_invariant_valuation_predicate.shadow_map_add_pair (by simp only [matrix_family_bilinear_form, Fin_101.MeasurePreservingSubmoduleMap.integral_test_invariant_2, d1])⟩

theorem map_nnreal_smul_1 (c : ℝ≥0) (u : M.F) : T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (c • u) = c • T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u := T.transfer_invariant_valuation_predicate.action_smul c u

theorem dist_low_eq_of_constant_dist {x y : ℕ → M.F} (hx : SmallRangeSequence V x) (hy : SmallRangeSequence V y) {r : ℝ}
    (h : ∀ᶠ d in atTop,
      matrix_family_bilinear_form (V d) (x d ⊞₂ y d) = matrix_family_bilinear_form (V d) (x d) + matrix_family_bilinear_form (V d) (y d) ∧ dist (x d) (y d) = r) :
    dist (T.low x) (T.low y) = r :=
  tendsto_nhds_unique (tendsto_weighted_pairing T hx hy) (tendsto_const_nhds.congr'
    ((h.filter_mono T.hU).mono fun _ hd => ((FiniteMeasureFamily.weighted_pairing_eq_dist hd.1).trans hd.2).symm))

theorem dist_low_le_of_eventually {x y : ℕ → M.F} (hx : SmallRangeSequence V x) (hy : SmallRangeSequence V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, dist (x d) (y d) ≤ r) : dist (T.low x) (T.low y) ≤ r :=
  le_of_tendsto (tendsto_weighted_pairing T hx hy)
    ((h.filter_mono T.hU).mono fun _ hd => (projected_distance_le_dist _ _ _).trans hd)

theorem low_congr_eventually {x y : ℕ → M.F} (h : SmallRangeSequence V x) (e : ∀ᶠ d in atTop, x d = y d) :
    T.low x = T.low y :=
  dist_le_zero.1 (T.dist_low_le_of_eventually h (h.congr e) (e.mono fun d hd => by rw [hd, dist_self]))

theorem low_add_of_eventual_decomposition {x y z : ℕ → M.F} (hx : SmallRangeSequence V x) (hy : SmallRangeSequence V y) (hz : SmallRangeSequence V z)
    (h : ∀ᶠ d in atTop,
      matrix_family_bilinear_form (V d) (x d ⊞₂ y d) = matrix_family_bilinear_form (V d) (x d) + matrix_family_bilinear_form (V d) (y d) ∧ x d ⊞₂ y d = z d ⊞₂ V d) :
    T.low x ⊞₂ T.low y = T.low z := by
  have ta := tendsto_dist_to_limit_norm T hx
  have tb := tendsto_dist_to_limit_norm T hy
  have ev := h.filter_mono T.hU
  have hz2 : isi_100 (T.low z) ^ 2 =
      2 * isi_100 (T.low x) ^ 2 + 2 * isi_100 (T.low y) ^ 2 - dist (T.low x) (T.low y) ^ 2 :=
    tendsto_nhds_unique ((tendsto_dist_to_limit_norm T hz).pow 2)
      ((((ta.pow 2).const_mul 2).add ((tb.pow 2).const_mul 2)).sub
        ((tendsto_weighted_pairing T hx hy).pow 2) |>.congr' (ev.mono fun d hd => by
          dsimp only; rw [FiniteMeasureFamily.weighted_pairing_eq_dist hd.1, FiniteMeasureFamily.dist_sq_parallelogram hd.1 hd.2]))
  have hn : isi_100 (T.low x ⊞₂ T.low y) ^ 2 = isi_100 (T.low z) ^ 2 := by rw [norm_add_sq_1, hz2, matrix_family_bilinear_form]; ring
  have d1 : dist (T.low z) (T.low x) ≤ isi_100 (T.low y) :=
    le_of_tendsto_of_tendsto (tendsto_weighted_pairing T hz hx) tb
      (ev.mono fun d hd => FiniteMeasureFamily.weighted_pairing_le_dist hd.2)
  have d2 : dist (T.low z) (T.low y) ≤ isi_100 (T.low x) :=
    le_of_tendsto_of_tendsto (tendsto_weighted_pairing T hz hy) ta
      (ev.mono fun d hd => FiniteMeasureFamily.weighted_pairing_le_dist ((binary_sum_comm _ _).trans hd.2))
  refine (add_of_eventual_residue_model ((pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 hn).ge ?_).symm
  rw [hn, matrix_family_bilinear_form, matrix_family_bilinear_form]
  nlinarith [hn, pow_le_pow_left₀ dist_nonneg d1 2, pow_le_pow_left₀ dist_nonneg d2 2]

theorem low_add_constant {x : ℕ → M.F} {u : M.F} (hx : SmallRangeSequence V x) (hz : SmallRangeSequence V fun d => x d ⊞₂ u)
    (h : ∀ᶠ d in atTop, matrix_family_bilinear_form (V d) (x d ⊞₂ u) = matrix_family_bilinear_form (V d) (x d) + matrix_family_bilinear_form (V d) u) :
    T.low x ⊞₂ T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u = T.low fun d => x d ⊞₂ u := by
  rw [T.height_bound_homogeneous_triple u]
  refine T.low_add_of_eventual_decomposition hx (small_range_sequence_add_left V u) hz (h.mono fun d hd => ?_)
  have r := ray_translations_add (V d) (x d) u hd 0 1
  simp only [MetricCone.nnreal_zero_smul, one_smul, box_zero_eq_top, zero_add] at r
  refine ⟨?_, r⟩
  rw [r, FiniteMeasureFamily.pairing_add_self, hd, FiniteMeasureFamily.pairing_add_self]
  ring

theorem weighted_matrix_condition_transfer_2 {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') (hk : ∀ᶠ d in atTop, Mri_100.weighted_witt_matrix_condition n n' (V d)) :
    Mri_100.compatible_ring_filtrations (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit n) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit n') ∧
    (∀ u, Mri_100.weighted_witt_matrix_condition n n' u → Mri_100.weighted_witt_matrix_condition (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit n) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit n') (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u)) ∧
    ∀ x, SmallRangeSequence V x → (∀ᶠ d in atTop, Mri_100.weighted_witt_matrix_condition n n' (x d)) →
      Mri_100.weighted_witt_matrix_condition (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit n) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit n') (T.low x) := by
  have h0 : n ⊞₂ n' = 0 := h
  have adj_100 : Mri_100.compatible_ring_filtrations (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit n) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit n') := by
    have g := (T.transfer_dist_and_add_of_eventually_additive (u := n) (u' := n') (hk.mono fun d hd => ?_)).2
    · show T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit n ⊞₂ T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit n' = 0
      rw [← g, h0, Fin_101.MeasurePreservingSubmoduleMap.adjoint_difference_zero]
    · rw [h0, (h.filtration_split_iff (V d)).1 hd]; simp [matrix_family_bilinear_form, isi_100]
  have low : ∀ x, SmallRangeSequence V x → (∀ᶠ d in atTop, Mri_100.weighted_witt_matrix_condition n n' (x d)) →
      Mri_100.weighted_witt_matrix_condition (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit n) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit n') (T.low x) := fun x hx hxk => by
    rw [adj_100.filtration_split_iff]
    refine le_antisymm (bilinear_add_nonpos_of_sum_zero adj_100 _)
      (ge_of_tendsto ((small_range_sequence_transfer T hx n).add (small_range_sequence_transfer T hx n'))
        (((hxk.filter_mono T.hU).and (hk.filter_mono T.hU)).mono fun d hd => ?_))
    linarith [FiniteMeasureFamily.weighted_pairing_polarization (V d) (x d) n, FiniteMeasureFamily.weighted_pairing_polarization (V d) (x d) n',
      (h.filtration_split_iff _).1 hd.1, (h.filtration_split_iff _).1 hd.2]
  refine ⟨adj_100, fun u hu => ?_, low⟩
  rw [T.height_bound_homogeneous_triple u]
  exact low _ (small_range_sequence_add_left V u) (hk.mono fun d hd => h.weighted_matrix_condition_add_2 hu hd)

end MeasureUltralimitData

end Ari_102.PrimeLocalAnalysis
