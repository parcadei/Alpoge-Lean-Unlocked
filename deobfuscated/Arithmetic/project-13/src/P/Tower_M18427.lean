import P.LiftedFieldBasisOfWitt_M62413
import P.ExistsIndependentSubfamilySpanEq_M81718
import P.LiftedBasisMatrixAction_M93689
import P.IndependentSumMatrixEstimate_M60458
import P.FiltrationSumTranslate_M09841
import P.SubmodulePreorder_M60356
import P.ExistsRelationWithNonzeroConstant_M11504
import P.GeodesicFunctionalEstimate_M76112

namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1

theorem prime_residue_condition_holds_5 : prime_residue_condition_8 :=
  prime_residue_of_height_one_bound nonzero_mod_prime unit_mod_prime square_mod_prime prime_modular_relation
      prime_residue_identity_2
    prime_modular_criterion

end w_arith.AllDegreesForm_1.ExactFibreBounds

namespace w_arith.AllDegreesForm_1

theorem residue_class_condition_holds : prime_reduction_property :=
  ExactFibreBounds.FixedPairDecomposition.prime_residue_reduction_2 ExactFibreBounds.FixedPairDecomposition.binary_sum_of_unit_difference_1 ExactFibreBounds.FixedPairDecomposition.prime_residue_bound_holds
      ExactFibreBounds.FixedPairDecomposition.residue_distance_bound_1
    ExactFibreBounds.FixedPairDecomposition.modular_combination_estimate_holds ExactFibreBounds.FixedPairDecomposition.dist_perfect_field_interpolant_le_tail_sum

end w_arith.AllDegreesForm_1

section

open Filter
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform prime_measure_space_2 Core)

namespace prime_open_set_estimate
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} (c : Core W) {n : ℕ}

theorem phi_measure_preserving : Fin_101.is_measure_preserving c.φ := c.eta_100

theorem map_torsion_action (N : Sig_100 c.W'.M) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) (x : c.W'.M.F) :
    c.exi_102 (unit_action_hom (N.tor p D t) • x) = unit_action_hom ((N.map (phi_measure_preserving c)).tor p D t) • c.exi_102 x := by
  rw [← N.map_104 (phi_measure_preserving c)]
  exact induced_map_units_smul (phi_measure_preserving c) _ x

theorem square_corner_map_iff {x y : c.W'.M.F} {δ : ℝ} : SquareCornerBounds (c.exi_102 x) (c.exi_102 y) δ ↔ SquareCornerBounds x y δ :=
  square_corner_bounds_map_iff (phi_measure_preserving c)

theorem weighted_membership_map (N : Sig_100 c.W'.M) {x : c.W'.M.F} (h : N.weighted_witt_matrix_condition x) :
    (N.map (phi_measure_preserving c)).weighted_witt_matrix_condition (c.exi_102 x) :=
  (PrimeLocalAnalysis.map_weighted_matrix_condition c.φ ((phi_measure_preserving c) Unit)).2 h

theorem lift_independent_sum_compatible {ζ : IndependentSum c.W' n} {ξ : local_measure_index c.W' n} {A : Type} [Fintype A]
    [DecidableEq A]
    {Z : A → characteristic_locus → ZMod (p ^ n)} {l : A} {N : Sig_100 c.W'.M} (h : level_set_compatibility ζ ξ Z l N) :
    level_set_compatibility (lift_independent_sum c ζ) (fun Z w a => c.exi_102 (ξ Z w a)) Z l (N.map (phi_measure_preserving c)) := by
  refine ⟨fun a => weighted_membership_map c N (h.1 a), fun w a t hw => ?_⟩
  obtain ⟨C, hC⟩ := h.2 w a t hw
  refine ⟨C, hC.mono fun D hD => ?_⟩
  beta_reduce at hD ⊢
  rw [← map_torsion_action]
  exact (square_corner_map_iff c).2 hD

variable [NeZero p]

theorem sum_uniform_lift {ζ : IndependentSum c.W' n} {ξ : local_measure_index c.W' n} (h : SumUniformizationConditions ζ ξ) :
    SumUniformizationConditions (lift_independent_sum c ζ) fun Z w a => c.exi_102 (ξ Z w a) where
  base E a hE := congrArg c.exi_102 (h.base E a hE)
  pull Z L w a int_109 hL hw := congrArg c.exi_102 (h.pull Z L w a int_109 hL hw)
  modular_action_equivariance Z w a g int_109 hw := (c.map_smul_residue g _).symm.trans (congrArg c.exi_102 (h.modular_action_equivariance Z w a g int_109 hw))
  congr Z w w' a int_109 hw hd := congrArg c.exi_102 (h.congr Z w w' a int_109 hw hd)
  witt_transform_of_linear_independent Z l int_109 := by
    obtain ⟨_, hN⟩ := h.witt_transform_of_linear_independent Z l int_109
    exact ⟨_, lift_independent_sum_compatible c hN⟩
  scaled_box_comparison := by
    intro _ B _ _ _ _ Z Z' int_109 hZ'
    obtain ⟨V, hV, hV', tor⟩ := h.scaled_box_comparison (B := B) Z Z' int_109 hZ'
    refine ⟨V, hV, hV', fun b => ?_⟩
    obtain ⟨_, k, k'⟩ := tor b
    exact ⟨_, lift_independent_sum_compatible c k, lift_independent_sum_compatible c k'⟩
  finite_polynomial_system_estimate E a α γ i χ ne hE hl := congrArg c.exi_102 (h.finite_polynomial_system_estimate E a α γ i χ ne hE hl)

omit [NeZero p] in
theorem map_preserves_zero_constant {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {φ : Ω.toint_102.Hom c.W'.M.toint_102} (h : Fin_101.is_measure_preserving φ)
    (x : Ω.F) :
    Fin_101.map_mem_cone_of_maps_generators (c.φ.comp φ) (h.comp (phi_measure_preserving c) Unit) x = c.exi_102 (Fin_101.map_mem_cone_of_maps_generators φ (h Unit) x) :=
        Mri_100.ext rfl

def lift_residue_measure_family {ζ : IndependentSum c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → characteristic_locus → ZMod (p ^ n)}
    (b : ResidueMeasureFamily ζ κ j E) : ResidueMeasureFamily (lift_independent_sum c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  eta_100 β := (b.eta_100 β).comp (phi_measure_preserving c)
  ske_100 β β' N N' ne hN hN' := by
    rw [map_preserves_zero_constant c (b.eta_100 β), map_preserves_zero_constant c (b.eta_100 β'), (c.preserves_pairing_and_invariant _ _).1,
        b.ske_100 β β' N N' ne hN hN']
  residue_index_condition β y i hi := by rw [map_preserves_zero_constant c (b.eta_100 β), b.residue_index_condition β y i hi]; rfl
  rational_field_element β i hi := by rw [map_preserves_zero_constant c (b.eta_100 β), b.rational_field_element β i hi]; rfl

theorem independence_lift {ζ : IndependentSum c.W' n} {ξ : local_measure_index c.W' n} {κ : ℝ}
    (h : independent_sum_matrix_condition ζ ξ κ) :
    independent_sum_matrix_condition (lift_independent_sum c ζ) (fun Z w a => c.exi_102 (ξ Z w a)) κ := by
  intro σ _ _ j hj E hE
  obtain ⟨b, hb⟩ := h j hj E hE
  refine ⟨lift_residue_measure_family c b, fun β z => ?_⟩
  obtain ⟨C, hC⟩ := hb β z
  refine ⟨C, hC.mono fun D hD x hx => ?_⟩
  have key := (square_corner_bounds_map_iff (phi_measure_preserving c)).2 (hD x hx)
  rw [induced_map_units_smul (phi_measure_preserving c), map_lie_weight_condition _ _ (phi_measure_preserving c)] at key
  exact key

end prime_open_set_estimate

theorem prime_open_set_estimate_holds : prime_open_set_estimate := fun _ _ _ _ c _ _ _ _ =>
  ⟨prime_open_set_estimate.sum_uniform_lift c, prime_open_set_estimate.independence_lift c⟩

end w_arith.AllDegreesForm_1

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 Ari_102.Pri_101 MetricCone PrimeLocalAnalysis

private def tower_1 {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}
    {n : ℕ} {η l : ℝ}
    (T : SubobjectIntervalQuotient D n η l) (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) : Tow_100 W n l η where
  G := T.G
  q := T.q
  f := T.f
  residue_sum_zero_index E _ := T.residue_sum_zero_index E
  equivariant_filtration_of_le := T.equivariant_filtration_of_le
  le_refl_1 j hj := T.g_mono_of_inseparable_residue_comparison j j le_rfl hj
  neg_invariant j hj E hE := by simpa using T.unit_mul_invariant j hj (-1) E hE
  congr_mod_prime_pow j hj E E' _ _ := T.congr_mod_prime_pow j hj E E'
  g_mono_of_inseparable_residue_comparison := T.le_smul_of_weight_le
  norm_sq_and_integrability j hj E hE := ⟨(T.pairing_eq_index_mul j hj E hE).2, ScaledFiltrationCompatibility.filtration_integrable_of_uniformization T (by linarith [h.meromorphic_data]) hj hE⟩
  equivariant_intermediate_filtration j hj α hα := by
    simpa only [ScaledFiltrationCompatibility.interpolate_apply_1 _ _ hα.1] using (T.equivariant_intermediate_filtration j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  weighted_le_smul_uniform j hj α hα := by
    simpa only [ScaledFiltrationCompatibility.interpolate_apply_1 _ _ hα.1] using (T.equivariant_intermediate_filtration j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  interpolation_sq_bound _ hj _ hα _ hE := ScaledFiltrationCompatibility.interpolation_sq_bound T hj h hα hE
  transfer_eq := T.transfer_eq
  conjugate_diagonal_quadratic_le := T.conjugate_diagonal_quadratic_le
  prime_measure_identity := T.prime_measure_identity
  filtration_assignment_equivariant := T.filtration_assignment_equivariant
  valuation_eval_le_one := T.measure_le_matrix_condition
  measure_identity := T.measure_identity
  integrable_weighted_sum j hj E₁ E₂ hE := (T.integrable_character_sum j hj 1 le_rfl E₁ E₂ hE).2.2.2
  congruence_of_prime_dvd_sub j hj _ _ _ _ hE hs := ScaledFiltrationCompatibility.reduction_relation.gluing_sum_independent (y := ReductionCompatible.mul (RationalSymplecticTransport η l) (T.G j))
      (T.uniform_trace_compat j hj) hE hs
  reduction_comparison_of_cases _ hj _ hr _ _ hE := ScaledFiltrationCompatibility.reduction_comparison_of_cases T hj hE h.meromorphic_data hr
  scaled_mem_polar_cone j hj ρ hρ E hE := ⟨(T.equivariant_assignment_of_dist_bound j hj ρ hρ).1.preserved_under_nonneg_shift E hE,
      (T.equivariant_assignment_of_dist_bound j hj ρ hρ).2 E hE⟩
  uniform_scale_estimate_1 j hj ϱ h_loc_1054 E E' hE := by
    have line : PrimeLocalAnalysis.homogeneous_gluing_base_change E E' p = fun ω => E ω + p * E' ω := funext fun ω => by
      rw [PrimeLocalAnalysis.homogeneous_gluing_base_change, Int.cast_natCast]
    exact line ▸ T.trace_comparison j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 h_loc_1054) E E' hE
  homogeneous_elimination_estimate_2 _ hj _ _ s _ _ _ hk hc hα hα₁ hE := ScaledFiltrationCompatibility.homogeneous_elimination_estimate_2 T hj hE hk hc h hα hα₁ s
  dist_interpolate_le_2 _ hj _ _ s _ _ hk hc hE := ScaledFiltrationCompatibility.dist_interpolate_le_2 T hj hE hk hc s

section Windows
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

private def product_differential_height (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, exists_group_factorization η l

private theorem is_open_height_domain : IsOpen (product_differential_height η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem product_differential_height_subset (hI : ∀ l ∈ Λ, exists_group_factorization η l ⊆ ima_100 p) : product_differential_height η Λ ⊆ ima_100 p :=
  Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem finite_spectrum_bound_pos (h : PrimeResidueMeasures.SeparatedPrimeScales p η Λ) (eva_108 : Λ.Nonempty) : 0 < finite_spectrum_bound η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) eva_108
  obtain ⟨-, eta_pos, eta_lt_quarter, exists_square_decomposition_of_quartic, -⟩ := h.par l hl
  have lo_pos_and_le : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have lo_lt_hi : lo η l < specialize_at_vanishing_parameter η l := by rw [lo, specialize_at_vanishing_parameter]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem affine_relations_of_height_bound (h : PrimeResidueMeasures.SeparatedPrimeScales p η Λ) (eva_108 : Λ.Nonempty)
    (hI : ∀ l ∈ Λ, exists_group_factorization η l ⊆ ima_100 p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, specialize_at_vanishing_parameter η l ≤ lam) : AffineRelationSystem p (recursive_weight_bound (product_differential_height η Λ)) lam where
  pf := residue_comparison_of_measurable_subset is_open_height_domain.measurableSet (product_differential_height_subset hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, h_loc_9020, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l h_loc_9020))
  pos := (separated_scale_measure_bound h hl).1 ▸ finite_spectrum_bound_pos h eva_108

omit [NeZero p] in
private theorem differential_height_weight_formula (h : PrimeResidueMeasures.SeparatedPrimeScales p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, specialize_at_vanishing_parameter η l ≤ lam) :
    pri_101 p (recursive_weight_bound (product_differential_height η Λ)) (recursive_weight_bound (product_differential_height η Λ)) = finite_spectrum_bound η Λ ∧ prime_profile_value p (recursive_weight_bound (product_differential_height η Λ)) = finite_set_scale η Λ :=
  ⟨(separated_scale_measure_bound h hl).1, (separated_scale_measure_bound h hl).2.1⟩

open Classical in
private theorem siegel_uniformization_combination [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) (h : PrimeResidueMeasures.SeparatedPrimeScales p η Λ)
    (L : ∀ l : Λ, FiltrationBreakpoints D η l) (𝒥 : NormalizedMomentBounds W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, siegel_uniformization_1 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
          ((L l).G (j + 1)).up n E)
    (hI : ∀ l ∈ Λ, exists_group_factorization η l ⊆ ima_100 p) {lam : ℝ≥0} (ok : AffineRelationSystem p (recursive_weight_bound (product_differential_height η Λ)) lam)
    (hl : ∀ l ∈ Λ, specialize_at_vanishing_parameter η l ≤ lam)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : siegel_uniformization_1 (fun ω α => E α ω)) :
    dist (S.exists_simultaneous_valuation_witness (recursive_weight_bound (product_differential_height η Λ)) n E a) (number_field_zeta_condition.tendsto_centered_value_log 𝒥 E a) ^ 2 ≤
      n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * det_scaled_evaluations_eq_smul η)) := by
  obtain ⟨-, -, mab_100⟩ := separated_scale_measure_bound h hl
  have link : ∀ (l : Λ) (j : Fin n) E, siegel_uniformization_1 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (window_indicator η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power j.2 hE)).symm
  have steps : InseparableResidueComparison p (∑ l ∈ Λ, (lo η l).toNNReal • window_indicator η l) :=
      InseparableResidueComparison.pol_100 fun l hl => (residue_comparison_of_window_subset (hI l hl)).smul _
  rw [S.evaluate_indicator_basis hI 𝒥 link hE a]
  exact (S.weighted_sum_sq_le ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left mab_100 (by positivity))

end Windows

open Classical in
theorem modular_coefficient_condition_holds : modular_coefficient_condition := by
  intro sc p _ _ W n η Λ hn h0 h4 hl hd hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c⟩ := degree_bound_of_fiberwise_lifting (exists_ne_zero_ne_one p) W
  obtain ⟨D⟩ := exists_indep_uniform_split (W := c.W')
  obtain ⟨S⟩ := bound_of_linear_weight D hp
  have h : ∀ l ∈ Λ, PrimeLocalAnalysis.HomogeneousEliminationData p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, FiltrationBreakpoints D η l := fun l => (exists_additive_lp_isometry (h l l.2)).some
  choose T hT using fun l : Λ => exists_lifted_interval_quotient (h l l.2) (L l) (m + 1)
  obtain ⟨𝒥, hK, e⟩ := comb_single_eq_step h hd T hp ⟨h0, h4⟩
  obtain ⟨h_arg_12912, hK', e'⟩ := c.rank_one_measure_comparison 𝒥 hK
  have hw : PrimeResidueMeasures.SeparatedPrimeScales p η Λ := ⟨h, hd⟩
  refine ⟨h_arg_12912, ⟨hK', fun eva_108 hI lam homogeneous_pred => ?_⟩, fun l =>
      ⟨⟨c.W', c.φ, c.eta_100 Unit, c.g, c.F, tower_1 (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.exi_102 (e l j E hE))⟩⟩
  have ok := affine_relations_of_height_bound hw eva_108 hI homogeneous_pred
  obtain ⟨ξ, hξ⟩ := sc p W c D S (product_differential_height η Λ) lam m is_open_height_domain (product_differential_height_subset hI) ok
  obtain ⟨exists_integral_lift_of_integer, frequency_weight_1⟩ := differential_height_weight_formula hw homogeneous_pred
  have zeta := S.moment_bounds_of_normalization (n := m + 1) ok.pf ok.le
  rw [exists_integral_lift_of_integer, frequency_weight_1] at zeta
  rw [exists_integral_lift_of_integer] at hξ
  refine ⟨lift_independent_sum c (S.exists_simultaneous_valuation_witness (recursive_weight_bound (product_differential_height η Λ)) (m + 1)), ξ, lift_independent_sum_additivity c zeta, hξ, fun E a hE => ?_⟩
  have tendsto_centered_value_log : number_field_zeta_condition.tendsto_centered_value_log h_arg_12912 E a = c.exi_102 (number_field_zeta_condition.tendsto_centered_value_log 𝒥 E a) := e' _ _
  rw [tendsto_centered_value_log]
  exact (congrArg (· ^ 2) (c.coordinate_map_isometry.dist_eq _ _)).trans_le
    (siegel_uniformization_combination S hw L 𝒥 (fun l j E hE => by rw [e l j E hE, hT]) hI ok homogeneous_pred E a hE)

end w_arith.AllDegreesForm_1

end

end
