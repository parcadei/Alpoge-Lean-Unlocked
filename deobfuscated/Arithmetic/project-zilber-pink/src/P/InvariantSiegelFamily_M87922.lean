module

public import P.SqrtLePrimeMeasureBound_M14040
import P.EventuallyFiltrationDistLe_M15416
import P.ParameterCornerBound_M27176
import P.ObservableRelationPrimePowerZeroOne_M72875
import P.MapPreservesBilinearForm_M69934
import P.BoundedFiltration_M26432

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (EncodingSizeBounds depends_on_single_prime_index dist_normalize_le_of_zero eventually_dist_bound_of_integrable eventually_prime_weight_pos mem_polar_cone_iff_pairing_eq_zero)
export _root_.Ari_102.PrimeLocalAnalysis (mem_polar_cone_of_action_eq_zero map_preserves_integral_test prime_measure_cutoff eventual_residue_model_of_local eventual_residue_model_top bounded_filtration_map_const)
export _root_.Ari_102.PrimeLocalAnalysis (map_to_residue_field_smul)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.EncodingSizeBounds
export _root_.Ari_102.PrimeLocalAnalysis.EncodingSizeBounds (hat)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.EncodingSizeBounds
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Lift
export _root_.Ari_102.PrimeLocalAnalysis.Lift (eventually_filtration_dist_le_1 finite_coordinate_stabilizer_finite exists_rational_approximation_step subgroup_average subgroup_average_nonexpansive finite_coordinate_stabilizer)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Lift
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ModularMeasure_3
export _root_.Ari_102.PrimeLocalAnalysis.ModularMeasure_3 (measure_le_add_of_cover)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ModularMeasure_3
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.hol_101
export _root_.Ari_102.PrimeLocalAnalysis.hol_101 (weighted_finset_estimate mono)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.hol_101
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.TupleClosureAxioms
export _root_.Ari_102.PrimeLocalAnalysis.TupleClosureAxioms (exists_finite_generators_affine_image)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.TupleClosureAxioms
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ}

abbrev Inv_100 (A : DenseRationalPlaceSystem) (n C₀ : ℕ) (s : Sc) :=
  ∀ p : TupleClosureAxioms C₀ s.J, EquivariantResidueModel (p := p.1) (A.res p.1) n s.lam s.weight_pairing_of_twisted_conjugacy
def CompatibleReductionLift {s : Sc} (𝒮 : Inv_100 A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : TupleClosureAxioms C₀ s.J, (characteristic_locus → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : characteristic_locus → ℤ) : Prop :=
  hol_101 ς fun p => ∀ E, prime_power_residue_family_condition s E V → dist (A.map_105 p.1 y) ((𝒮 p).exi_102 (x p E)) ≤ e

section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {OrbitChartFamily : prime_measure_space_2 p} {lam η : ℝ} (S : EquivariantResidueModel OrbitChartFamily n lam η)
theorem EquivariantResidueModel.dist_embedding_eq (x y : S.W.M.F) : dist (S.exi_102 x) (S.exi_102 y) = dist x y :=
  (Fin_101.isometry_cone_map S.φ S.eta_100).dist_eq x y
theorem EquivariantResidueModel.map_pair_add (x y : S.W.M.F) : S.exi_102 (x ⊞₂ y) = S.exi_102 x ⊞₂ S.exi_102 y :=
  Fin_101.map_binary_sum _ _ x y
theorem EquivariantResidueModel.map_nnreal_smul (c : ℝ≥0) (x : S.W.M.F) : S.exi_102 (c • x) = c • S.exi_102 x :=
  Fin_101.map_cone_smul _ _ c x
theorem EquivariantResidueModel.relation_map_smul (g : residue_coordinate_space) (x : S.W.M.F) : S.exi_102 (g • x) = g • S.exi_102 x :=
  S.map_smul_residue g x
theorem EquivariantResidueModel.relation_prime_weight_bound (a : ℝ≥0) (x : S.W.M.F) : S.exi_102 (x.prime_weight_bound_of_uniform_estimate a) = (S.exi_102 x).prime_weight_bound_of_uniform_estimate a :=
  Fin_101.map_prime_weight _ _ a x
theorem EquivariantResidueModel.projection_preserves_invariants (x : S.W.M.F) : (S.exi_102 x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average ∧ isi_100 (S.exi_102 x) = isi_100 x :=
  ⟨Fin_101.cone_map_preserves_coordinate _ _ x, map_preserves_integral_test _ _ x⟩
theorem EquivariantResidueModel.relation_at_zero : S.exi_102 0 = 0 :=
  Fin_101.cone_map_zero _ _
theorem EquivariantResidueModel.map_valuation_matrix_of_loc {Γ : Type} {Z : characteristic_locus → Γ} (h : Loc Z) : S.exi_102 (witt_lift_matrix_condition S.W Z) = witt_lift_matrix_condition OrbitChartFamily Z :=
  S.map_eq_orbit_chart _ (eventual_residue_model_of_local h)
theorem EquivariantResidueModel.map_finite_coordinate_element (I : Finset prime_measure_index) : S.exi_102 (finite_coordinate_element S.W I) = finite_coordinate_element OrbitChartFamily I :=
  S.map_eq_orbit_chart _ (eventual_residue_model_top I)
theorem EquivariantResidueModel.fixed_point_relation (Γ : Subgroup residue_coordinate_space) [Finite Γ] (x : S.W.M.F) :
    S.exi_102 (Had_100.proj {y | ∀ g ∈ Γ, g • y = y} x) =
      Had_100.proj {y | ∀ g ∈ Γ, g • y = y} (S.exi_102 x) := by
  have := Fintype.ofFinite Γ
  have : IsIsometricSMul Γ S.W.M.F := ⟨fun g : Γ => isometry_smul _ (g : residue_coordinate_space)⟩
  have : IsIsometricSMul Γ OrbitChartFamily.M.F := ⟨fun g : Γ => isometry_smul _ (g : residue_coordinate_space)⟩
  have e : ∀ (X : Type) [MulAction residue_coordinate_space X],
      {y : X | ∀ g ∈ Γ, g • y = y} = MulAction.fixedPoints Γ X :=
    fun _ _ => Set.ext fun y => ⟨fun h g => h g.1 g.2, fun h g hg => h ⟨g, hg⟩⟩
  have h1 : ∑ _g ∈ (Finset.univ : Finset Γ), (1 / Fintype.card Γ : ℝ) = 1 := by simp
  rw [e, e, ← Had_100.orbit_average_eq_projection x, ← Had_100.orbit_average_eq_projection (S.exi_102 x)]
  refine (Had_100.map_weighted_barycenter _ _ _ (fun _ _ => by positivity) h1
    (Fin_101.isometry_cone_map S.φ S.eta_100)).trans ?_
  congr 1
  funext g
  exact S.map_smul_residue (g : residue_coordinate_space) x
theorem EquivariantResidueModel.map_interpolate_filtration_at_int {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    (z : Fin k → S.W.M.F) (s : ℤ) : S.exi_102 (int_109 p c z s) = int_109 p c (fun v => S.exi_102 (z v)) s :=
  (hom_of_submodule_bounds p hc S.φ S.eta_100 z s).symm
end Inc

namespace CompatibleReductionLift
variable {s : Sc} {𝒮 : Inv_100 A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : TupleClosureAxioms C₀ s.J, (characteristic_locus → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : characteristic_locus → ℤ}
theorem mono (h : CompatibleReductionLift 𝒮 ς e y x V) {h_arg_6303 e' : ℝ} (h_arg_11528 : ς ≤ h_arg_6303) (he : e ≤ e') :
    CompatibleReductionLift 𝒮 h_arg_6303 e' y x V :=
  hol_101.mono h h_arg_11528 fun _ hp E hE => (hp E hE).trans he
theorem g (h : CompatibleReductionLift 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : residue_coordinate_space) :
    CompatibleReductionLift 𝒮 ς e (g • y) x (prime_power_lift_condition_reindex g V) :=
  hol_101.mono h le_rfl fun p hp E hE => by
    have hat : prime_power_residue_family_condition s (prime_power_lift_condition_reindex g⁻¹ E) V := by simpa only [ModularMeasures.reindex_inv_reindex] using hE.prime_power_lift_condition_reindex (hV.prime_power_lift_condition_reindex g) g⁻¹
    rw [← ModularMeasures.reindex_inv_cancel_1 g E, ← hx p g _ hat.1, EquivariantResidueModel.relation_map_smul, map_to_residue_field_smul, _root_.dist_smul]
    exact hp _ hat
end CompatibleReductionLift
private theorem eventually_log_card_zmod_le (n C₀ : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ p : TupleClosureAxioms C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [eval_threshold_atom 1, aeval_bind_of_aeval_eq (n * (C₀ + 1)) 1, eventually_mul_pow_le_scale 1 1, eventually_le_scale 1] with s ht hl blo_104 hJ1 p
  have h_loc_16021 : 0 < s.J := by linarith
  have lp : Real.log (p.1 : ℕ) ≤ Real.log 2 + C₀ * s.t := by
    rw [Sc.t, ← Real.log_pow, ← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by exact_mod_cast p.1.2.pos) p.2.2
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  nlinarith [Real.log_two_lt_d9, mul_le_mul_of_nonneg_left lp (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
set_option linter.unusedVariables false in
theorem exists_uniform_siegel_bound_1 (h₀ : 10 ≤ C₀) (c : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (ς e : ℝ)
    (y : A.M.F) x (V V' : characteristic_locus → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (witt_lift_matrix_condition (𝒮 p).W)) → EncodingSizeBounds s n C₀ V' →
    thi_100 (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → CompatibleReductionLift 𝒮 ς e y x V →
    CompatibleReductionLift 𝒮 ς (e + s.inu_100 c) y x V' := by
  filter_upwards [eventually_le_scale 4, eventually_le_scale_parameter 4, eventually_bin_entropy_bound (c + 1), eventually_log_card_zmod_le n C₀, eventually_pos_and_antitone] with
    s blo_104 hl exists_uniform_approximation_exponent card ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx hV' h_loc_6616 h
  refine hol_101.mono h le_rfl fun p hp E hE => ?_
  obtain ⟨E₁, u₁, h₁⟩ := hV'.2 p
  have i : s.J⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) blo_104
  have i0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  have k : 4 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 := by rw [pow_succ]; nlinarith [pow_nonneg i0 4]
  have hat : prime_power_residue_family_condition s E₁ V :=
    ⟨u₁, (ModularMeasure_3.measure_le_add_of_cover h₁ h_loc_6616 fun ω a b => by simp_all [derivation_residue_set]).trans (by linarith)⟩
  have F : ModularMeasures.finite_alphabet_entropy_bound (ZMod ((p.1 : ℕ) ^ n)) (2 * s.J⁻¹ ^ 4) (s.inu_100 c) :=
    ⟨by nlinarith [pow_le_pow_left₀ i0 i 4], (mul_le_mul_of_nonneg_right
      (hl.trans (le_self_pow₀ (by linarith) (by omega))) (Real.sqrt_nonneg _)).trans
      ((exists_uniform_approximation_exponent _ _ (by positivity) (by rw [pow_succ]; nlinarith [pow_nonneg i0 3]) (card p)).trans
        (anti (by omega)))⟩
  have := F.uniformized_family_estimate (ϱ := 1) (hx p).1 (by simpa only [one_smul] using (hx p).2) u₁ hE.1
    (ModularMeasures.residue_disagreement_le_div ⟨u₁, h₁.trans (by linarith [pow_nonneg i0 5])⟩ hE)
  rw [NNReal.coe_one, one_mul] at this
  linarith [dist_triangle (A.map_105 p.1 y) ((𝒮 p).exi_102 (x p E₁)) ((𝒮 p).exi_102 (x p E)),
    EquivariantResidueModel.dist_embedding_eq (𝒮 p) (x p E₁) (x p E), hp E₁ hat]
variable (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem exists_integrable_prime_family (c : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x
    (V : characteristic_locus → ℤ), (∀ p E, siegel_uniformization_1 E → filtration_integrability_condition (x p E) ∧ isi_100 (x p E) ≤ 1 ∧ (x p E).mul_volume_ball_le_lintegral_of_circle_average = 0) →
    EncodingSizeBounds s n C₀ V → ς < 1 → e ≤ 1 / 2 → IsRat d y R B → CompatibleReductionLift 𝒮 ς e y x V →
    ∃ y', IsRat d y' (s.t + 1) B ∧ CompatibleReductionLift 𝒮 ς (e + s.inu_100 c) y' x V := by
  filter_upwards [eventually_scale_bounds, eval_threshold_atom 100, eventually_le_scale_parameter 2, eventually_dist_bound_of_integrable (c + 1), EncodingSizeBounds.hat, eventually_prime_weight_pos h₀,
    eventually_pos_and_antitone] with
    s ⟨_, core_of_structural_hypotheses, _⟩ h_loc_18083 exc_100 clip lie_representation_subquotient prime_measure_cutoff ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx hV h_arg_11528 he hy h
  set a := s.t.toNNReal
  have ha : (a : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  have t1 : s.inu_100 (c + 1) ≤ 1 / 2 := (anti (by omega : 1 ≤ c + 1)).trans
    (by rw [Sc.inu_100, pow_one, inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
  have h_loc_9688 : 10 ≤ √s.t := (Real.le_sqrt' (by norm_num)).2 (by norm_num; linarith)
  have step : ∀ p E, prime_power_residue_family_condition s E V → dist (A.map_105 p.1 y) ((𝒮 p).exi_102 (x p E)) ≤ e →
      dist (A.map_105 p.1 (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation) ((𝒮 p).exi_102 (x p E)) ≤ e + s.inu_100 (c + 1) ∧
        |(y.prime_weight_bound_of_uniform_estimate a).mul_volume_ball_le_lintegral_of_circle_average| ≤ e + s.inu_100 (c + 1) := by
    intro p E hE hd
    obtain ⟨sg, n1, m0⟩ := hx p E hE.1
    have k := dist_normalize_le_of_zero (show paired_integrals_eq_diagonal ((A.res p.1).M.Sub Unit) = 1 from (A.res p.1).mass)
      ((A.map_105 p.1 y).prime_weight_bound_of_uniform_estimate a) ((((𝒮 p).projection_preserves_invariants _).1).trans m0)
    have q := clip (x p E) a sg
      (by rw [ha, pow_succ]; nlinarith [one_le_pow₀ (by linarith : 1 ≤ s.lam) (n := c)])
      (by rw [ha]; nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ s.t), matrix_norm_nonneg (x p E)])
    rw [← EquivariantResidueModel.dist_embedding_eq (𝒮 p), EquivariantResidueModel.relation_prime_weight_bound, dist_comm] at q
    have l := (Mri_100.lipschitz_scaled_projection a).dist_le_mul (A.map_105 p.1 y) ((𝒮 p).exi_102 (x p E))
    rw [Lift.map_residue_centered, DenseRationalPlaceSystem.map_prime_weight_bound, ← (residue_map_preserves_invariants p.1 (y.prime_weight_bound_of_uniform_estimate a)).1, DenseRationalPlaceSystem.map_prime_weight_bound]
    simp only [NNReal.coe_one, one_mul] at l
    constructor <;> linarith [k.1, k.2,
      dist_triangle ((A.map_105 p.1 y).prime_weight_bound_of_uniform_estimate a) (((𝒮 p).exi_102 (x p E)).prime_weight_bound_of_uniform_estimate a) ((𝒮 p).exi_102 (x p E))]
  obtain ⟨p, hp⟩ := hol_101.weighted_finset_estimate h h_arg_11528 prime_measure_cutoff
  obtain ⟨E, hE⟩ := lie_representation_subquotient hV p
  have := (step p E hE (hp E hE)).2
  exact ⟨_, (hy.prime_weight_bound_of_uniform_estimate hA a).mono (by rw [ha]; linarith) le_rfl, hol_101.mono h le_rfl fun p hp E hE =>
    (step p E hE (hp E hE)).1.trans (by linarith [anti (by omega : c ≤ c + 1)])⟩
theorem exists_eventual_scale_bound (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) {Γ : Type} (Z : characteristic_locus → Γ)
    (v : A.M.F) (R B : ℝ) (exists_witness_of_auxiliary_minor : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c →
    B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (filtration_level_condition_bounded_filtration_map Z v) ≤ s.inu_100 c ∧ hol_101 (s.inu_100 c) fun p =>
      dist (A.map_105 p.1 w) ((𝒮 p).exi_102 (filtration_level_condition_bounded_filtration_map Z (exists_witness_of_auxiliary_minor p))) ≤
        dist (A.map_105 p.1 v) ((𝒮 p).exi_102 (exists_witness_of_auxiliary_minor p)) + s.inu_100 c := by
  obtain ⟨C', hC'⟩ := Lift.exists_rational_approximation_step hA h₀ (c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [hC', eventually_le_scale_parameter 1, eventually_scaled_shift_le 3 0 c, eventually_pos_and_antitone] with
    s mean hl matrix_submodule_bound_combined ⟨_, _, pos, anti⟩ 𝒮 Γ Z v R B exists_witness_of_auxiliary_minor int_109 wed_100 hR hB
  have := TupleClosureAxioms.exists_finite_generators_affine_image C₀ s.J
  obtain ⟨I, hI, hIp⟩ := ((Lift.eventually_filtration_dist_le_1 int_109 v (pos (c + 2))).and
    (Filter.eventually_all.2 fun p => Lift.eventually_filtration_dist_le_1 int_109 (exists_witness_of_auxiliary_minor p) (pos (c + 2)))).exists
  have := Lift.finite_coordinate_stabilizer_finite Z I
  obtain ⟨w, hw, d₁, field_condition_of_adjoint_spectrum⟩ :=
    mean (Lift.finite_coordinate_stabilizer Z I) v R B wed_100 (hR.trans (pow_le_pow_right₀ hl (by omega))) hB
  simp only [pow_zero, mul_one, add_zero] at matrix_submodule_bound_combined
  have := anti (by omega : c + 1 ≤ c + 2)
  refine ⟨w, hw, by linarith [dist_triangle w (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) v) (filtration_level_condition_bounded_filtration_map Z v)],
    field_condition_of_adjoint_spectrum.mono (by linarith [pos (c + 1)]) fun p hp => ?_⟩
  have := hIp p
  rw [← EquivariantResidueModel.dist_embedding_eq (𝒮 p), EquivariantResidueModel.fixed_point_relation] at this
  linarith [Lift.subgroup_average_nonexpansive (Lift.finite_coordinate_stabilizer Z I) (A.map_105 p.1 v) ((𝒮 p).exi_102 (exists_witness_of_auxiliary_minor p)),
    dist_triangle4 (A.map_105 p.1 w)
    (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) (A.map_105 p.1 v)) (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) ((𝒮 p).exi_102 (exists_witness_of_auxiliary_minor p)))
    ((𝒮 p).exi_102 (filtration_level_condition_bounded_filtration_map Z (exists_witness_of_auxiliary_minor p)))]
theorem eventually_distance_bound_of_rationality (c : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (v : A.M.F) (R B : ℝ)
    (exists_witness_of_auxiliary_minor : ∀ p, (𝒮 p).W.M.F), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    hol_101 (s.inu_100 c) fun p =>
      isi_100 (exi_148 (exists_witness_of_auxiliary_minor p)) ≤ dist (A.map_105 p.1 v) ((𝒮 p).exi_102 (exists_witness_of_auxiliary_minor p)) + s.inu_100 c := by
  obtain ⟨C', hC'⟩ := exists_eventual_scale_bound hA h₀ (c + 1)
  filter_upwards [hC', eventually_le_scale_parameter 1, eventually_scaled_shift_le 2 0 c, eventually_pos_and_antitone] with
    s op hl t2 ⟨_, _, pos, _⟩ 𝒮 v R B exists_witness_of_auxiliary_minor wed_100 hR hB
  simp only [pow_zero, mul_one, add_zero] at t2
  obtain ⟨w, -, d₁, field_condition_of_adjoint_spectrum⟩ := op 𝒮 (fun _ => ()) v R B exists_witness_of_auxiliary_minor ⟨∅, fun _ _ _ => rfl⟩ wed_100
    (hR.trans (pow_le_pow_right₀ hl (by omega))) hB
  simp only [bounded_filtration_map_const] at d₁ field_condition_of_adjoint_spectrum
  rw [(mem_polar_cone_iff_pairing_eq_zero v).1 (mem_polar_cone_of_action_eq_zero wed_100.mean)] at d₁
  refine field_condition_of_adjoint_spectrum.mono (by linarith [pos (c + 1)]) fun p hp => ?_
  have h1 := dist_triangle ((𝒮 p).exi_102 (exi_148 (exists_witness_of_auxiliary_minor p))) (A.map_105 p.1 w) 0
  have h2 := (residue_map_preserves_invariants p.1 w).2
  rw [← ((𝒮 p).projection_preserves_invariants _).2]
  unfold isi_100 at h2 ⊢
  rw [dist_comm] at hp
  linarith
theorem siegel_family_level_comparison (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R D : ℝ) (nonpos_of_binary_coordinates : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' →
    Real.log q + Real.log q' ≤ s.t ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, bou_100 (exi_114 B.X B.Y) (nonpos_of_binary_coordinates p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * s.t ^ 2) (3 * D + s.lam ^ C') ∧
      dist w (filtration_level_condition_bounded_filtration_map B.X w) ≤ s.inu_100 c ∧
      isi_100 w ≤ 3 * isi_100 z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ hol_101 (s.inu_100 c) fun p =>
        let e := 3 * dist (A.map_105 p.1 z) ((𝒮 p).exi_102 (nonpos_of_binary_coordinates p)) + 20
        let u := differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B (nonpos_of_binary_coordinates p)
        dist (B.g 6 • A.map_105 p.1 w) ((𝒮 p).exi_102 (filtration_level_condition_bounded_filtration_map B.box_residue u)) ≤ e ∧ isi_100 (exi_148 u) ≤ e ∧
          isi_100 (exi_148 (filtration_level_condition_bounded_filtration_map B.box_residue u)) ≤ e := by
  obtain ⟨C₁, log_height_ratio_le⟩ := Lift.theta_bound_of_rational_coordinates hA h₀ (c + 4)
  obtain ⟨C₂, proj⟩ := exists_eventual_scale_bound hA h₀ (c + 4)
  refine ⟨C₁ + C₂ + 1, ?_⟩
  filter_upwards [log_height_ratio_le, proj, eventually_distance_bound_of_rationality hA h₀ (c + 4), ModularMeasures.eventually_seven_le_prime h₀, eventually_scale_bounds, eventually_le_scale_parameter 23,
    eventually_mul_pow_le_scale 1 (C₁ + C₂), eventually_le_scale 3, eventually_scaled_shift_le 18 0 c, eventually_pos_and_antitone] with
    s log_height_ratio_le proj co prime ⟨height_pair_one, core_of_structural_hypotheses, _⟩ hl h_mem_2078 complex_real_data h_le_8213
    ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D nonpos_of_binary_coordinates hq hq' hH hz hR hD hfix
  simp only [pow_zero, mul_one, one_mul, add_zero] at h_le_8213 h_mem_2078
  have h1 : (1 : ℝ) ≤ s.lam := by linarith
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ h1 h
  have := anti (by omega : c + 1 ≤ c + 4)
  have t1 : s.inu_100 (c + 4) ≤ 1 := by simpa [Sc.inu_100] using anti (Nat.zero_le (c + 4))
  have := pos (c + 4)
  have p2 := pow_nonneg (by linarith : (0 : ℝ) ≤ s.lam) C₂
  have exi_138 : 3 * R + 2 * s.lam * s.t ^ 2 + 18 ≤ s.lam ^ (c + 4) := by
    rw [pow_succ s.lam (c + 3)]
    have := one_le_pow₀ (n := c + 3) h1
    have := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ s.lam ^ (c + 3))
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) core_of_structural_hypotheses 2)
      (by linarith : 0 ≤ s.lam)
    nlinarith [exists_uniform_valuation_bound_of_is_algebraic (by omega : c ≤ c + 3), exists_uniform_valuation_bound_of_is_algebraic (by omega : 3 ≤ c + 3)]
  have bracket_quadratic_form_le := exists_uniform_valuation_bound_of_is_algebraic (by omega : C₁ ≤ C₁ + C₂)
  have definable_formula_exists_arrays := exists_uniform_valuation_bound_of_is_algebraic (by omega : C₂ ≤ C₁ + C₂)
  have block_fractional_action : 3 * D + s.lam ^ C₁ + s.lam ^ C₂ + s.lam ^ C₂ ≤ 2 * s.J ^ 2 := by nlinarith
  obtain ⟨w₀, r₀, n₀, m₀⟩ := log_height_ratio_le (fun v => B.g (polynomial_bound_by_sixth_power v) • z) R D B.I (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam)
    (fun v => hz.g hA _)
    (hR.trans (exists_uniform_valuation_bound_of_is_algebraic (by omega))) hD (by rwa [Lift.projection_entropy_eq_log_add B hq hq']) (Lift.scale_le_twice (by linarith))
  obtain ⟨w₂, r₂, d₂, m₂⟩ := proj 𝒮 (fin_110 B.I) w₀ _ _ (fun p => int_109 (p.1 : ℕ) (fun v => (polynomial_bound_by_sixth_power v : ℤ))
    (fun v => B.g (polynomial_bound_by_sixth_power v) • nonpos_of_binary_coordinates p) 6 ⊞₂ nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam • finite_coordinate_element (𝒮 p).W B.I) (finite_projection_uniformization B.I).1 r₀
    (by linarith) (by linarith)
  obtain ⟨w, r, d, m₃⟩ := proj 𝒮 B.X ((B.g 6)⁻¹ • w₂) _ _
    (fun p => (B.g 6)⁻¹ • differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B (nonpos_of_binary_coordinates p))
    ⟨_, depends_on_single_prime_index _ _⟩ (r₂.g hA _) (by linarith) (by linarith)
  have m₄ := co 𝒮 w₂ _ _ (fun p => differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B (nonpos_of_binary_coordinates p)) r₂ (by linarith) (by linarith)
  have h_loc_20820 := co 𝒮 (B.g 6 • w) _ _ (fun p => filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B (nonpos_of_binary_coordinates p))) (r.g hA _)
    (by linarith) (by linarith)
  have polynomial_family_relation_of_det_bound : ∀ (g : residue_coordinate_space) (u : A.M.F), isi_100 (g • u) = isi_100 u := fun g u => by
    rw [isi_100, isi_100, ← _root_.dist_smul g u 0, pri_109]
  have eva_104 : 3 * s.lam ^ (C₁ + C₂) ≤ s.lam ^ (C₁ + C₂ + 1) := by rw [pow_succ]; nlinarith
  refine ⟨w, r.mono (by nlinarith [pow_le_pow_left₀ (by norm_num) height_pair_one 2]) (by linarith), ?_, ?_, ?_⟩
  · exact (Had_100.dist_proj_le ((box_cone_and_is_closed_of_bounded_parameters B.X).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters B.X).2) w
      (ModularMeasures.bounded_filtration_map_mem B.X ((B.g 6)⁻¹ • w₂))).trans (d.trans (by linarith))
  · have := Lift.parameter_corner_bound (fin_110 B.I) w₀
    have := Lift.parameter_corner_bound B.X ((B.g 6)⁻¹ • w₂)
    simp only [Fin.sum_univ_three, polynomial_family_relation_of_det_bound, Lift.projection_entropy_eq_log_add B hq hq'] at n₀ this
    unfold isi_100 at *
    linarith [dist_triangle w (filtration_level_condition_bounded_filtration_map B.X ((B.g 6)⁻¹ • w₂)) 0, dist_triangle w₂ (filtration_level_condition_bounded_filtration_map (fin_110 B.I) w₀) 0]
  · refine ((((m₀.eve_100 m₂).eve_100 m₃).eve_100 m₄).eve_100 h_loc_20820).mono (by linarith)
      fun p ⟨⟨⟨⟨h₀', h₂⟩, h₃⟩, h₄⟩, h₅⟩ => ?_
    rw [← Lift.sixth_power_filtration_bound B hq hq' (prime p) _ (hfix p), EquivariantResidueModel.map_pair_add, EquivariantResidueModel.map_nnreal_smul,
      EquivariantResidueModel.map_interpolate_filtration_at_int _ (int_cast_injective_of_seven_le (prime p)), EquivariantResidueModel.map_finite_coordinate_element] at h₂
    have := h₀' fun v => (𝒮 p).exi_102 (B.g (polynomial_bound_by_sixth_power v) • nonpos_of_binary_coordinates p)
    simp only [map_to_residue_field_smul, EquivariantResidueModel.relation_map_smul, _root_.dist_smul, Fin.sum_univ_three] at this h₂ h₃ h₅
    rw [← _root_.dist_smul (B.g 6) (A.map_105 p.1 w), ← EquivariantResidueModel.relation_map_smul, smul_bounded_filtration_map, smul_inv_smul] at h₃
    dsimp only [Box.box_residue] at h₅ ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
