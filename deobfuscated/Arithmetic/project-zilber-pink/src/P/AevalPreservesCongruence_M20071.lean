module

public import P.PrimeWeightBoundOfUniformEstimate_M95573
public import P.DistNormalizeLeOfZero_M88122
import P.NormKroneckerEqMul_M07387
import P.EventuallyOneLeScale_M11041

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.PrimeMetricCones
open RealScaleEstimates

structure ScaleStepHypotheses (A : DenseRationalPlaceSystem) : Type 1 where
  P : Type
  [ad_commutes_with_local_operators : MetricSpace P]
  [coordinate_field_const : Had_100 P]
  [relation_witness_weight : MulAction configuration_permutation_subgroup P]
  [h_loc_9411 : IsIsometricSMul configuration_permutation_subgroup P]
  o : P
  fixed_by_permutations : ∀ g : configuration_permutation_subgroup, g • o = o
  ν : A.M.F → P
  b : A.M.F → P → ℝ
attribute [instance] ScaleStepHypotheses.ad_commutes_with_local_operators ScaleStepHypotheses.coordinate_field_const ScaleStepHypotheses.relation_witness_weight ScaleStepHypotheses.h_loc_9411

structure ScaleStepHypotheses.EquivariantRadialContraction {A : DenseRationalPlaceSystem} (T : ScaleStepHypotheses A) : Prop where
  map_smul_1 : ∀ (g : configuration_permutation_subgroup) y, T.ν (g • y) = g • T.ν y
  dist_map_le_1 : ∀ y y', dist (T.ν y) (T.ν y') ≤ dist y y'
  dist_origin : ∀ y, dist (T.ν y) T.o = MetricCone.isi_100 y.exists_maximal_ideal_of_valuation
  busemann_function_condition : ∀ y, Had_100.real_function_measure_condition (T.b y)
  busemann_basepoint_eq_zero : ∀ y, T.b y T.o = 0
  bound_smul : ∀ (t : ℝ≥0) y p, T.b (t • y) p = t * T.b y p
  pairing_smul_invariant : ∀ (g : configuration_permutation_subgroup) y p, T.b (g • y) (g • p) = T.b y p
  abs_sub_le_mul_dist : ∀ y y' p q, (T.b y p - T.b y' p) - (T.b y q - T.b y' q) ≤ dist y y' * dist p q
  pairing_le_busemann : ∀ y z, MetricCone.matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation ≤ T.b y (T.ν z)
  dist_sq_le : ∀ y p, dist p (T.ν y) ^ 2 ≤ dist p T.o ^ 2 + MetricCone.isi_100 y ^ 2 - 2 * T.b y p

namespace ScaleStepHypotheses.EquivariantRadialContraction
variable {A : DenseRationalPlaceSystem} {T : ScaleStepHypotheses A} (h : T.EquivariantRadialContraction)
include h

theorem radial_map_zero : T.ν 0 = T.o := by
  have e := h.dist_sq_le 0 T.o
  simp only [dist_self, h.busemann_basepoint_eq_zero, MetricCone.prime_local_map_zero] at e
  exact (dist_eq_zero.1 (by nlinarith [dist_nonneg (x := T.o) (y := T.ν 0)])).symm

theorem eq_zero_of_derivation_relation (p : T.P) : T.b 0 p = 0 := by
  simpa [MetricCone.nnreal_zero_smul] using h.bound_smul 0 0 p

theorem abs_pairing_sub_le_dist_mul_dist (y y' : A.M.F) (p q : T.P) :
    |T.b y p - T.b y' q| ≤ dist y y' * dist p T.o + dist y' 0 * dist p q := by
  have e₁ := h.abs_sub_le_mul_dist y y' p T.o
  have e₂ := h.abs_sub_le_mul_dist y' y p T.o
  have e₃ := h.abs_sub_le_mul_dist y' 0 p q
  have e₄ := h.abs_sub_le_mul_dist y' 0 q p
  simp only [h.busemann_basepoint_eq_zero, h.eq_zero_of_derivation_relation, sub_zero, dist_comm y' y, dist_comm q p] at e₁ e₂ e₃ e₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem abs_coordinate_le_mul_dist (y : A.M.F) (p : T.P) : |T.b y p| ≤ dist y 0 * dist p T.o := by
  simpa [h.eq_zero_of_derivation_relation] using h.abs_pairing_sub_le_dist_mul_dist y 0 p p

end ScaleStepHypotheses.EquivariantRadialContraction

variable {R : UltrafilterScale} (S : ResidueDerivationData R) (T : ℕ → ScaleStepHypotheses S.A)

abbrev nonnegative_real_parameter := BoundedScaledSequence R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)
abbrev FermionicVacuumRelations := BoundedScaledSequence R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)
abbrev TwoPointTestFunction := pointed_metric_ultralimit R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)

variable {S T}

theorem FermionicVacuumRelations.eventually_scaled_dist_le (g : ProjectiveVarieties_1) (p : FermionicVacuumRelations S T) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
      |1 / (S.lam i : ℝ)| * dist (g i • p.val i) (T i).o ≤ C := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨C, hC.mono fun i hi => ?_⟩
  rwa [← (T i).fixed_by_permutations (g i), dist_smul]

def FermionicVacuumRelations.aeval_preserves_congruence (g : ProjectiveVarieties_1) (p : FermionicVacuumRelations S T) : FermionicVacuumRelations S T := ⟨fun i => g i • p.val i, p.eventually_scaled_dist_le g⟩
def FermionicVacuumRelations.exists_valuation_adapted_coordinates : FermionicVacuumRelations S T := ⟨fun i => (T i).o, 0, .of_forall fun _ => by rw [dist_self, mul_zero]⟩

theorem ultralimit_map_mk_2 (g : ProjectiveVarieties_1) :
    ∃ F : TwoPointTestFunction S T → TwoPointTestFunction S T, ∀ p : FermionicVacuumRelations S T, F (pointed_metric_ultralimit.mk p) = pointed_metric_ultralimit.mk (p.aeval_preserves_congruence g) := by
  refine (pointed_metric_ultralimit.exists_hom_of_period_map (fun i (x : (T i).P) => g i • x) 1
    (fun i => (isometry_smul _ (g i)).lipschitzWith) ⟨0, .of_forall fun i => ?_⟩).imp
    fun F hF p => hF.2 p (p.aeval_preserves_congruence g) fun _ => rfl
  simp [(T i).fixed_by_permutations]

def translate_level_set (g : ProjectiveVarieties_1) : TwoPointTestFunction S T → TwoPointTestFunction S T := (ultralimit_map_mk_2 g).choose

theorem ultralimit_action_mk (g : ProjectiveVarieties_1) (p : FermionicVacuumRelations S T) : translate_level_set g (pointed_metric_ultralimit.mk p) = pointed_metric_ultralimit.mk (p.aeval_preserves_congruence g) :=
  (ultralimit_map_mk_2 g).choose_spec p

theorem translate_one (p : TwoPointTestFunction S T) : translate_level_set 1 p = p := by
  obtain ⟨p, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 p
  rw [ultralimit_action_mk]
  exact pointed_metric_ultralimit.ideal_sheaf_data_congr (.of_forall fun i => one_smul _ (p.val i))

theorem translate_mul (g h : ProjectiveVarieties_1) (p : TwoPointTestFunction S T) : translate_level_set (g * h) p = translate_level_set g (translate_level_set h p) := by
  obtain ⟨p, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 p
  rw [ultralimit_action_mk, ultralimit_action_mk, ultralimit_action_mk]
  exact pointed_metric_ultralimit.ideal_sheaf_data_congr (.of_forall fun i => mul_smul (g i) (h i) (p.val i))

theorem isometry_translate (g : ProjectiveVarieties_1) : Isometry (translate_level_set g : TwoPointTestFunction S T → TwoPointTestFunction S T) := by
  refine Isometry.of_dist_eq fun p q => ?_
  obtain ⟨p, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 p
  obtain ⟨q, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 q
  rw [ultralimit_action_mk, ultralimit_action_mk, pointed_metric_ultralimit.dist_mk_mk, pointed_metric_ultralimit.dist_mk_mk]
  congr 1
  funext i
  exact congrArg _ (dist_smul (g i) (p.val i) (q.val i))

instance : MulAction ProjectiveVarieties_1 (TwoPointTestFunction S T) where
  smul := translate_level_set
  one_smul := translate_one
  mul_smul := translate_mul
instance : IsIsometricSMul ProjectiveVarieties_1 (TwoPointTestFunction S T) := ⟨isometry_translate⟩

theorem ultralimit_mk_action (g : ProjectiveVarieties_1) (p : FermionicVacuumRelations S T) : g • pointed_metric_ultralimit.mk p = pointed_metric_ultralimit.mk (p.aeval_preserves_congruence g) := ultralimit_action_mk g p

def two_point_test_value (x : S.root_coroot_span) (p : TwoPointTestFunction S T) : ℝ := exists_pointwise_ultrafilter_limit R.U fun i =>
  (T i).b ((pointed_metric_ultralimit.mk_surjective_1 x).choose.val i) ((pointed_metric_ultralimit.mk_surjective_1 p).choose.val i) /
    (S.lam i : ℝ) ^ 2

private theorem abs_inv_mul_abs_inv_eq_div_sq (i : ℕ) (a c : ℝ) :
    |1 / (S.lam i : ℝ)| * a * (|1 / (S.lam i : ℝ)| * c) = a * c / (S.lam i : ℝ) ^ 2 := by
  rw [mul_mul_mul_comm, ← sq, sq_abs]
  ring

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).EquivariantRadialContraction)
include H

theorem exists_nonexpansive_test_function : ∃ F : S.root_coroot_span → TwoPointTestFunction S T, LipschitzWith 1 F ∧
    (∀ y : nonnegative_real_parameter S, ∃ p : FermionicVacuumRelations S T, ∀ i, p.val i = (T i).ν (y.val i)) ∧
    ∀ (y : nonnegative_real_parameter S) (p : FermionicVacuumRelations S T),
      (∀ᶠ i in (R.U : Filter ℕ), p.val i = (T i).ν (y.val i)) →
      F (pointed_metric_ultralimit.mk y) = pointed_metric_ultralimit.mk p := by
  refine pointed_metric_ultralimit.exists_pointed_ultralimit_map (fun i => (T i).ν) 1 (H.mono fun i hi a b => ?_)
    ⟨0, H.mono fun i hi => ?_⟩
  · rw [NNReal.coe_one, one_mul]
    exact mul_le_mul_of_nonneg_left (hi.dist_map_le_1 a b) (abs_nonneg _)
  · simp [hi.radial_map_zero]

def encode_integral_pair : S.root_coroot_span → TwoPointTestFunction S T := (exists_nonexpansive_test_function H).choose

theorem eventually_bounded_scaled_dist_1 (y : nonnegative_real_parameter S) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
      |1 / (S.lam i : ℝ)| * dist ((T i).ν (y.val i)) (T i).o ≤ C := by
  obtain ⟨C, hC⟩ := y.bdd
  refine ⟨C, (H.and hC).mono fun i hi => le_trans ?_ hi.2⟩
  gcongr
  simpa [hi.1.radial_map_zero] using hi.1.dist_map_le_1 (y.val i) 0

def vacuum_relations_of_parameter (y : nonnegative_real_parameter S) : FermionicVacuumRelations S T := ⟨fun i => (T i).ν (y.val i), eventually_bounded_scaled_dist_1 H y⟩

theorem ultralimit_map_mk_1 (y : nonnegative_real_parameter S) : encode_integral_pair H (pointed_metric_ultralimit.mk y) = pointed_metric_ultralimit.mk (vacuum_relations_of_parameter H y) :=
  (exists_nonexpansive_test_function H).choose_spec.2.2 y (vacuum_relations_of_parameter H y) (.of_forall fun _ => rfl)

theorem metric_ultralimit_representative_identity : encode_integral_pair H 0 = pointed_metric_ultralimit.mk FermionicVacuumRelations.exists_valuation_adapted_coordinates := by
  rw [show (0 : S.root_coroot_span) = pointed_metric_ultralimit.mk (⟨fun _ => 0, 0, by simp⟩ : nonnegative_real_parameter S) from rfl, ultralimit_map_mk_1]
  exact pointed_metric_ultralimit.ideal_sheaf_data_congr (H.mono fun i hi => hi.radial_map_zero)

theorem tendsto_rescaled_pairing (y : nonnegative_real_parameter S) (q : FermionicVacuumRelations S T) :
    Tendsto (fun i => (T i).b (y.val i) (q.val i) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 (two_point_test_value (pointed_metric_ultralimit.mk y) (pointed_metric_ultralimit.mk q))) := by
  obtain ⟨hy, hq⟩ := And.intro (pointed_metric_ultralimit.mk_surjective_1 (pointed_metric_ultralimit.mk y : S.root_coroot_span)).choose_spec
    (pointed_metric_ultralimit.mk_surjective_1 (pointed_metric_ultralimit.mk q : TwoPointTestFunction S T)).choose_spec
  unfold two_point_test_value
  generalize (pointed_metric_ultralimit.mk_surjective_1 (pointed_metric_ultralimit.mk y : S.root_coroot_span)).choose = y' at hy ⊢
  generalize (pointed_metric_ultralimit.mk_surjective_1 (pointed_metric_ultralimit.mk q : TwoPointTestFunction S T)).choose = q' at hq ⊢
  let z : nonnegative_real_parameter S := ⟨fun _ => 0, 0, by simp⟩
  have hP := ((pointed_metric_ultralimit.tendsto_dist_lift y' z).mul (pointed_metric_ultralimit.tendsto_dist_lift q' FermionicVacuumRelations.exists_valuation_adapted_coordinates)).eventually_le_const
    (lt_add_one _)
  have hlim := ((pointed_metric_ultralimit.scheme_with_ideal_mk_congr.1 hy).mul (pointed_metric_ultralimit.tendsto_dist_lift q' FermionicVacuumRelations.exists_valuation_adapted_coordinates)).add
    ((pointed_metric_ultralimit.tendsto_dist_lift y z).mul (pointed_metric_ultralimit.scheme_with_ideal_mk_congr.1 hq))
  rw [zero_mul, mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_dist
    (tendsto_ultrafilter_of_bounded_1 R.U ((H.and hP).mono fun i hi => le_trans ?_ hi.2))
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) (H.mono fun i hi => ?_) hlim)
  · rw [abs_div, abs_of_nonneg (sq_nonneg (S.lam i : ℝ)), abs_inv_mul_abs_inv_eq_div_sq]
    exact div_le_div_of_nonneg_right (hi.1.abs_coordinate_le_mul_dist _ _) (sq_nonneg _)
  · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg (S.lam i : ℝ)), abs_inv_mul_abs_inv_eq_div_sq,
      abs_inv_mul_abs_inv_eq_div_sq, ← add_div]
    exact div_le_div_of_nonneg_right (hi.abs_pairing_sub_le_dist_mul_dist _ _ _ _) (sq_nonneg _)

def hadamard_action : S.HadamardAction := { B := TwoPointTestFunction S T, ν := fun x => encode_integral_pair H x.1, modular_matrix_entry := fun x => two_point_test_value x.1 }

end Ari_102.number_field_zeta_condition.PrimeMetricCones
