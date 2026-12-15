module

public import P.WittLevelRepresentationBound_M08541

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.Lift
open MetricCone Had_100

def finite_coordinate_stabilizer {Γ : Type} (Z : characteristic_locus → Γ) (I : Finset prime_measure_index) : Subgroup residue_coordinate_space where
  carrier := {g | prime_power_lift_condition_reindex g Z = Z ∧ Renaming g.1 I}
  mul_mem' hg hh := ⟨reindex_eq_self_iff_mem_stabilizer.2 (mul_mem (reindex_eq_self_iff_mem_stabilizer.1 hg.1) (reindex_eq_self_iff_mem_stabilizer.1 hh.1)), hg.2.mul hh.2⟩
  one_mem' := ⟨rfl, Renaming.tendsto_of_flat_valuation_transfer I⟩
  inv_mem' hg := ⟨reindex_eq_self_iff_mem_stabilizer.2 (inv_mem (reindex_eq_self_iff_mem_stabilizer.1 hg.1)), hg.2.exi_104⟩

theorem finite_coordinate_stabilizer_finite {Γ : Type} (Z : characteristic_locus → Γ) (I : Finset prime_measure_index) : Finite (finite_coordinate_stabilizer Z I) :=
  have := finite_residue_permutation_subgroup I
  Finite.of_injective (fun g : finite_coordinate_stabilizer Z I => (⟨g.1.1, g.2.2⟩ : residue_permutation_subgroup I))
    fun _ _ e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] [MulAction residue_coordinate_space X] [IsIsometricSMul residue_coordinate_space X]
  [SMulCommClass residue_coordinate_space ℝ≥0 X]

abbrev subgroup_average (S : Subgroup residue_coordinate_space) (u : X) : X := proj {y | ∀ g ∈ S, g • y = y} u

theorem fixed_points_closed_convex (S : Subgroup residue_coordinate_space) : NonemptyClosedConvexSet {y : X | ∀ g ∈ S, g • y = y} :=
  (fixed_points_box_cone_is_closed (S : Set residue_coordinate_space)).1.clo_100 (fixed_points_box_cone_is_closed _).2

theorem subgroup_average_nonexpansive (S : Subgroup residue_coordinate_space) (u u' : X) : dist (subgroup_average S u) (subgroup_average S u') ≤ dist u u' := by
  simpa only [NNReal.coe_one, one_mul] using (lipschitz_with_proj (fixed_points_closed_convex (X := X) S)).dist_le_mul u u'

theorem eventually_filtration_dist_le_1 {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I in atTop, dist (subgroup_average (finite_coordinate_stabilizer Z I) u) (filtration_level_condition_bounded_filtration_map Z u) ≤ ε := by
  obtain ⟨I, -, h⟩ := dist_projection_filtration_le int_109 u hε ∅
  refine eventually_atTop.2 ⟨I, fun I' hI' => ?_⟩
  have e : {y : X | ∀ g ∈ finite_coordinate_stabilizer Z I', g • y = y} =
      {y | ∀ g : residue_coordinate_space, prime_power_lift_condition_reindex g Z = Z → Renaming g.1 I' → g • y = y} :=
    Set.ext fun y => ⟨fun h g hg hr => h g ⟨hg, hr⟩, fun h g hg => h g hg.1 hg.2⟩
  rw [subgroup_average, e]
  exact h I' hI'

def residue_orbit_step {S : Subgroup residue_coordinate_space} {N : ℕ} (θ : Fin N → S) (u : X) (i : ℕ) : X :=
  if h : i < N then (θ ⟨i, h⟩).1 • u else u

theorem expected_sq_dist_average_le (S : Subgroup residue_coordinate_space) [Fintype S] {u : X} {R : ℝ} (hu : isi_100 u ≤ R) {N : ℕ}
    (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (finite_sequence_average (residue_orbit_step θ u) N) (subgroup_average S u) ^ 2) ≤ R ^ 2 / N := by
  have h0 : 0 ≤ isi_100 u := dist_nonneg
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]
  exact (mean_sq_dist_projection_bound S u hN).trans (by gcongr)

end Cone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {C₀ : ℕ}

theorem residue_map_orbit_step (P) {S : Subgroup residue_coordinate_space} {N : ℕ} (θ : Fin N → S) (v : A.M.F) (i : ℕ) :
    A.map_105 P (residue_orbit_step θ v i) = residue_orbit_step θ (A.map_105 P v) i := by
  unfold residue_orbit_step
  split_ifs
  exacts [map_to_residue_field_smul P _ v, rfl]

private theorem scaled_ratio_le_inv_pow {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have x0 : 0 < l ^ c := pow_pos (by linarith) c
  have e : l ^ (5 * c + 1) = (l ^ c) ^ 5 * l := by rw [← pow_mul, pow_succ, mul_comm c]
  have is_compatible_lie_extension : 0 < N := by nlinarith [pow_pos x0 5]
  have key : 3 * (R ^ 2 / N) * (l ^ c) ^ 3 ≤ 1 := by
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_one is_compatible_lie_extension]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hR 2) (pow_pos x0 3).le,
      pow_pos x0 5]
  rw [inv_pow, div_le_iff₀ (inv_pos.2 x0), show (l ^ c)⁻¹ ^ 2 * (l ^ c)⁻¹ = 1 / (l ^ c) ^ 3 by ring,
    le_div_iff₀ (by positivity)]
  exact key

theorem exists_rational_approximation_step (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀) (c : ℕ) :
    ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (S : Subgroup residue_coordinate_space) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (subgroup_average S v) ≤ 2 * s.inu_100 c ∧
      hol_101 (2 * s.inu_100 c) fun p : TupleClosureAxioms C₀ s.J =>
        dist (A.map_105 p.1 w) (subgroup_average S (A.map_105 p.1 v)) ≤ 2 * s.inu_100 c := by
  obtain ⟨C', ops⟩ := eventually_exists_rat_approx_of_is_rat hA h₀ (5 * c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [ops, eventually_le_scale_parameter 3, eventually_pos_and_antitone] with s ops hl ⟨_, _, pos, anti⟩ S _ v R B wed_100 hR hB
  have := Fintype.ofFinite S
  have integral_field_realization_norm_of_coords := (wed_100.range.exists_uniform_weight_power_bound (paired_integrals_unit A)).1
  obtain ⟨N, hN, hN'⟩ : ∃ N : ℕ, s.lam ^ (5 * c + 1) ≤ N ∧ (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have := Nat.ceil_lt_add_one (pow_pos (by linarith : (0 : ℝ) < s.lam) (5 * c + 1)).le
    have := one_le_pow₀ (n := 5 * c + 1) (by linarith : (1 : ℝ) ≤ s.lam)
    exact ⟨_, Nat.le_ceil _, by nlinarith [pow_succ s.lam (5 * c + 1)]⟩
  have is_compatible_lie_extension : 0 < N := Nat.cast_pos.1 ((pow_pos (by linarith) _).trans_le hN)
  have cont_diff_at_smul_fderiv_apply : 3 * (R ^ 2 / N) / s.inu_100 c ≤ s.inu_100 c ^ 2 :=
    scaled_ratio_le_inv_pow hl (dist_nonneg.trans integral_field_realization_norm_of_coords) hR hN
  have t1 : s.inu_100 c ≤ 1 := by simpa [Sc.inu_100] using anti (Nat.zero_le c)
  have valuation_of_lie_reduction_1 : s.inu_100 (5 * c + 2) ≤ s.inu_100 c := anti (by omega)
  have sq : ∀ x : ℝ, x ^ 2 ≤ 3 * (R ^ 2 / N) / s.inu_100 c → 0 ≤ x → x ≤ s.inu_100 c := fun x hx h =>
    (pow_le_pow_iff_left₀ h (pos c).le two_ne_zero).1 (hx.trans cont_diff_at_smul_fderiv_apply)
  obtain ⟨θ, h_arg_13641, hθ⟩ := hol_101.choice
    (fun θ : Fin N → S => dist (finite_sequence_average (residue_orbit_step θ v) N) (subgroup_average S v) ^ 2)
    (fun θ p => dist (finite_sequence_average (residue_orbit_step θ (A.map_105 p.1 v)) N) (subgroup_average S (A.map_105 p.1 v)) ^ 2)
    (fun _ => by positivity) (fun _ _ => by positivity) (expected_sq_dist_average_le S integral_field_realization_norm_of_coords is_compatible_lie_extension) (pos c)
    (hol_101.pri_100 (le_refl 0) fun p => expected_sq_dist_average_le S ((residue_map_preserves_invariants p.1 v).2.trans_le integral_field_realization_norm_of_coords) is_compatible_lie_extension)
  obtain ⟨w, rat, mab_100, field_condition_of_adjoint_spectrum⟩ := ops (residue_orbit_step θ v) N R B is_compatible_lie_extension
    (fun i hi => by rw [residue_orbit_step, dif_pos hi]; exact wed_100.g hA _) hN'
    (hR.trans (pow_le_pow_right₀ (by linarith) (by omega))) hB
  have pair_eq_code_of_equality := sq _ (h_arg_13641.trans (le_div_self (by positivity) (pos c) t1)) dist_nonneg
  refine ⟨w, rat, (dist_triangle _ _ _).trans (by linarith),
    (field_condition_of_adjoint_spectrum.eve_100 hθ).mono (by linarith) fun p hp => ?_⟩
  rw [congrArg (finite_sequence_average · N) (funext (residue_map_orbit_step p.1 θ v))] at hp
  linarith [sq _ hp.2 dist_nonneg,
    dist_triangle (A.map_105 p.1 w) (finite_sequence_average (residue_orbit_step θ (A.map_105 p.1 v)) N) (subgroup_average S (A.map_105 p.1 v))]

end Ari_102.PrimeLocalAnalysis.Lift
