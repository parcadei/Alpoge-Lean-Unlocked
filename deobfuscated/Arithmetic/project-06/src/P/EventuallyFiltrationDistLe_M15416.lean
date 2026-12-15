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
  haveI := finite_residue_permutation_subgroup I
  Finite.of_injective (fun g : finite_coordinate_stabilizer Z I => (⟨g.1.1, g.2.2⟩ : residue_permutation_subgroup I)) fun _ _ h =>
    Subtype.ext (Subtype.ext (Subtype.mk.inj h))

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] [MulAction residue_coordinate_space X] [IsIsometricSMul residue_coordinate_space X]
  [SMulCommClass residue_coordinate_space ℝ≥0 X]

abbrev subgroup_average (S : Subgroup residue_coordinate_space) (u : X) : X := proj {y | ∀ g ∈ S, g • y = y} u

theorem fixed_points_closed_convex (S : Subgroup residue_coordinate_space) : NonemptyClosedConvexSet {y : X | ∀ g ∈ S, g • y = y} :=
  (fixed_points_box_cone_is_closed (S : Set residue_coordinate_space)).1.clo_100 (fixed_points_box_cone_is_closed (S : Set residue_coordinate_space)).2
theorem subgroup_average_nonexpansive (S : Subgroup residue_coordinate_space) (u u' : X) : dist (subgroup_average S u) (subgroup_average S u') ≤ dist u u' := by
  simpa only [NNReal.coe_one, one_mul] using (lipschitz_with_proj (fixed_points_closed_convex S)).dist_le_mul u u'

theorem eventually_filtration_dist_le_1 {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I in atTop, dist (subgroup_average (finite_coordinate_stabilizer Z I) u) (filtration_level_condition_bounded_filtration_map Z u) ≤ ε := by
  obtain ⟨I, -, hI⟩ := dist_projection_filtration_le int_109 u hε ∅
  filter_upwards [eventually_ge_atTop I] with I' hI'
  have e : {y : X | ∀ g ∈ finite_coordinate_stabilizer Z I', g • y = y} = {y | ∀ g : residue_coordinate_space, prime_power_lift_condition_reindex g Z = Z → Renaming g.1 I' → g • y = y} :=
    Set.ext fun _ => ⟨fun h g h₁ h₂ => h g ⟨h₁, h₂⟩, fun h g hg => h g hg.1 hg.2⟩
  rw [subgroup_average, e]
  exact hI I' hI'

def residue_orbit_step {S : Subgroup residue_coordinate_space} {N : ℕ} (θ : Fin N → S) (u : X) (i : ℕ) : X :=
  if h : i < N then (θ ⟨i, h⟩).1 • u else u

theorem expected_sq_dist_average_le (S : Subgroup residue_coordinate_space) [Fintype S] {u : X} {R : ℝ} (hu : isi_100 u ≤ R) {N : ℕ} (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (finite_sequence_average (residue_orbit_step θ u) N) (subgroup_average S u) ^ 2) ≤ R ^ 2 / N := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine (mean_sq_dist_projection_bound S u hN).trans ?_
  gcongr
  exact matrix_norm_nonneg u
end Cone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {C₀ : ℕ}

theorem residue_map_orbit_step (P) {S : Subgroup residue_coordinate_space} {N : ℕ} (θ : Fin N → S) (v : A.M.F) (i : ℕ) :
    A.map_105 P (residue_orbit_step θ v i) = residue_orbit_step θ (A.map_105 P v) i := by
  unfold residue_orbit_step
  split_ifs
  exacts [map_to_residue_field_smul P _ v, rfl]

private theorem scaled_ratio_le_inv_pow {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have hlo_200 : 0 < l := by linarith
  have lie_103 : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ l * ((l ^ c) ^ 2 / l ^ (5 * c + 1)) / l⁻¹ ^ c := by gcongr
    _ = (l⁻¹ ^ c) ^ 2 := by
      simp only [inv_pow]
      field_simp
      ring

theorem exists_rational_approximation_step (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (S : Subgroup residue_coordinate_space) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (subgroup_average S v) ≤ 2 * s.inu_100 c ∧
      hol_101 (2 * s.inu_100 c) fun p : TupleClosureAxioms C₀ s.J => dist (A.map_105 p.1 w) (subgroup_average S (A.map_105 p.1 v)) ≤ 2 * s.inu_100 c := by
  obtain ⟨C', hC'⟩ := eventually_exists_rat_approx_of_is_rat hA h₀ (5 * c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [hC', eventually_le_scale_parameter 3, eventually_pos_and_antitone] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B wed_100 hR hB
  have := Fintype.ofFinite S
  have h1 : 1 ≤ s.lam := by linarith
  set N := ⌈s.lam ^ (5 * c + 1)⌉₊
  have low : s.lam ^ (5 * c + 1) ≤ N := Nat.le_ceil _
  have hN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have up : (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have : (N : ℝ) < s.lam ^ (5 * c + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 1 ≤ s.lam ^ (5 * c + 1) := one_le_pow₀ h1
    rw [pow_succ s.lam (5 * c + 1)]
    nlinarith
  have height_cons_one_le_sum : isi_100 v ≤ R := (wed_100.range.exists_uniform_weight_power_bound A.mass).1
  have small := scaled_ratio_le_inv_pow hl ((matrix_norm_nonneg v).trans height_cons_one_le_sum) hR low
  have h_le_5033 : s.inu_100 c ≤ 1 := by simpa [Sc.inu_100] using anti (Nat.zero_le c)
  have h_le_8325 : s.inu_100 (5 * c + 2) ≤ s.inu_100 c := anti (by omega)
  obtain ⟨θ, hθ, h_exists_206⟩ := hol_101.choice (C₀ := C₀) (J := s.J) (ε' := 0)
    (fun θ : Fin N → S => dist (finite_sequence_average (residue_orbit_step θ v) N) (subgroup_average S v) ^ 2)
    (fun θ p => dist (finite_sequence_average (residue_orbit_step θ (A.map_105 p.1 v)) N) (subgroup_average S (A.map_105 p.1 v)) ^ 2)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (expected_sq_dist_average_le S height_cons_one_le_sum hN) (pos c)
    (hol_101.pri_100 le_rfl fun p => expected_sq_dist_average_le S ((residue_map_preserves_invariants p.1 v).2.trans_le height_cons_one_le_sum) hN)
  have rat : ∀ i < N, IsRat d (residue_orbit_step θ v i) R B := fun i hi => by
    rw [residue_orbit_step, dite_eq_left hi]
    exact wed_100.g hA _
  obtain ⟨w, hw, mab_100, h_arg_9088⟩ := mean _ N R B hN rat up (hR.trans (pow_le_pow_right₀ h1 (by omega))) hB
  refine ⟨w, hw, ?_, (h_arg_9088.eve_100 h_exists_206).mono (by linarith) fun p ⟨h₁, h₂⟩ => ?_⟩
  · have : dist (finite_sequence_average (residue_orbit_step θ v) N) (subgroup_average S v) ≤ s.inu_100 c :=
      (sq_le_sq₀ dist_nonneg (pos c).le).1 (hθ.trans ((le_div_self (by positivity) (pos c) h_le_5033).trans small))
    linarith [dist_triangle w (finite_sequence_average (residue_orbit_step θ v) N) (subgroup_average S v)]
  · simp only [residue_map_orbit_step] at h₁
    have := (sq_le_sq₀ dist_nonneg (pos c).le).1 (h₂.trans small)
    linarith [dist_triangle (A.map_105 p.1 w) (finite_sequence_average (residue_orbit_step θ (A.map_105 p.1 v)) N) (subgroup_average S (A.map_105 p.1 v))]

end Ari_102.PrimeLocalAnalysis.Lift
