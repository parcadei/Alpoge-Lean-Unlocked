module
public import P.WittLevelRepresentationBound_M08541
public import P.AffineRelationSystem_M06503
public import P.EventuallyExistsRatCombination_M97765
public import P.EventuallyFiltrationDistLe_M15416

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.Lift
variable [w_arith.ResidueBasisLifts.Ari_100]
open MetricCone Had_100
section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] [MulAction residue_coordinate_space X] [IsIsometricSMul residue_coordinate_space X]
  [SMulCommClass residue_coordinate_space ℝ≥0 X]
end Cone
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {C₀ : ℕ}
private theorem scaled_ratio_le_inv_pow {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have hlo_200 : 0 < l := by linarith
  have lie_103 : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ l * ((l ^ c) ^ 2 / l ^ (5 * c + 1)) / l⁻¹ ^ c := by gcongr
    _ = (l⁻¹ ^ c) ^ 2 := by
      simp only [inv_pow]
      field_simp
      ring
theorem _root_.w_arith.ResidueBasisLifts.exists_rational_approximation_step (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C : ℝ)] (h_loc_7519 : 30 * c + 19 ≤ w_arith.ResidueBasisLifts.Ari_100.be) : ∃ C' : ℕ, C' = 30 * c + 17 ∧ (∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (S : Subgroup residue_coordinate_space) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (subgroup_average S v) ≤ 2 * s.inu_100 c ∧
      hol_101 (2 * s.inu_100 c) fun p : TupleClosureAxioms C₀ s.J => dist (A.map_105 p.1 w) (subgroup_average S (A.map_105 p.1 v)) ≤ 2 * s.inu_100 c) := by
  obtain ⟨C', h_arg_5657, hC'⟩ := w_arith.ResidueBasisLifts.eventually_exists_rat_approx_of_is_rat hA h₀ (5 * c + 2) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    w_arith.ResidueBasisLifts.eventually_le_scale_parameter 3 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.eventually_pos_and_antitone] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B wed_100 hR hB
  clear h_loc_7519 h_arg_5657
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
