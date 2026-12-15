module

public import P.ScaledCoordinateMeasure_M95856
public import P.UniformizationOfBasisImages_M24480

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticResidueChoice
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem abs_le_exp_of_log_le {x B : ℝ} (h : Real.log x ≤ B) : |x| ≤ Real.exp B := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (Real.exp_pos B).le
  · rw [← Real.exp_log_eq_abs hx]
    exact Real.exp_le_exp.mpr h

theorem next_multiple_bounds (q d : ℕ) (hd : 0 < d) : q ≤ d * (q / d + 1) ∧ d * (q / d + 1) ≤ q + d := by
  have h1 := Nat.div_add_mod q d
  have h2 := Nat.mod_lt q hd
  rw [mul_add, mul_one]
  generalize d * (q / d) = t at h1 ⊢
  generalize q % d = s at h1 h2
  omega

theorem exists_power_between_bounds (u Ω P : ℕ) (hP : 1 < P) (h_mem_2487 : 1 ≤ Ω) (h_arg_10901 : Ω ≤ u) :
    ∃ a : ℕ, u ≤ Ω * P ^ a ∧ Ω * P ^ a ≤ P * u := by
  have hex : ∃ a : ℕ, u ≤ Ω * P ^ a :=
    ⟨u, (Nat.lt_pow_self hP : u < P ^ u).le.trans (le_mul_of_one_le_left (Nat.zero_le _) h_mem_2487)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero, mul_one]
    exact h_arg_10901.trans (le_mul_of_one_le_left (Nat.zero_le _) hP.le)
  · have stable_subspace_of_commuting_span : ¬ u ≤ Ω * P ^ (Nat.find hex - 1) := Nat.find_min hex (by omega)
    have hs : Nat.find hex = Nat.find hex - 1 + 1 := by omega
    rw [hs, pow_succ, ← mul_assoc, mul_comm P u]
    exact Nat.mul_le_mul_right P (not_le.mp stable_subspace_of_commuting_span).le

set_option maxHeartbeats 800000 in
theorem exists_rational_scale_of_exp_bound : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m m' r q : ℕ), 1 ≤ m → m ≤ m' → 1 ≤ r → r ≤ m' → (m' : ℝ) ≤ E.Z → m' ≤ E.sc.n →
      SmallRangeSequence E.w E.sc m q → E.RelativeDifferentialPointData m r q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) →
      ∃ S : rational_scale_bound, S.P = E.P ∧ S.υ = E.υ ∧ S.r = r ∧ q ≤ S.Ω ∧ (S.Ω : ℝ) - q ≤ (E.P : ℝ) ^ r ∧
        SmallRangeSequence E.w E.sc m (S.N 0) ∧ SmallRangeSequence E.w E.sc m S.Ω ∧ (∀ j ≤ r, SmallRangeSequence E.w E.sc m' (S.N j)) ∧
        SmallRangeSequence E.w E.sc m' S.nilpotent_period_map_det_norm_criterion ∧ (∀ j ≤ r, E.RelativeDifferentialPointData m r (S.N j)) ∧ E.RelativeDifferentialPointData m r S.Ω ∧ E.Υ * S.nilpotent_period_map_det_norm_criterion ≤ S.N r ∧
        E.sc.Y ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ S.nilpotent_period_map_det_norm_criterion ∧ E.Υ * S.Ω ≤ S.nilpotent_period_map_det_norm_criterion ∧ S.N 0 * E.Υ ≤ E.top ∧
        (S.Ω : ℝ) * E.Υ ≤ 2 * Real.exp (E.Z ^ 2) := by
  refine ⟨7, ?_⟩
  intro E hE m m' r q hm hmm' hr h_loc_15035 h_loc_17113 hmn h_loc_5708 h_loc_23479 hqX
  obtain ⟨hS1, hS2, -⟩ := h_loc_23479
  have h_loc_11658 : 5 ≤ E.P := E.five_le_of_matrix_bound
  have h_lt_117 : 0 < E.P := by omega
  have hP1 : 1 < E.P := by omega
  have h_loc_8390 : (5 : ℝ) ≤ E.P := by exact_mod_cast h_loc_11658
  have h_loc_452 : (1 : ℝ) < E.P := by linarith
  have h_loc_2087 : (0 : ℝ) < E.P := by linarith
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : (0 : ℝ) ≤ E.Z := by linarith
  have h_loc_13196 : 2 * E.Z ≤ E.Z ^ 2 := by nlinarith
  have h_lt_473 : 0 < E.Υ := pow_pos h_lt_117 _
  have h_le_6670 : 1 ≤ E.Υ := h_lt_473
  have h_loc_19922 : (E.Υ : ℝ) = (E.P : ℝ) ^ E.υ := by simp [BlowupSequenceOpenCover.Υ]
  have h_loc_11449 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast h_le_6670
  have h_le_6301 : 1 ≤ E.P ^ r := Nat.one_le_pow _ _ h_lt_117
  have h_le_3611 : E.P ^ r ≤ q := le_trans (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ h_lt_473)) hS2
  have tangent_size_one_of_height_axioms : 1 ≤ q := h_le_6301.trans h_le_3611
  set K : ℕ := ⌈E.Z ^ 2⌉₊ with h_loc_10744
  have h_loc_12289 : E.Z ^ 2 ≤ K := Nat.le_ceil _
  have hKr : (K : ℝ) ≤ E.Z ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have h_ne_zero_1119 : Real.sqrt E.Z ≤ E.Z := by
    calc Real.sqrt E.Z ≤ Real.sqrt (E.Z ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = E.Z := Real.sqrt_sq h_diff
  have hs0 : 0 ≤ Real.sqrt E.Z := Real.sqrt_nonneg _
  have hB : Real.exp (E.Z ^ 2) ≤ (E.P : ℝ) ^ K := by
    calc Real.exp (E.Z ^ 2) ≤ Real.exp (K : ℝ) := Real.exp_le_exp.mpr h_loc_12289
      _ = Real.exp 1 ^ K := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (E.P : ℝ) ^ K :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) K
  have h_loc_18040 : (q : ℝ) ≤ Real.exp (E.Z ^ 2) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg q) h_loc_11449).trans hqX
  have h_loc_11889 : q ≤ E.P ^ K := by
    have h : (q : ℝ) ≤ (E.P : ℝ) ^ K := h_loc_18040.trans hB
    exact_mod_cast h
  have h_loc_22259 : |E.sc.Y| ^ m' ≤ Real.exp (E.Z ^ 2) := by
    calc |E.sc.Y| ^ m' ≤ Real.exp (Real.sqrt E.Z) ^ m' :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_le_exp_of_log_le E.parameter_eq) _
      _ = Real.exp (m' * Real.sqrt E.Z) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (E.Z ^ 2) := Real.exp_le_exp.mpr (by
          rw [sq]; exact mul_le_mul h_loc_17113 h_ne_zero_1119 hs0 h_diff)
  have hlo : |E.sc.lo| ≤ Real.exp (Real.sqrt E.Z) := abs_le_exp_of_log_le E.parameter_eq_2
  have h_mem_539 : E.υ ≤ K + 1 := by
    have h_le_3419 : E.sc.lo ^ 2 ≤ Real.exp (E.Z ^ 2) := by
      calc E.sc.lo ^ 2 = |E.sc.lo| * |E.sc.lo| := by rw [← sq_abs, sq]
        _ ≤ Real.exp (Real.sqrt E.Z) * Real.exp (Real.sqrt E.Z) :=
          mul_le_mul hlo hlo (abs_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (Real.sqrt E.Z + Real.sqrt E.Z) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (E.Z ^ 2) := Real.exp_le_exp.mpr (by linarith)
    have h1 : (E.P : ℝ) ^ E.υ ≤ (E.P : ℝ) ^ (K + 1) := by
      calc (E.P : ℝ) ^ E.υ ≤ E.P * E.sc.lo ^ 2 := E.prime_pow_le
        _ ≤ E.P * (E.P : ℝ) ^ K := by gcongr; exact h_le_3419.trans hB
        _ = (E.P : ℝ) ^ (K + 1) := by ring
    exact (pow_le_pow_iff_right₀ h_loc_452).mp h1
  have h_le_8202 : r ≤ K := by
    have h : (r : ℝ) ≤ K := by
      have : (r : ℝ) ≤ m' := by exact_mod_cast h_loc_15035
      linarith
    exact_mod_cast h
  have h_le_8717 : |E.sc.lo| ≤ E.Υ := by
    have h2 : E.sc.lo ^ 2 ≤ E.Υ := by rw [h_loc_19922]; exact E.lower_scale_sq_le_prime_pow
    rcases le_or_gt |E.sc.lo| 1 with h | h
    · linarith
    · calc |E.sc.lo| ≤ |E.sc.lo| ^ 2 := le_self_pow₀ h.le two_ne_zero
        _ = E.sc.lo ^ 2 := sq_abs _
        _ ≤ E.Υ := h2
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = q / E.P ^ r + 1 := ⟨_, rfl⟩
  have h_loc_10126 : 0 < w := by rw [hw]; exact Nat.succ_pos _
  obtain ⟨h_mem_1223, h_loc_12415⟩ := next_multiple_bounds q (E.P ^ r) (by omega)
  rw [← hw] at h_mem_1223 h_loc_12415
  obtain ⟨Ω, h_mem_2487⟩ : ∃ Ω : ℕ, Ω = E.P ^ r * w := ⟨_, rfl⟩
  rw [← h_mem_2487] at h_mem_1223 h_loc_12415
  have h_le_2311 : Ω ≤ 2 * q := by omega
  have h_loc_5753 : 1 ≤ Ω := tangent_size_one_of_height_axioms.trans h_mem_1223
  have h_le_708 : Ω ≤ E.P ^ (K + 1) := by
    calc Ω ≤ 2 * q := h_le_2311
      _ ≤ E.P * E.P ^ K := Nat.mul_le_mul (by omega) h_loc_11889
      _ = E.P ^ (K + 1) := by ring
  have h_le_2197 : E.Υ ≤ E.P ^ (K + 1) := Nat.pow_le_pow_right h_lt_117 h_mem_539
  obtain ⟨nilpotent_period_map_det_norm_criterion, h_loc_17169⟩ : ∃ nilpotent_period_map_det_norm_criterion : ℕ,
      nilpotent_period_map_det_norm_criterion = ⌈max (|E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2) ((E.Υ : ℝ) * Ω)⌉₊ := ⟨_, rfl⟩
  have h_loc_22778 : |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ nilpotent_period_map_det_norm_criterion :=
    h_loc_17169 ▸ (le_max_left _ _).trans (Nat.le_ceil _)
  have h_loc_330 : (E.Υ : ℝ) * Ω ≤ nilpotent_period_map_det_norm_criterion := h_loc_17169 ▸ (le_max_right _ _).trans (Nat.le_ceil _)
  have h_le_1439 : E.Υ * Ω ≤ nilpotent_period_map_det_norm_criterion := by exact_mod_cast h_loc_330
  have h_loc_7686 : 1 ≤ nilpotent_period_map_det_norm_criterion := le_trans (Nat.mul_le_mul h_le_6670 h_loc_5753) h_le_1439
  have h_le_968 : nilpotent_period_map_det_norm_criterion ≤ E.P ^ (4 * K + 2) := by
    rw [h_loc_17169, Nat.ceil_le]
    have h_loc_14782 : (E.P : ℝ) ^ r ≤ (E.P : ℝ) ^ K := pow_le_pow_right₀ h_loc_452.le h_le_8202
    have h_loc_4523 : (E.Υ : ℝ) ≤ (E.P : ℝ) ^ (K + 1) := by exact_mod_cast h_le_2197
    have h_loc_16844 : (Ω : ℝ) ≤ (E.P : ℝ) ^ (K + 1) := by exact_mod_cast h_le_708
    push_cast
    apply max_le
    · calc |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2
          ≤ (E.P : ℝ) ^ K * (E.P : ℝ) ^ K * ((E.P : ℝ) ^ (K + 1)) ^ 2 := by
            gcongr
            exact h_loc_22259.trans hB
        _ = (E.P : ℝ) ^ (4 * K + 2) := by ring
    · calc (E.Υ : ℝ) * Ω ≤ (E.P : ℝ) ^ (K + 1) * (E.P : ℝ) ^ (K + 1) := by gcongr
        _ = (E.P : ℝ) ^ (2 * K + 2) := by ring
        _ ≤ (E.P : ℝ) ^ (4 * K + 2) := pow_le_pow_right₀ h_loc_452.le (by omega)
  obtain ⟨a, h_arg_14138, h_arg_674⟩ := exists_power_between_bounds (E.Υ * nilpotent_period_map_det_norm_criterion) Ω E.P hP1 h_loc_5753
    ((le_mul_of_one_le_left (Nat.zero_le _) h_le_6670).trans (h_le_1439.trans (le_mul_of_one_le_left (Nat.zero_le _) h_le_6670)))
  let S : rational_scale_bound := ⟨E.P, w, E.υ, a, r, nilpotent_period_map_det_norm_criterion, by omega, h_loc_10126, hr, h_loc_7686⟩
  have h_subset_49 : S.Ω = Ω := by rw [h_mem_2487]; rfl
  have h_loc_15685 : ∀ j, S.N j = Ω * E.P ^ (a + (r - j) * (E.υ + 1)) := fun j => by rw [← h_subset_49]; rfl
  have h_loc_14644 : S.nilpotent_period_map_det_norm_criterion = nilpotent_period_map_det_norm_criterion := rfl
  have hne_109 : K ^ 2 + 8 * K + 5 ≤ ⌈E.Z ^ 5⌉₊ := by
    have h : ((K ^ 2 + 8 * K + 5 : ℕ) : ℝ) ≤ E.Z ^ 5 := by
      push_cast
      have h1 : (K : ℝ) ^ 2 ≤ (E.Z ^ 2 + 1) ^ 2 := pow_le_pow_left₀ hK0 hKr 2
      have hy : (1 : ℝ) ≤ E.Z ^ 2 := by linarith
      have h_loc_7969 : E.Z ^ 2 ≤ (E.Z ^ 2) ^ 2 := le_self_pow₀ hy two_ne_zero
      have h5 : (E.Z ^ 2) ^ 2 * 100 ≤ E.Z ^ 5 := by
        have : E.Z ^ 5 = (E.Z ^ 2) ^ 2 * E.Z := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left int_109 (by positivity)
      linarith
    exact_mod_cast h.trans (Nat.le_ceil _)
  have h_le_7468 : S.N 0 * E.Υ ≤ E.top := by
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : r * (E.υ + 1) ≤ K * (K + 2) := Nat.mul_le_mul h_le_8202 (by omega)
    rw [h_loc_15685]
    calc Ω * E.P ^ (a + (r - 0) * (E.υ + 1)) * E.Υ
        = Ω * E.P ^ a * E.P ^ (r * (E.υ + 1)) * E.Υ := by rw [Nat.sub_zero, pow_add]; ring
      _ ≤ E.P * (E.Υ * nilpotent_period_map_det_norm_criterion) * E.P ^ (K * (K + 2)) * E.P ^ (K + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul h_arg_674 (Nat.pow_le_pow_right h_lt_117 parabolic_lie_automorphism_exp_of_nilpotent_ad)) h_le_2197
      _ ≤ E.P * (E.P ^ (K + 1) * E.P ^ (4 * K + 2)) * E.P ^ (K * (K + 2)) * E.P ^ (K + 1) := by
          gcongr
      _ = E.P ^ (K ^ 2 + 8 * K + 5) := by ring
      _ ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := Nat.pow_le_pow_right h_lt_117 hne_109
  have h_le_2119 : ∀ j, S.N j ≤ S.N 0 := fun j => by
    rw [h_loc_15685, h_loc_15685]
    exact Nat.mul_le_mul_left Ω (Nat.pow_le_pow_right h_lt_117
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) a))
  have h_le_6998 : ∀ j, S.N r ≤ S.N j := fun j => by
    rw [h_loc_15685, h_loc_15685]
    exact Nat.mul_le_mul_left Ω (Nat.pow_le_pow_right h_lt_117
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) a))
  have h_le_8780 : ∀ j, Ω ≤ S.N j := fun j => by
    rw [h_loc_15685]; exact le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ h_lt_117)
  have h_le_2294 : S.N 0 ≤ E.top := (le_mul_of_one_le_right (Nat.zero_le _) h_le_6670).trans h_le_7468
  have log_size_le : E.Υ * nilpotent_period_map_det_norm_criterion ≤ S.N r := by
    rw [h_loc_15685, Nat.sub_self, zero_mul, add_zero]; exact h_arg_14138
  have exh_100 : ∀ N : ℕ, 1 ≤ N → N ≤ E.top → (Fintype.card E.w.D : ℝ) * Real.log N ≤ E.sc.T := by
    intro N hN1 h_loc_18819
    have h_loc_15806 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have h_loc_23672 : (N : ℝ) ≤ (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
      have : N ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := h_loc_18819
      exact_mod_cast this
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have h_le_110 : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ Real.log E.Z := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos h_loc_2087 _) E.pow_le
    have h_loc_24871 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h_loc_9480 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log E.P :=
      mul_nonneg has_matrix_derivative_at_ratio (Real.log_nonneg h_loc_452.le)
    have hu : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ (by linarith)
    calc (Fintype.card E.w.D : ℝ) * Real.log N
        ≤ (Fintype.card E.w.D : ℝ) * Real.log ((E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h_loc_23672) has_matrix_derivative_at_ratio
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by
          rw [Real.log_pow]; ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z :=
          mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le (h_le_110.trans h_loc_24871) h_loc_9480 (by positivity)
      _ ≤ E.Z ^ 7 := by
          linarith [mul_nonneg (mul_nonneg h_diff (by linarith : (0 : ℝ) ≤ E.Z ^ 5)) (by linarith : (0 : ℝ) ≤ E.Z - 2),
            le_mul_of_one_le_right h_diff hu]
      _ ≤ E.sc.T := hE.2.1
  have h_le_2202 : nilpotent_period_map_det_norm_criterion ≤ E.top :=
    (le_mul_of_one_le_left (Nat.zero_le _) h_le_6670).trans (log_size_le.trans ((h_le_6998 0).trans h_le_2294))
  have h_loc_24559 : E.sc.Y ^ m' * E.sc.lo ≤ nilpotent_period_map_det_norm_criterion := by
    have h_mem_1528 : 0 ≤ |E.sc.Y| ^ m' := pow_nonneg (abs_nonneg _) _
    have h_loc_17197 : (1 : ℝ) ≤ (E.P : ℝ) ^ r * E.Υ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_loc_452.le) h_loc_11449
    calc E.sc.Y ^ m' * E.sc.lo ≤ |E.sc.Y ^ m' * E.sc.lo| := le_abs_self _
      _ = |E.sc.Y| ^ m' * |E.sc.lo| := by rw [abs_mul, abs_pow]
      _ ≤ |E.sc.Y| ^ m' * E.Υ := mul_le_mul_of_nonneg_left h_le_8717 h_mem_1528
      _ ≤ |E.sc.Y| ^ m' * E.Υ * ((E.P : ℝ) ^ r * E.Υ) :=
          le_mul_of_one_le_right (mul_nonneg h_mem_1528 (by positivity)) h_loc_17197
      _ = |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 := by ring
      _ ≤ nilpotent_period_map_det_norm_criterion := h_loc_22778
  have h_loc_14967 : ∀ N : ℕ, q ≤ N → N ≤ S.N 0 → E.RelativeDifferentialPointData m r N := fun N h1 h2 =>
    And.intro (hS1.trans (by exact_mod_cast h1)) (And.intro (hS2.trans h1)
      (Or.inl ((Nat.mul_le_mul_right _ h2).trans h_le_7468)))
  refine ⟨S, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h_le_7468, ?_⟩
  · rw [h_subset_49]; exact h_mem_1223
  · rw [h_subset_49]
    have : (Ω : ℝ) ≤ q + (E.P ^ r : ℕ) := by exact_mod_cast h_loc_12415
    push_cast at this
    linarith
  · exact And.intro (h_loc_5708.1.trans (by exact_mod_cast h_mem_1223.trans (h_le_8780 0)))
      (exh_100 _ (tangent_size_one_of_height_axioms.trans (h_mem_1223.trans (h_le_8780 0))) h_le_2294)
  · rw [h_subset_49]
    exact And.intro (h_loc_5708.1.trans (by exact_mod_cast h_mem_1223))
      (exh_100 _ h_loc_5753 ((h_le_8780 0).trans h_le_2294))
  · intro j _
    have h_le_1260 : nilpotent_period_map_det_norm_criterion ≤ S.N j :=
      (le_mul_of_one_le_left (Nat.zero_le _) h_le_6670).trans (log_size_le.trans (h_le_6998 j))
    exact And.intro (h_loc_24559.trans (by exact_mod_cast h_le_1260))
      (exh_100 _ (h_loc_5753.trans (h_le_8780 j)) ((h_le_2119 j).trans h_le_2294))
  · rw [h_loc_14644]
    exact And.intro h_loc_24559 (exh_100 _ h_loc_7686 h_le_2202)
  · intro j _
    exact h_loc_14967 _ (h_mem_1223.trans (h_le_8780 j)) (h_le_2119 j)
  · rw [h_subset_49]
    exact h_loc_14967 _ h_mem_1223 (h_le_8780 0)
  · rw [h_loc_14644]; exact log_size_le
  · rw [h_loc_14644]
    have hY : E.sc.Y ^ m' ≤ |E.sc.Y| ^ m' := (le_abs_self _).trans (abs_pow _ _).le
    calc E.sc.Y ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2
        ≤ |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hY (by positivity)) (by positivity)
      _ ≤ (nilpotent_period_map_det_norm_criterion : ℝ) := h_loc_22778
  · rw [h_loc_14644, h_subset_49]; exact h_le_1439
  · rw [h_subset_49]
    have h2 : (Ω : ℝ) ≤ 2 * q := by exact_mod_cast h_le_2311
    calc (Ω : ℝ) * E.Υ ≤ 2 * q * E.Υ := by gcongr
      _ = 2 * ((q : ℝ) * E.Υ) := by ring
      _ ≤ 2 * Real.exp (E.Z ^ 2) := by linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticResidueChoice

end
