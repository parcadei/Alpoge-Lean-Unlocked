module

public import P.LocalizedIndicatorWeightSubEq_M59447

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.FinitePlaceMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_sq_le_scale (E : BlowupSequenceOpenCover L) : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
    one_add_mul_le_pow (by norm_num) _
  have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.five_le_of_matrix_bound
  have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) hP _
  have h3 := E.pow_le
  norm_num at h1
  linarith

theorem card_weight_indices_le_exp {E : BlowupSequenceOpenCover L} (F : E.WeightSequenceData) {k : ℕ} (hk : k < F.r) (h_le_4131 : E.Z ^ 10 ≤ E.sc.T) :
    (Fintype.card (weight_stage F k) : ℝ) ≤ Real.exp E.sc.T := by
  have hr := F.r_eq
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have hd := card_sq_le_scale E
  have h_linIndep_34 : (F.S.r : ℝ) ≤ E.Z := by rw [hr]; exact (Nat.cast_le.2 F.r_le).trans F.index_le_scale
  have h_loc_11658 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.five_le_of_matrix_bound
  have h_loc_14487 : ∀ (q : ℕ) [NeZero q],
      (Fintype.card (mem_of_coordinate_extension E.w.D q) : ℝ) = Real.exp ((Fintype.card E.w.D : ℝ) * Real.log q) := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    simp [mem_of_coordinate_extension, Fintype.card_pi, ZMod.card]
  have h_le_2922 : ∀ (q : ℕ) [NeZero q], (Fintype.card (mem_of_coordinate_extension E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [h_loc_14487, ← Real.log_pow, Real.exp_log (pow_pos hq _)]
  have h_loc_9300 : ∀ j, j ≤ F.r → (F.S.N j : ℝ) ≤ E.top := by
    intro j hj
    rcases (F.side j hj).2.2 with h | h
    · have h_le_6670 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      exact_mod_cast (Nat.le_mul_of_pos_right _ h_le_6670).trans h
    · exact_mod_cast h.le
  set t : ℝ := (E.top : ℝ) ^ Fintype.card E.w.D with ht
  have h_loc_8640 : (1 : ℝ) ≤ E.top := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne E.top)
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := one_le_pow₀ h_loc_8640
  have h_loc_13737 : (Fintype.card ((i : Fin k) → mem_of_coordinate_extension E.w.D (F.S.N i)) : ℝ) ≤ t ^ k := by
    rw [Fintype.card_pi]; push_cast
    calc (∏ i : Fin k, (Fintype.card (mem_of_coordinate_extension E.w.D (F.S.N i)) : ℝ)) ≤ ∏ _i : Fin k, t :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => by
            rw [h_le_2922]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (h_loc_9300 i (by have := i.isLt; omega)) _)
      _ = t ^ k := by simp
  have hBc : (Fintype.card ((i : Fin (F.S.r - k - 1)) → mem_of_coordinate_extension E.w.D (F.S.N (k + (i + 2)))) : ℝ) ≤
      t ^ (F.S.r - k - 1) := by
    rw [Fintype.card_pi]; push_cast
    calc (∏ i : Fin (F.S.r - k - 1), (Fintype.card (mem_of_coordinate_extension E.w.D (F.S.N (k + (i + 2)))) : ℝ)) ≤
          ∏ _i : Fin (F.S.r - k - 1), t :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => by
            rw [h_le_2922]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (h_loc_9300 _ (by have := i.isLt; omega)) _)
      _ = t ^ (F.S.r - k - 1) := by simp
  have hsum : t ^ k * t ^ (F.S.r - k - 1) ≤ t ^ F.S.r := by
    rw [← pow_add]; exact pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)
  have h_loc_14575 : (Fintype.card (weight_stage F k) : ℝ) ≤ t ^ F.S.r := by
    simp only [weight_stage, Fintype.card_prod, Nat.cast_mul]
    exact (mul_le_mul h_loc_13737 hBc (Nat.cast_nonneg _) (by positivity)).trans hsum
  have h_le_110 : 0 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have h_loc_18785 : (Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) E.pow_le
  have h_loc_24871 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ 2 * E.Z ^ 5 := by
    have := Nat.ceil_lt_add_one (pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 5)
    have h1 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ map_zeta_ratio
    linarith
  have h_loc_13896 : ((E.top : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    simp [BlowupSequenceOpenCover.top]
  have hlo_102 : (F.S.r : ℝ) * Real.log t ≤ E.sc.T := by
    rw [ht, Real.log_pow, h_loc_13896, Real.log_pow]
    have h0 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) h_le_110
    have e1 : (F.S.r : ℝ) * ((Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ))) =
        (F.S.r : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ))) := by ring
    rw [e1]
    have h_le_3220 : 2 * E.Z ^ 7 ≤ E.Z ^ 10 := by
      have h7 : 0 < E.Z ^ 7 := pow_pos (by linarith) 7
      have h23 : (2 : ℝ) ≤ E.Z ^ 3 := by linarith [le_self_pow₀ map_zeta_ratio (by norm_num : (3 : ℕ) ≠ 0)]
      calc 2 * E.Z ^ 7 ≤ E.Z ^ 3 * E.Z ^ 7 := mul_le_mul_of_nonneg_right h23 h7.le
        _ = E.Z ^ 10 := by ring
    calc (F.S.r : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ)))
        ≤ E.Z * (2 * E.Z ^ 5 * E.Z) := by
          apply mul_le_mul h_linIndep_34 _ (by positivity) (by linarith)
          exact mul_le_mul hceil (h_loc_18785.trans h_loc_24871) h0 (by positivity)
      _ = 2 * E.Z ^ 7 := by ring
      _ ≤ E.sc.T := h_le_3220.trans h_le_4131
  calc (Fintype.card (weight_stage F k) : ℝ) ≤ t ^ F.S.r := h_loc_14575
    _ = Real.exp (F.S.r * Real.log t) := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ Real.exp E.sc.T := Real.exp_le_exp.2 hlo_102

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.FinitePlaceMeasure

end
