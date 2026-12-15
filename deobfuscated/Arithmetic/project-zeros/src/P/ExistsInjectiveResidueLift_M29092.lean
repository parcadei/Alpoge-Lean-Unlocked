module

public import P.PairedCoordinateIndices_M32793

@[expose] public section

noncomputable section

open MeasureTheory

namespace ExtendedRiemannHypothesis_1.ArithmeticDistributions.ArithmeticExponential

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem real_slice_eq_ioc (E : BlowupSequenceOpenCover L) (j : ℕ) :
    E.real_slice j = Set.Ioc (E.measure_scale_2 j) (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant) := by
  have hmono : Monotone fun t : ℕ => E.g.β * Real.exp (t * E.g.η) := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left _ E.g.beta_condition.le
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) E.g.inv_sq_pos.le
  have h := hmono.biUnion_Ico_Ioc_map_succ (j * E.N₁) ((j + 1) * E.N₁ - 1)
  have hN : 1 ≤ E.N₁ := le_trans (by norm_num) E.two_le_threshold
  have e1 : E.measure_scale_2 j = E.g.β * Real.exp (((j * E.N₁ : ℕ) : ℝ) * E.g.η) := by
    simp only [BlowupSequenceOpenCover.measure_scale_2]; push_cast; ring_nf
  have e2 : E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant =
      E.g.β * Real.exp ((((j + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η) := by
    have hle : 1 ≤ (j + 1) * E.N₁ := le_trans hN (Nat.le_mul_of_pos_left _ (Nat.succ_pos j))
    simp only [BlowupSequenceOpenCover.measure_scale_2, BlowupSequenceOpenCover.arithmetic_measure_constant]
    rw [Nat.cast_sub hle, mul_assoc, ← Real.exp_add]
    push_cast; ring_nf
  rw [e2, e1]
  refine Eq.trans ?_ h
  ext μ
  simp [BlowupSequenceOpenCover.real_slice, BlowupSequenceOpenCover.eli_100, com_125.FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Finset.mem_Ico, Set.mem_Ico, Set.mem_Ioc,
    Order.succ_eq_add_one, and_assoc, and_left_comm]

theorem measure_scale_pos_1 (E : BlowupSequenceOpenCover L) (j : ℕ) : 0 < E.measure_scale_2 j := by
  unfold BlowupSequenceOpenCover.measure_scale_2; exact mul_pos E.g.beta_condition (Real.exp_pos _)

theorem measure_scale_zero (E : BlowupSequenceOpenCover L) : E.measure_scale_2 0 = E.g.β := by
  simp [BlowupSequenceOpenCover.measure_scale_2]

theorem measure_scale_succ (E : BlowupSequenceOpenCover L) (j : ℕ) :
    E.measure_scale_2 (j + 1) = E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant * Real.exp E.g.η := by
  simp only [BlowupSequenceOpenCover.measure_scale_2, BlowupSequenceOpenCover.arithmetic_measure_constant, mul_assoc, ← Real.exp_add]
  congr 1; congr 1; push_cast; ring

theorem measure_scale_strict_mono (E : BlowupSequenceOpenCover L) {i i' : ℕ} (h : i < i') : E.measure_scale_2 i < E.measure_scale_2 i' := by
  unfold BlowupSequenceOpenCover.measure_scale_2
  apply mul_lt_mul_of_pos_left _ E.g.beta_condition
  apply Real.exp_lt_exp.2
  have hN : (0 : ℝ) < E.N₁ := by have := E.two_le_threshold; positivity
  have hi : (i : ℝ) < i' := by exact_mod_cast h
  have := mul_lt_mul_of_pos_right hi (mul_pos hN E.g.inv_sq_pos)
  nlinarith

theorem measure_scale_mono_1 (E : BlowupSequenceOpenCover L) {i i' : ℕ} (h : i ≤ i') : E.measure_scale_2 i ≤ E.measure_scale_2 i' := by
  rcases h.lt_or_eq with h | h
  · exact (measure_scale_strict_mono E h).le
  · rw [h]

theorem measure_scale_add_period_1 (E : BlowupSequenceOpenCover L) (j k : ℕ) :
    E.measure_scale_2 (j + k * E.m₁) = (E.P : ℝ) ^ k * E.measure_scale_2 j := by
  have hP : (0 : ℝ) < E.P := by exact_mod_cast E.p.1.P.prop.pos
  have hm := E.relation_term_weight
  unfold BlowupSequenceOpenCover.measure_scale_2
  have e : ((j + k * E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η = j * E.N₁ * E.g.η + k * Real.log E.P := by
    push_cast
    rw [show ((E.P : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) from rfl, ← hm]; ring
  rw [e, Real.exp_add, Real.exp_nat_mul, Real.exp_log hP]; ring

theorem exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hx := Real.exp_pos x
  have e : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_right h hx.le
  nlinarith

theorem sum_measure_scale (E : BlowupSequenceOpenCover L) (M : ℕ) :
    (Real.exp E.arithmetic_measure_constant * Real.exp E.g.η - 1) * ∑ j ∈ Finset.range M, E.measure_scale_2 j = E.measure_scale_2 M - E.g.β := by
  induction M with
  | zero => simp [BlowupSequenceOpenCover.measure_scale_2]
  | succ M ih => rw [Finset.sum_range_succ, mul_add, ih, measure_scale_succ E M]; ring

theorem card_intervals_meeting_set_le {A B : ℕ → ℝ} (hAB : ∀ i i', i < i' → B i' < A i) (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (s : Finset ℝ) (M : ℕ) :
    ((Finset.range M).filter (fun j => ∃ v ∈ s, A (φ j) ≤ v ∧ v ≤ B (φ j))).card ≤ s.card := by
  classical
  have hsub : (Finset.range M).filter (fun j => ∃ v ∈ s, A (φ j) ≤ v ∧ v ≤ B (φ j)) ⊆
      s.biUnion (fun v => (Finset.range M).filter (fun j => A (φ j) ≤ v ∧ v ≤ B (φ j))) := by
    intro j hj
    obtain ⟨h_loc_12511, v, wed_100, h1, h2⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_biUnion.2 ⟨v, wed_100, Finset.mem_filter.2 ⟨h_loc_12511, h1, h2⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ v ∈ s, ((Finset.range M).filter (fun j => A (φ j) ≤ v ∧ v ≤ B (φ j))).card
      ≤ ∑ _v ∈ s, 1 := Finset.sum_le_sum fun v _ => by
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        obtain ⟨-, harnack_imaginary_part, polynomial_differentiation⟩ := Finset.mem_filter.1 ha
        obtain ⟨-, hb1, hb2⟩ := Finset.mem_filter.1 hb
        by_contra eva_108
        rcases lt_or_gt_of_ne eva_108 with h | h
        · have := hAB _ _ (hφ h); linarith
        · have := hAB _ _ (hφ h); linarith
    _ = s.card := by simp

theorem measure_scale_log_bound (E : BlowupSequenceOpenCover L) {a₀ : ℝ} (ha : 0 < a₀) {i i' : ℕ} (hii : i < i') :
    Real.log (a₀ / E.measure_scale_2 i') < Real.log (a₀ / (E.measure_scale_2 i * Real.exp E.arithmetic_measure_constant)) := by
  have hei_109 := measure_scale_pos_1 E
  have h_loc_23716 : 1 < Real.exp E.arithmetic_measure_constant := by
    have : 0 < E.arithmetic_measure_constant := by
      unfold BlowupSequenceOpenCover.arithmetic_measure_constant
      have := E.two_le_threshold
      have h2 : (1 : ℝ) < E.N₁ := by exact_mod_cast this
      exact mul_pos (by linarith) E.g.inv_sq_pos
    linarith [Real.add_one_le_exp E.arithmetic_measure_constant]
  have h1 : E.measure_scale_2 i * Real.exp E.arithmetic_measure_constant < E.measure_scale_2 i' := by
    have h2 : E.measure_scale_2 (i + 1) ≤ E.measure_scale_2 i' := measure_scale_mono_1 E hii
    have h3 : 1 < Real.exp E.g.η := by linarith [Real.add_one_le_exp E.g.η, E.g.inv_sq_pos]
    have h4 : 0 < E.measure_scale_2 i * Real.exp E.arithmetic_measure_constant := mul_pos (hei_109 i) (Real.exp_pos _)
    rw [measure_scale_succ] at h2
    have := mul_lt_mul_of_pos_left h3 h4
    linarith
  apply Real.log_lt_log (div_pos ha (hei_109 i'))
  rw [div_lt_div_iff₀ (hei_109 i') (mul_pos (hei_109 i) (Real.exp_pos _))]
  exact mul_lt_mul_of_pos_left h1 ha

theorem exists_injective_residue_lift (E : BlowupSequenceOpenCover L) {a₀ : ℝ} (ha : 0 < a₀) (s s' : Finset ℝ) (d M : ℕ) :
    ((Finset.range M).filter (fun j => ¬((∀ v ∈ s, v < Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)) ∨
        Real.log (a₀ / E.measure_scale_2 j) < v) ∧ (∀ v ∈ s', v < Real.log (a₀ / (E.measure_scale_2 (j + d) *
        Real.exp E.arithmetic_measure_constant)) ∨ Real.log (a₀ / E.measure_scale_2 (j + d)) < v)))).card ≤ s.card + s'.card := by
  classical
  have hAB := fun i i' (h : i < i') => measure_scale_log_bound E ha h
  have c1 := card_intervals_meeting_set_le (A := fun i => Real.log (a₀ / (E.measure_scale_2 i * Real.exp E.arithmetic_measure_constant)))
    (B := fun i => Real.log (a₀ / E.measure_scale_2 i)) hAB id strictMono_id s M
  have c2 := card_intervals_meeting_set_le (A := fun i => Real.log (a₀ / (E.measure_scale_2 i * Real.exp E.arithmetic_measure_constant)))
    (B := fun i => Real.log (a₀ / E.measure_scale_2 i)) hAB (fun j => j + d) (fun a b h => Nat.add_lt_add_right h _) s' M
  refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans (add_le_add c1 c2))
  intro j hj
  obtain ⟨h_loc_12511, hn⟩ := Finset.mem_filter.1 hj
  rcases not_and_or.1 hn with h | h
  · simp only [not_forall, not_or, not_lt] at h
    obtain ⟨v, wed_100, h1, h2⟩ := h
    exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h_loc_12511, v, wed_100, h1, h2⟩)
  · simp only [not_forall, not_or, not_lt] at h
    obtain ⟨v, wed_100, h1, h2⟩ := h
    exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h_loc_12511, v, wed_100, h1, h2⟩)

end ExtendedRiemannHypothesis_1.ArithmeticDistributions.ArithmeticExponential
