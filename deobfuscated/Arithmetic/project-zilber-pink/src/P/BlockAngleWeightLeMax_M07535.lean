module

public import P.BlockInclusionsTransposeRecover_M76324

@[expose] public section

open Bornology Real
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteIntegration_1
variable {V V' : Type} [Fintype V] [Fintype V'] {θ : ℝ}

theorem triangle_weight_eq_half_perimeter (p q r : double_block_equiv) (θ : ℝ) :
    ultrametric_theta_torsion_criterion (Set.range ![p, q, r]) θ + ultrametric_theta_torsion_criterion (Set.range ![p, q, r]) (θ + π) =
      (|block_angle_weight θ (p - q)| + |block_angle_weight θ (q - r)| + |block_angle_weight θ (r - p)|) / 2 := by
  rw [triple_weight_eq_max, triple_weight_eq_max, angle_weight_add_pi, angle_weight_add_pi, angle_weight_add_pi, block_angle_weight_sub,
    block_angle_weight_sub, block_angle_weight_sub]
  rcases abs_cases (block_angle_weight θ p - block_angle_weight θ q) with ⟨h1, h_loc_21736⟩ | ⟨h1, h_loc_21736⟩ <;>
  rcases abs_cases (block_angle_weight θ q - block_angle_weight θ r) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (block_angle_weight θ r - block_angle_weight θ p) with ⟨h3, h_loc_24669⟩ | ⟨h3, h_loc_24669⟩ <;>
  rw [h1, h2, h3] <;> simp only [max_def] <;> split_ifs <;> linarith

theorem rectangle_weight_right {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : 0 ≤ cos θ) :
    ultrametric_theta_torsion_criterion (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (block_angle_weight θ !₂[a', 0]) (block_angle_weight θ !₂[c', L]) := by
  refine le_antisymm (range_bound_le fun i => ?_) (max_le
    (le_range_theta_bound ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 1 θ)
    (le_range_theta_bound ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 3 θ))
  fin_cases i <;> simp [angle_weight_pair, le_max_iff] <;>
    first
    | exact Or.inl (by nlinarith [mul_le_mul_of_nonneg_right ha h])
    | exact Or.inr (by nlinarith [mul_le_mul_of_nonneg_right hc h])

theorem rectangle_weight_left {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : cos θ ≤ 0) :
    ultrametric_theta_torsion_criterion (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (block_angle_weight θ !₂[a, 0]) (block_angle_weight θ !₂[c, L]) := by
  refine le_antisymm (range_bound_le fun i => ?_) (max_le
    (le_range_theta_bound ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 0 θ)
    (le_range_theta_bound ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 2 θ))
  fin_cases i <;> simp [angle_weight_pair, le_max_iff] <;>
    first
    | exact Or.inl (by nlinarith [mul_le_mul_of_nonpos_right ha h])
    | exact Or.inr (by nlinarith [mul_le_mul_of_nonpos_right hc h])

theorem weight_eq_base_of_lower_extension (k : V → double_block_equiv) {a a' d : ℝ} (h : ∀ i, -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') (hθ : 0 ≤ sin θ) :
    ultrametric_theta_torsion_criterion (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ = ultrametric_theta_torsion_criterion (Set.range k) θ := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨i', hi'⟩ := ha'
  have : Nonempty V := ⟨i⟩
  refine le_antisymm (range_bound_le ?_) (range_bound_le fun v =>
    le_range_theta_bound (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inl v) θ)
  rintro (v | j)
  · exact le_range_theta_bound k v θ
  · fin_cases j
    · refine le_trans ?_ (le_range_theta_bound k i θ)
      simp [angle_weight_pair, block_angle_weight, hi]
      nlinarith [mul_le_mul_of_nonneg_right (h i) hθ]
    · refine le_trans ?_ (le_range_theta_bound k i' θ)
      simp [angle_weight_pair, block_angle_weight, hi']
      nlinarith [mul_le_mul_of_nonneg_right (h i') hθ]

theorem weight_eq_lower_pair_max (k : V → double_block_equiv) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (hθ : sin θ ≤ 0) :
    ultrametric_theta_torsion_criterion (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ =
      max (block_angle_weight θ !₂[a, -d]) (block_angle_weight θ !₂[a', -d]) := by
  refine le_antisymm (range_bound_le ?_)
    (max_le (le_range_theta_bound (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 0) θ)
      (le_range_theta_bound (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 1) θ))
  rintro (v | j)
  · obtain ⟨h1, h2, h3⟩ := h v
    rw [Sum.elim_inl, angle_weight_pair, angle_weight_pair, block_angle_weight, le_max_iff]
    have := mul_le_mul_of_nonpos_right h3 hθ
    rcases le_total 0 (cos θ) with hc | hc
    · right; nlinarith [mul_le_mul_of_nonneg_right h2 hc]
    · left; nlinarith [mul_le_mul_of_nonpos_right h1 hc]
  · fin_cases j <;> simp

theorem block_angle_weight_le_max {p : double_block_equiv} {H : ℝ} (h0 : p 0 * cos θ ≤ 0) (h1 : 0 ≤ p 1) (h2 : p 1 ≤ H) :
    block_angle_weight θ p ≤ max (block_angle_weight θ 0) (block_angle_weight θ !₂[0, H]) := by
  rw [block_angle_weight_zero, angle_weight_pair, block_angle_weight, le_max_iff]
  rcases le_total 0 (sin θ) with hs | hs
  · right; nlinarith [mul_le_mul_of_nonneg_right h2 hs]
  · left; nlinarith [mul_le_mul_of_nonpos_right h1 hs]

theorem weight_option_extension (y : V → double_block_equiv) {u v : V} {H : ℝ} (hu : y u = 0) (wed_100 : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : double_block_equiv)
    (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) (θ : ℝ) :
    ultrametric_theta_torsion_criterion (Set.range fun o : Option V => o.elim b y) θ - ultrametric_theta_torsion_criterion (Set.range y) θ =
      ultrametric_theta_torsion_criterion (Set.range ![0, !₂[0, H], b]) θ - ultrametric_theta_torsion_criterion (Set.range ![0, !₂[0, H]]) θ := by
  have : Nonempty V := ⟨u⟩
  have hM : max (block_angle_weight θ 0) (block_angle_weight θ !₂[0, H]) ≤ ultrametric_theta_torsion_criterion (Set.range y) θ :=
    max_le (by rw [← hu]; exact le_range_theta_bound y u θ) (by rw [← wed_100]; exact le_range_theta_bound y v θ)
  rw [weight_insert_eq_max, triple_weight_eq_max, pair_angle_weight_eq_max]
  rcases le_total 0 (cos θ) with hc | hc
  · have hb' := block_angle_weight_le_max (θ := θ) (p := b) (H := H) (by nlinarith [hb.1]) hb.2.1 hb.2.2
    rw [max_eq_right (hb'.trans hM), ← max_assoc, max_eq_left hb', sub_self, sub_self]
  · have hS : ultrametric_theta_torsion_criterion (Set.range y) θ = max (block_angle_weight θ 0) (block_angle_weight θ !₂[0, H]) :=
      le_antisymm (range_bound_le fun w => block_angle_weight_le_max (θ := θ) (p := y w) (H := H)
        (by nlinarith [(hy w).1]) (hy w).2.1 (hy w).2.2) hM
    rw [hS, max_comm (block_angle_weight θ b), max_assoc]

theorem mul_cos_le_sin {s : ℝ} (hs : 0 ≤ s) (h1 : min s (π / 2) ≤ θ) (h2 : θ ≤ π / 2) :
    s * cos θ ≤ sin θ := by
  have h0 : 0 ≤ θ := (le_min hs (by positivity)).trans h1
  rcases eq_or_lt_of_le h2 with rfl | h2
  · simp
  have h_le_6621 : s ≤ θ := by
    rcases le_total s (π / 2) with h | h
    · rwa [min_eq_left h] at h1
    · rw [min_eq_right h] at h1; linarith
  have := h_le_6621.trans (le_tan h0 h2)
  rwa [tan_eq_sin_div_cos, le_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h2⟩)] at this

theorem angle_weight_le_vertical {p : double_block_equiv} {ϖ Y H : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hp : p 1 = 0 ∧ -ϖ ≤ p 0 ∧ p 0 ≤ Y) (h1 : min (Y / H) (π / 2) ≤ θ)
    (h2 : θ ≤ π - min (ϖ / H) (π / 2)) :
    block_angle_weight θ p ≤ block_angle_weight θ !₂[0, H] := by
  have hY' := le_min (div_nonneg hY hH.le) (by positivity : (0 : ℝ) ≤ π / 2)
  have h_irred := le_min (div_nonneg hϖ hH.le) (by positivity : (0 : ℝ) ≤ π / 2)
  rw [block_angle_weight, angle_weight_pair, hp.1]
  rcases le_total θ (π / 2) with h | h
  · have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h⟩
    have := mul_cos_le_sin (div_nonneg hY hH.le) h1 h
    rw [div_mul_eq_mul_div, div_le_iff₀ hH] at this
    nlinarith [mul_le_mul_of_nonneg_right hp.2.2 hc]
  · have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])
    have := mul_cos_le_sin (θ := π - θ) (div_nonneg hϖ hH.le) (by linarith) (by linarith)
    rw [cos_pi_sub, sin_pi_sub, div_mul_eq_mul_div, div_le_iff₀ hH] at this
    nlinarith [mul_le_mul_of_nonpos_right hp.2.1 hc]

theorem base_weight_le_translated_union (base : V → double_block_equiv) (k : V' → double_block_equiv) (t : double_block_equiv) (h0 : ∃ i, k i = 0) (θ : ℝ) :
    ultrametric_theta_torsion_criterion (Set.range fun o : Option V => o.elim t base) θ ≤
      ultrametric_theta_torsion_criterion (Set.range (Sum.elim base fun i => t + k i)) θ := by
  obtain ⟨i, hi⟩ := h0
  refine range_bound_le ?_
  rintro (_ | v)
  · show block_angle_weight θ t ≤ _
    simpa only [Sum.elim_inr, hi, add_zero] using
      le_range_theta_bound (Sum.elim base fun i => t + k i) (.inr i) θ
  · exact le_range_theta_bound (Sum.elim base fun i => t + k i) (.inl v) θ

theorem translated_weight_le_union [Nonempty V'] (base : V → double_block_equiv) (k : V' → double_block_equiv) (t : double_block_equiv)
    (h : ∀ v, block_angle_weight θ (base v) ≤ block_angle_weight θ t) :
    ultrametric_theta_torsion_criterion (Set.range fun o : Option V => o.elim t base) θ + ultrametric_theta_torsion_criterion (Set.range k) θ ≤
      ultrametric_theta_torsion_criterion (Set.range (Sum.elim base fun i => t + k i)) θ := by
  have h1 : ultrametric_theta_torsion_criterion (Set.range fun o : Option V => o.elim t base) θ ≤ block_angle_weight θ t :=
    range_bound_le fun o => by cases o; exacts [le_rfl, h _]
  have h2 : ultrametric_theta_torsion_criterion (Set.range k) θ ≤
      ultrametric_theta_torsion_criterion (Set.range (Sum.elim base fun i => t + k i)) θ - block_angle_weight θ t :=
    range_bound_le fun i => by
      rw [le_sub_iff_add_le, add_comm, ← block_angle_weight_add]
      exact le_range_theta_bound (Sum.elim base fun i => t + k i) (.inr i) θ
  linarith

omit [Fintype V'] in
theorem weight_le_of_norm_le [Nonempty V'] {k : V' → double_block_equiv} {δ : ℝ} (hk : ∀ i, ‖k i‖ ≤ δ) (θ : ℝ) :
    ultrametric_theta_torsion_criterion (Set.range k) θ ≤ δ :=
  range_bound_le fun i => (le_abs_self _).trans ((abs_block_angle_weight_le_norm θ (k i)).trans (hk i))

omit [Fintype V'] in
theorem weight_le_of_small_angle [Nonempty V'] {k : V' → double_block_equiv} {δ s : ℝ} (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ)
    (h0 : 0 ≤ θ)
    (h1 : θ ≤ s) (h2 : θ ≤ π / 2) : ultrametric_theta_torsion_criterion (Set.range k) θ ≤ δ * s := by
  refine range_bound_le fun i => ?_
  obtain ⟨h_loc_20358, hi⟩ := hk i
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h2⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have h_loc_21736 : |k i 1| ≤ δ := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (k i) 1).trans hi
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h_loc_21736
  rw [block_angle_weight]
  nlinarith [mul_le_mul_of_nonneg_right h_loc_20358 hc, mul_le_mul_of_nonneg_right (le_abs_self (k i 1)) hs,
    mul_le_mul_of_nonneg_right h_loc_21736 hs, mul_le_mul_of_nonneg_left ((sin_le h0).trans h1) hδ]

end Ari_102.FiniteConfigurations.FiniteIntegration_1
