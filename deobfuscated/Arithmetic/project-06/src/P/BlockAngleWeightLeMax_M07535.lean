module

public import P.BlockInclusionsTransposeRecover_M76324

@[expose] public section

open Bornology Real
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteIntegration_1
variable {V V' : Type} [Fintype V] [Fintype V'] {θ : ℝ}

theorem range_eq_half_sum_pairwise_distances (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) = (|a - b| + |b - c| + |c - a|) / 2 := by
  simp only [max_def, abs]
  split_ifs <;> linarith

theorem triangle_weight_eq_half_perimeter (p q r : double_block_equiv) (θ : ℝ) :
    ultrametric_theta_torsion_criterion (Set.range ![p, q, r]) θ + ultrametric_theta_torsion_criterion (Set.range ![p, q, r]) (θ + π) =
      (|block_angle_weight θ (p - q)| + |block_angle_weight θ (q - r)| + |block_angle_weight θ (r - p)|) / 2 := by
  simp only [triple_weight_eq_max, angle_weight_add_pi, block_angle_weight_sub, range_eq_half_sum_pairwise_distances]

theorem rectangle_weight_right {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : 0 ≤ cos θ) :
    ultrametric_theta_torsion_criterion (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (block_angle_weight θ !₂[a', 0]) (block_angle_weight θ !₂[c', L]) := by
  refine le_antisymm (range_bound_le fun i => ?_) (max_le
    (le_range_theta_bound ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 1 θ)
    (le_range_theta_bound ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 3 θ))
  have h1 : block_angle_weight θ !₂[a, 0] ≤ block_angle_weight θ !₂[a', 0] := by
    simpa only [angle_weight_pair, add_le_add_iff_right] using mul_le_mul_of_nonneg_right ha h
  have h2 : block_angle_weight θ !₂[c, L] ≤ block_angle_weight θ !₂[c', L] := by
    simpa only [angle_weight_pair, add_le_add_iff_right] using mul_le_mul_of_nonneg_right hc h
  fin_cases i
  exacts [h1.trans (le_max_left _ _), le_max_left _ _, h2.trans (le_max_right _ _), le_max_right _ _]

theorem rectangle_weight_left {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : cos θ ≤ 0) :
    ultrametric_theta_torsion_criterion (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (block_angle_weight θ !₂[a, 0]) (block_angle_weight θ !₂[c, L]) := by
  refine le_antisymm (range_bound_le fun i => ?_) (max_le
    (le_range_theta_bound ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 0 θ)
    (le_range_theta_bound ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 2 θ))
  have h1 : block_angle_weight θ !₂[a', 0] ≤ block_angle_weight θ !₂[a, 0] := by
    simpa only [angle_weight_pair, add_le_add_iff_right] using mul_le_mul_of_nonpos_right ha h
  have h2 : block_angle_weight θ !₂[c', L] ≤ block_angle_weight θ !₂[c, L] := by
    simpa only [angle_weight_pair, add_le_add_iff_right] using mul_le_mul_of_nonpos_right hc h
  fin_cases i
  exacts [le_max_left _ _, h1.trans (le_max_left _ _), le_max_right _ _, h2.trans (le_max_right _ _)]

theorem weight_eq_base_of_lower_extension (k : V → double_block_equiv) {a a' d : ℝ} (h : ∀ i, -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') (hθ : 0 ≤ sin θ) :
    ultrametric_theta_torsion_criterion (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ = ultrametric_theta_torsion_criterion (Set.range k) θ := by
  have corner : ∀ x : ℝ, (∃ i, k i 0 = x) → block_angle_weight θ !₂[x, -d] ≤ ultrametric_theta_torsion_criterion (Set.range k) θ := by
    rintro _ ⟨i, rfl⟩
    refine le_trans ?_ (le_range_theta_bound k i θ)
    rw [angle_weight_pair, block_angle_weight]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (h i) hθ) _
  have : Nonempty V := ⟨ha.choose⟩
  refine le_antisymm (range_bound_le ?_)
    (range_bound_le fun i => le_range_theta_bound (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inl i) θ)
  rintro (i | i)
  · exact le_range_theta_bound k i θ
  · fin_cases i
    exacts [corner a ha, corner a' ha']

theorem weight_eq_lower_pair_max (k : V → double_block_equiv) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (hθ : sin θ ≤ 0) :
    ultrametric_theta_torsion_criterion (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ =
      max (block_angle_weight θ !₂[a, -d]) (block_angle_weight θ !₂[a', -d]) := by
  refine le_antisymm (range_bound_le ?_) (max_le
    (le_range_theta_bound (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 0) θ)
    (le_range_theta_bound (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 1) θ))
  rintro (i | i)
  · obtain ⟨h1, h2, h3⟩ := h i
    have hs := mul_le_mul_of_nonpos_right h3 hθ
    rw [Sum.elim_inl, angle_weight_pair, angle_weight_pair, block_angle_weight]
    rcases le_total 0 (cos θ) with hc | hc
    · exact le_max_of_le_right (add_le_add (mul_le_mul_of_nonneg_right h2 hc) hs)
    · exact le_max_of_le_left (add_le_add (mul_le_mul_of_nonpos_right h1 hc) hs)
  · fin_cases i
    exacts [le_max_left _ _, le_max_right _ _]

theorem block_angle_weight_le_max {p : double_block_equiv} {H : ℝ} (h0 : p 0 * cos θ ≤ 0) (h1 : 0 ≤ p 1) (h2 : p 1 ≤ H) :
    block_angle_weight θ p ≤ max (block_angle_weight θ 0) (block_angle_weight θ !₂[0, H]) := by
  rw [block_angle_weight_zero, angle_weight_pair, block_angle_weight]
  rcases le_total 0 (sin θ) with hs | hs
  · exact le_max_of_le_right (by linarith [mul_le_mul_of_nonneg_right h2 hs])
  · exact le_max_of_le_left (by linarith [mul_nonpos_of_nonneg_of_nonpos h1 hs])

theorem weight_option_extension (y : V → double_block_equiv) {u v : V} {H : ℝ} (hu : y u = 0) (wed_100 : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : double_block_equiv) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) (θ : ℝ) :
    ultrametric_theta_torsion_criterion (Set.range fun o : Option V => o.elim b y) θ - ultrametric_theta_torsion_criterion (Set.range y) θ =
      ultrametric_theta_torsion_criterion (Set.range ![0, !₂[0, H], b]) θ - ultrametric_theta_torsion_criterion (Set.range ![0, !₂[0, H]]) θ := by
  have : Nonempty V := ⟨u⟩
  have h_le_937 : max (block_angle_weight θ 0) (block_angle_weight θ !₂[0, H]) ≤ ultrametric_theta_torsion_criterion (Set.range y) θ :=
    max_le (hu ▸ le_range_theta_bound y u θ) (wed_100 ▸ le_range_theta_bound y v θ)
  rw [weight_insert_eq_max, triple_weight_eq_max, pair_angle_weight_eq_max, ← max_assoc]
  rcases le_total 0 (cos θ) with hc | hc
  · have hle := block_angle_weight_le_max (θ := θ) (mul_nonpos_of_nonpos_of_nonneg hb.1 hc) hb.2.1 hb.2.2
    rw [max_eq_right (hle.trans h_le_937), max_eq_left hle, sub_self, sub_self]
  · have heq : ultrametric_theta_torsion_criterion (Set.range y) θ = max (block_angle_weight θ 0) (block_angle_weight θ !₂[0, H]) :=
      le_antisymm (range_bound_le fun w =>
        block_angle_weight_le_max (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1 (hy w).2.2) h_le_937
    rw [heq, max_comm]

theorem mul_cos_le_sin {s : ℝ} (hs : 0 ≤ s) (h1 : min s (π / 2) ≤ θ) (h2 : θ ≤ π / 2) : s * cos θ ≤ sin θ := by
  rcases h2.eq_or_lt with rfl | hlt
  · simp
  have h_le_6621 : s ≤ θ := (min_le_iff.1 h1).resolve_right (not_le.2 hlt)
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hlt⟩
  have htan := h_le_6621.trans (le_tan (hs.trans h_le_6621) hlt)
  rwa [tan_eq_sin_div_cos, le_div_iff₀ hcos] at htan

theorem angle_weight_le_vertical {p : double_block_equiv} {ϖ Y H : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hp : p 1 = 0 ∧ -ϖ ≤ p 0 ∧ p 0 ≤ Y) (h1 : min (Y / H) (π / 2) ≤ θ) (h2 : θ ≤ π - min (ϖ / H) (π / 2)) :
    block_angle_weight θ p ≤ block_angle_weight θ !₂[0, H] := by
  rw [angle_weight_pair, block_angle_weight, hp.1, zero_mul, zero_mul, add_zero, zero_add]
  rcases le_total θ (π / 2) with hθ | hθ
  · have h_le_7000 := mul_cos_le_sin (div_nonneg hY hH.le) h1 hθ
    have h0 : 0 ≤ θ := (le_min (div_nonneg hY hH.le) pi_div_two_pos.le).trans h1
    have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_div_two_pos], hθ⟩
    rw [div_mul_eq_mul_div, div_le_iff₀' hH] at h_le_7000
    exact (mul_le_mul_of_nonneg_right hp.2.2 hc).trans h_le_7000
  · have h_le_7000 := mul_cos_le_sin (θ := π - θ) (div_nonneg hϖ hH.le) (by linarith) (by linarith)
    have h0 : 0 ≤ min (ϖ / H) (π / 2) := le_min (div_nonneg hϖ hH.le) pi_div_two_pos.le
    have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ (by linarith [pi_div_two_pos])
    rw [cos_pi_sub, sin_pi_sub, div_mul_eq_mul_div, div_le_iff₀' hH] at h_le_7000
    linarith [mul_le_mul_of_nonpos_right hp.2.1 hc]

theorem base_weight_le_translated_union (base : V → double_block_equiv) (k : V' → double_block_equiv) (t : double_block_equiv) (h0 : ∃ i, k i = 0) (θ : ℝ) :
    ultrametric_theta_torsion_criterion (Set.range fun o : Option V => o.elim t base) θ ≤ ultrametric_theta_torsion_criterion (Set.range (Sum.elim base fun i => t + k i)) θ := by
  obtain ⟨i, hi⟩ := h0
  refine range_bound_le ?_
  rintro (_ | v)
  · simpa [hi] using le_range_theta_bound (Sum.elim base fun i => t + k i) (.inr i) θ
  · exact le_range_theta_bound (Sum.elim base fun i => t + k i) (.inl v) θ

theorem translated_weight_le_union [Nonempty V'] (base : V → double_block_equiv) (k : V' → double_block_equiv) (t : double_block_equiv)
    (h : ∀ v, block_angle_weight θ (base v) ≤ block_angle_weight θ t) :
    ultrametric_theta_torsion_criterion (Set.range fun o : Option V => o.elim t base) θ + ultrametric_theta_torsion_criterion (Set.range k) θ ≤
      ultrametric_theta_torsion_criterion (Set.range (Sum.elim base fun i => t + k i)) θ := by
  have h1 : ultrametric_theta_torsion_criterion (Set.range fun o : Option V => o.elim t base) θ ≤ block_angle_weight θ t := by
    refine range_bound_le ?_
    rintro (_ | v)
    exacts [le_rfl, h v]
  have h2 : ultrametric_theta_torsion_criterion (Set.range k) θ ≤ ultrametric_theta_torsion_criterion (Set.range (Sum.elim base fun i => t + k i)) θ - block_angle_weight θ t :=
    range_bound_le fun i => by
      rw [le_sub_iff_add_le', ← block_angle_weight_add]
      exact le_range_theta_bound (Sum.elim base fun i => t + k i) (.inr i) θ
  linarith

omit [Fintype V'] in
theorem weight_le_of_norm_le [Nonempty V'] {k : V' → double_block_equiv} {δ : ℝ} (hk : ∀ i, ‖k i‖ ≤ δ) (θ : ℝ) :
    ultrametric_theta_torsion_criterion (Set.range k) θ ≤ δ :=
  range_bound_le fun i => (le_abs_self _).trans ((abs_block_angle_weight_le_norm θ _).trans (hk i))

omit [Fintype V'] in
theorem weight_le_of_small_angle [Nonempty V'] {k : V' → double_block_equiv} {δ s : ℝ} (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) (h0 : 0 ≤ θ)
    (h1 : θ ≤ s) (h2 : θ ≤ π / 2) : ultrametric_theta_torsion_criterion (Set.range k) θ ≤ δ * s := by
  refine range_bound_le fun i => ?_
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_div_two_pos], h2⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_div_two_pos])
  have val_151 : k i 1 ≤ δ := (le_abs_self _).trans ((PiLp.norm_apply_le (k i) 1).trans (hk i).2)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hk i).2
  have := mul_le_mul val_151 ((sin_le h0).trans h1) hs hδ
  rw [block_angle_weight]
  linarith [mul_nonpos_of_nonpos_of_nonneg (hk i).1 hc]

end Ari_102.FiniteConfigurations.FiniteIntegration_1
