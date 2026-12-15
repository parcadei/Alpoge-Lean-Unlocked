module

public import P.WeightedGroupProfile_M39422

@[expose] public section

namespace ExtendedRiemannHypothesis_1.IntegrableSums.WeightedSum

open MeasureTheory

namespace PowerSeriesLift

theorem variation_le_of_majorants {f M₁ M₂ : ℝ → ℝ} {B₁ B₂ : ℝ} (hf : ∀ u, f u = M₁ u - M₂ u)
    (h₁ : Monotone M₁) (h₂ : Monotone M₂) (h_loc_13208 : ∀ u, 0 ≤ M₁ u) (h_arg_10874 : ∀ u, M₁ u ≤ B₁)
    (h_loc_17848 : ∀ u, 0 ≤ M₂ u) (h_le_3812 : ∀ u, M₂ u ≤ B₂) :
    eVariationOn f Set.univ ≤ ENNReal.ofReal (B₁ + B₂) := by
  unfold eVariationOn
  refine iSup_le fun ⟨n, u, hu, _⟩ => ?_
  have h_loc_1503 : ∀ i, 0 ≤ (M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i)) := by
    intro i
    have a1 := h₁ (hu (Nat.le_succ i))
    have a2 := h₂ (hu (Nat.le_succ i))
    linarith
  have h_loc_5629 : ∀ i, edist (f (u (i + 1))) (f (u i)) ≤
      ENNReal.ofReal ((M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i))) := by
    intro i
    have a1 := h₁ (hu (Nat.le_succ i))
    have a2 := h₂ (hu (Nat.le_succ i))
    rw [edist_dist, Real.dist_eq, hf, hf]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_le]
    constructor <;> linarith
  have e1 := Finset.sum_range_sub (fun i => M₁ (u i)) n
  have e2 := Finset.sum_range_sub (fun i => M₂ (u i)) n
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n,
          ENNReal.ofReal ((M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i))) :=
        Finset.sum_le_sum fun i _ => h_loc_5629 i
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n,
          ((M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i)))) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => h_loc_1503 i).symm
    _ ≤ ENNReal.ofReal (B₁ + B₂) := by
        apply ENNReal.ofReal_le_ofReal
        rw [Finset.sum_add_distrib, e1, e2]
        linarith [h_loc_13208 (u 0), h_arg_10874 (u n), h_loc_17848 (u 0), h_le_3812 (u n)]

noncomputable def con_101 (T u : ℝ) : ℝ := if T ≤ u then 1 else 0

noncomputable def finite_set_weight_2 (η T u : ℝ) : ℝ :=
  if u < T then 0 else if u < T + η then 1 - Real.exp (-((u - T) / 2)) else 1 - Real.exp (-(η / 2))

theorem nat_mul_one_add_mono (T : ℝ) : Monotone (con_101 T) := by
  intro x y hxy
  unfold con_101
  split_ifs <;> first | (exfalso; linarith) | norm_num

theorem nonneg_lift_kernel (T u : ℝ) : 0 ≤ con_101 T u := by
  unfold con_101
  split_ifs <;> norm_num

theorem lift_kernel_le_one (T u : ℝ) : con_101 T u ≤ 1 := by
  unfold con_101
  split_ifs <;> norm_num

theorem monotone_finite_set_weight {η : ℝ} (hη : 0 ≤ η) (T : ℝ) : Monotone (finite_set_weight_2 η T) := by
  intro x y hxy
  have hq : Real.exp (-(η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold finite_set_weight_2
  split_ifs <;> first
    | linarith
    | (have := Real.exp_le_one_iff.mpr (show -((y - T) / 2) ≤ 0 by linarith); linarith)
    | (have := Real.exp_le_exp.mpr (show -(η / 2) ≤ -((x - T) / 2) by linarith); linarith)
    | (have := Real.exp_le_exp.mpr (show -((y - T) / 2) ≤ -((x - T) / 2) by linarith); linarith)

theorem finite_set_weight_nonneg {η : ℝ} (hη : 0 ≤ η) (T u : ℝ) : 0 ≤ finite_set_weight_2 η T u := by
  have hq : Real.exp (-(η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold finite_set_weight_2
  split_ifs <;> first
    | linarith
    | (have := Real.exp_le_one_iff.mpr (show -((u - T) / 2) ≤ 0 by linarith); linarith)

theorem transform_weights_le_four_mul {η : ℝ} (hη : 0 ≤ η) (T u : ℝ) : finite_set_weight_2 η T u ≤ 1 - Real.exp (-(η / 2)) := by
  have hq : Real.exp (-(η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold finite_set_weight_2
  split_ifs <;> first
    | linarith
    | (have := Real.exp_le_exp.mpr (show -(η / 2) ≤ -((u - T) / 2) by linarith); linarith)

theorem exp_indicator_eq_sub_shift {η : ℝ} (hη : 0 ≤ η) (T u : ℝ) :
    Real.exp (-((u - T) / 2)) * (if T ≤ u ∧ u < T + η then 1 else 0) =
      con_101 T u - finite_set_weight_2 η T u - Real.exp (-(η / 2)) * con_101 (T + η) u := by
  unfold con_101 finite_set_weight_2
  by_cases h1 : u < T
  · rw [if_neg (fun h => absurd h.1 (not_le.mpr h1)), if_neg (not_le.mpr h1), if_pos h1,
      if_neg (show ¬ T + η ≤ u by intro h; linarith)]
    ring
  · by_cases h2 : u < T + η
    · rw [if_pos ⟨not_lt.mp h1, h2⟩, if_pos (not_lt.mp h1), if_neg h1, if_pos h2,
        if_neg (not_le.mpr h2)]
      ring
    · rw [if_neg (fun h => h2 h.2), if_pos (not_lt.mp h1), if_neg h1, if_neg h2,
        if_pos (not_lt.mp h2)]
      ring

theorem sum_ico_sub_succ {g : ℕ → ℝ} {m n : ℕ} (h : m ≤ n) :
    ∑ s ∈ Finset.Ico m n, (g s - g (s + 1)) = g m - g n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, ih]
    ring

theorem interval_sum_shift {η : ℝ} (hη : 0 < η) {ψ : ℕ → ℝ} {N : ℕ} (hN : ∀ k, N ≤ k → ψ k = 0)
    (s : ℕ) (u : ℝ) :
    distance_sq_extrapolation_bound η ψ s u = ∑ k ∈ Finset.range N, ψ k *
      (if ((s : ℝ) + k) * η ≤ u ∧ u < ((s : ℝ) + k) * η + η then 1 else 0) := by
  unfold distance_sq_extrapolation_bound
  by_cases hs : (s : ℝ) * η ≤ u
  · rw [if_pos hs]
    have hx : 0 ≤ (u - s * η) / η := div_nonneg (by linarith) hη.le
    have hiff : ∀ k : ℕ, (((s : ℝ) + k) * η ≤ u ∧ u < ((s : ℝ) + k) * η + η) ↔
        k = ⌊(u - s * η) / η⌋₊ := by
      intro k
      rw [eq_comm, Nat.floor_eq_iff hx, le_div_iff₀ hη, div_lt_iff₀ hη]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simp only [hiff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hk
    · rfl
    · exact hN _ (not_lt.mp hk)
  · rw [if_neg hs]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]
    · ring
    rintro ⟨h1, -⟩
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact hs (le_trans (by nlinarith) h1)

theorem admissible_scales_eq_ico {η β a Δ : ℝ} (hη : 0 < η) (h_le_2958 : η ≤ β) (h_arg_4317 : 4 * β ≤ Δ)
    (ha : 0 ≤ a) :
    admissible_scales η β a Δ = Finset.Ico ⌈a / η⌉₊ (⌊(a + Δ - β - η) / η⌋₊ + 1) := by
  have hx : 0 ≤ (a + Δ - β - η) / η := div_nonneg (by linarith) hη.le
  ext s
  simp only [admissible_scales, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨Nat.ceil_le.mpr ((div_le_iff₀ hη).mpr h1),
      Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hη).mpr (by linarith)))⟩
  · rintro ⟨h1, h2⟩
    have h_loc_21736 : a ≤ (s : ℝ) * η := (div_le_iff₀ hη).mp (Nat.ceil_le.mp h1)
    have h2' : (s : ℝ) ≤ (a + Δ - β - η) / η := (Nat.le_floor_iff hx).mp (Nat.lt_succ_iff.mp h2)
    rw [le_div_iff₀ hη] at h2'
    have h3 : (s : ℝ) ≤ (a + Δ) / η := by
      rw [le_div_iff₀ hη]
      linarith
    exact ⟨Nat.lt_succ_of_le (Nat.cast_le.mp (h3.trans (Nat.le_ceil _))), h_loc_21736, by linarith⟩

end PowerSeriesLift

open PowerSeriesLift in
theorem profile_kernel_variation_le {η β a Δ : ℝ} (hη : 0 < η) (h_le_2958 : η ≤ β) (h_arg_4317 : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (h_ne_zero_999 : ∀ k, 0 ≤ ψ k)
    (h_loc_23639 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) :
    eVariationOn (profile_kernel η β a Δ ψ) Set.univ ≤ ENNReal.ofReal (4 * weighted_sequence_bound_1 η β ψ) := by
  set N := ⌊β / η⌋₊ + 1 with h_loc_22791
  have hN : ∀ k, N ≤ k → ψ k = 0 := by
    intro k hk
    apply h_loc_23639
    have h1 : β / η < (N : ℝ) := by
      rw [h_loc_22791, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have h2 : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
    rw [div_lt_iff₀ hη] at h1
    nlinarith
  set s0 := ⌈a / η⌉₊ with hs0
  set s2 := ⌊(a + Δ - β - η) / η⌋₊ + 1 with det_eq_weight_two_minor
  set S := admissible_scales η β a Δ with h_loc_17124
  have hS : S = Finset.Ico s0 s2 := admissible_scales_eq_ico hη h_le_2958 h_arg_4317 ha
  have hx : 0 ≤ (a + Δ - β - η) / η := div_nonneg (by linarith) hη.le
  have h_loc_7844 : s0 ≤ s2 := by
    refine (Nat.ceil_le_floor_add_one _).trans (Nat.add_le_add_right (Nat.floor_mono ?_) 1)
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  have h_le_6082 : (S.card : ℝ) * η ≤ Δ := by
    rw [hS, Nat.card_Ico, Nat.cast_sub h_loc_7844]
    have e1 : (⌊(a + Δ - β - η) / η⌋₊ : ℝ) * η ≤ a + Δ - β - η := by
      have := Nat.floor_le hx
      rwa [le_div_iff₀ hη] at this
    have e2 : a ≤ (s0 : ℝ) * η := by
      have := Nat.le_ceil (a / η)
      rwa [div_le_iff₀ hη] at this
    rw [det_eq_weight_two_minor, Nat.cast_add, Nat.cast_one]
    nlinarith
  set q := Real.exp (-(η / 2)) with h_arg_1052
  have tangent_size_one_of_height_axioms : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have rat_norm_inv_two_le_one : 1 - q ≤ η / 2 := by linarith [Real.add_one_le_exp (-(η / 2))]
  have h_mem_1460 : (1 - q) * S.card ≤ 1 := by
    have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ k, c k = ψ k * Real.exp (-((k : ℝ) * η / 2)) := ⟨_, fun _ => rfl⟩
  have hc0 : ∀ k, 0 ≤ c k := fun k => by rw [hc]; exact mul_nonneg (h_ne_zero_999 k) (Real.exp_pos _).le
  have h_loc_15578 : ∀ k, c k ≤ ψ k := fun k => by
    rw [hc]
    have : Real.exp (-((k : ℝ) * η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith)
    nlinarith [h_ne_zero_999 k]
  obtain ⟨M₁, hM₁⟩ : ∃ M : ℝ → ℝ, ∀ u, M u = ∑ k ∈ Finset.range N, c k *
      (con_101 (((s0 : ℝ) + k) * η) u + (1 - q) * ∑ s ∈ S, con_101 (((s : ℝ) + k) * η + η) u) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M : ℝ → ℝ, ∀ u, M u = ∑ k ∈ Finset.range N, c k *
      (con_101 (((s2 : ℝ) + k) * η) u + ∑ s ∈ S, finite_set_weight_2 η (((s : ℝ) + k) * η) u) :=
    ⟨_, fun _ => rfl⟩
  have local_valuation_transfer_of_variable_family : ∀ u, profile_kernel η β a Δ ψ u = M₁ u - M₂ u := by
    intro u
    have h1 : profile_kernel η β a Δ ψ u = ∑ k ∈ Finset.range N, c k * ∑ s ∈ S,
        (con_101 (((s : ℝ) + k) * η) u - finite_set_weight_2 η (((s : ℝ) + k) * η) u -
          q * con_101 (((s : ℝ) + k) * η + η) u) := by
      rw [profile_kernel, Finset.mul_sum]
      simp_rw [interval_sum_shift hη hN, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [h_arg_1052, ← exp_indicator_eq_sub_shift hη.le, hc]
      have e : Real.exp (-(u / 2)) * Real.exp ((s : ℝ) * η / 2) =
          Real.exp (-((k : ℝ) * η / 2)) * Real.exp (-((u - ((s : ℝ) + k) * η) / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      linear_combination (ψ k * (if ((s : ℝ) + k) * η ≤ u ∧ u < ((s : ℝ) + k) * η + η
        then (1 : ℝ) else 0)) * e
    rw [h1, hM₁, hM₂, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub]
    congr 1
    have ht := sum_ico_sub_succ (g := fun s : ℕ => con_101 (((s : ℝ) + k) * η) u) h_loc_7844
    simp only [Nat.cast_add, Nat.cast_one] at ht
    have h_mem_1115 : ∑ s ∈ S, (con_101 (((s : ℝ) + k) * η) u - con_101 (((s : ℝ) + k) * η + η) u) =
        con_101 (((s0 : ℝ) + k) * η) u - con_101 (((s2 : ℝ) + k) * η) u := by
      rw [← ht, hS]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show ((s : ℝ) + k) * η + η = ((s : ℝ) + 1 + k) * η by ring]
    have e : ∀ s : ℕ, con_101 (((s : ℝ) + k) * η) u - finite_set_weight_2 η (((s : ℝ) + k) * η) u -
        q * con_101 (((s : ℝ) + k) * η + η) u =
        (con_101 (((s : ℝ) + k) * η) u - con_101 (((s : ℝ) + k) * η + η) u) +
          (1 - q) * con_101 (((s : ℝ) + k) * η + η) u - finite_set_weight_2 η (((s : ℝ) + k) * η) u :=
      fun s => by ring
    rw [Finset.sum_congr rfl (fun s _ => e s), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      h_mem_1115, ← Finset.mul_sum]
    ring
  have h_loc_15663 : ∀ (u : ℝ) (k : ℕ), ∑ s ∈ S, con_101 (((s : ℝ) + k) * η + η) u ≤ S.card := fun u k =>
    (Finset.sum_le_sum fun s _ => lift_kernel_le_one _ u).trans (by simp)
  have h_loc_2682 : ∀ (u : ℝ) (k : ℕ), ∑ s ∈ S, finite_set_weight_2 η (((s : ℝ) + k) * η) u ≤ (1 - q) * S.card :=
    fun u k => (Finset.sum_le_sum fun s _ => transform_weights_le_four_mul hη.le _ u).trans
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
  have hB : ∑ k ∈ Finset.range N, c k * (1 + (1 - q) * S.card) +
      ∑ k ∈ Finset.range N, c k * (1 + (1 - q) * S.card) ≤ 4 * weighted_sequence_bound_1 η β ψ := by
    have hle : ∑ k ∈ Finset.range N, c k * (1 + (1 - q) * S.card) ≤
        ∑ k ∈ Finset.range N, ψ k * 2 :=
      Finset.sum_le_sum fun k _ => mul_le_mul (h_loc_15578 k) (by linarith) (by nlinarith [tangent_size_one_of_height_axioms,
        (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]) (h_ne_zero_999 k)
    rw [← Finset.sum_mul (Finset.range N) ψ 2] at hle
    rw [weighted_sequence_bound_1, ← h_loc_22791]
    linarith
  refine (variation_le_of_majorants local_valuation_transfer_of_variable_family ?_ ?_ ?_ ?_ ?_ ?_).trans (ENNReal.ofReal_le_ofReal hB)
  · intro x y hxy
    rw [hM₁, hM₁]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (add_le_add (nat_mul_one_add_mono _ hxy) (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun s _ => nat_mul_one_add_mono _ hxy) (by linarith))) (hc0 k)
  · intro x y hxy
    rw [hM₂, hM₂]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (add_le_add (nat_mul_one_add_mono _ hxy) (Finset.sum_le_sum fun s _ => monotone_finite_set_weight hη.le _ hxy)) (hc0 k)
  · intro u
    rw [hM₁]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hc0 k) (add_nonneg (nonneg_lift_kernel _ _)
      (mul_nonneg (by linarith) (Finset.sum_nonneg fun s _ => nonneg_lift_kernel _ _)))
  · intro u
    rw [hM₁]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (add_le_add (lift_kernel_le_one _ _)
      (mul_le_mul_of_nonneg_left (h_loc_15663 u k) (by linarith))) (hc0 k)
  · intro u
    rw [hM₂]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hc0 k) (add_nonneg (nonneg_lift_kernel _ _)
      (Finset.sum_nonneg fun s _ => finite_set_weight_nonneg hη.le _ _))
  · intro u
    rw [hM₂]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (add_le_add (lift_kernel_le_one _ _) (h_loc_2682 u k)) (hc0 k)

end ExtendedRiemannHypothesis_1.IntegrableSums.WeightedSum
