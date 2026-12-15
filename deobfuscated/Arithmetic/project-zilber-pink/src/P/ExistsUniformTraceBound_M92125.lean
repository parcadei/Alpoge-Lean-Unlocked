module

public import P.LatticeConvolution_M67583
public import P.ExistsDualCoordinateExpansion_M16081

@[expose] public section

open Finset
open scoped ENNReal
namespace Ari_102.FiniteConfigurations.FiniteNormBounds

instance {L L' : Type*} [Lattice L] [Lattice L'] [IsModularLattice L] [IsModularLattice L'] :
    IsModularLattice (L × L') where
  sup_inf_le_assoc_of_le _ _ h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le _ h.1, IsModularLattice.sup_inf_le_assoc_of_le _ h.2⟩

variable {L : Type*} [Lattice L]

structure InterpolationHypotheses (M : RelativeLatticeMeasure L) (s t v C : ℝ) (P₀ P₁ P Q₀ Q₁ Q : ℝ → L) (B : L) : Prop where
  hs : 0 < s
  ht : 0 < t
  hst : s + t = 1
  wed_100 : 0 ≤ v
  hC : 0 ≤ C
  lower_monotone : Monotone P₀
  upper_monotone : Monotone P₁
  ad_commutes_with_local_operators : Monotone P
  scale_monotone : Monotone Q₀
  monotone_q : Monotone Q₁
  mQ : Monotone Q
  col : ∀ a a', P (s * a + t * a') ≤ P₀ a ⊔ P₁ a' ⊔ B
  row : ∀ a a' Λ, Q₀ a ⊓ Q₁ a' ⊓ (P₀ Λ ⊔ P₁ Λ) ≤ Q (s * a + t * a')
  bound_le_first_at_zero : B ≤ Q₀ 0
  bound_le_second_at_zero : B ≤ Q₁ 0
  bot : B ≤ Q 0
  rel_first_first : ∀ a a', M.rel (P₀ a) (Q₀ a') = .ofReal (v * Real.exp (a - a'))
  rel_second_second : ∀ a a', M.rel (P₁ a) (Q₁ a') = .ofReal (v * Real.exp (a - a'))
  val : ∀ a a', M.rel (P a) (Q a') = .ofReal (v * Real.exp (a - a'))
  rel_first_second_le : ∀ a a', M.rel (P₀ a) (Q₁ a') ≤ .ofReal (C * Real.exp (a - a'))
  rel_second_first_le : ∀ a a', M.rel (P₁ a) (Q₀ a') ≤ .ofReal (C * Real.exp (a - a'))

namespace InterpolationHypotheses
variable {M : RelativeLatticeMeasure L} {s t v C : ℝ} {P₀ P₁ P Q₀ Q₁ Q : ℝ → L} {B : L}

theorem symm (h : InterpolationHypotheses M s t v C P₀ P₁ P Q₀ Q₁ Q B) : InterpolationHypotheses M t s v C P₁ P₀ P Q₁ Q₀ Q B :=
  ⟨h.ht, h.hs, by linarith [h.hst], h.wed_100, h.hC, h.upper_monotone, h.lower_monotone, h.ad_commutes_with_local_operators, h.monotone_q, h.scale_monotone, h.mQ,
    fun a a' => by rw [add_comm, sup_comm (P₁ a)]; exact h.col a' a,
    fun a a' Λ => by rw [add_comm, inf_comm (Q₁ a), sup_comm (P₁ Λ)]; exact h.row a' a Λ,
    h.bound_le_second_at_zero, h.bound_le_first_at_zero, h.bot, h.rel_second_second, h.rel_first_first, h.val, h.rel_second_first_le, h.rel_first_second_le⟩

def exi_114 (P₀ P₁ Q₀ Q₁ : ℝ → L) (B T : L) (y a : ℝ) : L × L :=
  (P₀ a ⊔ P₁ (a - y) ⊔ B, Q₀ a ⊓ Q₁ (a + y) ⊓ T)

variable (h : InterpolationHypotheses M s t v C P₀ P₁ P Q₀ Q₁ Q B)
include h

theorem monotone_trace_bound (T : L) (y : ℝ) : Monotone (exi_114 P₀ P₁ Q₀ Q₁ B T y) := fun a b hab =>
  Prod.mk_le_mk.2 ⟨sup_le_sup_right (sup_le_sup (h.lower_monotone hab) (h.upper_monotone (by linarith))) _,
    inf_le_inf_right _ (inf_le_inf (h.scale_monotone hab) (h.monotone_q (by linarith)))⟩

theorem le_uniform_trace_value (T : L) (y a : ℝ) : P (a - t * y) ≤ (exi_114 P₀ P₁ Q₀ Q₁ B T y a).1 := by
  have := h.col a (a - y)
  rwa [show s * a + t * (a - y) = a - t * y by linear_combination a * h.hst] at this

variable [IsModularLattice L]

theorem weighted_sum_eq_matrix_trace {a a' Λ b : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : s * a + t * a' ≤ b) :
    Q₀ a ⊓ Q₁ a' ⊓ (P₀ Λ ⊔ P₁ Λ ⊔ B) ≤ Q b := by
  have hB : B ≤ Q₀ a ⊓ Q₁ a' := le_inf (h.bound_le_first_at_zero.trans (h.scale_monotone ha)) (h.bound_le_second_at_zero.trans (h.monotone_q ha'))
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := by nlinarith [h.hs, h.ht]
  rw [← inf_sup_assoc_of_le _ hB]
  exact sup_le ((h.row a a' Λ).trans (h.mQ hb)) (h.bot.trans (h.mQ analytic_polynomial_condition_of_special_linear))

theorem gaussian_pair_bound {y a Λ b : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : a + t * y ≤ b) :
    (exi_114 P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) y a).2 ≤ Q b :=
  h.weighted_sum_eq_matrix_trace ha (by linarith) (by linear_combination hb + a * h.hst)

theorem trace_error_le_exponential {y a Λ : ℝ} (hy : 0 ≤ y) (h0 : 0 ≤ a) (ha : a ≤ Λ) :
    M.rel (exi_114 P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) y a).1
        (exi_114 P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) y a).2 ≤
      .ofReal (v + (v + 2 * C) * Real.exp (-y)) := by
  have hC := h.hC
  have wed_100 := h.wed_100
  simp only [exi_114]
  rw [M.relative_measure_inf_right_of_le (sup_le_sup_right (sup_le_sup (h.lower_monotone ha) (h.upper_monotone (by linarith))) _),
    M.rel_sup_left_of_le_1 _ (le_inf (h.bound_le_first_at_zero.trans (h.scale_monotone h0)) (h.bound_le_second_at_zero.trans (h.monotone_q (by linarith))))]
  refine (M.relative_measure_sup_le_1 _ _ _).trans ((add_le_add (M.rel_inf_le_add_2 _ _ _)
    (M.rel_inf_le_add_2 _ _ _)).trans ((add_le_add (add_le_add (h.rel_first_first _ _).le (h.rel_first_second_le _ _))
    (add_le_add (h.rel_second_first_le _ _) (h.rel_second_second _ _).le)).trans ?_))
  rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add]
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [sub_self, Real.exp_zero, show a - (a + y) = -y by ring, show a - y - a = -y by ring]
    nlinarith [mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by linarith : a - y - (a + y) ≤ -y)) wed_100]
  all_goals positivity

omit [IsModularLattice L] in
theorem scaled_linear_exponent_bound {η : ℝ} (hη : 0 ≤ η) {k l : ℕ} (hk : k ≤ l + 1) :
    l * η ≤ (l + 1 : ℕ) * (η / s) - t * (k * η) := by
  have hs := h.hs
  have ht := h.ht
  have hu : 0 ≤ η / s := div_nonneg hη hs.le
  have hk' : (k : ℝ) ≤ l + 1 := by exact_mod_cast hk
  obtain ⟨u, rfl⟩ : ∃ u, η = s * u := ⟨η / s, by field_simp⟩
  rw [mul_div_cancel_left₀ _ hs.ne'] at hu ⊢
  obtain rfl : t = 1 - s := by linarith [h.hst]
  push_cast
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ht.le hs.le) hu) (sub_nonneg.2 hk'),
    mul_nonneg hs.le hu,
    mul_nonneg (mul_nonneg (sq_nonneg (1 - s)) hu) (by positivity : (0:ℝ) ≤ l + 1)]

omit [IsModularLattice L] in
theorem weighted_index_sum_le {η : ℝ} (hη : 0 ≤ η) {k i q n : ℕ} (hq : t * n ≤ q) (hn : i + q + k ≤ n) :
    i * (η / s) + t * (k * η) ≤ (i + q : ℕ) * η := by
  have hs := h.hs
  have ht := h.ht
  have hu : 0 ≤ η / s := div_nonneg hη hs.le
  have hn' : (i : ℝ) + q + k ≤ n := by exact_mod_cast hn
  obtain ⟨u, rfl⟩ : ∃ u, η = s * u := ⟨η / s, by field_simp⟩
  rw [mul_div_cancel_left₀ _ hs.ne'] at hu ⊢
  obtain rfl : t = 1 - s := by linarith [h.hst]
  have key : (i : ℝ) + s * (1 - s) * k ≤ s * (i + q) := by
    nlinarith [mul_le_mul_of_nonneg_left hn' ht.le, mul_nonneg (mul_nonneg ht.le ht.le)
      (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left key hu]

theorem lattice_convolution_bound {η Λ : ℝ} (hη : 0 ≤ η) {k l n p q : ℕ} (hk : k ≤ l + 1) (hn : l + 1 + k ≤ n)
    (hp : s * n ≤ p) (hq : t * n ≤ q) (hl : l + 1 < p + q) {z : ℕ → L × L}
    (hz : LatticeConvolution (fun i : ℕ => exi_114 P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k * η) (i * (η / s)))
      (fun j : ℕ => exi_114 P₁ P₀ Q₁ Q₀ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k * η) (j * (η / t))) p q z)
    [BoundedOrder L] :
    M.rel ((P₀ (l * η) ⊔ B) ⊓ (P₁ (l * η) ⊔ B)) (P (l * η) ⊔ Q (l * η + η)) +
        .ofReal (v * Real.exp (-η)) ≤
      M.rel (z (l + 1)).1 (z (l + 1)).2 := by
  have hs := h.hs
  have ht := h.ht
  have h_loc_9441 : 0 ≤ (k : ℝ) * η := by positivity
  have norm_kronecker_eq_mul : ∀ i j : ℕ, s * (i * (η / s)) + t * (j * (η / t)) = (i + j : ℕ) * η := by
    intro i j; push_cast; field_simp <;> ring
  set m := (P₀ (l * η) ⊔ B) ⊓ (P₁ (l * η) ⊔ B) with hm
  have up : (z (l + 1)).2 ≤ Q (l * η + η) := by
    refine (Prod.le_def.1 (hz.le (l + 1) hl (⊤, Q (l * η + η)) (fun i _ j _ e => ?_)
      (fun i _ e => ?_) (fun j _ e => ?_))).2 <;> refine Prod.le_def.2 ⟨le_top, ?_⟩
    · have := h.weighted_sum_eq_matrix_trace (Λ := Λ) (b := l * η + η) (by positivity) (by positivity)
        ((norm_kronecker_eq_mul i j).le.trans (le_of_eq (by rw [e]; push_cast; ring)))
      simp only [exi_114, Prod.snd_inf]
      order
    · have := h.weighted_index_sum_le hη hq (by omega : i + q + k ≤ n)
      rw [e] at this; push_cast at this
      exact h.gaussian_pair_bound h_loc_9441 (by positivity) (by linarith)
    · have := h.symm.weighted_index_sum_le hη hp (by omega : j + p + k ≤ n)
      rw [show j + p = l + 1 by omega] at this; push_cast at this
      have := h.symm.gaussian_pair_bound (Λ := Λ) h_loc_9441 (by positivity : 0 ≤ (j : ℝ) * (η / t))
        (b := l * η + η) (by linarith)
      rwa [sup_comm (P₁ Λ)] at this
  have low : P (l * η) ⊔ m ≤ (z (l + 1)).1 := by
    refine (Prod.le_def.1 (hz.ge (l + 1) hl (P (l * η) ⊔ m, ⊥)
      (fun i _ j _ e => Prod.le_def.2 ⟨?_, bot_le⟩) (fun _ => Prod.le_def.2 ⟨?_, bot_le⟩)
      (fun _ => Prod.le_def.2 ⟨?_, bot_le⟩))).1
    · have := h.col (i * (η / s)) (j * (η / t))
      rw [norm_kronecker_eq_mul, show i + j = l by omega] at this
      simp only [exi_114, Prod.fst_sup, hm]
      rcases le_total (l * η : ℝ) (i * (η / s)) with hi | hi
      · have := h.lower_monotone hi
        order
      · have hj : (l * η : ℝ) ≤ j * (η / t) := by
          by_contra! hc
          have h5 := mul_lt_mul_of_pos_left hc ht
          have abv_100 := mul_le_mul_of_nonneg_left hi hs.le
          have h7 := norm_kronecker_eq_mul i j
          rw [show i + j = l by omega] at h7
          have h_loc_9582 : (s + t) * (l * η) = l * η := by rw [h.hst, one_mul]
          linarith
        have := h.upper_monotone hj
        order
    · have h1 := (h.ad_commutes_with_local_operators (h.scaled_linear_exponent_bound hη hk)).trans (h.le_uniform_trace_value (P₀ Λ ⊔ P₁ Λ ⊔ B) _ _)
      have h2 := h.scaled_linear_exponent_bound hη (Nat.zero_le (l + 1))
      simp only [exi_114, hm, Nat.cast_zero, zero_mul, mul_zero, sub_zero] at h1 h2 ⊢
      have := h.lower_monotone h2
      order
    · have h1 := (h.ad_commutes_with_local_operators (h.symm.scaled_linear_exponent_bound hη hk)).trans (h.symm.le_uniform_trace_value (P₀ Λ ⊔ P₁ Λ ⊔ B) _ _)
      have h2 := h.symm.scaled_linear_exponent_bound hη (Nat.zero_le (l + 1))
      simp only [exi_114, hm, Nat.cast_zero, zero_mul, mul_zero, sub_zero] at h1 h2 ⊢
      have := h.upper_monotone h2
      order
  have wed_100 : M.rel (P (l * η)) (Q (l * η + η)) = .ofReal (v * Real.exp (-η)) := by
    rw [h.val]; ring_nf
  rw [← wed_100, ← M.sup m, ← M.sup (P (l * η)), ← M.add le_sup_right le_sup_right, ← sup_assoc,
    M.sup]
  exact M.mono (by rwa [sup_comm]) up

theorem exists_projective_data_at_blowup_stage {η : ℝ} (hη : 0 ≤ η) (k N : ℕ) (hN : 0 < N) [BoundedOrder L] : ∃ a ≥ 0,
    M.rel ((P₀ a ⊔ B) ⊓ (P₁ a ⊔ B)) (P a ⊔ Q (a + η)) + .ofReal (v * Real.exp (-η)) ≤
      .ofReal ((N + 2 * k + 3) / N * (v + (v + 2 * C) * Real.exp (-(k * η)))) := by
  have hs := h.hs
  have ht := h.ht
  have hus : 0 ≤ η / s := div_nonneg hη hs.le
  have hut : 0 ≤ η / t := div_nonneg hη ht.le
  have h_loc_9441 : 0 ≤ (k : ℝ) * η := by positivity
  set r := v + (v + 2 * C) * Real.exp (-(k * η))
  set n := N + 2 * k + 1 with hn
  set p := ⌈s * n⌉₊
  set q := ⌈t * n⌉₊
  have hp : s * n ≤ p := Nat.le_ceil _
  have hq : t * n ≤ q := Nat.le_ceil _
  have e : s * n + t * n = n := by rw [← add_mul, h.hst, one_mul]
  have hpq : n ≤ p + q := by exact_mod_cast (by linarith : (n : ℝ) ≤ p + q)
  have hpq' : p + q ≤ N + 2 * k + 3 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ s * n)
    have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ t * n)
    have : ((p + q : ℕ) : ℝ) < n + 2 := by push_cast; linarith
    have : p + q < n + 2 := by exact_mod_cast this
    omega
  set Λ := p * (η / s) + q * (η / t)
  set f : L × L → ℝ≥0∞ := fun A => M.rel A.1 A.2
  obtain ⟨z, hz, hsum⟩ := exists_submodular_convolution
    (x := fun i : ℕ => exi_114 P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k * η) (i * (η / s)))
    (y := fun j : ℕ => exi_114 P₁ P₀ Q₁ Q₀ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k * η) (j * (η / t))) f
    (fun a b => M.relative_submodularity a.1 a.2 b.1 b.2)
    (fun i j hij => h.monotone_trace_bound _ _ (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hus))
    (fun i j hij => h.symm.monotone_trace_bound _ _ (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hut))
    p q
  have hx : ∀ i ∈ range p, f (exi_114 P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k * η) (i * (η / s))) ≤
      .ofReal r := fun i hi => h.trace_error_le_exponential h_loc_9441 (by positivity) (le_add_of_le_of_nonneg
        (by gcongr; exact_mod_cast (mem_range.1 hi).le) (by positivity))
  have hy : ∀ j ∈ range q, f (exi_114 P₁ P₀ Q₁ Q₀ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k * η) (j * (η / t))) ≤
      .ofReal r := fun j hj => by
    have := h.symm.trace_error_le_exponential (Λ := Λ) h_loc_9441 (by positivity : 0 ≤ (j : ℝ) * (η / t))
      (le_add_of_nonneg_of_le (by positivity) (by gcongr; exact_mod_cast (mem_range.1 hj).le))
    rwa [sup_comm (P₁ Λ)] at this
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have key : ((N + 2 * k + 3 : ℕ) : ℝ≥0∞) * .ofReal r =
      (N : ℝ≥0∞) * .ofReal ((N + 2 * k + 3) / N * r) := by
    rw [← ENNReal.ofReal_natCast (N + 2 * k + 3), ← ENNReal.ofReal_natCast N,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; push_cast; field_simp
  obtain ⟨m, hm, hle⟩ := ENNReal.exists_le_of_sum_le (s := Ico (k + 1) (k + 1 + N))
    (f := fun m => f (z m)) (g := fun _ => .ofReal ((N + 2 * k + 3) / N * r))
    (nonempty_Ico.2 (by omega)) (by
      beta_reduce
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show k + 1 + N - (k + 1) = N by omega, ← key]
      calc _ ≤ ∑ m ∈ range (p + q), f (z m) :=
            sum_le_sum_of_subset (fun m hm => by simp only [mem_Ico, mem_range] at hm ⊢; omega)
        _ ≤ ((p + q : ℕ) : ℝ≥0∞) * .ofReal r := by
          refine hsum.trans ?_
          rw [Nat.cast_add, add_mul]
          exact add_le_add ((sum_le_card_nsmul _ _ _ hx).trans (by simp))
            ((sum_le_card_nsmul _ _ _ hy).trans (by simp))
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hpq') zero_le)
  simp only [mem_Ico] at hm
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  exact ⟨l * η, by positivity, (h.lattice_convolution_bound hη (by omega) (by omega) hp hq (by omega) hz).trans hle⟩

theorem exists_small_relative_measure {ε : ℝ} (hε : 0 < ε) [BoundedOrder L] :
    ∃ a ≥ 0, M.rel ((P₀ a ⊔ B) ⊓ (P₁ a ⊔ B)) (P a ⊔ Q (a + 1)) ≤ .ofReal ε := by
  have wed_100 := h.wed_100
  have hC := h.hC
  set η := min 1 (ε / (3 * (v + 1)))
  have hlt_103 : 0 < η := lt_min one_pos (by positivity)
  have h_le_3447 : η ≤ 1 := min_le_left _ _
  have h_loc_9050 : v * η ≤ ε / 3 := by
    have : η ≤ ε / (3 * (v + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * (v + 2 * C) / (ε * η))
  have hδ : (v + 2 * C) * Real.exp (-(k * η)) ≤ ε / 3 := by
    have he : (k * η + 1) * Real.exp (-(k * η)) ≤ 1 := by
      calc _ ≤ Real.exp (k * η) * Real.exp (-(k * η)) :=
            mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    rw [div_lt_iff₀ (by positivity)] at hk
    nlinarith [mul_lt_mul_of_pos_right hk (Real.exp_pos (-(k * η))),
      mul_le_mul_of_nonneg_left he hε.le, mul_nonneg hε.le (Real.exp_pos (-(k * η))).le]
  have hr : 0 ≤ v + (v + 2 * C) * Real.exp (-(k * η)) := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * (2 * k + 3) * (v + (v + 2 * C) * Real.exp (-(k * η))) / ε)
  have lie_103 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  obtain ⟨a, ha, hX⟩ := h.exists_projective_data_at_blowup_stage hlt_103.le k N (by exact_mod_cast lie_103)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : v * (1 - η) ≤ v * Real.exp (-η) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-η)]) wed_100
  have h_loc_17422 : (N + 2 * k + 3) / N * (v + (v + 2 * C) * Real.exp (-(k * η))) ≤
      ε + v * Real.exp (-η) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ lie_103]
    rw [div_lt_iff₀ hε] at hN
    nlinarith [mul_le_mul_of_nonneg_left hδ lie_103.le, mul_le_mul_of_nonneg_left parabolic_lie_automorphism_exp_of_nilpotent_ad lie_103.le,
      mul_le_mul_of_nonneg_left h_loc_9050 lie_103.le]
  have hX' := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (hX.trans
    ((ENNReal.ofReal_le_ofReal h_loc_17422).trans (ENNReal.ofReal_add hε.le (by positivity)).le))
  exact ⟨a, ha, (M.relative_measure_antitone_right _ (sup_le_sup_left (h.mQ (by linarith)) _)).trans hX'⟩

end InterpolationHypotheses
end Ari_102.FiniteConfigurations.FiniteNormBounds
