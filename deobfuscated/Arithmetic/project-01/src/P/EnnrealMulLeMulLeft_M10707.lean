import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.RealFinrankComplexSpace_M75577
import P.CutoffHasCompactSupport_M52220
import P.InteriorDifferentialEstimate_M30322
import P.ContinuousKernelOnSupport_M81747
import P.LipschitzCutoffEstimate_M53238

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1

open w_arith.Hyperbolic_1.ComplexIntegration_1 w_arith.Hyperbolic_1.SemicontinuousIntegrals w_arith.Hyperbolic_1.CompactlySupportedMaps w_arith.Hyperbolic_1.ContinuousLinearIntegral w_arith.Hyperbolic_1.CircleIsometries


private theorem le_of_tendsto_frequently_le {u : ℕ → ℝ} {L c : ℝ} (hu : Tendsto u atTop (𝓝 L))
    (h : ∃ᶠ k in atTop, u k ≤ c) : L ≤ c := by
  by_contra hc
  replace hc := not_le.1 hc
  obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩ := (h.and_eventually (hu.eventually (lt_mem_nhds hc))).exists
  linarith

private theorem local_differential_congr {n : ℕ} {f g : Space_1 n → ℝ} {z : Space_1 n} (h : f =ᶠ[𝓝 z] g) :
    local_differential_value f z = local_differential_value g z := by
  unfold local_differential_value mem_weight_subgroup_of_block_diagonal
  rw [h.fderiv.fderiv_eq]

private theorem ennreal_mul_le_mul_left {a c : ENNReal} (h : a ≤ c) (d : ENNReal) : d * a ≤ d * c := by
  gcongr

private theorem twice_differentiable_of_smooth {n : ℕ} {f : Space_1 n → ℝ} {x : Space_1 n} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ 2 f x :=
  h.of_le (by norm_num)

private theorem local_differential_nonneg {n : ℕ} {f : Space_1 n → ℝ} {x : Space_1 n} (h : ∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal f x v) :
    0 ≤ local_differential_value f x :=
  Finset.sum_nonneg fun _ _ => h _

private theorem mem_ball_of_dist_lt_of_le {n : ℕ} {x y : Space_1 n} {a c : ℝ} (h : dist x y < a) (hac : a ≤ c) :
    x ∈ ball y c := lt_of_lt_of_le h hac

theorem lifted_complexity_estimate : lifted_complexity_bound := by
  intro hL hG hS n y₀ r b w ρ hr hw hb hρ
  obtain ⟨hconv, eval2_smul_of_is_homogeneous⟩ := (hS n).2 (ball y₀ r) w ρ isOpen_ball hw hρ
  obtain ⟨C₂, h_arg_4425, hC₂⟩ :=
    interior_differential_estimate y₀ (r₁ := 4 * r / 5) (r₂ := 9 * r / 10) (by positivity) (by linarith)
  obtain ⟨C₃, h_loc_13037⟩ := lipschitz_cutoff_estimate hL hG hρ
  obtain ⟨C₄, h_arg_3453, h_loc_13704⟩ := cutoff_mass_bound hρ
  have hcb : ∀ (x : Space_1 n) (c t : ℝ), dist x y₀ < c → c + t ≤ r → closedBall x t ⊆ ball y₀ r := by
    intro x c t hx hct z hz
    rw [mem_ball]
    rw [mem_closedBall] at hz
    linarith [dist_triangle z x y₀]
  set K : ENNReal := ENNReal.ofReal (3 ^ (2 * n)) * (ENNReal.ofReal b * C₂) with hK
  have h_ne_104 : K ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_arg_4425)
  set B : Set (Space_1 n) := ball y₀ (r / 2) with hB
  have h_lt_849 : 0 < volume B := isOpen_ball.measure_pos _ (nonempty_ball.2 (by positivity))
  have h_ne_57 : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have h_lt_1290 : 0 < (volume B).toReal := ENNReal.toReal_pos h_lt_849.ne' h_ne_57
  set Λ : ℝ := (K.toReal + 1) / (volume B).toReal with hΛ
  have h_lt_1291 : 0 < Λ := by positivity
  have h_lt_1094 : K < ENNReal.ofReal Λ * volume B := by
    have h1 : ENNReal.ofReal Λ * volume B = ENNReal.ofReal (K.toReal + 1) := by
      rw [← ENNReal.ofReal_toReal h_ne_57, ← ENNReal.ofReal_mul h_lt_1291.le, hΛ, div_mul_cancel₀ _ h_lt_1290.ne']
    rw [h1]
    calc K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal h_ne_104).symm
      _ < ENNReal.ofReal (K.toReal + 1) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  set Λ₂ : ℝ := (C₄ * ENNReal.ofReal (11 ^ (2 * n)) * ENNReal.ofReal Λ).toReal with h_le_6791
  have h_ne_101 : C₄ * ENNReal.ofReal (11 ^ (2 * n)) * ENNReal.ofReal Λ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top h_arg_3453 ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  set Λ' : ℝ := max (C₃ * Λ) Λ₂ with h_loc_20888
  set ε : ℕ → ℝ := fun k => r / (200 * ((k : ℝ) + 1)) with hε
  have h_lt_1201 : ∀ k, 0 < ε k := fun k => by positivity
  have h_le_5723 : ∀ k, ε k ≤ r / 200 := fun k => by
    simp only [hε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hgt_100 : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => h_lt_1201 k⟩
    refine tendsto_const_nhds.div_atTop ?_
    exact Tendsto.const_mul_atTop (by norm_num)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  set v : ℕ → Space_1 n → ℝ := fun k => scaled_weight_operator ρ (ε k) w with wed_100
  have h_loc_4643 : ∀ k, ∀ x : Space_1 n, dist x y₀ < 9 * r / 10 →
      ContDiffAt ℝ ∞ (v k) x ∧ w x ≤ v k x ∧ ∀ u, 0 ≤ mem_weight_subgroup_of_block_diagonal (v k) x u := fun k x hx =>
    eval2_smul_of_is_homogeneous (ε k) (h_lt_1201 k) x (hcb x _ _ hx (by linarith [h_le_5723 k]))
  set f : ℕ → Space_1 n → ENNReal :=
    fun k => (ball y₀ (4 * r / 5)).indicator fun z => ENNReal.ofReal (local_differential_value (v k) z) with hf
  set reduction_of_canonical_height_hypotheses : ℕ → Set (Space_1 n) := fun k => {y | y ∈ B ∧ ∃ τ ∈ Ioc (0 : ℝ) (11 * r / 100),
    ENNReal.ofReal Λ * volume (ball y τ) < ∫⁻ z in ball y τ, f k z} with h_arg_8914
  have h_loc_9509 : ∀ k, ENNReal.ofReal Λ * volume (reduction_of_canonical_height_hypotheses k) ≤ K := by
    intro k
    refine (weak_type_ball_covering (f k) (reduction_of_canonical_height_hypotheses k) _ _ fun y hy => hy.2).trans
      (ennreal_mul_le_mul_left ?_ _)
    rw [lintegral_indicator measurableSet_ball]
    refine hC₂ b (v k) (fun x hx => twice_differentiable_of_smooth (h_loc_4643 k x hx).1) (fun x hx => ?_)
      (fun x hx => local_differential_nonneg (h_loc_4643 k x hx).2.2)
    refine abs_scaled_weight_le hρ (h_lt_1201 k) fun z hz => hb z ?_
    exact ball_subset_closedBall.trans (hcb x _ _ (mem_ball.1 hx) (by linarith [h_le_5723 k])) hz
  refine ⟨Λ', ?_⟩
  set G : Set (Space_1 n) := {y ∈ ball y₀ (r / 2) | ∀ s ∈ Ioo 0 (r / 100),
    scaled_weight_operator ρ s w y ≤ w y + Λ' * s ^ 2 ∧ ∀ z ∈ ball y (10 * s), local_differential_value (scaled_weight_operator ρ s w) z ≤ Λ'}
    with h_loc_7129
  have key : ∀ y ∈ B, y ∉ G → ∀ᶠ k in atTop, y ∈ reduction_of_canonical_height_hypotheses k := by
    intro y hy h_loc_24887
    have hyr : dist y y₀ < r / 2 := hy
    by_contra exi_115
    rw [Filter.not_eventually] at exi_115
    apply h_loc_24887
    refine ⟨hy, fun s hs => ?_⟩
    obtain ⟨hs0, hs1⟩ := hs
    have h_exists_106 : ∃ᶠ k in atTop, ∀ τ ∈ Ioc (0 : ℝ) (11 * r / 100),
        ∫⁻ z in ball y τ, ENNReal.ofReal (local_differential_value (v k) z) ≤ ENNReal.ofReal Λ * volume (ball y τ) := by
      refine exi_115.mono fun k hk τ hτ => ?_
      have hsub : ball y τ ⊆ ball y₀ (4 * r / 5) :=
        ball_subset_ball' (by linarith [hτ.2, hyr.le])
      rw [← setLIntegral_congr_fun measurableSet_ball
        (fun z hz => indicator_of_mem (hsub hz) (fun z => ENNReal.ofReal (local_differential_value (v k) z)))]
      by_contra hlt
      replace hlt := not_le.1 hlt
      exact hk ⟨hy, τ, hτ, hlt⟩
    constructor
    · have hlim : Tendsto (fun k => scaled_weight_operator ρ s (v k) y - v k y) atTop
          (𝓝 (scaled_weight_operator ρ s w y - w y)) := by
        have h1 : (fun k => scaled_weight_operator ρ s (v k) y) = fun k => scaled_weight_operator ρ (ε k) (scaled_weight_operator ρ s w) y :=
          funext fun k => scaled_weight_estimate_1 hρ isOpen_ball hw.1.1 hb hs0 (h_lt_1201 k)
            (hcb y _ _ hyr (by linarith [h_le_5723 k]))
        have h2 : Tendsto (fun k => scaled_weight_operator ρ s (v k) y) atTop (𝓝 (scaled_weight_operator ρ s w y)) := by
          rw [h1]
          refine (tendsto_scaled_weight hρ (δ := r / 10) (by positivity) ?_).comp hgt_100
          intro x hx
          have hx' : dist x y₀ < 6 * r / 10 := by linarith [dist_triangle x y y₀, mem_ball.1 hx]
          exact (eval2_smul_of_is_homogeneous s hs0 x (hcb x _ _ hx' (by linarith))).1.continuousAt.continuousWithinAt
        exact h2.sub ((hconv y (ball_subset_ball (by linarith) hy)).comp hgt_100)
      have hle := le_of_tendsto_frequently_le hlim (h_exists_106.mono fun k hk => h_loc_13037 (v k) y s Λ hs0 h_lt_1291.le
        (fun z hz => twice_differentiable_of_smooth (h_loc_4643 k z (by linarith [dist_triangle z y y₀, mem_ball.1 hz])).1)
        (fun z hz => (h_loc_4643 k z (by linarith [dist_triangle z y y₀, mem_ball.1 hz])).2.2)
        (fun τ hτ => hk τ ⟨hτ.1, by linarith [hτ.2]⟩))
      have h2 : C₃ * s ^ 2 * Λ ≤ Λ' * s ^ 2 := by
        have := le_max_left (C₃ * Λ) Λ₂
        nlinarith [sq_nonneg s]
      linarith
    · intro z hz
      have hzy : dist z y < 10 * s := hz
      have h_exists_182 : ∃ᶠ k in atTop, local_differential_value (scaled_weight_operator ρ s (v k)) z ≤ Λ₂ := by
        refine h_exists_106.mono fun k hk => ?_
        have hV0 : volume (ball z s) ≠ 0 := (isOpen_ball.measure_pos _ (nonempty_ball.2 hs0)).ne'
        have h_ne_50 : volume (ball z s) ≠ ⊤ := measure_ball_lt_top.ne
        have h1 := h_loc_13704 (v k) z s hs0
          (fun x hx => twice_differentiable_of_smooth (h_loc_4643 k x (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx])).1)
          (fun x hx => local_differential_nonneg (h_loc_4643 k x (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx])).2.2)
        have h2 : ∫⁻ x in ball z s, ENNReal.ofReal (local_differential_value (v k) x) ≤
            ENNReal.ofReal Λ * volume (ball y (11 * s)) :=
          (lintegral_mono_set (ball_subset_ball' (by linarith))).trans
            (hk (11 * s) ⟨by positivity, by linarith⟩)
        have h3 : volume (ball y (11 * s)) = ENNReal.ofReal (11 ^ (2 * n)) * volume (ball z s) := by
          rw [volume_ball_mul_radius y (by norm_num) hs0, Measure.addHaar_ball_center volume y,
            Measure.addHaar_ball_center volume z]
        rw [h3] at h2
        have h4 : ENNReal.ofReal (local_differential_value (scaled_weight_operator ρ s (v k)) z) * volume (ball z s) ≤
            (C₄ * ENNReal.ofReal (11 ^ (2 * n)) * ENNReal.ofReal Λ) * volume (ball z s) := by
          calc _ ≤ _ := h1
            _ ≤ C₄ * (ENNReal.ofReal Λ * (ENNReal.ofReal (11 ^ (2 * n)) * volume (ball z s))) :=
              ennreal_mul_le_mul_left h2 _
            _ = _ := by ring
        exact (ENNReal.ofReal_le_iff_le_toReal h_ne_101).1 ((ENNReal.mul_le_mul_iff_left hV0 h_ne_50).1 h4)
      have hlim : Tendsto (fun k => local_differential_value (scaled_weight_operator ρ s (v k)) z) atTop
          (𝓝 (local_differential_value (scaled_weight_operator ρ s w) z)) := by
        have heq : ∀ k, local_differential_value (scaled_weight_operator ρ s (v k)) z =
            scaled_weight_operator ρ (ε k) (local_differential_value (scaled_weight_operator ρ s w)) z := by
          intro k
          rw [local_differential_congr (g := scaled_weight_operator ρ (ε k) (scaled_weight_operator ρ s w)) ?_,
            local_differential_scaled_weight hρ (h_lt_1201 k) (fun x hx => twice_differentiable_of_smooth (eval2_smul_of_is_homogeneous s hs0 x
              (hcb x (62 * r / 100) _ (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx, h_le_5723 k])
                (by linarith))).1)]
          filter_upwards [ball_mem_nhds z (show 0 < r / 100 by positivity)] with x hx
          exact scaled_weight_estimate_1 hρ isOpen_ball hw.1.1 hb hs0 (h_lt_1201 k)
            (hcb x (62 * r / 100) _ (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx])
              (by linarith [h_le_5723 k]))
        simp_rw [heq]
        refine (tendsto_scaled_weight hρ (δ := r / 100) (by positivity)
          (continuous_on_local_differential isOpen_ball fun x hx => twice_differentiable_of_smooth (eval2_smul_of_is_homogeneous s hs0 x ?_).1)).comp hgt_100
        exact hcb x (62 * r / 100) _ (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx]) (by linarith)
      exact (le_of_tendsto_frequently_le hlim h_exists_182).trans (le_max_right _ _)
  set A : ℕ → Set (Space_1 n) := fun N => ⋂ k, ⋂ (_ : N ≤ k), reduction_of_canonical_height_hypotheses k with hA
  have h_mono_1 : Monotone A := by
    intro N M hNM y hy
    simp only [hA, mem_iInter] at hy ⊢
    exact fun k hk => hy k (hNM.trans hk)
  have hcover : B ⊆ G ∪ ⋃ N, A N := by
    intro y hy
    by_cases h_loc_24887 : y ∈ G
    · exact Or.inl h_loc_24887
    right
    obtain ⟨N, hN⟩ := eventually_atTop.1 (key y hy h_loc_24887)
    exact mem_iUnion.2 ⟨N, by simp only [hA, mem_iInter]; exact fun k hk => hN k hk⟩
  have hUnion : ENNReal.ofReal Λ * volume (⋃ N, A N) ≤ K := by
    rw [h_mono_1.measure_iUnion, ENNReal.mul_iSup]
    refine iSup_le fun N => (ennreal_mul_le_mul_left (measure_mono fun y hy => ?_) _).trans (h_loc_9509 N)
    simp only [hA, mem_iInter] at hy
    exact hy N le_rfl
  intro hne_106
  have h_loc_22652 : volume B ≤ volume (⋃ N, A N) :=
    calc volume B ≤ volume (G ∪ ⋃ N, A N) := measure_mono hcover
      _ ≤ volume G + volume (⋃ N, A N) := measure_union_le _ _
      _ = volume (⋃ N, A N) := by rw [hne_106, zero_add]
  exact lt_irrefl _ (h_lt_1094.trans_le ((ennreal_mul_le_mul_left h_loc_22652 _).trans hUnion))


end w_arith.Hyperbolic_1
