module

public import P.BarycenterVarianceLe_M09709
public import P.DistPairedCoordinates_M98918
public import P.Place_M18843

@[expose] public section

noncomputable section
open scoped NNReal BigOperators

namespace ExtendedRiemannHypothesis_1.Local_1.FiniteNonnegativeSum

open Ari_102 Ari_102.Had_100
open Filter Topology

variable {X : Type*} [MetricSpace X] [Had_100 X] [Nonempty X] {ι : Type*}

def mul_volume_ball_le_lintegral_of_circle_average (s : Finset ι) (x : ι → X) : X := weighted_barycenter s (fun _ => ((s.card : ℝ))⁻¹) x

theorem weighted_sum_le_barycenter_entry {γ : ℝ≥0 → X} {c : ℝ} (hγ : curve_growth_condition_1 γ c) (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * modular_matrix_entry γ (x i) ≤ modular_matrix_entry γ (weighted_barycenter s w x) := by
  have hb : ∀ t : ℝ≥0, ∑ i ∈ s, w i * curve_distance γ (x i) t ≤ curve_distance γ (weighted_barycenter s w x) t := by
    intro t
    have hspec := FiniteApproximation.barycenter_variance_le (s := s) (w := w) (x := x) (h0 := h0) (h1 := h1) (γ t)
    have hnn : 0 ≤ ∑ i ∈ s, w i * dist (weighted_barycenter s w x) (x i) ^ 2 :=
      Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) (sq_nonneg _)
    have e : ∑ i ∈ s, w i * curve_distance γ (x i) t =
        (dist (γ 0) (γ t) ^ 2 - ∑ i ∈ s, w i * dist (γ t) (x i) ^ 2) / (2 * t) := by
      simp only [curve_distance]
      simp_rw [← mul_div_assoc, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1,
        one_mul, dist_comm (x _) (γ t)]
    rw [e, curve_distance, dist_comm (weighted_barycenter s w x) (γ t)]
    gcongr
    linarith
  exact le_of_tendsto_of_tendsto' (tendsto_finset_sum s fun i _ => (hγ.tendsto_curve_distance (x i)).const_mul (w i))
    (hγ.tendsto_curve_distance _) hb

theorem pairing_weighted_sum_le {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏) (y : Mri_100 𝔏) (s : Finset ι) (w : ι → ℝ)
    [Nonempty v.T.toCommensurableSublatticeFamily.X] (x : ι → v.T.toCommensurableSublatticeFamily.X) (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * v.b y (x i) ≤ v.b y (weighted_barycenter s w x) :=
  weighted_sum_le_barycenter_entry (v.filtration_projection_properties y y).2.2.1 s w x h0 h1

theorem finite_average_mem {K : Set X} (hK : NonemptyClosedConvexSet K) {s : Finset ι} (hs : s.Nonempty) {x : ι → X}
    (hx : ∀ k ∈ s, x k ∈ K) :
    mul_volume_ball_le_lintegral_of_circle_average s x ∈ K :=
  FiniteApproximation.weighted_barycenter_mem (s := s) (w := fun _ => ((s.card : ℝ))⁻¹) (x := x)
    (h0 := fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (h1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hs.card_pos.ne')]) hK hx

theorem convex_normalized_weight_estimate {K : Set X} (hK : NonemptyClosedConvexSet K) {s : Finset ι} (hs : s.Nonempty) {x : ι → X}
    (hx : ∀ k ∈ s, x k ∈ K) {β : ι → X → ℝ} {L ε a D : ℝ} (hL : 0 < L)
    (hlip : ∀ k ∈ s, ∀ p ∈ K, ∀ q ∈ K, |β k p - β k q| ≤ L * dist p q)
    (h_loc_21451 : ∑ k ∈ s, β k (mul_volume_ball_le_lintegral_of_circle_average s x) ≤ (s.card : ℝ) * ε) (hβ : ∀ k ∈ s, a - ε ≤ β k (x k))
    (ha : 2 * ε ≤ a) {x' : X} (hD : ∀ k ∈ s, dist x' (x k) ≤ D) :
    dist (mul_volume_ball_le_lintegral_of_circle_average s x) x' ^ 2 ≤ D ^ 2 - ((a - 2 * ε) / L) ^ 2 := by
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h0 : ∀ i ∈ s, (0 : ℝ) ≤ ((s.card : ℝ))⁻¹ := fun _ _ => inv_nonneg.mpr hn.le
  have h1 : ∑ _i ∈ s, ((s.card : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  have hm : mul_volume_ball_le_lintegral_of_circle_average s x ∈ K :=
    FiniteApproximation.weighted_barycenter_mem (s := s) (w := fun _ => ((s.card : ℝ))⁻¹) (x := x) (h0 := h0) (h1 := h1) hK hx
  have hd : ∀ k ∈ s, a - ε - β k (mul_volume_ball_le_lintegral_of_circle_average s x) ≤ L * dist (mul_volume_ball_le_lintegral_of_circle_average s x) (x k) := by
    intro k hk
    have h2 := hlip k hk (x k) (hx k hk) (mul_volume_ball_le_lintegral_of_circle_average s x) hm
    have h3 := hβ k hk
    rw [dist_comm] at h2
    linarith [le_abs_self (β k (x k) - β k (mul_volume_ball_le_lintegral_of_circle_average s x))]
  have hsum : (s.card : ℝ) * (a - 2 * ε) ≤ L * ∑ k ∈ s, dist (mul_volume_ball_le_lintegral_of_circle_average s x) (x k) := by
    have h2 := Finset.sum_le_sum hd
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h2
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun k => dist (mul_volume_ball_le_lintegral_of_circle_average s x) (x k))
  have e1 : 0 ≤ (s.card : ℝ) * (a - 2 * ε) := mul_nonneg hn.le (by linarith)
  have e2 := pow_le_pow_left₀ e1 hsum 2
  have finite_prime_condition_of_max_valuation_diff : (s.card : ℝ) * ((s.card : ℝ) * (a - 2 * ε) ^ 2) ≤
      (s.card : ℝ) * (L ^ 2 * ∑ k ∈ s, dist (mul_volume_ball_le_lintegral_of_circle_average s x) (x k) ^ 2) := by
    calc (s.card : ℝ) * ((s.card : ℝ) * (a - 2 * ε) ^ 2) = ((s.card : ℝ) * (a - 2 * ε)) ^ 2 := by ring
      _ ≤ (L * ∑ k ∈ s, dist (mul_volume_ball_le_lintegral_of_circle_average s x) (x k)) ^ 2 := e2
      _ = L ^ 2 * (∑ k ∈ s, dist (mul_volume_ball_le_lintegral_of_circle_average s x) (x k)) ^ 2 := by ring
      _ ≤ L ^ 2 * ((s.card : ℝ) * ∑ k ∈ s, dist (mul_volume_ball_le_lintegral_of_circle_average s x) (x k) ^ 2) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcs) (sq_nonneg L)
      _ = (s.card : ℝ) * (L ^ 2 * ∑ k ∈ s, dist (mul_volume_ball_le_lintegral_of_circle_average s x) (x k) ^ 2) := by ring
  have integral_polynomial_hypothesis_of_aux_conditions := le_of_mul_le_mul_left finite_prime_condition_of_max_valuation_diff hn
  have hei_109 : ((a - 2 * ε) / L) ^ 2 ≤ ((s.card : ℝ))⁻¹ * ∑ k ∈ s, dist (mul_volume_ball_le_lintegral_of_circle_average s x) (x k) ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity), inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hn]
    calc (a - 2 * ε) ^ 2 * (s.card : ℝ) = (s.card : ℝ) * (a - 2 * ε) ^ 2 := mul_comm _ _
      _ ≤ L ^ 2 * ∑ k ∈ s, dist (mul_volume_ball_le_lintegral_of_circle_average s x) (x k) ^ 2 := integral_polynomial_hypothesis_of_aux_conditions
      _ = (∑ k ∈ s, dist (mul_volume_ball_le_lintegral_of_circle_average s x) (x k) ^ 2) * L ^ 2 := mul_comm _ _
  have hspec : dist x' (mul_volume_ball_le_lintegral_of_circle_average s x) ^ 2 + ∑ k ∈ s, ((s.card : ℝ))⁻¹ * dist (mul_volume_ball_le_lintegral_of_circle_average s x) (x k) ^ 2 ≤
      ∑ k ∈ s, ((s.card : ℝ))⁻¹ * dist x' (x k) ^ 2 :=
    FiniteApproximation.barycenter_variance_le (s := s) (w := fun _ => ((s.card : ℝ))⁻¹) (x := x) (h0 := h0) (h1 := h1) x'
  have hQ : ∑ k ∈ s, ((s.card : ℝ))⁻¹ * dist x' (x k) ^ 2 ≤ D ^ 2 := by
    calc ∑ k ∈ s, ((s.card : ℝ))⁻¹ * dist x' (x k) ^ 2 ≤ ∑ _k ∈ s, ((s.card : ℝ))⁻¹ * D ^ 2 :=
          Finset.sum_le_sum fun k hk => by gcongr; exact hD k hk
      _ = D ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  rw [← Finset.mul_sum] at hspec
  rw [dist_comm]
  linarith

end ExtendedRiemannHypothesis_1.Local_1.FiniteNonnegativeSum
