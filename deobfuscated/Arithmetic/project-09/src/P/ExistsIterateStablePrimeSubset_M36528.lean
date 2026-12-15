module

public import P.DistGeodesic_M83999

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace FiniteAverage
variable {P : Type}

theorem plane_dist_sq (p q : double_block_equiv) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem dist_affine_combination_sq (p q z : double_block_equiv) (r : ℝ) : dist ((1 - r) • p + r • q) z ^ 2 =
    (1 - r) * dist p z ^ 2 + r * dist q z ^ 2 - r * (1 - r) * dist p q ^ 2 := by
  simp only [plane_dist_sq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem dist_pair_zero (s t : ℝ) : dist (!₂[s, 0] : double_block_equiv) !₂[t, 0] = |s - t| := by
  refine (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 ?_
  simp [plane_dist_sq]

theorem dist_left_segment (p q : double_block_equiv) {r : ℝ} (hr : 0 ≤ r) : dist p ((1 - r) • p + r • q) = r * dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg hr dist_nonneg) two_ne_zero).1 ?_
  rw [dist_comm, dist_affine_combination_sq, dist_self, dist_comm q p]
  ring

theorem dist_segment_right (p q : double_block_equiv) {r : ℝ} (hr : r ≤ 1) : dist ((1 - r) • p + r • q) q = (1 - r) * dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg (sub_nonneg.2 hr) dist_nonneg) two_ne_zero).1 ?_
  rw [dist_affine_combination_sq, dist_self]
  ring

def agree_on_incident_indices (F : MonotoneTensorFunctional P) (γ : ℝ → P) (x : P) (X : double_block_equiv) : Prop := ∀ t, F.d x (γ t) = dist X !₂[t, 0]

theorem agree_on_incident_of_dist (F : MonotoneTensorFunctional P) {γ : ℝ → P} (hγ : ∀ s t, F.d (γ s) (γ t) = |s - t|) {x : P} {X : double_block_equiv}
    (hle : ∀ t, F.d x (γ t) ^ 2 ≤ dist X !₂[t, 0] ^ 2) (s : ℝ) (hs : F.d x (γ s) = dist X !₂[s, 0]) :
    agree_on_incident_indices F γ x X := fun t => by
  refine (pow_left_inj₀ (F.degree_nonneg_of_frame ..) dist_nonneg two_ne_zero).1 (le_antisymm (hle t) ?_)
  have h_le_8549 : |t - (2 * s - t)| = 2 * |t - s| := by
    rw [show t - (2 * s - t) = 2 * (t - s) by ring, abs_mul, abs_two]
  have uniform_point_valuation_bound := F.common_zero_iff_of_span_eq (x := γ t) (v := γ (2 * s - t)) (c := γ s) (r := 1 / 2) (by norm_num)
    (by rw [hγ, hγ, h_le_8549]; ring)
    (by rw [hγ, hγ, h_le_8549, show s - (2 * s - t) = t - s by ring]; ring) x
  have h_loc_8599 := hle (2 * s - t)
  rw [F.dist_comm_1 (γ s), F.dist_comm_1 (γ t), F.dist_comm_1 (γ _) x, hs, hγ, sq_abs] at uniform_point_valuation_bound
  simp only [plane_dist_sq, Matrix.cons_val_zero, Matrix.cons_val_one] at uniform_point_valuation_bound h_loc_8599 ⊢
  linarith

variable (G : GeodesicTensorFunctional P) {γ : ℝ → P}

theorem agree_on_incident_indices.exists_iterate_stable_prime_subset (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : double_block_equiv} (hq : agree_on_incident_indices G.toMonotoneTensorFunctional γ q Q) (s : ℝ)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    agree_on_incident_indices G.toMonotoneTensorFunctional γ (G.exists_iterate_stable_prime_subset (γ s) q l) ((1 - l) • !₂[s, 0] + l • Q) := by
  refine agree_on_incident_of_dist _ hγ (fun t => ?_) s ?_
  · have := dist_sq_le_of_geodesic_interpolation G (γ s) q hl (γ t)
    rwa [hγ, hq, G.dist_comm_1 (γ s) q, hq, ← dist_pair_zero, dist_comm Q !₂[s, 0], ← dist_affine_combination_sq] at this
  · rw [G.dist_comm_1, dist_interpolate G _ _ hl, G.dist_comm_1, hq, dist_comm _ !₂[s, 0], dist_comm _ !₂[s, 0],
      dist_left_segment _ _ hl.1]

theorem agree_on_incident_indices.incident_distance_eq {F : MonotoneTensorFunctional P} {x y : P} {X Y : double_block_equiv} (hx : agree_on_incident_indices F γ x X) (hy : agree_on_incident_indices F γ y Y) (h0 : X 1 = 0) :
    F.d x y = dist X Y := by
  have hX : X = !₂[X 0, 0] := by ext i; fin_cases i <;> simp [h0]
  have hz : F.d x (γ (X 0)) = 0 := by rw [hx, ← hX, dist_self]
  rw [distance_eq_of_distance_zero F hz, F.dist_comm_1, hy, ← hX, dist_comm]

theorem agree_on_incident_indices.dist_le_of_approx_minimizers (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {x y : P} {X Y : double_block_equiv} (hx : agree_on_incident_indices G.toMonotoneTensorFunctional γ x X)
    (hy : agree_on_incident_indices G.toMonotoneTensorFunctional γ y Y) (hX : 0 ≤ X 1) (hY : 0 ≤ Y 1) : dist X Y ≤ G.d x y := by
  rcases hX.eq_or_lt with hX | hX
  · exact (hx.incident_distance_eq hy hX.symm).ge
  rcases hY.eq_or_lt with hY | hY
  · rw [dist_comm, G.dist_comm_1]; exact (hy.incident_distance_eq hx hY.symm).ge
  obtain ⟨σ, h0, h1, hσ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ (1 - σ) * X 1 = σ * Y 1 :=
    ⟨X 1 / (X 1 + Y 1), by positivity, by rw [div_lt_one (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, (1 - σ) * X 0 + σ * u = σ * Y 0 :=
    ⟨(σ * Y 0 - (1 - σ) * X 0) / σ, by field_simp; ring⟩
  have h_loc_4251 : (1 - σ) • X + σ • !₂[u, 0] = (1 - (1 - σ)) • Y + (1 - σ) • (!₂[0, 0] : double_block_equiv) := by
    ext i; fin_cases i <;> simp [hσ, hu]
  have hσ1 : σ ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
  have hσ2 : 1 - σ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have c0 := dist_sq_le_of_geodesic_interpolation G x (γ u) hσ1 (G.exists_iterate_stable_prime_subset y (γ 0) (1 - σ))
  have c1 := mul_le_mul_of_nonneg_left (dist_sq_le_of_geodesic_interpolation G y (γ 0) hσ2 x) hσ2.1
  have c2 := mul_le_mul_of_nonneg_left (dist_sq_le_of_geodesic_interpolation G y (γ 0) hσ2 (γ u)) h0.le
  rw [G.dist_comm_1 x (G.exists_iterate_stable_prime_subset ..), G.dist_comm_1 (γ u), hx] at c0
  rw [G.dist_comm_1 (γ 0), hx, hy, G.dist_comm_1 y x] at c1
  rw [hy, hy, hγ, ← dist_pair_zero] at c2
  have e0 := dist_affine_combination_sq X !₂[u, 0] ((1 - (1 - σ)) • Y + (1 - σ) • (!₂[0, 0] : double_block_equiv)) σ
  rw [h_loc_4251, dist_self, dist_comm X, dist_comm !₂[u, 0], dist_affine_combination_sq, dist_affine_combination_sq, dist_comm Y X, dist_comm _ X] at e0
  have h_loc_20176 : 0 ≤ (1 - σ) * σ * (G.d x y ^ 2 - dist X Y ^ 2) := by
    have := sq_nonneg (G.d (G.exists_iterate_stable_prime_subset x (γ u) σ) (G.exists_iterate_stable_prime_subset y (γ 0) (1 - σ)))
    linarith
  have hsq := sub_nonneg.1 (nonneg_of_mul_nonneg_right h_loc_20176 (mul_pos (sub_pos.2 h1) h0))
  exact (pow_le_pow_iff_left₀ dist_nonneg (G.degree_nonneg_of_frame ..) two_ne_zero).1 hsq

theorem interpolated_distance_bound (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : double_block_equiv} (hQ : 0 ≤ Q 1)
    (hq : agree_on_incident_indices G.toMonotoneTensorFunctional γ q Q) (s t : ℝ) {l m : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.exists_iterate_stable_prime_subset (γ s) q l) (G.exists_iterate_stable_prime_subset (γ t) q m) =
      dist ((1 - l) • !₂[s, 0] + l • Q : double_block_equiv) ((1 - m) • !₂[t, 0] + m • Q) := by
  have h1 := hq.exists_iterate_stable_prime_subset G hγ s hl
  have h2 := hq.exists_iterate_stable_prime_subset G hγ t hm
  refine le_antisymm (distance_le_of_sq_le_sq _ dist_nonneg ?_)
    (h1.dist_le_of_approx_minimizers G hγ h2 (by simpa using mul_nonneg hl.1 hQ) (by simpa using mul_nonneg hm.1 hQ))
  have uniform_point_valuation_bound := dist_sq_le_of_geodesic_interpolation G (γ s) q hl (G.exists_iterate_stable_prime_subset (γ t) q m)
  rw [G.dist_comm_1 (γ s), h2, G.dist_comm_1 q, dist_interpolate_right_1 G _ _ hm, G.dist_comm_1 (γ t), G.dist_comm_1 (γ s), hq, hq] at uniform_point_valuation_bound
  rw [dist_affine_combination_sq, dist_comm Q, dist_segment_right _ _ hm.2, dist_comm !₂[t, 0], dist_comm !₂[s, 0], dist_comm !₂[s, 0]]
  exact uniform_point_valuation_bound

theorem exists_analytic_strip_extension (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : double_block_equiv} (hQ : 0 < Q 1)
    (hq : agree_on_incident_indices G.toMonotoneTensorFunctional γ q Q) : ∃ f : double_block_equiv → P,
      (∀ p ∈ {w : double_block_equiv | 0 ≤ w 1 ∧ w 1 < Q 1}, ∀ p' ∈ {w : double_block_equiv | 0 ≤ w 1 ∧ w 1 < Q 1}, G.d (f p) (f p') = dist p p') ∧
      ∀ s l, l < 1 → f ((1 - l) • !₂[s, 0] + l • Q) = G.exists_iterate_stable_prime_subset (γ s) q l := by
  refine ⟨fun w => G.exists_iterate_stable_prime_subset (γ ((w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1))) q (w 1 / Q 1), ?_, fun s l hl => ?_⟩
  · have key : ∀ w : double_block_equiv, 0 ≤ w 1 ∧ w 1 < Q 1 → w 1 / Q 1 ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 - w 1 / Q 1) • !₂[(w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1), 0] + (w 1 / Q 1) • Q = w := fun w hw => by
      have h1 : w 1 / Q 1 < 1 := (div_lt_one hQ).2 hw.2
      refine ⟨⟨div_nonneg hw.1 hQ.le, h1.le⟩, ?_⟩
      ext i
      fin_cases i
      · simp [mul_div_cancel₀ _ (sub_pos.2 h1).ne']
      · simp [hQ.ne']
    intro p hp p' hp'
    rw [interpolated_distance_bound G hγ hQ.le hq _ _ (key p hp).1 (key p' hp').1, (key p hp).2, (key p' hp').2]
  · have h1 : ((1 - l) • !₂[s, 0] + l • Q : double_block_equiv) 1 / Q 1 = l := by simp [hQ.ne']
    have h2 : ((1 - l) • !₂[s, 0] + l • Q : double_block_equiv) 0 - l * Q 0 = (1 - l) * s := by simp
    simp only [h1, h2, mul_div_cancel_left₀ _ (sub_pos.2 hl).ne']

theorem weighted_tensor_functional_bound {ι : Type} [Fintype ι] (F : MonotoneTensorFunctional P) (f : double_block_equiv → P) (H : Set double_block_equiv) (hH : Convex ℝ H)
    (hf : ∀ p ∈ H, ∀ q ∈ H, F.d (f p) (f q) = dist p q) (A : ι → double_block_equiv) (hA : ∀ i, A i ∈ H) (l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (level_ne_one : ∑ i, l i = 1) (p : P) :
    F.d p (f (∑ j, l j • A j)) ^ 2 ≤ ∑ i, l i * (F.d p (f (A i)) ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) := by
  set w := ∑ j, l j • A j with hw
  have hconv : ConvexOn ℝ H fun u => F.d (f u) p ^ 2 - dist u w ^ 2 := by
    refine ⟨hH, fun u hu v wed_100 α β hα hβ hsum => ?_⟩
    have hm := hH hu wed_100 hα hβ hsum
    obtain rfl : α = 1 - β := by linarith
    have h_le_1699 : β ≤ 1 := by linarith
    have uniform_point_valuation_bound := F.common_zero_iff_of_span_eq (x := f u) (v := f v) (c := f ((1 - β) • u + β • v)) ⟨hβ, h_le_1699⟩
      (by rw [hf _ hu _ hm, hf _ hu _ wed_100, dist_left_segment _ _ hβ])
      (by rw [hf _ hm _ wed_100, hf _ hu _ wed_100, dist_segment_right _ _ h_le_1699]) p
    rw [hf _ hu _ wed_100] at uniform_point_valuation_bound
    simp only [smul_eq_mul, dist_affine_combination_sq]
    linarith
  have hj := hconv.map_sum_le (t := univ) (fun i _ => hl i) level_ne_one fun i _ => hA i
  simp only [← hw, dist_self, smul_eq_mul] at hj
  simpa only [F.dist_comm_1 p, dist_comm w, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] using hj

end FiniteAverage

end Ari_102
