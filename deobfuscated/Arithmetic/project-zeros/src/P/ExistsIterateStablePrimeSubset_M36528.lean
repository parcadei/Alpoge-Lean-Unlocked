module

public import P.DistGeodesic_M83999

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace FiniteAverage
variable {P : Type}

theorem plane_dist_sq (p q : double_block_equiv) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private theorem dist_axis_point_sq (X : double_block_equiv) (t : ℝ) : dist X !₂[t, 0] ^ 2 = (X 0 - t) ^ 2 + X 1 ^ 2 := by
  simp [plane_dist_sq]

theorem dist_affine_combination_sq (p q z : double_block_equiv) (r : ℝ) : dist ((1 - r) • p + r • q) z ^ 2 =
    (1 - r) * dist p z ^ 2 + r * dist q z ^ 2 - r * (1 - r) * dist p q ^ 2 := by
  simp only [plane_dist_sq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem dist_pair_zero (s t : ℝ) : dist (!₂[s, 0] : double_block_equiv) !₂[t, 0] = |s - t| := by
  rw [EuclideanSpace.dist_eq]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

theorem dist_left_segment (p q : double_block_equiv) {r : ℝ} (hr : 0 ≤ r) :
    dist p ((1 - r) • p + r • q) = r * dist p q := by
  rw [← AffineMap.lineMap_apply_module, dist_left_lineMap, Real.norm_of_nonneg hr]

theorem dist_segment_right (p q : double_block_equiv) {r : ℝ} (hr : r ≤ 1) :
    dist ((1 - r) • p + r • q) q = (1 - r) * dist p q := by
  rw [← AffineMap.lineMap_apply_module, dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.2 hr)]

def agree_on_incident_indices (F : MonotoneTensorFunctional P) (γ : ℝ → P) (x : P) (X : double_block_equiv) : Prop := ∀ t, F.d x (γ t) = dist X !₂[t, 0]

theorem agree_on_incident_of_dist (F : MonotoneTensorFunctional P) {γ : ℝ → P} (hγ : ∀ s t, F.d (γ s) (γ t) = |s - t|) {x : P} {X : double_block_equiv}
    (hle : ∀ t, F.d x (γ t) ^ 2 ≤ dist X !₂[t, 0] ^ 2) (s : ℝ)
    (hs : F.d x (γ s) = dist X !₂[s, 0]) :
    agree_on_incident_indices F γ x X := by
  intro t
  have e : t - (2 * s - t) = 2 * (t - s) := by ring
  have key := F.common_zero_iff_of_span_eq (x := γ t) (v := γ (2 * s - t)) (c := γ s) (r := 1 / 2)
    ⟨by norm_num, by norm_num⟩
    (by rw [hγ, hγ, e, abs_mul, abs_two]; ring)
    (by rw [hγ, hγ, e, show s - (2 * s - t) = t - s by ring, abs_mul, abs_two]; ring) x
  rw [F.dist_comm_1 _ x, F.dist_comm_1 _ x, F.dist_comm_1 _ x, hs, hγ, sq_abs] at key
  have h2 := hle (2 * s - t)
  refine (pow_left_inj₀ (F.degree_nonneg_of_frame _ _) dist_nonneg two_ne_zero).1 (le_antisymm (hle t) ?_)
  rw [dist_axis_point_sq] at *
  nlinarith

variable (G : GeodesicTensorFunctional P) {γ : ℝ → P}

theorem agree_on_incident_indices.exists_iterate_stable_prime_subset (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : double_block_equiv}
    (hq : agree_on_incident_indices G.toMonotoneTensorFunctional γ q Q) (s : ℝ)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    agree_on_incident_indices G.toMonotoneTensorFunctional γ (G.exists_iterate_stable_prime_subset (γ s) q l) ((1 - l) • !₂[s, 0] + l • Q) := by
  refine agree_on_incident_of_dist G.toMonotoneTensorFunctional hγ (fun t => ?_) s ?_
  · have h := dist_sq_le_of_geodesic_interpolation G (γ s) q hl (γ t)
    rw [hγ, G.dist_comm_1 (γ s) q, hq, hq] at h
    rw [dist_affine_combination_sq, dist_pair_zero, dist_comm _ Q]; exact h
  · rw [G.dist_comm_1, dist_interpolate G _ _ hl, dist_comm, dist_left_segment _ _ hl.1, dist_comm, ← hq, G.dist_comm_1]

theorem agree_on_incident_indices.incident_distance_eq {F : MonotoneTensorFunctional P} {x y : P} {X Y : double_block_equiv} (hx : agree_on_incident_indices F γ x X) (hy : agree_on_incident_indices F γ y Y)
    (h0 : X 1 = 0) :
    F.d x y = dist X Y := by
  have hX : X = !₂[X 0, 0] := by ext i; fin_cases i <;> simp [h0]
  rw [distance_eq_of_distance_zero F (y := γ (X 0)) (by rw [hx, ← hX, dist_self]) y, F.dist_comm_1, hy, dist_comm, ← hX]

theorem agree_on_incident_indices.dist_le_of_approx_minimizers (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {x y : P} {X Y : double_block_equiv}
    (hx : agree_on_incident_indices G.toMonotoneTensorFunctional γ x X)
    (hy : agree_on_incident_indices G.toMonotoneTensorFunctional γ y Y) (hX : 0 ≤ X 1) (hY : 0 ≤ Y 1) : dist X Y ≤ G.d x y := by
  rcases hX.eq_or_lt with h0 | h_loc_24386
  · exact (agree_on_incident_indices.incident_distance_eq hx hy h0.symm).ge
  rcases hY.eq_or_lt with h0 | h_mem_1528
  · rw [G.dist_comm_1, dist_comm]; exact (agree_on_incident_indices.incident_distance_eq hy hx h0.symm).ge
  obtain ⟨σ, h_le_6533, hσ1, hs⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ (1 - σ) * X 1 = σ * Y 1 :=
    ⟨X 1 / (X 1 + Y 1), by positivity, (div_lt_one (by positivity)).2 (by linarith),
      by field_simp; ring⟩
  obtain ⟨u, hu⟩ : ∃ u, (1 - σ) * X 0 + σ * u = σ * Y 0 :=
    ⟨(σ * Y 0 - (1 - σ) * X 0) / σ, by field_simp; ring⟩
  have hσ : σ ∈ Set.Icc (0 : ℝ) 1 := ⟨h_le_6533.le, hσ1.le⟩
  have hw := agree_on_incident_indices.exists_iterate_stable_prime_subset G hγ hy 0 hσ
  set w := G.exists_iterate_stable_prime_subset (γ 0) y σ
  have hW : (1 - σ) • X + σ • !₂[u, 0] = (1 - σ) • !₂[0, 0] + σ • Y := by
    ext i; fin_cases i <;> simp <;> linarith
  have h1 := dist_sq_le_of_geodesic_interpolation G x (γ u) hσ w
  have h2 := dist_sq_le_of_geodesic_interpolation G (γ 0) y hσ x
  have e1 := dist_affine_combination_sq X !₂[u, 0] ((1 - σ) • !₂[0, 0] + σ • Y) σ
  have e2 := dist_affine_combination_sq !₂[0, 0] Y X σ
  rw [G.dist_comm_1 (γ u), hw, hx] at h1
  rw [G.dist_comm_1 w, G.dist_comm_1 (γ 0) x, hx, G.dist_comm_1 y, G.dist_comm_1 (γ 0), hy] at h2
  rw [hW, dist_self, dist_comm !₂[u, 0]] at e1
  rw [dist_comm _ X, dist_comm !₂[0, 0] X, dist_comm Y, dist_comm !₂[0, 0] Y] at e2
  have shifted_commutator_sandwich_eq_zero : 0 ≤ (1 - σ) * (G.d x w ^ 2 - dist X ((1 - σ) • !₂[0, 0] + σ • Y) ^ 2) := by
    nlinarith [sq_nonneg (G.d (G.exists_iterate_stable_prime_subset x (γ u) σ) w)]
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := (mul_nonneg_iff_of_pos_left (by linarith)).1 shifted_commutator_sandwich_eq_zero
  have scaled_product_le_scaled_sq : 0 ≤ G.d x y ^ 2 - dist X Y ^ 2 := (mul_nonneg_iff_of_pos_left h_le_6533).1 (by linarith)
  exact (pow_le_pow_iff_left₀ dist_nonneg (G.degree_nonneg_of_frame x y) two_ne_zero).1 (by linarith)

theorem interpolated_distance_bound (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : double_block_equiv} (hQ : 0 ≤ Q 1)
    (hq : agree_on_incident_indices G.toMonotoneTensorFunctional γ q Q) (s t : ℝ) {l m : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.exists_iterate_stable_prime_subset (γ s) q l) (G.exists_iterate_stable_prime_subset (γ t) q m) =
      dist ((1 - l) • !₂[s, 0] + l • Q : double_block_equiv) ((1 - m) • !₂[t, 0] + m • Q) := by
  have ha := agree_on_incident_indices.exists_iterate_stable_prime_subset G hγ hq s hl
  refine le_antisymm ?_ (agree_on_incident_indices.dist_le_of_approx_minimizers G hγ ha (agree_on_incident_indices.exists_iterate_stable_prime_subset G hγ hq t hm)
    (by simpa using mul_nonneg hl.1 hQ) (by simpa using mul_nonneg hm.1 hQ))
  rw [G.dist_comm_1]
  refine distance_le_of_sq_le_sq _ dist_nonneg ?_
  have h := dist_sq_le_of_geodesic_interpolation G (γ t) q hm (G.exists_iterate_stable_prime_subset (γ s) q l)
  rw [G.dist_comm_1 (γ t), ha, G.dist_comm_1 q, dist_interpolate_right_1 G _ _ hl, G.dist_comm_1 (γ s), hq, G.dist_comm_1 (γ t),
    hq] at h
  rw [dist_comm, dist_affine_combination_sq, dist_comm !₂[t, 0], dist_comm Q, dist_segment_right _ _ hl.2,
    dist_comm !₂[s, 0], dist_comm !₂[t, 0]]
  exact h

theorem exists_analytic_strip_extension (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : double_block_equiv} (hQ : 0 < Q 1)
    (hq : agree_on_incident_indices G.toMonotoneTensorFunctional γ q Q) : ∃ f : double_block_equiv → P,
      (∀ p ∈ {w : double_block_equiv | 0 ≤ w 1 ∧ w 1 < Q 1}, ∀ p' ∈ {w : double_block_equiv | 0 ≤ w 1 ∧ w 1 < Q 1},
        G.d (f p) (f p') = dist p p') ∧
      ∀ s l, l < 1 → f ((1 - l) • !₂[s, 0] + l • Q) = G.exists_iterate_stable_prime_subset (γ s) q l := by
  have hl (w : double_block_equiv) (h0 : 0 ≤ w 1) (h1 : w 1 < Q 1) : w 1 / Q 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg h0 hQ.le, ((div_lt_one hQ).2 h1).le⟩
  have key (p : double_block_equiv) (h1 : p 1 < Q 1) :
      (1 - p 1 / Q 1) • !₂[(p 0 - p 1 / Q 1 * Q 0) / (1 - p 1 / Q 1), 0] + (p 1 / Q 1) • Q = p := by
    have : Q 1 - p 1 ≠ 0 := (sub_pos.2 h1).ne'
    ext i; fin_cases i <;> simp [hQ.ne'] <;> field_simp <;> ring
  refine ⟨fun w => G.exists_iterate_stable_prime_subset (γ ((w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1))) q (w 1 / Q 1), ?_,
    fun s l h => ?_⟩
  · rintro p ⟨hp0, hp1⟩ p' ⟨h_le_5329, h_loc_15960⟩
    dsimp only
    rw [interpolated_distance_bound G hγ hQ.le hq _ _ (hl p hp0 hp1) (hl p' h_le_5329 h_loc_15960), key p hp1, key p' h_loc_15960]
  · have h1 : 1 - l ≠ 0 := by linarith
    have e1 : ((1 - l) • !₂[s, 0] + l • Q : double_block_equiv) 1 / Q 1 = l := by simp [hQ.ne']
    dsimp only
    rw [e1]
    congr
    simp [h1]

theorem weighted_tensor_functional_bound {ι : Type} [Fintype ι] (F : MonotoneTensorFunctional P) (f : double_block_equiv → P) (H : Set double_block_equiv) (hH : Convex ℝ H)
    (hf : ∀ p ∈ H, ∀ q ∈ H, F.d (f p) (f q) = dist p q) (A : ι → double_block_equiv) (hA : ∀ i, A i ∈ H) (l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (level_ne_one : ∑ i, l i = 1) (p : P) :
    F.d p (f (∑ j, l j • A j)) ^ 2 ≤
      ∑ i, l i * (F.d p (f (A i)) ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) := by
  set w := ∑ j, l j • A j
  have hc : ConvexOn ℝ H fun u => F.d (f u) p ^ 2 - dist u w ^ 2 := by
    refine ⟨hH, fun a ha b hb α β hα hβ hαβ => ?_⟩
    obtain rfl : α = 1 - β := by linarith
    have hm := hH ha hb hα hβ hαβ
    have h := F.common_zero_iff_of_span_eq (x := f a) (v := f b) (c := f ((1 - β) • a + β • b)) ⟨hβ, by linarith⟩
      (by rw [hf _ ha _ hm, hf _ ha _ hb, dist_left_segment _ _ hβ])
      (by rw [hf _ hm _ hb, hf _ ha _ hb, dist_segment_right _ _ (by linarith)]) p
    rw [hf _ ha _ hb] at h
    have e := dist_affine_combination_sq a b w β
    simp only [smul_eq_mul]; linarith
  have : F.d (f w) p ^ 2 - dist w w ^ 2 ≤ _ := hc.map_sum_le (fun i _ => hl i) level_ne_one (fun i _ => hA i)
  simp only [dist_self, smul_eq_mul] at this
  simp only [F.dist_comm_1 p, dist_comm w]
  linarith

end FiniteAverage

end Ari_102
