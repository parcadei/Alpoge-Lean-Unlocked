module

public import P.ExistsIterateStablePrimeSubset_M36528
public import P.DifferenceEqSumSelfPairings_M87224

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace FiniteAverage
variable {P : Type} {G : GeodesicTensorFunctional P}

theorem tendsto_scaled_difference_of_has_deriv_at {ψ : ℝ → ℝ} {ψ' r : ℝ} (h : HasDerivAt ψ ψ' r) (k : ℝ) :
    Tendsto (fun n : ℕ => n * (ψ (r + k / n) - ψ r)) (hyperfilter ℕ) (𝓝 (k * ψ')) := by
  have hn : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) (hyperfilter ℕ) atTop := by
    simpa using tendsto_natCast_atTop_atTop.mono_left
      (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  simpa [div_eq_inv_mul] using h.hasFDerivAt.lim k hn

theorem geodesic_interpolate_toward_endpoint (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.exists_iterate_stable_prime_subset (G.exists_iterate_stable_prime_subset a b r) b τ) = G.d q (G.exists_iterate_stable_prime_subset a b (r + τ * (1 - r))) := by
  have h1 := mul_le_mul_of_nonneg_right hτ.2 (sub_nonneg.2 hr.2)
  refine distance_eq_of_distance_zero_1 _ (distance_to_interpolation_eq_zero G ⟨by nlinarith [mul_nonneg hτ.1 (sub_nonneg.2 hr.2), hr.1],
    by linarith [hr.2]⟩ ((G.dist_triangle_1 a (G.exists_iterate_stable_prime_subset a b r) _).trans_eq ?_) (le_of_eq ?_)) q
  · rw [dist_interpolate G a b hr, dist_interpolate G _ b hτ, dist_interpolate_right_1 G a b hr]; ring
  · rw [dist_interpolate_right_1 G _ b hτ, dist_interpolate_right_1 G a b hr]; ring

theorem geodesic_interpolate_toward_start (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.exists_iterate_stable_prime_subset (G.exists_iterate_stable_prime_subset a b r) a τ) = G.d q (G.exists_iterate_stable_prime_subset a b (r - τ * r)) := by
  have hza : G.d (G.exists_iterate_stable_prime_subset a b r) a = r * G.d a b := by rw [G.dist_comm_1, dist_interpolate G a b hr]
  have h1 := mul_le_mul_of_nonneg_right hτ.2 hr.1
  refine distance_eq_of_distance_zero_1 _ (distance_to_interpolation_eq_zero G
    ⟨by linarith [hr.1], by linarith [hr.2, mul_nonneg hτ.1 hr.1]⟩
    (le_of_eq ?_) ((G.dist_triangle_1 _ (G.exists_iterate_stable_prime_subset a b r) b).trans_eq ?_)) q
  · rw [G.dist_comm_1, dist_interpolate_right_1 G _ a hτ, hza]; ring
  · rw [G.dist_comm_1 _ (G.exists_iterate_stable_prime_subset a b r), dist_interpolate G _ a hτ, hza, dist_interpolate_right_1 G a b hr]; ring

noncomputable def exists_branched_fibers_and_pullback {Q : Type} (difference_eq_sum_self_pairings : P → ℝ → Q) (a b : P) (α β t : ℝ) : Q :=
  if 0 ≤ t then difference_eq_sum_self_pairings b (t / β) else difference_eq_sum_self_pairings a (-t / α)

namespace BoxCone
variable {Q : Type} {G₁ : MonotoneTensorFunctional Q} {difference_eq_sum_self_pairings : P → ℝ → Q}

theorem scale_step_pairing_estimate {z a b : P} (h : BoxCone G z G₁ difference_eq_sum_self_pairings) (hab : G.d a b = G.d z a + G.d z b)
    (ha : 0 < G.d z a) (hb : 0 < G.d z b) (s t : ℝ) :
    G₁.d (exists_branched_fibers_and_pullback difference_eq_sum_self_pairings a b (G.d z a) (G.d z b) s) (exists_branched_fibers_and_pullback difference_eq_sum_self_pairings a b (G.d z a) (G.d z b) t) =
      |s - t| := by
  have key : ∀ u v : ℝ, 0 ≤ u → v < 0 →
      G₁.d (difference_eq_sum_self_pairings b (u / G.d z b)) (difference_eq_sum_self_pairings a (-v / G.d z a)) = |u - v| := fun u v hu wed_100 => by
    rw [G₁.dist_comm_1, h.cone_distance_additive_formula hab (div_nonneg (by linarith) ha.le) (div_nonneg hu hb.le),
      div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hb.ne', abs_of_nonneg (by linarith)]
    ring
  unfold exists_branched_fibers_and_pullback
  split_ifs with hs ht ht
  · rw [h.distance_along_segment _ (div_nonneg hs hb.le) (div_nonneg ht hb.le), ← sub_div, abs_div,
      abs_of_pos hb, div_mul_cancel₀ _ hb.ne']
  · exact key s t hs (not_le.1 ht)
  · rw [G₁.dist_comm_1, key t s ht (not_le.1 hs), abs_sub_comm]
  · rw [h.distance_along_segment _ (div_nonneg (by linarith) ha.le) (div_nonneg (by linarith) ha.le), ← sub_div,
      abs_div, abs_of_pos ha, div_mul_cancel₀ _ ha.ne', abs_sub_comm s t]
    congr 1; ring

theorem box_cone_distance_formula {a b q : P} {r κ : ℝ} (h : BoxCone G (G.exists_iterate_stable_prime_subset a b r) G₁ difference_eq_sum_self_pairings)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.exists_iterate_stable_prime_subset a b s)) (-κ * G.d a b) r) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) : G₁.d (difference_eq_sum_self_pairings q s) (exists_branched_fibers_and_pullback difference_eq_sum_self_pairings a b (r * G.d a b) ((1 - r) * G.d a b) t) ^ 2 ≤
      t ^ 2 - 2 * (s * G.d q (G.exists_iterate_stable_prime_subset a b r)) * κ * t + (s * G.d q (G.exists_iterate_stable_prime_subset a b r)) ^ 2 := by
  obtain ⟨hr0, hr1⟩ := hr
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr0.le, hr1.le⟩
  have hk := tendsto_scaled_difference_of_has_deriv_at hd (t / G.d a b)
  have h_loc_22856 : G.d (G.exists_iterate_stable_prime_subset a b r) q = G.d q (G.exists_iterate_stable_prime_subset a b r) := G.dist_comm_1 ..
  have h1r : 1 - r ≠ 0 := (sub_pos.2 hr1).ne'
  unfold exists_branched_fibers_and_pullback
  split_ifs with ht
  · have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr1) hab
    refine (h.sq_pairing_difference_le b q hs (div_nonneg ht hβ.le) (hk.congr' ?_)).trans_eq ?_
    · filter_upwards [eventually_div_nat_mem_unit_interval (div_nonneg ht hβ.le)] with n ⟨hn, hm⟩
      rw [geodesic_interpolate_toward_endpoint a b q hr' hm, h_loc_22856]
      congr 4; field_simp
    · rw [dist_interpolate_right_1 G a b hr', div_mul_cancel₀ _ hβ.ne', h_loc_22856]; field_simp; ring
  · have hα : 0 < r * G.d a b := mul_pos hr0 hab
    have ht' : 0 ≤ -t / (r * G.d a b) := div_nonneg (by linarith) hα.le
    refine (h.sq_pairing_difference_le a q hs ht' (hk.congr' ?_)).trans_eq ?_
    · filter_upwards [eventually_div_nat_mem_unit_interval ht'] with n ⟨hn, hm⟩
      rw [geodesic_interpolate_toward_start a b q hr' hm, h_loc_22856]
      congr 4; field_simp; ring
    · rw [G.dist_comm_1 _ a, dist_interpolate G a b hr', div_mul_cancel₀ _ hα.ne', h_loc_22856]; field_simp; ring

theorem box_cone_angle_comparison {a b q : P} {r θ : ℝ} (h : BoxCone G (G.exists_iterate_stable_prime_subset a b r) G₁ difference_eq_sum_self_pairings)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s => G.d q (G.exists_iterate_stable_prime_subset a b s)) (-Real.cos θ * G.d a b) r) (hab : 0 < G.d a b)
    (hγ : ∀ s t, G₁.d (exists_branched_fibers_and_pullback difference_eq_sum_self_pairings a b (r * G.d a b) ((1 - r) * G.d a b) s)
      (exists_branched_fibers_and_pullback difference_eq_sum_self_pairings a b (r * G.d a b) ((1 - r) * G.d a b) t) = |s - t|) {s : ℝ} (hs : 0 ≤ s) :
    agree_on_incident_indices G₁ (exists_branched_fibers_and_pullback difference_eq_sum_self_pairings a b (r * G.d a b) ((1 - r) * G.d a b)) (difference_eq_sum_self_pairings q s)
      (s • G.d q (G.exists_iterate_stable_prime_subset a b r) • !₂[Real.cos θ, Real.sin θ]) := by
  have hX : ∀ t, dist (s • G.d q (G.exists_iterate_stable_prime_subset a b r) • !₂[Real.cos θ, Real.sin θ] : double_block_equiv) !₂[t, 0] ^ 2 =
      t ^ 2 - 2 * (s * G.d q (G.exists_iterate_stable_prime_subset a b r)) * Real.cos θ * t + (s * G.d q (G.exists_iterate_stable_prime_subset a b r)) ^ 2 :=
    fun t => by
      rw [plane_dist_sq]; simp
      linear_combination (s * G.d q (G.exists_iterate_stable_prime_subset a b r)) ^ 2 * Real.sin_sq_add_cos_sq θ
  refine agree_on_incident_of_dist G₁ hγ (fun t => (h.box_cone_distance_formula hr hab hd hs t).trans_eq (hX t).symm) 0 ?_
  rw [← pow_left_inj₀ (G₁.degree_nonneg_of_frame ..) dist_nonneg two_ne_zero, hX, exists_branched_fibers_and_pullback, if_pos le_rfl, zero_div,
    G₁.dist_comm_1, h.distance_scaled_path _ _ hs, G.dist_comm_1]
  ring

end BoxCone

theorem geodesic_distance_first_variation {Q₁ : Type} {G₁ : GeodesicTensorFunctional Q₁} {difference_eq_sum_self_pairings : P → ℝ → Q₁} {a b q : P} {r θ : ℝ}
    (h : BoxCone G (G.exists_iterate_stable_prime_subset a b r) G₁.toMonotoneTensorFunctional difference_eq_sum_self_pairings) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.exists_iterate_stable_prime_subset a b s)) (-Real.cos θ * G.d a b) r) {A B Q : double_block_equiv}
    (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.exists_iterate_stable_prime_subset a b r) • !₂[Real.cos θ, Real.sin θ]) (h_loc_3705 : 0 < Q 1) {T : ℝ}
    (hT : 1 < T) :
    ∃ f : double_block_equiv → Q₁, (∀ p ∈ {w : double_block_equiv | 0 ≤ w 1 ∧ w 1 < T * Q 1},
      ∀ p' ∈ {w : double_block_equiv | 0 ≤ w 1 ∧ w 1 < T * Q 1}, G₁.d (f p) (f p') = dist p p') ∧
        ∀ i, G₁.d (f (![A, B, Q] i)) (difference_eq_sum_self_pairings (![a, b, q] i) 1) = 0 := by
  have hr' := Set.Ioo_subset_Icc_self hr
  have hza : G.d (G.exists_iterate_stable_prime_subset a b r) a = r * G.d a b := by rw [G.dist_comm_1, dist_interpolate G a b hr']
  have hzb := dist_interpolate_right_1 G a b hr'
  have hα : 0 < r * G.d a b := mul_pos hr.1 hab
  have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr.2) hab
  have hγ := h.scale_step_pairing_estimate (a := a) (b := b) (by rw [hza, hzb]; ring) (hza ▸ hα) (hzb ▸ hβ)
  rw [hza, hzb] at hγ
  have adj_101 : 0 < T := by linarith
  obtain ⟨f, hf, hf'⟩ := exists_analytic_strip_extension G₁ hγ (q := difference_eq_sum_self_pairings q T) (Q := T • Q) (mul_pos adj_101 h_loc_3705)
    (by rw [hQ]; exact h.box_cone_angle_comparison hr hd hab hγ adj_101.le)
  have e0 : ∀ s, f !₂[s, 0] = G₁.exists_iterate_stable_prime_subset (exists_branched_fibers_and_pullback difference_eq_sum_self_pairings a b _ _ s) (difference_eq_sum_self_pairings q T) 0 := fun s => by
    simpa using hf' s 0 zero_lt_one
  have pol_110 : T⁻¹ < 1 := inv_lt_one_of_one_lt₀ hT
  refine ⟨f, hf, fun i => ?_⟩
  fin_cases i
  · show G₁.d (f A) (difference_eq_sum_self_pairings a 1) = 0
    rw [hA, e0, exists_branched_fibers_and_pullback, if_neg (not_le.2 (by linarith)), neg_neg, div_self hα.ne']
    exact dist_interpolate_zero G₁ _ _
  · show G₁.d (f B) (difference_eq_sum_self_pairings b 1) = 0
    rw [hB, e0, exists_branched_fibers_and_pullback, if_pos hβ.le, div_self hβ.ne']
    exact dist_interpolate_zero G₁ _ _
  · have e := hf' 0 T⁻¹ pol_110
    rw [smul_smul, inv_mul_cancel₀ adj_101.ne', one_smul,
      show (1 - T⁻¹) • (!₂[0, 0] : double_block_equiv) = 0 by ext j; fin_cases j <;> simp, zero_add] at e
    show G₁.d (f Q) (difference_eq_sum_self_pairings q 1) = 0
    rw [e, exists_branched_fibers_and_pullback, if_pos le_rfl, zero_div, G₁.dist_comm_1]
    refine distance_to_interpolation_eq_zero G₁ ⟨(inv_pos.2 adj_101).le, pol_110.le⟩ ?_ ?_
    · rw [h.distance_scaled_path _ _ zero_le_one, h.distance_scaled_path _ _ adj_101.le, one_mul, inv_mul_cancel_left₀ adj_101.ne']
    · rw [h.distance_along_segment _ zero_le_one adj_101.le, h.distance_scaled_path _ _ adj_101.le, abs_sub_comm,
        abs_of_pos (by linarith)]
      exact le_of_eq (by field_simp)

theorem convex_horizontal_strip (h : ℝ) : Convex ℝ {w : double_block_equiv | 0 ≤ w 1 ∧ w 1 < h} :=
  have hl : IsLinearMap ℝ fun w : double_block_equiv => w 1 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  (convex_halfSpace_ge hl 0).inter (convex_halfSpace_lt hl h)

theorem coordinate_strip_mem_nhds {h : ℝ} {c : double_block_equiv} (h0 : 0 < c 1) (h1 : c 1 < h) :
    {w : double_block_equiv | 0 ≤ w 1 ∧ w 1 < h} ∈ 𝓝 c :=
  mem_of_superset ((isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : double_block_equiv →L[ℝ] ℝ).continuous
    ).mem_nhds ⟨h0, h1⟩) fun _ hw => ⟨hw.1.le, hw.2⟩

theorem first_variation_of_distance (G : GeodesicTensorFunctional P) (a b q : P) (r θ : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hab : 0 < G.d a b) (hq : 0 < G.d q (G.exists_iterate_stable_prime_subset a b r))
    (hd : HasDerivAt (fun s => G.d q (G.exists_iterate_stable_prime_subset a b s)) (-Real.cos θ * G.d a b) r)
    (A B Q c : double_block_equiv) (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.exists_iterate_stable_prime_subset a b r) • !₂[Real.cos θ, Real.sin θ]) (hc : 0 < c 1) :
    ∃ F' : Flat, F'.finsupp_integer_weight_compatibility ∧ (∀ O, G.dist_le_of_observable_family_close O → F'.dist_le_of_observable_family_close O) ∧
      ∀ (x : IsCompatibleSplitIndex P) (N ε : ℝ) (l : x.V → Fin 3 → ℝ), x.has_real_bound N → 0 ≤ ε →
        (∀ v, (∀ i, 0 ≤ l v i) ∧ ∑ i, l v i = 1) →
        (∀ v, ∑ i, l v i * (G.d (x.y v) (![a, b, q] i) ^ 2 -
          dist (∑ j, l v j • ![A, B, Q] j) (![A, B, Q] i) ^ 2) ≤ ε ^ 2) →
        F'.val { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } ≤ G.val x + ε * N := by
  obtain ⟨Q₁, G₁, difference_eq_sum_self_pairings, orbit_height, com_102, hcone⟩ := exists_extended_bound_model G (G.exists_iterate_stable_prime_subset a b r)
  have h_loc_3705 : 0 < Q 1 := by
    rw [hQ]; simpa using mul_pos hq (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  obtain ⟨f, hf, h_le_7004⟩ := geodesic_distance_first_variation hcone hr hab hd hA hB hQ h_loc_3705
    (lt_add_of_pos_right 1 (div_pos hc h_loc_3705))
  rw [show (1 + c 1 / Q 1) * Q 1 = Q 1 + c 1 by field_simp] at hf
  have hmem : ∀ i, ![A, B, Q] i ∈ {w : double_block_equiv | 0 ≤ w 1 ∧ w 1 < Q 1 + c 1} := by
    intro i; fin_cases i <;> simp [hA, hB, hc, h_loc_3705.le] <;> linarith
  obtain ⟨F', hhom, h_loc_19431, hle⟩ := G₁.exists_tensor_preserving_bounds f _ (convex_horizontal_strip _) c
    (coordinate_strip_mem_nhds hc (by linarith)) hf
  refine ⟨F', hhom, fun O hO => h_loc_19431 O (orbit_height O hO), fun x N ε l hN hε hl h_loc_8305 => ?_⟩
  calc _ ≤ G₁.val { x with y := fun v => f (∑ j, l v j • ![A, B, Q] j) } :=
        (hle _ fun v => by
          simpa using (convex_horizontal_strip _).sum_mem (fun i _ => (hl v).1 i) (hl v).2 fun i _ => hmem i
          ).trans_eq (by simp)
    _ ≤ G₁.val { x with y := fun v => difference_eq_sum_self_pairings (x.y v) 1 } + ε * N :=
      G₁.functional_bound_of_perturbation (x := { x with y := fun v => difference_eq_sum_self_pairings (x.y v) 1 }) hN _ hε fun v => by
        refine distance_le_of_sq_le_sq _ hε ((weighted_tensor_functional_bound _ f _ (convex_horizontal_strip _) hf _ hmem _ (hl v).1 (hl v).2
          _).trans ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _)
            ((hl v).1 i)).trans (h_loc_8305 v)))
        rw [distance_eq_of_distance_zero_1 _ (h_le_7004 i)]
        exact pow_le_pow_left₀ (G₁.degree_nonneg_of_frame ..) (hcone.unit_cone_map_nonexpansive _ _) 2
    _ ≤ G.val x + ε * N := by linarith [com_102 x]

end FiniteAverage

end Ari_102
