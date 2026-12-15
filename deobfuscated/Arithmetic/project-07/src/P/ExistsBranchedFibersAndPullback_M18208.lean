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
  have hc : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) atTop atTop := tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop
  have := (h.hasFDerivAt.lim k hc).mono_left Nat.hyperfilter_le_atTop
  simpa [div_eq_inv_mul] using this

theorem geodesic_interpolate_toward_endpoint (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.exists_iterate_stable_prime_subset (G.exists_iterate_stable_prime_subset a b r) b τ) = G.d q (G.exists_iterate_stable_prime_subset a b (r + τ * (1 - r))) := by
  have h0 : 0 ≤ τ * (1 - r) := mul_nonneg hτ.1 (sub_nonneg.2 hr.2)
  have hm : r + τ * (1 - r) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by nlinarith [hr.2, hτ.2]⟩
  refine (distance_eq_of_distance_zero_1 _ (distance_to_interpolation_eq_zero G hτ (le_of_eq ?_) (le_of_eq ?_)) q).symm
  · rw [dist_geodesic G a b hr hm, dist_interpolate_right_1 G a b hr, sub_add_cancel_left, abs_neg, abs_of_nonneg h0, mul_assoc]
  · rw [dist_interpolate_right_1 G a b hm, dist_interpolate_right_1 G a b hr]; ring

theorem geodesic_interpolate_toward_start (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.exists_iterate_stable_prime_subset (G.exists_iterate_stable_prime_subset a b r) a τ) = G.d q (G.exists_iterate_stable_prime_subset a b (r - τ * r)) := by
  have h0 : 0 ≤ τ * r := mul_nonneg hτ.1 hr.1
  have hm : r - τ * r ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith [hr.1, hτ.2], by linarith [hr.2]⟩
  refine (distance_eq_of_distance_zero_1 _ (distance_to_interpolation_eq_zero G hτ (le_of_eq ?_) (le_of_eq ?_)) q).symm
  · rw [dist_geodesic G a b hr hm, G.dist_comm_1 _ a, dist_interpolate G a b hr, sub_sub_cancel, abs_of_nonneg h0, mul_assoc]
  · rw [G.dist_comm_1 _ a, G.dist_comm_1 _ a, dist_interpolate G a b hm, dist_interpolate G a b hr]; ring

noncomputable def exists_branched_fibers_and_pullback {Q : Type} (difference_eq_sum_self_pairings : P → ℝ → Q) (a b : P) (α β t : ℝ) : Q :=
  if 0 ≤ t then difference_eq_sum_self_pairings b (t / β) else difference_eq_sum_self_pairings a (-t / α)

namespace BoxCone
variable {Q : Type} {G₁ : MonotoneTensorFunctional Q} {difference_eq_sum_self_pairings : P → ℝ → Q}

theorem scale_step_pairing_estimate {z a b : P} (h : BoxCone G z G₁ difference_eq_sum_self_pairings) (hab : G.d a b = G.d z a + G.d z b) (ha : 0 < G.d z a)
    (hb : 0 < G.d z b) (s t : ℝ) :
    G₁.d (exists_branched_fibers_and_pullback difference_eq_sum_self_pairings a b (G.d z a) (G.d z b) s) (exists_branched_fibers_and_pullback difference_eq_sum_self_pairings a b (G.d z a) (G.d z b) t) = |s - t| := by
  have adj_100 : ∀ s t : ℝ, 0 ≤ s → t < 0 → G₁.d (difference_eq_sum_self_pairings a (-t / G.d z a)) (difference_eq_sum_self_pairings b (s / G.d z b)) = s - t := fun s t hs ht => by
    rw [h.cone_distance_additive_formula hab (div_nonneg (by linarith) ha.le) (div_nonneg hs hb.le), div_mul_cancel₀ _ ha.ne',
      div_mul_cancel₀ _ hb.ne']
    ring
  unfold exists_branched_fibers_and_pullback
  split_ifs with hs ht ht
  · rw [h.distance_along_segment b (div_nonneg hs hb.le) (div_nonneg ht hb.le), ← sub_div, abs_div, abs_of_pos hb,
      div_mul_cancel₀ _ hb.ne']
  · rw [G₁.dist_comm_1, adj_100 s t hs (not_le.1 ht), abs_of_nonneg (by linarith)]
  · rw [adj_100 t s ht (not_le.1 hs), abs_sub_comm, abs_of_nonneg (by linarith)]
  · rw [h.distance_along_segment a (div_nonneg (by linarith) ha.le) (div_nonneg (by linarith) ha.le), ← sub_div, abs_div,
      abs_of_pos ha, div_mul_cancel₀ _ ha.ne', neg_sub_neg, abs_sub_comm]

theorem box_cone_distance_formula {a b q : P} {r κ : ℝ} (h : BoxCone G (G.exists_iterate_stable_prime_subset a b r) G₁ difference_eq_sum_self_pairings) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hab : 0 < G.d a b) (hd : HasDerivAt (fun s => G.d q (G.exists_iterate_stable_prime_subset a b s)) (-κ * G.d a b) r) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) : G₁.d (difference_eq_sum_self_pairings q s) (exists_branched_fibers_and_pullback difference_eq_sum_self_pairings a b (r * G.d a b) ((1 - r) * G.d a b) t) ^ 2 ≤
      t ^ 2 - 2 * (s * G.d q (G.exists_iterate_stable_prime_subset a b r)) * κ * t + (s * G.d q (G.exists_iterate_stable_prime_subset a b r)) ^ 2 := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have h0 := hr.1
  have h1 := sub_pos.2 hr.2
  unfold exists_branched_fibers_and_pullback
  split_ifs with ht
  · have hτ : 0 ≤ t / ((1 - r) * G.d a b) := by positivity
    refine (h.sq_pairing_difference_le b q hs hτ ((tendsto_scaled_difference_of_has_deriv_at        hd (t / G.d a b)).congr' ?_)).trans_eq ?_
    · filter_upwards [eventually_div_nat_mem_unit_interval hτ] with n         ⟨hn, hn'⟩
      rw [geodesic_interpolate_toward_endpoint a b q hr' hn', G.dist_comm_1       _ q]
      congr 4
      field_simp
    · rw [dist_interpolate_right_1 G a b hr', G.dist_comm_1 _ q]
      field_simp
      ring
  · have hτ : 0 ≤ -t / (r * G.d a b) := div_nonneg (by linarith) (by positivity)
    refine (h.sq_pairing_difference_le a q hs hτ ((tendsto_scaled_difference_of_has_deriv_at hd (t / G.d a b)).congr' ?_)).trans_eq ?_
    · filter_upwards [eventually_div_nat_mem_unit_interval hτ] with n ⟨hn, hn'⟩
      rw [geodesic_interpolate_toward_start a b q hr' hn', G.dist_comm_1 _ q]
      congr 4
      field_simp
      ring
    · rw [G.dist_comm_1 _ a, dist_interpolate G a b hr', G.dist_comm_1 _ q]
      field_simp
      ring

theorem box_cone_angle_comparison {a b q : P} {r θ : ℝ} (h : BoxCone G (G.exists_iterate_stable_prime_subset a b r) G₁ difference_eq_sum_self_pairings) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s => G.d q (G.exists_iterate_stable_prime_subset a b s)) (-Real.cos θ * G.d a b) r) (hab : 0 < G.d a b)
    (hγ : ∀ s t, G₁.d (exists_branched_fibers_and_pullback difference_eq_sum_self_pairings a b (r * G.d a b) ((1 - r) * G.d a b) s)
      (exists_branched_fibers_and_pullback difference_eq_sum_self_pairings a b (r * G.d a b) ((1 - r) * G.d a b) t) = |s - t|) {s : ℝ} (hs : 0 ≤ s) :
    agree_on_incident_indices G₁ (exists_branched_fibers_and_pullback difference_eq_sum_self_pairings a b (r * G.d a b) ((1 - r) * G.d a b)) (difference_eq_sum_self_pairings q s)
      (s • G.d q (G.exists_iterate_stable_prime_subset a b r) • !₂[Real.cos θ, Real.sin θ]) := by
  have hdist : ∀ t : ℝ, dist (s • G.d q (G.exists_iterate_stable_prime_subset a b r) • !₂[Real.cos θ, Real.sin θ] : double_block_equiv) !₂[t, 0] ^ 2 =
      t ^ 2 - 2 * (s * G.d q (G.exists_iterate_stable_prime_subset a b r)) * Real.cos θ * t + (s * G.d q (G.exists_iterate_stable_prime_subset a b r)) ^ 2 := fun t => by
    simp only [plane_dist_sq, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (s * G.d q (G.exists_iterate_stable_prime_subset a b r)) ^ 2 * Real.sin_sq_add_cos_sq θ
  refine agree_on_incident_of_dist G₁ hγ (fun t => (h.box_cone_distance_formula hr hab hd hs t).trans_eq (hdist t).symm) 0 ?_
  refine (pow_left_inj₀ (G₁.degree_nonneg_of_frame ..) dist_nonneg two_ne_zero).1 ?_
  rw [hdist, exists_branched_fibers_and_pullback, ite_eq_left le_rfl, zero_div, G₁.dist_comm_1, h.distance_scaled_path b q hs, G.dist_comm_1 _ q]
  ring

end BoxCone

theorem geodesic_distance_first_variation {Q₁ : Type} {G₁ : GeodesicTensorFunctional Q₁} {difference_eq_sum_self_pairings : P → ℝ → Q₁} {a b q : P} {r θ : ℝ}
    (h : BoxCone G (G.exists_iterate_stable_prime_subset a b r) G₁.toMonotoneTensorFunctional difference_eq_sum_self_pairings) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.exists_iterate_stable_prime_subset a b s)) (-Real.cos θ * G.d a b) r) {A B Q : double_block_equiv}
    (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.exists_iterate_stable_prime_subset a b r) • !₂[Real.cos θ, Real.sin θ]) (h_loc_3705 : 0 < Q 1) {T : ℝ} (hT : 1 < T) :
    ∃ f : double_block_equiv → Q₁, (∀ p ∈ {w : double_block_equiv | 0 ≤ w 1 ∧ w 1 < T * Q 1}, ∀ p' ∈ {w : double_block_equiv | 0 ≤ w 1 ∧ w 1 < T * Q 1},
      G₁.d (f p) (f p') = dist p p') ∧ ∀ i, G₁.d (f (![A, B, Q] i)) (difference_eq_sum_self_pairings (![a, b, q] i) 1) = 0 := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have adj_101 : 0 < T := one_pos.trans hT
  have hα : 0 < r * G.d a b := mul_pos hr.1 hab
  have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr.2) hab
  have ha : G.d (G.exists_iterate_stable_prime_subset a b r) a = r * G.d a b := by rw [G.dist_comm_1, dist_interpolate G a b hr']
  have hb := dist_interpolate_right_1 G a b hr'
  have hγ := h.scale_step_pairing_estimate (a := a) (b := b) (by rw [ha, hb]; ring) (ha ▸ hα) (hb ▸ hβ)
  rw [ha, hb] at hγ
  have h_loc_5010 := h.box_cone_angle_comparison hr hd hab hγ adj_101.le
  rw [← hQ] at h_loc_5010
  obtain ⟨f, hf, h_loc_17783⟩ := exists_analytic_strip_extension G₁ hγ (Q := T • Q) (mul_pos adj_101 h_loc_3705) h_loc_5010
  have h_loc_21657 : ∀ s, G₁.d (f !₂[s, 0]) (exists_branched_fibers_and_pullback difference_eq_sum_self_pairings a b (r * G.d a b) ((1 - r) * G.d a b) s) = 0 := fun s => by
    have := h_loc_17783 s 0 one_pos
    rw [sub_zero, one_smul, zero_smul, add_zero] at this
    rw [this, dist_interpolate_zero]
  refine ⟨f, hf, fun i => ?_⟩
  fin_cases i
  · have := h_loc_21657 (-(r * G.d a b))
    rwa [exists_branched_fibers_and_pullback, ite_eq_right (by linarith), neg_neg, div_self hα.ne', ← hA] at this
  · have := h_loc_21657 ((1 - r) * G.d a b)
    rwa [exists_branched_fibers_and_pullback, ite_eq_left hβ.le, div_self hβ.ne', ← hB] at this
  · have hl : T⁻¹ < 1 := inv_lt_one_of_one_lt₀ hT
    have hf := h_loc_17783 0 T⁻¹ hl
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ((1 - T⁻¹) • !₂[0, 0] + T⁻¹ • T • Q : double_block_equiv) = Q := by
      ext i; fin_cases i <;> simp [adj_101.ne']
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings, exists_branched_fibers_and_pullback, ite_eq_left le_rfl, zero_div] at hf
    show G₁.d (f Q) (difference_eq_sum_self_pairings q 1) = 0
    rw [hf, G₁.dist_comm_1]
    refine distance_to_interpolation_eq_zero G₁ ⟨inv_nonneg.2 adj_101.le, hl.le⟩ (le_of_eq ?_) (le_of_eq ?_)
    · rw [h.distance_scaled_path b q zero_le_one, h.distance_scaled_path b q adj_101.le]
      field_simp
    · rw [h.distance_along_segment q zero_le_one adj_101.le, h.distance_scaled_path b q adj_101.le, abs_of_nonpos (by linarith)]
      field_simp
      ring

theorem convex_horizontal_strip (h : ℝ) : Convex ℝ {w : double_block_equiv | 0 ≤ w 1 ∧ w 1 < h} :=
  (convex_Ico (0 : ℝ) h).is_linear_preimage (f := fun w : double_block_equiv => w 1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem coordinate_strip_mem_nhds {h : ℝ} {c : double_block_equiv} (h0 : 0 < c 1) (h1 : c 1 < h) : {w : double_block_equiv | 0 ≤ w 1 ∧ w 1 < h} ∈ 𝓝 c :=
  (by fun_prop : Continuous fun w : double_block_equiv => w 1).continuousAt.preimage_mem_nhds (Ico_mem_nhds h0 h1)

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
  have h_loc_3705 : 0 < Q 1 := by simpa [hQ] using mul_pos hq (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hT : 1 < 1 + c 1 / Q 1 := lt_add_of_pos_right _ (div_pos hc h_loc_3705)
  have h_le_2133 : (1 + c 1 / Q 1) * Q 1 = Q 1 + c 1 := by field_simp
  obtain ⟨f, hf, h_loc_2140⟩ := geodesic_distance_first_variation hcone hr hab hd hA hB hQ h_loc_3705 hT
  rw [h_le_2133] at hf
  have hH := convex_horizontal_strip (Q 1 + c 1)
  have hmem : ∀ i, ![A, B, Q] i ∈ {w : double_block_equiv | 0 ≤ w 1 ∧ w 1 < Q 1 + c 1} := fun i => by
    fin_cases i
    · simpa [hA] using add_pos h_loc_3705 hc
    · simpa [hB] using add_pos h_loc_3705 hc
    · simpa [h_loc_3705.le] using hc
  obtain ⟨F', hhom, h_loc_19431, hle⟩ := G₁.exists_tensor_preserving_bounds f _ hH c (coordinate_strip_mem_nhds hc (lt_add_of_pos_left _ h_loc_3705)) hf
  refine ⟨F', hhom, fun O hO => h_loc_19431 O (orbit_height O hO), fun x N ε l hN hε hl h_loc_8305 => ?_⟩
  have homogeneous_component_mem_move : ∀ v, G₁.d (difference_eq_sum_self_pairings (x.y v) 1) (f (∑ j, l v j • ![A, B, Q] j)) ≤ ε := fun v => by
    refine distance_le_of_sq_le_sq _ hε ((weighted_tensor_functional_bound _ f _ hH hf _ hmem _ (hl v).1 (hl v).2 _).trans (le_trans ?_ (h_loc_8305 v)))
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) ((hl v).1 i)
    rw [distance_eq_of_distance_zero_1 _ (h_loc_2140 i)]
    exact pow_le_pow_left₀ (G₁.degree_nonneg_of_frame ..) (hcone.unit_cone_map_nonexpansive _ _) 2
  have h1 := hle { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } fun v => by
    rw [add_sub_cancel]
    exact hH.sum_mem (fun i _ => (hl v).1 i) (hl v).2 fun i _ => hmem i
  have h2 := G₁.functional_bound_of_perturbation (x := { x with y := fun v => difference_eq_sum_self_pairings (x.y v) 1 }) hN _ hε homogeneous_component_mem_move
  simp only [add_sub_cancel] at h1
  exact h1.trans (h2.trans (add_le_add_left (com_102 x) _))

end FiniteAverage

end Ari_102
