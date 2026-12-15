module

public import P.DistGeodesic_M83999

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace FiniteAverage
variable {P : Type} (G : GeodesicTensorFunctional P) (z : P)

abbrev Germ : Type := {p : ℕ → P // ∃ b, ∀ n : ℕ, n * G.d z (p n) ≤ b}

noncomputable def real_scale (r : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one r

theorem clamped_angles_mem_box (r : ℝ) : real_scale r ∈ Set.Icc (0 : ℝ) 1 :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one r).2

theorem real_scale_of_mem_unit_interval {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : real_scale r = r :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hr)

theorem scaled_distance_interpolation_bounded (p q : Germ G z) (r : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.exists_iterate_stable_prime_subset (p.1 n) (q.1 n) (real_scale r)) ≤ b := by
  obtain ⟨b, hb⟩ := p.2
  obtain ⟨b', hb'⟩ := q.2
  have hc := clamped_angles_mem_box r
  refine ⟨b + b', fun n => ?_⟩
  have h := distance_convex_along_segment G.toMonotoneTensorFunctional hc (G.dist_interpolate_2 (p.1 n) (q.1 n) _ hc).1
    (G.dist_interpolate_2 _ _ _ hc).2 z
  rw [G.dist_comm_1 (p.1 n), G.dist_comm_1 (q.1 n), G.dist_comm_1] at h
  have h0 := hb 0
  have h_loc_23187 := hb' 0
  simp only [Nat.cast_zero, zero_mul] at h0 h_loc_23187
  nlinarith [mul_le_mul_of_nonneg_left h n.cast_nonneg, hb n, hb' n, hc.1, hc.2,
    mul_nonneg (sub_nonneg.2 hc.2) (sub_nonneg.2 (hb n)), mul_nonneg hc.1 (sub_nonneg.2 (hb' n))]

noncomputable def interpolate_germs (p q : Germ G z) (r : ℝ) : Germ G z :=
  ⟨fun n => G.exists_iterate_stable_prime_subset (p.1 n) (q.1 n) (real_scale r), scaled_distance_interpolation_bounded G z p q r⟩

theorem scaled_distance_ray_bounded (p : P) (t : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.exists_iterate_stable_prime_subset z p (real_scale (t / n))) ≤ b := by
  refine ⟨|t| * G.d z p, fun n => ?_⟩
  rw [dist_interpolate G _ _ (clamped_angles_mem_box _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (G.degree_nonneg_of_frame _ _)
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc (n : ℝ) * real_scale (t / n) ≤ n * |t / n| := mul_le_mul_of_nonneg_left (by
        rw [real_scale, Set.coe_projIcc]
        exact max_le (abs_nonneg _) ((min_le_right _ _).trans (le_abs_self _))) n.cast_nonneg
    _ = |t| := by rw [abs_div, Nat.abs_cast]; field_simp

noncomputable def difference_eq_sum_self_pairings (p : P) (t : ℝ) : Germ G z :=
  ⟨fun n => G.exists_iterate_stable_prime_subset z p (real_scale (t / n)), scaled_distance_ray_bounded G z p t⟩

def exp_bound_of_based_comparison (n : ℕ) : MonotoneTensorFunctional (Germ G z) :=
  (G.exi_108 fun p : Germ G z => p.1 n).eval_weighted_homogeneous_scale n (Nat.cast_nonneg n)

theorem scaled_germ_distance (n : ℕ) (p q : Germ G z) : (exp_bound_of_based_comparison G z n).d p q = n * G.d (p.1 n) (q.1 n) := by
  simp [exp_bound_of_based_comparison]

theorem eventually_div_nat_mem_unit_interval {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in hyperfilter ℕ, (n : ℝ) ≠ 0 ∧ t / n ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop ⌈t⌉₊),
    Nat.hyperfilter_le_atTop (eventually_ne_atTop 0)] with n hn h0
  exact ⟨Nat.cast_ne_zero.2 h0, div_nonneg ht n.cast_nonneg,
    div_le_one_of_le₀ (Nat.ceil_le.1 hn) n.cast_nonneg⟩

def BoxCone {Q : Type} (G₁ : MonotoneTensorFunctional Q) (difference_eq_sum_self_pairings : P → ℝ → Q) : Prop :=
  ∀ p p' s t, 0 ≤ s → 0 ≤ t →
    Tendsto (fun n : ℕ => n * G.d (G.exists_iterate_stable_prime_subset z p (s / n)) (G.exists_iterate_stable_prime_subset z p' (t / n)))
    (hyperfilter ℕ) (𝓝 (G₁.d (difference_eq_sum_self_pairings p s) (difference_eq_sum_self_pairings p' t)))

theorem exists_extended_bound_model : ∃ (Q : Type) (G₁ : GeodesicTensorFunctional Q) (difference_eq_sum_self_pairings : P → ℝ → Q), (∀ O, G.dist_le_of_observable_family_close O → G₁.dist_le_of_observable_family_close O) ∧
    (∀ x : IsCompatibleSplitIndex P, G₁.val { x with y := fun v => difference_eq_sum_self_pairings (x.y v) 1 } ≤ G.val x) ∧
      BoxCone G z G₁.toMonotoneTensorFunctional difference_eq_sum_self_pairings := by
  obtain ⟨F, hF, orbit_height⟩ := MonotoneTensorFunctional.exists_pointwise_approximation (hyperfilter ℕ) (exp_bound_of_based_comparison G z) fun p q => by
    obtain ⟨b, hb⟩ := p.2
    obtain ⟨b', hb'⟩ := q.2
    refine ⟨b + b', .of_forall fun n => ?_⟩
    have h := G.dist_triangle_1 (p.1 n) z (q.1 n)
    rw [G.dist_comm_1 (p.1 n) z] at h
    rw [scaled_germ_distance]
    linarith [mul_le_mul_of_nonneg_left h n.cast_nonneg, hb n, hb' n]
  have hd := MonotoneTensorFunctional.tendsto_distance_of_pointwise hF
  refine ⟨Germ G z, ⟨F, interpolate_germs G z, fun p q r hr => ⟨tendsto_nhds_unique (hd _ _)
      (((hd p q).const_mul r).congr fun n => ?_), tendsto_nhds_unique (hd _ _)
      (((hd p q).const_mul (1 - r)).congr fun n => ?_)⟩⟩, difference_eq_sum_self_pairings G z,
    fun O hO => orbit_height O (.of_forall fun n => MonotoneTensorFunctional.dist_le_of_observable_family_close.eval_weighted_homogeneous_scale (hO.exi_108 _) _ _), fun x => ?_,
    fun p p' s t hs ht => (hd _ _).congr' ?_⟩
  · simp only [scaled_germ_distance, interpolate_germs, real_scale_of_mem_unit_interval hr, (G.dist_interpolate_2 _ _ r hr).1]; ring
  · simp only [scaled_germ_distance, interpolate_germs, real_scale_of_mem_unit_interval hr, (G.dist_interpolate_2 _ _ r hr).2]; ring
  · refine le_of_tendsto (hF _) ?_
    filter_upwards [eventually_div_nat_mem_unit_interval zero_le_one] with n ⟨hn, h1⟩
    have := G.hol_100 x.T (fun _ => z) x.y (fun v => G.exists_iterate_stable_prime_subset z (x.y v) (1 / n)) h1
      fun v => G.dist_interpolate_2 _ _ _ h1
    rw [G.number_field_polynomial_of_local_data x.T (fun _ => z) fun _ _ => rfl, mul_zero, zero_add] at this
    show (n : ℝ) * G.val (is_term_eval_section x.T fun v => G.exists_iterate_stable_prime_subset z (x.y v) (real_scale (1 / n))) ≤ _
    rw [real_scale_of_mem_unit_interval h1]
    refine (mul_le_mul_of_nonneg_left this n.cast_nonneg).trans_eq ?_
    rw [← mul_assoc, mul_one_div_cancel hn, one_mul]
  · filter_upwards [eventually_div_nat_mem_unit_interval hs, eventually_div_nat_mem_unit_interval ht] with n hs' ht'
    rw [scaled_germ_distance]
    show (n : ℝ) * G.d (G.exists_iterate_stable_prime_subset z p (real_scale (s / n))) (G.exists_iterate_stable_prime_subset z p' (real_scale (t / n))) = _
    rw [real_scale_of_mem_unit_interval hs'.2, real_scale_of_mem_unit_interval ht'.2]

namespace BoxCone
variable {G z} {Q : Type} {G₁ : MonotoneTensorFunctional Q} {difference_eq_sum_self_pairings : P → ℝ → Q} (h : BoxCone G z G₁ difference_eq_sum_self_pairings)
include h

theorem distance_along_segment (p : P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    G₁.d (difference_eq_sum_self_pairings p s) (difference_eq_sum_self_pairings p t) = |s - t| * G.d z p :=
  tendsto_nhds_unique (h p p s t hs ht) (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_div_nat_mem_unit_interval hs, eventually_div_nat_mem_unit_interval ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
    rw [dist_geodesic G _ _ hs' ht', ← sub_div, abs_div, Nat.abs_cast]
    field_simp))

theorem distance_scaled_path (p p' : P) {t : ℝ} (ht : 0 ≤ t) : G₁.d (difference_eq_sum_self_pairings p 0) (difference_eq_sum_self_pairings p' t) = t * G.d z p' :=
  tendsto_nhds_unique (h p p' 0 t le_rfl ht) (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_div_nat_mem_unit_interval ht] with n ⟨hn, ht'⟩
    rw [zero_div, distance_eq_of_distance_zero _ (dist_interpolate_zero G z p), dist_interpolate G _ _ ht']
    field_simp))

theorem unit_cone_map_nonexpansive (p p' : P) : G₁.d (difference_eq_sum_self_pairings p 1) (difference_eq_sum_self_pairings p' 1) ≤ G.d p p' :=
  le_of_tendsto (h p p' 1 1 zero_le_one zero_le_one) (by
    filter_upwards [eventually_div_nat_mem_unit_interval zero_le_one] with n ⟨hn, h1⟩
    exact (mul_le_mul_of_nonneg_left (interpolation_distance_le_mul G z p p' h1) n.cast_nonneg).trans_eq
      (by field_simp))

theorem cone_distance_additive_formula {a b : P} (hab : G.d a b = G.d z a + G.d z b) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : G₁.d (difference_eq_sum_self_pairings a s) (difference_eq_sum_self_pairings b t) = s * G.d z a + t * G.d z b :=
  tendsto_nhds_unique (h a b s t hs ht) (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_div_nat_mem_unit_interval hs, eventually_div_nat_mem_unit_interval ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
    have h1 := G.dist_triangle_1 (G.exists_iterate_stable_prime_subset z a (s / n)) z (G.exists_iterate_stable_prime_subset z b (t / n))
    have h2 := G.dist_triangle_1 a (G.exists_iterate_stable_prime_subset z a (s / n)) b
    have h3 := G.dist_triangle_1 (G.exists_iterate_stable_prime_subset z a (s / n)) (G.exists_iterate_stable_prime_subset z b (t / n)) b
    rw [G.dist_comm_1 _ z, dist_interpolate G _ _ hs', dist_interpolate G _ _ ht'] at h1
    rw [hab, G.dist_comm_1 a, dist_interpolate_right_1 G _ _ hs'] at h2
    rw [dist_interpolate_right_1 G _ _ ht'] at h3
    rw [le_antisymm h1 (by linarith)]
    field_simp))

theorem sq_pairing_difference_le (p q : P) {s t e : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : Tendsto (fun n : ℕ => n * (G.d q (G.exists_iterate_stable_prime_subset z p (t / n)) - G.d z q)) (hyperfilter ℕ) (𝓝 e)) :
    G₁.d (difference_eq_sum_self_pairings q s) (difference_eq_sum_self_pairings p t) ^ 2 ≤
      (t * G.d z p) ^ 2 + 2 * (s * G.d z q) * e + (s * G.d z q) ^ 2 := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have hr := ((((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := s)).mul hi))
    |>.mul_const ((t * G.d z p) ^ 2)).add
      ((((he.pow 2).mul hi).add (he.const_mul (2 * G.d z q))).const_mul s)).add_const
    ((s * G.d z q) ^ 2)
  refine (le_of_tendsto_of_tendsto ((h q p s t hs ht).pow 2) hr ?_).trans_eq (by ring)
  filter_upwards [eventually_div_nat_mem_unit_interval hs, eventually_div_nat_mem_unit_interval ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
  have cn := dist_sq_le_of_geodesic_interpolation G z q hs' (G.exists_iterate_stable_prime_subset z p (t / n))
  rw [dist_interpolate G _ _ ht'] at cn
  calc _ = (n : ℝ) ^ 2 * G.d (G.exists_iterate_stable_prime_subset z q (s / n)) (G.exists_iterate_stable_prime_subset z p (t / n)) ^ 2 := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left cn (sq_nonneg _)
    _ = _ := by field_simp; ring

end BoxCone

end FiniteAverage

end Ari_102
