module

public import P.DistGeodesic_M83999

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace FiniteAverage
variable {P : Type} (G : GeodesicTensorFunctional P) (z : P)

abbrev Germ : Type := {p : ℕ → P // ∃ b, ∀ n : ℕ, n * G.d z (p n) ≤ b}

noncomputable def real_scale (r : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one r

theorem clamped_angles_mem_box (r : ℝ) : real_scale r ∈ Set.Icc (0 : ℝ) 1 := (Set.projIcc (0 : ℝ) 1 zero_le_one r).2

theorem real_scale_of_mem_unit_interval {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : real_scale r = r := by
  rw [real_scale, Set.projIcc_of_mem _ hr]

theorem real_scale_le_abs (r : ℝ) : real_scale r ≤ |r| := by
  rw [real_scale, Set.coe_projIcc]
  exact max_le (abs_nonneg r) ((min_le_right ..).trans (le_abs_self r))

theorem scaled_distance_interpolation_bounded (p q : Germ G z) (r : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.exists_iterate_stable_prime_subset (p.1 n) (q.1 n) (real_scale r)) ≤ b := by
  obtain ⟨b, hb⟩ := p.2
  obtain ⟨b', hb'⟩ := q.2
  have hr := clamped_angles_mem_box r
  refine ⟨(1 - real_scale r) * b + real_scale r * b', fun n => ?_⟩
  have h := distance_convex_along_segment _ hr (dist_interpolate G (p.1 n) (q.1 n) hr) (dist_interpolate_right_1 G _ _ hr) z
  rw [G.dist_comm_1 _ z, G.dist_comm_1 _ z, G.dist_comm_1 _ z] at h
  have h1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  have h2 := mul_le_mul_of_nonneg_left (hb n) (sub_nonneg.2 hr.2)
  have h3 := mul_le_mul_of_nonneg_left (hb' n) hr.1
  linarith

noncomputable def interpolate_germs (p q : Germ G z) (r : ℝ) : Germ G z :=
  ⟨fun n => G.exists_iterate_stable_prime_subset (p.1 n) (q.1 n) (real_scale r), scaled_distance_interpolation_bounded G z p q r⟩

theorem scaled_distance_ray_bounded (p : P) (t : ℝ) : ∃ b, ∀ n : ℕ, n * G.d z (G.exists_iterate_stable_prime_subset z p (real_scale (t / n))) ≤ b := by
  refine ⟨|t| * G.d z p, fun n => ?_⟩
  rw [dist_interpolate G z p (clamped_angles_mem_box _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (G.degree_nonneg_of_frame ..)
  refine (mul_le_mul_of_nonneg_left (real_scale_le_abs _) (Nat.cast_nonneg n)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [abs_div, Nat.abs_cast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')]

noncomputable def difference_eq_sum_self_pairings (p : P) (t : ℝ) : Germ G z := ⟨fun n => G.exists_iterate_stable_prime_subset z p (real_scale (t / n)), scaled_distance_ray_bounded G z p t⟩

def exp_bound_of_based_comparison (n : ℕ) : MonotoneTensorFunctional (Germ G z) := (G.exi_108 fun p : Germ G z => p.1 n).eval_weighted_homogeneous_scale n (Nat.cast_nonneg n)

theorem scaled_germ_distance (n : ℕ) (p q : Germ G z) : (exp_bound_of_based_comparison G z n).d p q = n * G.d (p.1 n) (q.1 n) := by
  rw [exp_bound_of_based_comparison, MonotoneTensorFunctional.scaled_distance_eq, MonotoneTensorFunctional.pullback_distance]

theorem eventually_div_nat_mem_unit_interval {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in hyperfilter ℕ, (n : ℝ) ≠ 0 ∧ t / n ∈ Set.Icc (0 : ℝ) 1 := by
  refine Nat.hyperfilter_le_atTop ?_
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ).eventually_gt_atTop t] with n hn
  have h0 : (0 : ℝ) < n := ht.trans_lt hn
  exact ⟨h0.ne', div_nonneg ht h0.le, (div_le_one h0).2 hn.le⟩

def BoxCone {Q : Type} (G₁ : MonotoneTensorFunctional Q) (difference_eq_sum_self_pairings : P → ℝ → Q) : Prop :=
  ∀ p p' s t, 0 ≤ s → 0 ≤ t → Tendsto (fun n : ℕ => n * G.d (G.exists_iterate_stable_prime_subset z p (s / n)) (G.exists_iterate_stable_prime_subset z p' (t / n)))
    (hyperfilter ℕ) (𝓝 (G₁.d (difference_eq_sum_self_pairings p s) (difference_eq_sum_self_pairings p' t)))

theorem exists_extended_bound_model : ∃ (Q : Type) (G₁ : GeodesicTensorFunctional Q) (difference_eq_sum_self_pairings : P → ℝ → Q), (∀ O, G.dist_le_of_observable_family_close O → G₁.dist_le_of_observable_family_close O) ∧
    (∀ x : IsCompatibleSplitIndex P, G₁.val { x with y := fun v => difference_eq_sum_self_pairings (x.y v) 1 } ≤ G.val x) ∧ BoxCone G z G₁.toMonotoneTensorFunctional difference_eq_sum_self_pairings := by
  obtain ⟨F, hF, orbit_height⟩ := MonotoneTensorFunctional.exists_pointwise_approximation (hyperfilter ℕ) (exp_bound_of_based_comparison G z) fun p q => by
    obtain ⟨b, hb⟩ := p.2
    obtain ⟨b', hb'⟩ := q.2
    refine ⟨b + b', Eventually.of_forall fun n => ?_⟩
    have t := mul_le_mul_of_nonneg_left (G.dist_triangle_1 (p.1 n) z (q.1 n)) (Nat.cast_nonneg (α := ℝ) n)
    rw [G.dist_comm_1 (p.1 n) z] at t
    rw [scaled_germ_distance]
    linarith [hb n, hb' n]
  have hd := MonotoneTensorFunctional.tendsto_distance_of_pointwise hF
  have h_loc_17783 : ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1, F.d p (interpolate_germs G z p q r) = r * F.d p q ∧
      F.d (interpolate_germs G z p q r) q = (1 - r) * F.d p q := fun p q r hr => by
    refine ⟨tendsto_nhds_unique (hd _ _) (((hd p q).const_mul r).congr fun n => ?_),
      tendsto_nhds_unique (hd _ _) (((hd p q).const_mul (1 - r)).congr fun n => ?_)⟩
    · simp only [scaled_germ_distance, interpolate_germs, real_scale_of_mem_unit_interval hr, dist_interpolate G _ _ hr]; ring
    · simp only [scaled_germ_distance, interpolate_germs, real_scale_of_mem_unit_interval hr, dist_interpolate_right_1 G _ _ hr]; ring
  refine ⟨Germ G z, ⟨F, interpolate_germs G z, h_loc_17783⟩, difference_eq_sum_self_pairings G z, fun O hO => ?_, fun x => ?_, fun p p' s t hs ht => ?_⟩
  · exact orbit_height O (Eventually.of_forall fun n => MonotoneTensorFunctional.dist_le_of_observable_family_close.eval_weighted_homogeneous_scale (MonotoneTensorFunctional.dist_le_of_observable_family_close.exi_108 hO _) _ _)
  · refine le_of_tendsto (hF _) ?_
    filter_upwards [eventually_div_nat_mem_unit_interval zero_le_one] with n ⟨hn, hr⟩
    have h := G.hol_100 x.T (fun _ => z) x.y (fun v => G.exists_iterate_stable_prime_subset z (x.y v) (1 / n)) hr fun v => G.dist_interpolate_2 _ _ _ hr
    rw [G.number_field_polynomial_of_local_data x.T (fun _ => z) fun _ _ => rfl, mul_zero, zero_add] at h
    have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
    rw [← mul_assoc, mul_one_div_cancel hn, one_mul] at h'
    refine le_of_eq_of_le ?_ h'
    show n * G.val (is_term_eval_section x.T fun v => G.exists_iterate_stable_prime_subset z (x.y v) (real_scale (1 / n))) = _
    rw [real_scale_of_mem_unit_interval hr]
  · refine (hd (difference_eq_sum_self_pairings G z p s) (difference_eq_sum_self_pairings G z p' t)).congr' ?_
    filter_upwards [eventually_div_nat_mem_unit_interval hs, eventually_div_nat_mem_unit_interval ht] with n hs' ht'
    simp only [scaled_germ_distance, difference_eq_sum_self_pairings, real_scale_of_mem_unit_interval hs'.2, real_scale_of_mem_unit_interval ht'.2]

namespace BoxCone
variable {G z} {Q : Type} {G₁ : MonotoneTensorFunctional Q} {difference_eq_sum_self_pairings : P → ℝ → Q} (h : BoxCone G z G₁ difference_eq_sum_self_pairings)
include h

theorem distance_along_segment (p : P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : G₁.d (difference_eq_sum_self_pairings p s) (difference_eq_sum_self_pairings p t) = |s - t| * G.d z p := by
  refine tendsto_nhds_unique (h p p s t hs ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_div_nat_mem_unit_interval hs, eventually_div_nat_mem_unit_interval ht] with n hs' ht'
  rw [dist_geodesic G z p hs'.2 ht'.2, ← sub_div, abs_div, Nat.abs_cast]
  field_simp [hs'.1]

theorem distance_scaled_path (p p' : P) {t : ℝ} (ht : 0 ≤ t) : G₁.d (difference_eq_sum_self_pairings p 0) (difference_eq_sum_self_pairings p' t) = t * G.d z p' := by
  refine tendsto_nhds_unique (h p p' 0 t le_rfl ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_div_nat_mem_unit_interval ht] with n ht'
  rw [zero_div, distance_eq_of_distance_zero _ (dist_interpolate_zero G z p), dist_interpolate G z p' ht'.2]
  field_simp [ht'.1]

theorem unit_cone_map_nonexpansive (p p' : P) : G₁.d (difference_eq_sum_self_pairings p 1) (difference_eq_sum_self_pairings p' 1) ≤ G.d p p' := by
  refine le_of_tendsto (h p p' 1 1 zero_le_one zero_le_one) ?_
  filter_upwards [eventually_div_nat_mem_unit_interval zero_le_one] with n ⟨hn, hr⟩
  refine (mul_le_mul_of_nonneg_left (interpolation_distance_le_mul G z p p' hr) (Nat.cast_nonneg n)).trans_eq ?_
  field_simp

theorem cone_distance_additive_formula {a b : P} (hab : G.d a b = G.d z a + G.d z b) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    G₁.d (difference_eq_sum_self_pairings a s) (difference_eq_sum_self_pairings b t) = s * G.d z a + t * G.d z b := by
  refine tendsto_nhds_unique (h a b s t hs ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_div_nat_mem_unit_interval hs, eventually_div_nat_mem_unit_interval ht] with n hs' ht'
  have t1 := G.dist_triangle_1 (G.exists_iterate_stable_prime_subset z a (s / n)) z (G.exists_iterate_stable_prime_subset z b (t / n))
  have t2 := G.dist_triangle_1 a (G.exists_iterate_stable_prime_subset z a (s / n)) b
  have matrix_submodule_bound_combined := G.dist_triangle_1 (G.exists_iterate_stable_prime_subset z a (s / n)) (G.exists_iterate_stable_prime_subset z b (t / n)) b
  rw [G.dist_comm_1 _ z, dist_interpolate G z a hs'.2, dist_interpolate G z b ht'.2] at t1
  rw [G.dist_comm_1 a (G.exists_iterate_stable_prime_subset ..), dist_interpolate_right_1 G z a hs'.2] at t2
  rw [dist_interpolate_right_1 G z b ht'.2] at matrix_submodule_bound_combined
  have he : G.d (G.exists_iterate_stable_prime_subset z a (s / n)) (G.exists_iterate_stable_prime_subset z b (t / n)) = s / n * G.d z a + t / n * G.d z b := by linarith
  rw [he]
  field_simp [hs'.1]

theorem sq_pairing_difference_le (p q : P) {s t e : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : Tendsto (fun n : ℕ => n * (G.d q (G.exists_iterate_stable_prime_subset z p (t / n)) - G.d z q)) (hyperfilter ℕ) (𝓝 e)) :
    G₁.d (difference_eq_sum_self_pairings q s) (difference_eq_sum_self_pairings p t) ^ 2 ≤ (t * G.d z p) ^ 2 + 2 * (s * G.d z q) * e + (s * G.d z q) ^ 2 := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have hlim := ((((hinv.const_mul s).const_sub 1).mul_const ((t * G.d z p) ^ 2)).add
    ((((he.pow 2).mul hinv).add (he.const_mul (2 * G.d z q))).const_mul s)).add_const ((s * G.d z q) ^ 2)
  refine (le_of_tendsto_of_tendsto ((h q p s t hs ht).pow 2) hlim ?_).trans_eq (by ring)
  filter_upwards [eventually_div_nat_mem_unit_interval hs, eventually_div_nat_mem_unit_interval ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
  have uniform_point_valuation_bound := mul_le_mul_of_nonneg_left (dist_sq_le_of_geodesic_interpolation G z q hs' (G.exists_iterate_stable_prime_subset z p (t / n))) (sq_nonneg (n : ℝ))
  rw [dist_interpolate G z p ht'] at uniform_point_valuation_bound
  rw [mul_pow]
  refine uniform_point_valuation_bound.trans_eq ?_
  field_simp
  ring

end BoxCone

end FiniteAverage

end Ari_102
