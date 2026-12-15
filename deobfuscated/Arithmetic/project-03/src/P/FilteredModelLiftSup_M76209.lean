import P.RationalAbcInequality_M96370
import P.SkolemBoundHolds_M01656
import P.FilteredModelLiftZero_M15024

namespace w_arith.Roth_1.Subspace_1
open w_arith.E.finite_set_log_bound
open AbcStatement_1 (tower_1)

def signsExplicit_1 (k H : ℕ) : ℕ := (fun x : ℕ => 2 ^ x)^[7] (k.factorial + H + 490)

namespace ExplicitConstantsForm_1
section
variable {y h c c' a n d t k H D : ℕ}

theorem tower_succ_1 (h x : ℕ) : tower_1 (h + 1) x = tower_1 h (2 ^ x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [tower_1, ih, tower_1]

theorem filtered_lift_descend (ha : rooted_direction_relation (h + 1) y c a) : rooted_direction_relation h (2 ^ (y + c)) 0 a := by
  rwa [rooted_direction_relation, add_zero, ← tower_succ_1]

theorem filtered_lift_ascend (ha : rooted_direction_relation h (2 ^ (y + c)) c' a) : rooted_direction_relation (h + 1) y (c + c') a := by
  rw [rooted_direction_relation, tower_succ_1, ← add_assoc]
  exact ha.trans (tower_monotone (h + 2) (add_tower_le_tower_add 1 (y + c) c'))

theorem filtered_model_lift_sup {f : ℕ → ℕ} (hf : ∀ i ≤ n, rooted_direction_relation h y c (f i)) : rooted_direction_relation h y c ((Finset.range (n + 1)).sup f) :=
  Finset.sup_le fun i hi => hf i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

theorem filtered_model_lift_factorial (ha : rooted_direction_relation h y c a) : rooted_direction_relation (h + 1) y (c + 2) a.factorial :=
  ((ha.up.compare_scaled_points ha).hei_100 (Nat.factorial_le_pow a)).mono (by omega)

variable (hy : 20 ≤ y)
include hy

theorem filtered_model_lift_torsion_bound (hd : d + 1 ≤ y) : rooted_direction_relation 0 y 2 (torsionBound_1 d) := by
  rw [torsionBound_1, mul_pow]
  exact ((filtered_model_lift_pow (by omega) (by omega) hd : rooted_direction_relation 0 y 0 (2 ^ (d + 1))).mul
    (filtered_model_lift_pow (by omega) (by omega) hd : rooted_direction_relation 0 y 0 (d ^ (d + 1)))).mono (by decide)

theorem filtered_lift_positivity_search (hk : k ≤ y) (hH : H ≤ y) (hd : d + 1 ≤ y) : rooted_direction_relation 0 y 20 (positivity_search_bound k H d) := by
  have c := @nat_bound_of_large_parameter 0 y hy
  have com_109 : rooted_direction_relation 0 y 0 k := filtered_model_lift_zero_1 hk
  have H0 : rooted_direction_relation 0 y 0 H := filtered_model_lift_zero_1 hH
  exact (com_109.mul (((((c 8).mul (com_109.pow 3)).mul (H0.add (c 1))).add ((filtered_model_lift_torsion_bound hy hd).mul H0)).add (c 1))).mono
    (by decide)

theorem filtered_lift_positivity_index_bound {m : ℕ} (hd : rooted_direction_relation 0 y 0 d) (hn : rooted_direction_relation 0 y 0 n) (hm : rooted_direction_relation 0 y 2 m) (hD : rooted_direction_relation 1 y 50 D)
    (ha : rooted_direction_relation 0 y 30 a) : rooted_direction_relation 3 y 100 (positivity_index_bound d n m D a) := by
  have c1 := @nat_bound_of_large_parameter 1 y hy
  have c2 := @nat_bound_of_large_parameter 2 y hy
  have curve_point_vanishing_of_fiber_hypotheses := @nat_bound_of_large_parameter 3 y hy
  have side := ((c1 2).mul hn.up).mul hD
  have N : rooted_direction_relation 1 y 60 ((2 * positivity_threshold n D) ^ n) := (((c1 2).mul (side.add (c1 1))).compare_scaled_points hn).mono (by decide)
  have T : rooted_direction_relation 1 y 65 (positivity_cutoff n D) :=
    (((hn.up.mul ((side.add ((c1 2).mul hD)).add (c1 1))).add (c1 1)).mul (hn.up.add (c1 1))).mono (by decide)
  have box : rooted_direction_relation 2 y 80 (skolem_positivity_bound n m D a) :=
    (hm.up.up.mul (((((hm.up.up.add (c2 1)).compare_scaled_points T).mul
      ((T.mul ((ha.up.add hD).add (c1 1))).add (c1 1)).up).add ha.up.up).add (c2 1))).mono (by decide)
  have det : rooted_direction_relation 2 y 90 (positivity_height_bound ((2 * positivity_threshold n D) ^ n) (positivity_cutoff n D) (skolem_positivity_bound n m D a)) :=
    (((filtered_model_lift_factorial N).mul ((T.add (c1 2)).up.compare_scaled_points N)).mul ((N.up.mul box).add (c2 1))).mono (by decide)
  exact ((N.add (c1 1)).up.up.mul ((curve_point_vanishing_of_fiber_hypotheses 3).compare_scaled_points (((c2 2).mul hd.up.up).mul det))).mono (by decide)

theorem filtered_lift_degree_height_bound (hn : n ≤ y) (hd : d + 1 ≤ y) (ha : rooted_direction_relation 0 y 20 a) : rooted_direction_relation 4 y 150 (dimension_degree_height_bound n d a) := by
  have c := @nat_bound_of_large_parameter 0 y hy
  have c1 := @nat_bound_of_large_parameter 1 y hy
  have curve_point_vanishing_of_fiber_hypotheses := @nat_bound_of_large_parameter 3 y hy
  have integer_ring_criterion_of_saturation := @nat_bound_of_large_parameter 4 y hy
  have n0 : rooted_direction_relation 0 y 0 n := filtered_model_lift_zero_1 hn
  have d0 : rooted_direction_relation 0 y 0 d := filtered_model_lift_zero_1 (by omega)
  have L := filtered_model_lift_torsion_bound hy hd
  have ν : rooted_direction_relation 0 y 24 (2 * a * torsionBound_1 d) := (((c 2).mul ha).mul L).mono (by decide)
  have e : rooted_direction_relation 0 y 30 (2 * a + 2 * a * torsionBound_1 d + 2) := ((((c 2).mul ha).add ν).add (c 2)).mono (by decide)
  have h_loc_3715 : rooted_direction_relation 1 y 12 (skolem_dimension_bound d) :=
    (((c1 4).mul (d0.up.pow 2)).mul (((d0.add (c 2)).exp.add (c1 1)).compare_scaled_points (d0.add (c 1)))).mono (by decide)
  have rel : rooted_direction_relation 1 y 40 (positivity_bound_1 n d (2 * a * torsionBound_1 d)) :=
    ((((((n0.mul ν).up.mul h_loc_3715).add ((c 2).mul n0).up).add (c1 2)).compare_scaled_points n0).add (c1 1)).mono (by decide)
  have par : rooted_direction_relation 1 y 50 (skolem_positivity_bound_of_n_beta n (positivity_bound_1 n d (2 * a * torsionBound_1 d))) :=
    ((filtered_model_lift_factorial n0).mul ((rel.add (c1 1)).compare_scaled_points n0)).mono (by decide)
  have δ := filtered_lift_positivity_index_bound hy d0 n0 (((c 2).mul n0).mono (by decide)) par e
  have κ := (((((c 2).mul n0).up.mul ((c1 3).compare_scaled_points (d0.mul e))).up.up.mul δ).add (curve_point_vanishing_of_fiber_hypotheses 1)).mono (show _ ≤ 110 by decide)
  have R := (((c 16).mul ((n0.add (c 1)).pow 2)).up.up.up.mul (κ.pow 4)).mono (show _ ≤ 120 by decide)
  have E := ((integer_ring_criterion_of_saturation 3).compare_scaled_points (d0.up.up.up.mul (((n0.up.up.up.mul R).mul ν.up.up.up).add (curve_point_vanishing_of_fiber_hypotheses 1)))).mono
    (show _ ≤ 135 by decide)
  exact (((c 2).mul L).up.up.up.up.mul (((((integer_ring_criterion_of_saturation 4).mul E).mul
    ((((curve_point_vanishing_of_fiber_hypotheses 2).mul R).add (curve_point_vanishing_of_fiber_hypotheses 1)).compare_scaled_points n0.up.up).up).add (integer_ring_criterion_of_saturation 1)).add (integer_ring_criterion_of_saturation 2))).mono (by decide)

variable {S R : ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ}
  (hS : ∀ y n d t, 20 ≤ y → n ≤ y → d ≤ y → rooted_direction_relation 0 y 0 t → rooted_direction_relation 4 y 380 (S n d t))
  (hR : ∀ n d, n ≤ y → d ≤ y → rooted_direction_relation 4 y 420 (R n 0 d)) (hK : ∀ d, d ≤ y → rooted_direction_relation 1 y 20 (K d))
include hS hR hK

theorem filtered_lift_initial_bound (hn : n ≤ y) (hd : d ≤ y) (ht : rooted_direction_relation 1 y 40 t) : rooted_direction_relation 5 y 450 (polynomial_extension_bound_2 S R K n 0 d t) := by
  have c1 := @nat_bound_of_large_parameter 1 y hy
  have curve_point_bound_of_auxiliary_bounds := @nat_bound_of_large_parameter 5 y hy
  have n1 : rooted_direction_relation 1 y 0 n := filtered_model_lift_zero_1 hn
  have d1 : rooted_direction_relation 1 y 0 d := filtered_model_lift_zero_1 hd
  have K1 := hK d hd
  have q : rooted_direction_relation 1 y 50 (4 * d * (t + 1)) := (((c1 4).mul d1).mul (ht.add (c1 1))).mono (by decide)
  have le : y ≤ 2 ^ (y + 50) := (Nat.le_add_right y 50).trans Nat.lt_two_pow_self.le
  have s : rooted_direction_relation 5 y (50 + 380) (polynomial_complexity_bound_from_ternary_map S n d t) := filtered_model_lift_sup fun m hm =>
    filtered_lift_ascend (hS _ m d _ (hy.trans le) ((hm.trans hn).trans le) (hd.trans le) (filtered_lift_descend q))
  have r : rooted_direction_relation 4 y 420 (polynomial_degree_bound_9 R n 0 d) := filtered_model_lift_sup fun m hm => hR m d (hm.trans hn) hd
  have p := ((((c1 6).mul K1).mul (ht.add (c1 1))).mul d1).mul (n1.pow 3)
  have one := (c1 1).add (c1 0)
  have two := (c1 2).mul K1
  have first := (((c1 2).mul (p.mul one)).add ((p.mul (c1 0)).pow 2)).add (c1 1)
  have second := (((curve_point_bound_of_auxiliary_bounds 2).mul ((K1.up.up.up.up.mul s).add (two.mul one).up.up.up.up)).add
    ((two.mul (c1 0)).pow 2).up.up.up.up).add (curve_point_bound_of_auxiliary_bounds 1)
  exact (((first.up.up.up.up.add second).add r.up).add (curve_point_bound_of_auxiliary_bounds 1)).mono (by decide)

theorem filtered_lift_skolem_iteration_bound (hn : n ≤ y) (hd : d ≤ y) (ha : rooted_direction_relation 0 y 20 a) (hD : rooted_direction_relation 0 y 20 D) :
    rooted_direction_relation 5 y 460 (skolem_iteration_bound (polynomial_extension_bound_2 S R K) n d a D) := by
  have c := @nat_bound_of_large_parameter 0 y hy
  have c1 := @nat_bound_of_large_parameter 1 y hy
  have n0 : rooted_direction_relation 0 y 0 n := filtered_model_lift_zero_1 hn
  have d0 : rooted_direction_relation 0 y 0 d := filtered_model_lift_zero_1 hd
  have G : rooted_direction_relation 1 y 32 (2 * skolem_positivity_bound_degree_height d a) :=
    ((c1 2).mul ((c1 2).mul ((c1 3).compare_scaled_points (d0.mul (((c 4).mul ha).add (c 1)))))).mono (by decide)
  have t : rooted_direction_relation 1 y 40 (2 * skolem_positivity_bound_degree_height d a * n * a) := ((G.mul n0.up).mul ha.up).mono (by decide)
  have s := filtered_model_lift_sup fun m (hm : m ≤ n) => filtered_lift_initial_bound hy hS hR hK (hm.trans hn) hd t
  exact (((s.mul (((c 1).add (((c 2).mul n0).mul ha)).add hD).up.up.up.up.up).add
    (G.mul (n0.add (((c 2).mul d0).mul ha)).up).up.up.up.up).add (nat_bound_of_large_parameter hy 1)).mono (by decide)

theorem filtered_lift_core_degree (hk : k.factorial + 1 ≤ y) (hH : H ≤ y) :
    rooted_direction_relation 5 y 470 (combined_growth_bound (polynomial_extension_bound_2 S R K) core_degree_bound k H) := by
  have c := @nat_bound_of_large_parameter 0 y hy
  have le : k ≤ y := (Nat.self_le_factorial k).trans (by omega)
  refine filtered_model_lift_sup fun d hd => ?_
  have d0 : rooted_direction_relation 0 y 0 d := filtered_model_lift_zero_1 (by omega)
  have a := filtered_lift_positivity_search (d := d) hy le hH (by omega)
  have D : rooted_direction_relation 0 y 20 (core_degree_bound k d * (1 + k * H)) :=
    (((c 2).mul (d0.pow 3)).mul ((c 1).add ((filtered_model_lift_zero_1 le).mul (filtered_model_lift_zero_1 hH)))).mono (by decide)
  have s := filtered_model_lift_sup fun n (hn : n ≤ k) => (filtered_lift_skolem_iteration_bound (d := d) hy hS hR hK (hn.trans le) (by omega) a D).add
    (filtered_lift_degree_height_bound (d := d) hy (hn.trans le) (by omega) a).up
  exact ((filtered_model_lift_torsion_bound (d := d) hy (by omega)).up.up.up.up.up.mul (s.add (nat_bound_of_large_parameter hy 1))).mono (by decide)

omit hy hS hR hK in
theorem positivity_search_bound_le_combined_growth_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k H : ℕ) :
    positivity_search_bound_1 A C k H ≤ combined_growth_bound A C k H :=
  Finset.sup_mono_fun fun _ _ => Nat.mul_le_mul_left _
    (Nat.succ_le_succ (Finset.sup_mono_fun fun _ _ => Nat.le_add_right _ _))

omit hS hR hK in
theorem filtered_model_lift_degree_complexity_bound (hd : d ≤ y) : rooted_direction_relation 1 y 20 (degree_complexity_bound d) := by
  have c := @nat_bound_of_large_parameter 0 y hy
  have c1 := @nat_bound_of_large_parameter 1 y hy
  have d0 : rooted_direction_relation 0 y 0 d := filtered_model_lift_zero_1 hd
  exact (((c1 2).mul d0.up).mul ((d0.up.mul ((((c 2).mul (filtered_model_lift_pow (by omega) (by omega) hd :
    rooted_direction_relation 0 y 0 (6 ^ d))).add (c 1)).up.compare_scaled_points (d0.add (c 1)))).add (c1 1))).mono (by decide)

end

theorem iterate_two_pow_eq_tower (h z : ℕ) : (fun x : ℕ => 2 ^ x)^[h] z = tower_1 h z := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', ih, tower_1]

theorem positivity_tower_bound {S R : ℕ → ℕ → ℕ → ℕ}
    (hS : ∀ y n d t, 20 ≤ y → n ≤ y → d ≤ y → rooted_direction_relation 0 y 0 t → rooted_direction_relation 4 y 380 (S n d t))
    (hR : ∀ y n d, 20 ≤ y → n ≤ y → d ≤ y → rooted_direction_relation 4 y 420 (R n 0 d)) (k H : ℕ) :
    combined_growth_bound (polynomial_extension_bound_2 S R degree_complexity_bound) core_degree_bound k H ≤ signsExplicit_1 k H := by
  have hy : 20 ≤ k.factorial + H + 20 := by omega
  have key := filtered_lift_core_degree (k := k) (H := H) hy hS (fun n d => hR _ n d hy) (fun _ => filtered_model_lift_degree_complexity_bound hy)
    (by omega) (by omega)
  rw [signsExplicit_1, iterate_two_pow_eq_tower, tower_1, tower_1, show k.factorial + H + 490 = k.factorial + H + 20 + 470 by omega]
  exact key

end ExplicitConstantsForm_1

theorem explicit_positivity_bounds : PositivityThresholdWith_1 signsExplicit_1 ∧ PositivityFiniteWith_1 signsExplicit_1 := by
  obtain ⟨threshold, finite⟩ := skolem_bound_holds_1 _ _ (polynomial_extension_bound_spec linear_independence_bound_spec_for_kappa
    abc_bound_extension_degree_budget degree_complexity_bound_spec number_field_polynomial_condition_holds_9 number_field_polynomial_reduction_holds
    number_field_polynomial_bound_holds_3 polynomial_condition_over_number_fields_1) core_degree_bound_spec_1
  have le := ExplicitConstantsForm_1.positivity_tower_bound
    (S := kappa39_1 five_parameter_combinatorial_bound kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1) kappa36_1)
    (R := extension_degree_budget (kappa40_1 (kappa39_1 five_parameter_combinatorial_bound kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1)
      kappa36_1)) degree_complexity_bound) (fun _ _ _ _ => ExplicitConstantsForm_1.filtered_lift_combined_bound)
    fun _ _ _ hy hn hd => ExplicitConstantsForm_1.filtered_lift_extension_bound hy hn (Nat.zero_le _) hd
  exact ⟨fun k H a u simple eventually m hm => threshold k H a u simple eventually m
      (((ExplicitConstantsForm_1.positivity_search_bound_le_combined_growth_bound _ _ k H).trans (le k H)).trans hm),
    fun k H a u simple initial => finite k H a u simple fun m hm => initial m (hm.trans (le k H))⟩

end w_arith.Roth_1.Subspace_1
