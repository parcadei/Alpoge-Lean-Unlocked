module
public import P.Value_M15303
public import P.AdjoinEqTopOfConsecutiveOrders_M88003

public section

noncomputable section
namespace Corollaries_1.PolynomialAdjoin
open Polynomial Real w_arith.V.EffectiveForm_1 Corollaries_1.Curves_1

namespace number_ring_prime_ideal_condition

private def growth_index_bound (G : ℕ → ℕ) (n : ℕ) : ℕ := G (G ((n + 2) ^ 4) * (n + 1))

private theorem swap_coeff_coeff (p : ℚ[X][X]) (i k : ℕ) :
    ((Bivariate.swap p).coeff k).coeff i = (p.coeff i).coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hm : m = k <;> by_cases hn : n = i <;> simp [coeff_monomial, hm, hn]

private theorem coeff_degree_iff_swap_degree (p : ℚ[X][X]) (n : ℕ) :
    (∀ i, (p.coeff i).natDegree ≤ n) ↔ (Bivariate.swap p).natDegree ≤ n := by
  constructor
  · intro h
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    ext i
    rw [swap_coeff_coeff, coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt ((h i).trans_lt hk)
  · intro h i
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [← swap_coeff_coeff, coeff_eq_zero_of_natDegree_lt (h.trans_lt hk), coeff_zero]

private theorem coeff_degree_le_of_dvd {p q : ℚ[X][X]} {n : ℕ} (hq : q ∣ p) (hp : p ≠ 0)
    (h : ∀ i, (p.coeff i).natDegree ≤ n) : ∀ i, (q.coeff i).natDegree ≤ n := by
  rw [coeff_degree_iff_swap_degree] at h ⊢
  refine (natDegree_le_of_dvd (map_dvd Bivariate.swap hq) fun h0 => hp ?_).trans h
  exact Bivariate.swap.injective (h0.trans (map_zero _).symm)

private theorem is_unit_leading_coeff_get {P q : ℚ[X][X]} (hP : P.Monic) (h : q ∣ P) : IsUnit q.leadingCoeff := by
  obtain ⟨r, rfl⟩ := h
  have := hP.leadingCoeff
  rw [leadingCoeff_mul] at this
  exact ⟨⟨q.leadingCoeff, r.leadingCoeff, this, by rw [mul_comm]; exact this⟩, rfl⟩

private theorem nat_degree_pos_of_irreducible_dvd_monic {P q : ℚ[X][X]} (hP : P.Monic) (h : q ∣ P) (hq : Irreducible q) :
    0 < q.natDegree := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  apply hq.not_isUnit
  rw [eq_C_of_natDegree_eq_zero h0]
  have := is_unit_leading_coeff_get hP h
  rw [leadingCoeff, h0] at this
  exact this.map C

private theorem exists_monic_irreducible_same_zeros {P q : ℚ[X][X]} (hP : P.Monic) (h : q ∣ P) (hq : Irreducible q) :
    ∃ Q : ℚ[X][X], Q.Monic ∧ Irreducible Q ∧ Q ∣ P ∧ ∀ a b : ℚ, Q.evalEval a b = 0 ↔ q.evalEval a b = 0 := by
  obtain ⟨c, hc1⟩ : ∃ c : ℚ[X], c * q.leadingCoeff = 1 := ⟨_, (is_unit_leading_coeff_get hP h).val_inv_mul⟩
  have hcu : IsUnit c := ⟨⟨c, q.leadingCoeff, hc1, by rw [mul_comm]; exact hc1⟩, rfl⟩
  have hc : IsUnit (C c : ℚ[X][X]) := hcu.map C
  refine ⟨C c * q, ?_, (irreducible_isUnit_mul hc).2 hq, hc.mul_left_dvd.2 h, fun a b => ?_⟩
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C]
    exact hc1
  · rw [evalEval_mul, evalEval_C, mul_eq_zero, or_iff_right]
    have := (hcu.map (evalRingHom a)).ne_zero
    rwa [coe_evalRingHom] at this

private theorem exists_upper_triangular_factor {P : ℚ[X][X]} (hP : P.Monic) {T : Finset (Fin 2 → ℤ)}
    (hT : ∀ z ∈ T, P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0) (eva_108 : T.Nonempty) :
    ∃ Q : ℚ[X][X], Q.Monic ∧ Irreducible Q ∧ Q ∣ P ∧
      T.card ≤ P.natDegree * (T.filter fun z => Q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := by
  set m := UniqueFactorizationMonoid.factors P with hm
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hP.ne_zero
  have hcover : ∀ z ∈ T, ∃ q ∈ m, q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 := by
    intro z hz
    have h0 := hT z hz
    rw [← hu, evalEval_mul, evalEval_multiset_prod] at h0
    have hu0 : evalEval (z 0 : ℚ) (z 1 : ℚ) (u : ℚ[X][X]) ≠ 0 := by
      have := (u.isUnit.map (evalEvalRingHom (z 0 : ℚ) (z 1 : ℚ))).ne_zero
      rwa [coe_evalEvalRingHom] at this
    obtain ⟨q, hq, tan_101⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_right hu0))
    exact ⟨q, hq, tan_101⟩
  have exists_weighted_homogeneous_monic_relation : m.card ≤ P.natDegree := by
    have h1 : m.prod.natDegree ≤ P.natDegree := natDegree_le_of_dvd ⟨u, hu.symm⟩ hP.ne_zero
    have h0 : (0 : ℚ[X][X]) ∉ m := fun h => (UniqueFactorizationMonoid.irreducible_of_factor 0 h).ne_zero rfl
    rw [natDegree_multiset_prod m h0] at h1
    have h2 := Multiset.card_nsmul_le_sum (s := m.map natDegree) (a := 1) (by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
      exact nat_degree_pos_of_irreducible_dvd_monic hP (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
        (UniqueFactorizationMonoid.irreducible_of_factor q hq))
    simp only [Multiset.card_map, smul_eq_mul, mul_one] at h2
    omega
  obtain ⟨z, hz⟩ := eva_108
  obtain ⟨q₀, hq₀, -⟩ := hcover z hz
  obtain ⟨q, hq, hmax⟩ := m.toFinset.exists_max_image
    (fun q => (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card) ⟨q₀, Multiset.mem_toFinset.2 hq₀⟩
  rw [Multiset.mem_toFinset] at hq
  obtain ⟨Q, h_monic_31, hQi, hQP, hQz⟩ := exists_monic_irreducible_same_zeros hP (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
    (UniqueFactorizationMonoid.irreducible_of_factor q hq)
  refine ⟨Q, h_monic_31, hQi, hQP, ?_⟩
  rw [Finset.filter_congr fun z _ => hQz (z 0 : ℚ) (z 1 : ℚ)]
  calc T.card ≤ (m.toFinset.biUnion fun q => T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨q', hq', h_ne_zero_1227⟩ := hcover z hz
        exact Finset.mem_biUnion.2 ⟨q', Multiset.mem_toFinset.2 hq', Finset.mem_filter.2 ⟨hz, h_ne_zero_1227⟩⟩
    _ ≤ ∑ q ∈ m.toFinset, (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := Finset.card_biUnion_le
    _ ≤ m.toFinset.card • (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card :=
        Finset.sum_le_card_nsmul _ _ _ hmax
    _ ≤ P.natDegree * (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le m).trans exists_weighted_homogeneous_monic_relation)

private theorem degree_le_mono {Q : ℚ[X][X]} {n m : ℕ} (h : DegreeLe_1 Q n) (hnm : n ≤ m) : DegreeLe_1 Q m :=
  ⟨h.1.trans hnm, fun i => (h.2 i).trans hnm⟩

private theorem integral_pair_mono {Q : ℚ[X][X]} {J J' : ℝ} {T : Finset (Fin 2 → ℤ)} (h : integral_pair_condition Q J T) (blo_104 : J ≤ J') :
    integral_pair_condition Q J' T :=
  fun z hz => ⟨fun i => ((h z hz).1 i).trans (exp_le_exp.2 blo_104), (h z hz).2⟩

private theorem represents_fraction_height_mono {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {A : k[X][X]} {B : k[X]}
    (hab : a ≤ b) (h : represents_fraction S d a A B) : represents_fraction S d b A B :=
  ⟨h.1, fun i => (h.2.1 i).trans hab, h.2.2.1, h.2.2.2.1.trans hab, h.2.2.2.2⟩

private theorem lattice_bound_mono {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (Fin 2 → ℤ)}
    (hab : a ≤ b) (h : admissible_lattice_points S d a T) : admissible_lattice_points S d b T := by
  obtain ⟨A, B, p, r, α, β, E, hf, h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102, hlo_156, h_loc_5274⟩ := h
  exact ⟨A, B, p, r, α, β, E, represents_fraction_height_mono hab hf, h1, h2, h3, h4, h5.trans hab, abv_100.trans hab, h7, h_loc_9582, h_loc_102,
    hlo_156.trans hab, h_loc_5274⟩

private theorem rational_pair_mono {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (Fin 2 → ℤ)}
    (hab : a ≤ b) (h : rational_pair_condition S d a T) : rational_pair_condition S d b T := by
  obtain ⟨A, A', B, e, E, hf, hf', h1, h2, h3, h4, h5⟩ := h
  exact ⟨A, A', B, e, E, represents_fraction_height_mono hab hf, represents_fraction_height_mono hab hf', h1, h2, h3, h4.trans hab, h5⟩

private theorem exists_uniform_power_bound (n : ℕ) : n ≤ (n + 2) ^ 4 :=
  (Nat.le_add_right n 2).trans (Nat.le_self_pow (by norm_num) _)

private theorem pow_le_window_iterate_2 {G : ℕ → ℕ} (hG : Num_100 G) (n : ℕ) : (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) * (n + 1) :=
  (hG.weight_lt_of_boundary_bound _).le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))

private theorem growth_quartic_le_index {G : ℕ → ℕ} (hG : Num_100 G) (n : ℕ) : G ((n + 2) ^ 4) ≤ growth_index_bound G n :=
  hG.1 (((hG.weight_lt_of_boundary_bound _).le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))))

private theorem growth_succ_le_index {G : ℕ → ℕ} (hG : Num_100 G) (n : ℕ) : G (n + 1) ≤ growth_index_bound G n :=
  hG.1 ((show n + 1 ≤ (n + 2) ^ 4 from (by omega : n + 1 ≤ n + 2).trans (Nat.le_self_pow (by norm_num) _)).trans
    (pow_le_window_iterate_2 hG n))

private theorem mul_sq_mul_le_fourth_pow {G : ℕ → ℕ} (hG : Num_100 G) (n : ℕ) : 16 * n ^ 3 ≤ growth_index_bound G n := by
  have h0 : (16 * n ^ 3 : ℤ) ≤ ((n : ℤ) + 2) ^ 4 := by
    nlinarith [sq_nonneg ((n : ℤ) * ((n : ℤ) - 4)), sq_nonneg (n : ℤ), (Int.natCast_nonneg n)]
  have h1 : 16 * n ^ 3 ≤ (n + 2) ^ 4 := by exact_mod_cast h0
  exact h1.trans ((pow_le_window_iterate_2 hG n).trans (hG.weight_lt_of_boundary_bound _).le)

private theorem growth_index_le_six_iterates {G : ℕ → ℕ} (hG : Num_100 G) (n : ℕ) : growth_index_bound G n ≤ G^[6] n := by
  have a1 : (n + 2) ^ 4 ≤ G^[2] n := hG.pow_le_iterate_succ_of_prime_power_window (i := 1) (by simpa using (hG.weight_lt_of_boundary_bound n).le)
    (by have := hG.add_two_le_majorant_1 n; simp only [Function.iterate_one]; omega)
  have a2 : G ((n + 2) ^ 4) ≤ G^[3] n := hG.apply_le_iterate_succ a1
  have a3 : n + 1 ≤ G^[3] n := by have := hG.add_le_iterate_succ_of_le_iterate_2 3 n; omega
  have le_one_sub_inv_mul : G ((n + 2) ^ 4) * (n + 1) ≤ G^[4] n := hG.mat_101 a2 a3
  exact (hG.apply_le_iterate_succ le_one_sub_inv_mul).trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl)

private theorem mul_index_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) (n : ℕ) : n * growth_index_bound G n ≤ G^[7] n :=
  hG.mat_101 (hG.le_iterate_of_growth 6 n) (growth_index_le_six_iterates hG n)

private theorem finite_set_condition_of_card_le {n B : ℕ} {J : ℝ} {T : Finset (Fin 2 → ℤ)} (blo_104 : 0 ≤ J) (h : T.card ≤ B) :
    integer_family_bound (fun _ => B) n J T := by
  left
  calc (T.card : ℝ) ≤ B := by exact_mod_cast h
    _ ≤ B * exp (J / (n + 1)) := le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_exp (by positivity))

private theorem finset_bound_mono {G : ℕ → ℕ} {m n B : ℕ} {J : ℝ} {T : Finset (Fin 2 → ℤ)} (blo_104 : 0 ≤ J)
    (h : integer_family_bound G m J T) (hnm : n ≤ m) (hB : G m ≤ B) : integer_family_bound (fun _ => B) n J T := by
  rcases h with h | ⟨p, T', hT', hc, hp, hs⟩
  · left
    refine h.trans (mul_le_mul (by exact_mod_cast hB) (exp_le_exp.2 ?_) (exp_pos _).le (Nat.cast_nonneg _))
    exact div_le_div_of_nonneg_left blo_104 (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  · right
    refine ⟨p, T', hT', hc.trans (Nat.mul_le_mul_right _ hB), fun i => (hp i).trans hB, fun x hx => ?_⟩
    obtain ⟨s, hs1, det_eq_weight_two_minor⟩ := hs x hx
    exact ⟨s, hs1.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hB) blo_104)), det_eq_weight_two_minor⟩

private theorem finite_bound_of_card_le {G' : ℕ → ℕ} {n B : ℕ} {J : ℝ} {T T₀ : Finset (Fin 2 → ℤ)} (blo_104 : 0 ≤ J)
    (h : integer_family_bound (fun _ => B) n J T₀) (hsub : T₀ ⊆ T) (hcard : T.card ≤ n * T₀.card) (h1 : n * B ≤ G' n)
    (h2 : B ≤ G' n) : integer_family_bound G' n J T := by
  rcases h with h | ⟨p, T', hT', hc, hp, hs⟩
  · left
    calc (T.card : ℝ) ≤ n * T₀.card := by exact_mod_cast hcard
      _ ≤ n * (B * exp (J / (n + 1))) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = ((n * B : ℕ) : ℝ) * exp (J / (n + 1)) := by push_cast; ring
      _ ≤ G' n * exp (J / (n + 1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (exp_pos _).le
  · right
    refine ⟨p, T', hT'.trans hsub, ?_, fun i => (hp i).trans h2, fun x hx => ?_⟩
    · calc T.card ≤ n * T₀.card := hcard
        _ ≤ n * (B * T'.card) := Nat.mul_le_mul_left _ hc
        _ = n * B * T'.card := by ring
        _ ≤ G' n * T'.card := Nat.mul_le_mul_right _ h1
    · obtain ⟨s, hs1, det_eq_weight_two_minor⟩ := hs x hx
      exact ⟨s, hs1.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) blo_104)), det_eq_weight_two_minor⟩

private theorem integral_pair_bound_of_lattice_criterion {D : ∀ {k : Type} [Field k], (k → Prop) → ℕ → ℕ → Finset (Fin 2 → ℤ) → Prop}
    (mono : ∀ {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (Fin 2 → ℤ)}, a ≤ b → D S d a T →
      D S d b T)
    {G : ℕ → ℕ} (hG : Num_100 G) (adapted_family_of_lift : binary_lattice_criterion G D) (count : exponent_pair_criterion G D) {n : ℕ} {J : ℝ} (blo_104 : 1 ≤ J)
    {Q : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)} (hm : Q.Monic) (hi : Irreducible Q) (hd : DegreeLe_1 Q n)
    (hz : integral_pair_condition Q J T) (hD : D (k := AlgebraicClosure ℚ) (fun _ => True) Q.natDegree ((n + 2) ^ 4) T) :
    (T.card : ℝ) ≤ growth_index_bound G n * exp (J / (n + 1)) := by
  obtain ⟨F, _, _, hF, hDF⟩ := adapted_family_of_lift Q.natDegree ((n + 2) ^ 4) J T (hd.1.trans (exists_uniform_power_bound n)) blo_104
    (fun z h_loc_16434 => (hz z h_loc_16434).1) hD
  have h_loc_13319 := pow_le_window_iterate_2 hG n
  have h1 : 1 ≤ G ((n + 2) ^ 4) := by have := hG.add_two_le_majorant_1 ((n + 2) ^ 4); omega
  have h_loc_21736 : (1 : ℝ) ≤ G ((n + 2) ^ 4) := by exact_mod_cast h1
  have hF' : G ((n + 2) ^ 4) ≤ G ((n + 2) ^ 4) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have h_loc_13632 : 2 * (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) := by
    have := hG.lev_100 (i := 0) (b := (n + 2) ^ 4) (x := (n + 2) ^ 4) (y := (n + 2) ^ 4) le_rfl le_rfl
    exact (by omega : 2 * (n + 2) ^ 4 = (n + 2) ^ 4 + (n + 2) ^ 4) ▸ this
  have h2 : 2 * (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) * (n + 1) := h_loc_13632.trans hF'
  have hJ1 : (1 : ℝ) ≤ G ((n + 2) ^ 4) * J := by nlinarith
  have h_le_2654 : J ≤ G ((n + 2) ^ 4) * J := by nlinarith
  have hn : n ≤ G ((n + 2) ^ 4) * (n + 1) := (exists_uniform_power_bound n).trans h_loc_13319
  have hc := count (G ((n + 2) ^ 4) * (n + 1)) (G ((n + 2) ^ 4) * J) Q T F hJ1 hm hi (degree_le_mono hd hn)
    (integral_pair_mono hz h_le_2654) ⟨hF.1.trans hF', hF.2⟩ (mono h2 hDF)
  refine hc.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (Nat.cast_nonneg _))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

private theorem lattice_bound_of_factorization (branch : has_ideal_factorization_1) (evaluation_at_injective_places : dedekind_extension_condition_12) (rational_or_cubic_laurent_presentation : field_algebra_condition_11)
    (fraction : bounded_rational_representation) (base_field_condition : field_extension_property_1) (intermediate_valuation_data : fractional_ideal_condition) (common : dedekind_uniform_bound_2)
    {G : ℕ → ℕ} (hG : Num_100 G) (high : nat_function_growth_condition_2 G) (lift_polynomial_bound : binary_lattice_criterion G admissible_lattice_points)
    (effective_lift_polynomial_bound : binary_lattice_criterion G rational_pair_condition) (polynomial : integer_family_bound_of_monic_polynomial G) (absolute_value_index : exponent_pair_criterion G admissible_lattice_points)
    (polynomial_bound_of_lift_1 : exponent_pair_criterion G rational_pair_condition) {n : ℕ} {J : ℝ} (blo_104 : 1 ≤ J) {Q : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)}
    (hm : Q.Monic) (hi : Irreducible Q) (hd : DegreeLe_1 Q n) (hz : integral_pair_condition Q J T) :
    integer_family_bound (fun _ => growth_index_bound G n) n J T := by
  have h_loc_16021 : 0 ≤ J := by linarith
  have hpos : 0 < Q.natDegree := nat_degree_pos_of_irreducible_dvd_monic hm dvd_rfl hi
  by_cases h_loc_13305 : ∀ z ∈ T, (derivative Q).evalEval (z 0 : ℚ) (z 1 : ℚ) = 0
  · refine finite_set_condition_of_card_le h_loc_16021 (le_trans ?_ (mul_sq_mul_le_fourth_pow hG n))
    have eva_108 : derivative Q ≠ 0 := fun h => hpos.ne' (derivative_eq_zero.1 h)
    have hlt : (derivative Q).natDegree < Q.natDegree := natDegree_derivative_lt hpos.ne'
    have hcoeff : ∀ i, ((derivative Q).coeff i).natDegree ≤ n := by
      intro i
      rw [coeff_derivative, show ((i : ℚ[X]) + 1) = C ((i : ℚ) + 1) by simp]
      exact (natDegree_mul_C_le _ _).trans (hd.2 (i + 1))
    have hsub : (↑T : Set (Fin 2 → ℤ)) ⊆ {z : Fin 2 → ℤ | Q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧
        (derivative Q).evalEval (z 0 : ℚ) (z 1 : ℚ) = 0} := fun z h_loc_16434 => ⟨(hz z h_loc_16434).2, h_loc_13305 z h_loc_16434⟩
    have h := (Set.encard_le_encard hsub).trans (common ℚ n Q (derivative Q) hm hi hd eva_108 hlt hcoeff)
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  simp only [not_forall] at h_loc_13305
  obtain ⟨z, h_loc_16434, h_loc_8439⟩ := h_loc_13305
  obtain ⟨K, _, _, t, y, orbit_height⟩ := w_arith.PolynomialMeasure_10.FixedPairDecomposition.matrix_polynomial_estimate Q hi hpos
  obtain ⟨h_loc_11649, ι, hι⟩ := branch K Q t y (z 0 : ℚ) (z 1 : ℚ) hm orbit_height (hz z h_loc_16434).2 h_loc_8439
  by_cases hg : 2 ≤ Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry ℚ K
  · refine finite_set_condition_of_card_le h_loc_16021 (le_trans ?_ (growth_succ_le_index hG n))
    have h_loc_4613 := high n ℚ K Q t y h_loc_11649 hg orbit_height hd hm.isPrimitive
    rw [Module.finrank_self] at h_loc_4613
    have hsub : (fun z : Fin 2 → ℤ => ((z 0 : ℚ), (z 1 : ℚ))) '' ↑T ⊆ {p : ℚ × ℚ | Q.evalEval p.1 p.2 = 0} := by
      rintro _ ⟨z, h_loc_16434, rfl⟩
      exact (hz z h_loc_16434).2
    have hinj : Set.InjOn (fun z : Fin 2 → ℤ => ((z 0 : ℚ), (z 1 : ℚ))) ↑T := by
      intro a _ b _ hab
      simp only [Prod.mk.injEq, Int.cast_inj] at hab
      funext i
      fin_cases i
      · exact hab.1
      · exact hab.2
    have h := Set.encard_le_encard hsub
    rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h.trans h_loc_4613
  have hV : ∀ j : ℕ, ∃ V : Submodule ℚ K, j ≤ Module.finrank ℚ V ∧ ∀ f ∈ V, laurent_coefficient_condition ι j f := by
    intro j
    obtain ⟨V, h1, h2⟩ := evaluation_at_injective_places K Q t y (z 0 : ℚ) (z 1 : ℚ) ι hm orbit_height (hz z h_loc_16434).2 h_loc_8439 h_loc_11649 hι j
    exact ⟨V, by omega, h2⟩
  have h_loc_9801 := (rational_or_cubic_laurent_presentation K ι h_loc_11649 hV).elim
    (base_field_condition fraction K Q t y (z 0 : ℚ) (z 1 : ℚ) ι n J T hm orbit_height h_loc_11649 hd hι hz)
    (intermediate_valuation_data fraction K Q t y (z 0 : ℚ) (z 1 : ℚ) ι n J T hm orbit_height h_loc_11649 hd hι hz)
  rcases h_loc_9801 with hp | hu | hc
  · exact finset_bound_mono h_loc_16021 (polynomial _ J Q T blo_104 hm (degree_le_mono hd (exists_uniform_power_bound n)) hz hp) (exists_uniform_power_bound n)
      (growth_quartic_le_index hG n)
  · exact Or.inl (integral_pair_bound_of_lattice_criterion (D := admissible_lattice_points) lattice_bound_mono hG lift_polynomial_bound absolute_value_index blo_104 hm hi hd hz hu)
  · exact Or.inl (integral_pair_bound_of_lattice_criterion (D := rational_pair_condition) rational_pair_mono hG effective_lift_polynomial_bound polynomial_bound_of_lift_1 blo_104 hm hi hd hz hc)

end number_ring_prime_ideal_condition

open number_ring_prime_ideal_condition in
theorem lifted_bound_of_factorization (branch : has_ideal_factorization_1) (evaluation_at_injective_places : dedekind_extension_condition_12) (rational_or_cubic_laurent_presentation : field_algebra_condition_11)
    (fraction : bounded_rational_representation) (base_field_condition : field_extension_property_1) (intermediate_valuation_data : fractional_ideal_condition) (common : dedekind_uniform_bound_2)
    (G G' : ℕ → ℕ) (hG : w_arith.V.EffectiveForm_1.Lift G G') (high : Corollaries_1.Curves_1.nat_function_growth_condition_2 G)
    (lift_polynomial_bound : binary_lattice_criterion G admissible_lattice_points) (effective_lift_polynomial_bound : binary_lattice_criterion G rational_pair_condition) (polynomial : integer_family_bound_of_monic_polynomial G)
    (absolute_value_index : exponent_pair_criterion G admissible_lattice_points) (polynomial_bound_of_lift_1 : exponent_pair_criterion G rational_pair_condition) : number_ring_prime_ideal_condition G' := by
  intro n J P T blo_104 hP hd hz
  have h_loc_16021 : (0 : ℝ) ≤ J := by linarith
  rcases T.eq_empty_or_nonempty with rfl | hT
  · left
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨Q, h_monic_31, hQi, hQP, hcard⟩ := exists_upper_triangular_factor hP (fun z h_loc_16434 => (hz z h_loc_16434).2) hT
  have h_loc_7783 : DegreeLe_1 Q n :=
    ⟨(natDegree_le_of_dvd hQP hP.ne_zero).trans hd.1, coeff_degree_le_of_dvd hQP hP.ne_zero hd.2⟩
  have h_loc_12673 : integral_pair_condition Q J (T.filter fun z => Q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0) := fun z h_loc_16434 => by
    rw [Finset.mem_filter] at h_loc_16434
    exact ⟨(hz z h_loc_16434.1).1, h_loc_16434.2⟩
  exact finite_bound_of_card_le h_loc_16021 (lattice_bound_of_factorization branch evaluation_at_injective_places rational_or_cubic_laurent_presentation fraction base_field_condition intermediate_valuation_data common hG.1 high
    lift_polynomial_bound effective_lift_polynomial_bound polynomial absolute_value_index polynomial_bound_of_lift_1 blo_104 h_monic_31 hQi h_loc_7783 h_loc_12673) (Finset.filter_subset _ _)
    (hcard.trans (Nat.mul_le_mul_right _ hd.1)) (hG.le (mul_index_le_iterate hG.1 n) (by norm_num))
    (hG.le (growth_index_le_six_iterates hG.1 n) (by norm_num))

end Corollaries_1.PolynomialAdjoin
