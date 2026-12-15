module
public import P.SqEqNegDetSmulOfTraceZero_M08589

@[expose] public section

namespace Corollaries_1

open Matrix MulAction Corollaries_1.GaloisPrime

open scoped MatrixGroups Classical

section Count

private lemma exceptional_orders_and_genus_bound {a b c g n : ℕ} (hs : a + b + c = n + 2) (ha : 2 * a = n)
    (hb : 3 * b = n) (hc : g * c = n) (hg : 2 ≤ g) (h_mem_2364 : 3 ≤ b) :
    (n = 12 ∨ n = 24 ∨ n = 60) ∧ g ≤ 5 := by
  have abv_100 : 6 * c = n + 12 := by omega
  have h_le_3966 : g < 6 := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.zero_le c)]
  interval_cases g <;> omega

private lemma polyhedral_order_and_index_bounds {a b c f g n : ℕ} (hs : a + b + c = n + 2) (ha : 2 * a = n)
    (hb : f * b = n) (hc : g * c = n) (hf : 2 ≤ f) (hg : 2 ≤ g) (h_mem_2364 : 3 ≤ b) (hc3 : 3 ≤ c) :
    (n = 12 ∨ n = 24 ∨ n = 60) ∧ f ≤ 5 ∧ g ≤ 5 := by
  have h_loc_17662 : 3 ≤ f := by
    by_contra h
    have h' : f = 2 := by omega
    subst h'
    omega
  have hg3 : 3 ≤ g := by
    by_contra h
    have h' : g = 2 := by omega
    subst h'
    omega
  rcases (show f = 3 ∨ g = 3 ∨ (4 ≤ f ∧ 4 ≤ g) by omega) with h | h | ⟨h_arg_14818, h_le_4488⟩
  · subst h
    obtain ⟨h1, h2⟩ := exceptional_orders_and_genus_bound hs ha hb hc hg h_mem_2364
    exact ⟨h1, by norm_num, h2⟩
  · subst h
    obtain ⟨h1, h2⟩ := exceptional_orders_and_genus_bound (by omega : a + c + b = n + 2) ha hc hb hf hc3
    exact ⟨h1, h2, by norm_num⟩
  · exfalso
    nlinarith [mul_le_mul_of_nonneg_right h_arg_14818 (Nat.zero_le b),
      mul_le_mul_of_nonneg_right h_le_4488 (Nat.zero_le c)]

private lemma exceptional_orbit_orders {a b c e f g n : ℕ} (hs : a + b + c = n + 2) (ha : e * a = n)
    (hb : f * b = n) (hc : g * c = n) (he : 2 ≤ e) (hf : 2 ≤ f) (hg : 2 ≤ g) (analytic_germ_condition_holds : 3 ≤ a)
    (h_mem_2364 : 3 ≤ b) (hc3 : 3 ≤ c) : (n = 12 ∨ n = 24 ∨ n = 60) ∧ e ≤ 5 ∧ f ≤ 5 ∧ g ≤ 5 := by
  rcases (show e = 2 ∨ f = 2 ∨ g = 2 ∨ (3 ≤ e ∧ 3 ≤ f ∧ 3 ≤ g) by omega) with
    h | h | h | ⟨h_loc_4200, h_loc_17662, hg3⟩
  · subst h
    obtain ⟨h1, h2, h3⟩ := polyhedral_order_and_index_bounds hs ha hb hc hf hg h_mem_2364 hc3
    exact ⟨h1, by norm_num, h2, h3⟩
  · subst h
    obtain ⟨h1, h2, h3⟩ := polyhedral_order_and_index_bounds (by omega : b + a + c = n + 2) hb ha hc he hg analytic_germ_condition_holds hc3
    exact ⟨h1, h2, by norm_num, h3⟩
  · subst h
    obtain ⟨h1, h2, h3⟩ := polyhedral_order_and_index_bounds (by omega : c + a + b = n + 2) hc ha hb he hf analytic_germ_condition_holds h_mem_2364
    exact ⟨h1, h2, h3, by norm_num⟩
  · exfalso
    nlinarith [mul_le_mul_of_nonneg_right h_loc_4200 (Nat.zero_le a),
      mul_le_mul_of_nonneg_right h_loc_17662 (Nat.zero_le b),
      mul_le_mul_of_nonneg_right hg3 (Nat.zero_le c)]

variable {p : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin 2) (ZMod p))}

private abbrev local_galois_subgroup (G : Subgroup (GL (Fin 2) (ZMod p))) : Subgroup G :=
  (Subgroup.center (GL (Fin 2) (ZMod p))).subgroupOf G

private lemma central_subgroup_le_stabilizer (J : idempotent_transform_condition G) : local_galois_subgroup G ≤ stabilizer G J :=
  fun g hg =>
    mem_stabilizer_iff.mpr (central_smul_idempotent_eq_self g (Subgroup.mem_subgroupOf.mp hg) J)

private lemma two_le_stabilizer_index (J : idempotent_transform_condition G) :
    2 ≤ (local_galois_subgroup G).relIndex (stabilizer G J) := by
  obtain ⟨_, _, h, h_le_6588, int_109, hc⟩ := J.2
  have hmem : (⟨h, h_le_6588⟩ : G) ∈ stabilizer G J :=
    mem_stabilizer_iff.mpr ((quadratic_base_change_commutes _ _).mpr hc)
  have h1 : (local_galois_subgroup G).relIndex (stabilizer G J) ≠ 1 := by
    rw [Ne, Subgroup.relIndex_eq_one]
    intro hle
    exact int_109 (Subgroup.mem_subgroupOf.mp (hle hmem))
  have h0 : (local_galois_subgroup G).relIndex (stabilizer G J) ≠ 0 := by
    have := Subgroup.relIndex_mul_index (central_subgroup_le_stabilizer J)
    intro h0
    rw [h0, zero_mul] at this
    exact Subgroup.index_ne_zero_of_finite this.symm
  omega

private lemma orbit_count_index_formula (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) :
    Fintype.card (idempotent_transform_condition G) + 2 * (local_galois_subgroup G).index =
      Fintype.card (orbitRel.Quotient G (idempotent_transform_condition G)) * (local_galois_subgroup G).index + 2 := by
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (idempotent_transform_condition G)
  have hfix : ∀ g : G, Fintype.card (fixedBy (idempotent_transform_condition G) g) =
      if g ∈ local_galois_subgroup G then Fintype.card (idempotent_transform_condition G) else 2 := by
    intro g
    split_ifs with hg
    · have : fixedBy (idempotent_transform_condition G) g = Set.univ := by
        ext J
        simp [mem_fixedBy, central_smul_idempotent_eq_self g (Subgroup.mem_subgroupOf.mp hg) J]
      rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, this, Set.ncard_univ,
        Nat.card_eq_fintype_card]
    · exact card_fixed_idempotents_eq_two hp hG g fun h => hg (Subgroup.mem_subgroupOf.mpr h)
  rw [Finset.sum_congr rfl fun g _ => hfix g, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul] at hB
  set a := (Finset.univ.filter (· ∈ local_galois_subgroup G)).card with ha
  set b := (Finset.univ.filter (· ∉ local_galois_subgroup G)).card with hb
  have hab : a + b = Fintype.card G := Finset.card_filter_add_card_filter_not _
  have hca : Nat.card (local_galois_subgroup G) = a := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hidx := Subgroup.card_mul_index (local_galois_subgroup G)
  rw [hca, Nat.card_eq_fintype_card, ← hab] at hidx
  rw [← hab] at hB
  have h_lt_942 : 0 < a := by
    rw [← hca]
    exact Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left h_lt_942
  zify at hB hidx ⊢
  linear_combination hB + (2 - (Fintype.card (orbitRel.Quotient G (idempotent_transform_condition G)) : ℤ)) * hidx

private lemma sum_stabilizer_indices : Fintype.card (idempotent_transform_condition G) =
    ∑ ω : orbitRel.Quotient G (idempotent_transform_condition G), (stabilizer G ω.out).index := by
  rw [Fintype.card_congr (MulAction.selfEquivSigmaOrbits G (idempotent_transform_condition G)), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [index_stabilizer, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

private lemma stabilizer_index_out_eq (J : idempotent_transform_condition G) :
    (stabilizer G (Quotient.mk (orbitRel G (idempotent_transform_condition G)) J).out).index = (stabilizer G J).index := by
  rw [index_stabilizer, index_stabilizer, orbit_eq_iff.mpr]
  exact orbitRel_apply.mp (Quotient.exact (Quotient.out_eq _))

private lemma pow_rel_index_mem_center (J : idempotent_transform_condition G) {g : GL (Fin 2) (ZMod p)} (hg : g ∈ G)
    (blo_104 : (⟨g, hg⟩ : G) ∈ stabilizer G J) :
    g ^ (local_galois_subgroup G).relIndex (stabilizer G J) ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  set H := stabilizer G J
  set Z' := (local_galois_subgroup G).subgroupOf H
  have hnorm : Z'.Normal := ⟨fun x hx y => by
    have hx' : ((x : G) : GL (Fin 2) (ZMod p)) ∈ Subgroup.center (GL (Fin 2) (ZMod p)) :=
      Subgroup.mem_subgroupOf.mp (Subgroup.mem_subgroupOf.mp hx)
    have hc : y * x = x * y := by
      apply Subtype.ext
      apply Subtype.ext
      exact Subgroup.mem_center_iff.mp hx' _
    rw [hc, mul_inv_cancel_right]
    exact hx⟩
  have := Subgroup.pow_index_mem Z' ⟨⟨g, hg⟩, blo_104⟩
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf] at this
  exact (by simpa using this : g ^ Z'.index ∈ Subgroup.center (GL (Fin 2) (ZMod p)))

private lemma exists_trace_zero_sign_commutant
    (center_eq_comap_1 : ∀ g ∈ G, g ∈ Subgroup.center (GL (Fin 2) (ZMod p))) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), M.trace = 0 ∧ M.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * M = M * g.1 ∨ g.1 * M = -(M * g.1) := by
  refine ⟨!![1, 0; 0, -1], by simp [trace_fin_two], by simp [det_fin_two], fun g hg => Or.inl ?_⟩
  obtain ⟨a, ha⟩ := exists_scalar_of_mem_center (center_eq_comap_1 g hg)
  rw [ha, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

private lemma exists_invertible_sign_commutant (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (J : idempotent_transform_condition G)
    (blo_104 : (stabilizer G J).index ≤ 2) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), M.trace = 0 ∧ M.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * M = M * g.1 ∨ g.1 * M = -(M * g.1) := by
  obtain ⟨_, _, h, h_le_6588, int_109, hc⟩ := J.2
  set h' : G := ⟨h, h_le_6588⟩
  obtain ⟨c, hc0, h_loc_23654, hfix⟩ := noncentral_element_fixed_space hp hG h' int_109
  refine ⟨binary_matrix_transform h.1, trace_traceless_part (two_ne_zero_mod_prime hp) _,
    det_traceless_part_ne_zero_of_noncentral hp hG h_le_6588 int_109, fun g hg => ?_⟩
  have hnormal : (stabilizer G J).Normal := by
    have h0 : (stabilizer G J).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    rcases (show (stabilizer G J).index = 1 ∨ (stabilizer G J).index = 2 by omega) with hi | hi
    · rw [Subgroup.index_eq_one] at hi
      rw [hi]
      infer_instance
    · exact Subgroup.normal_of_index_eq_two hi
  set g' : G := ⟨g, hg⟩
  have hmem : h' ∈ stabilizer G J := mem_stabilizer_iff.mpr ((quadratic_base_change_commutes h' J).mpr hc)
  have hconj : g'⁻¹ * h' * g'⁻¹⁻¹ ∈ stabilizer G J := hnormal.conj_mem h' hmem g'⁻¹
  have h_loc_19603 : h' • (g' • J) = g' • J := by
    have := mem_stabilizer_iff.mp hconj
    rw [inv_inv, mul_smul, mul_smul] at this
    calc h' • g' • J = g' • (g'⁻¹ • h' • g' • J) := by rw [smul_inv_smul]
      _ = g' • J := by rw [this]
  have hJ1 := (hfix J).mp ((quadratic_base_change_commutes h' J).mpr hc)
  have hJ2 := (hfix (g' • J)).mp h_loc_19603
  have key : (g' • J).1 = J.1 ∨ (g' • J).1 = -J.1 := by
    rcases hJ1 with e1 | e1 <;> rcases hJ2 with e2 | e2 <;> simp [e1, e2]
  set A := (gl_base_change_quadratic p g).1 with hA
  have hAB : A * (gl_base_change_quadratic p g)⁻¹.1 = 1 := (gl_base_change_quadratic p g).mul_inv
  have hBA : (gl_base_change_quadratic p g)⁻¹.1 * A = 1 := (gl_base_change_quadratic p g).inv_mul
  have h_loc_25190 : A * J.1 = J.1 * A ∨ A * J.1 = -(J.1 * A) := by
    rcases key with e | e
    · exact Or.inl ((quadratic_base_change_commutes g' J).mp (Subtype.ext e))
    · right
      rw [smul_eq_conjugation] at e
      calc A * J.1 = A * J.1 * (gl_base_change_quadratic p g)⁻¹.1 * A := by rw [mul_assoc _ _ A, hBA, mul_one]
        _ = -(J.1 * A) := by rw [e, Matrix.neg_mul]
  set T := binary_matrix_transform (gl_base_change_quadratic p h).1 with hT
  obtain ⟨d, has_matrix_derivative_at_ratio, h_loc_5449⟩ : ∃ d : GaloisField p 2, d ≠ 0 ∧ J.1 = d • T := by
    rcases hJ1 with e | e
    · exact ⟨c, hc0, e⟩
    · exact ⟨-c, neg_ne_zero.mpr hc0, by rw [e, neg_smul]⟩
  have hinj : Function.Injective
      (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.map (algebraMap (ZMod p) (GaloisField p 2))) :=
    Matrix.map_injective (algebraMap (ZMod p) (GaloisField p 2)).injective
  have h_loc_7959 := map_traceless_part_quadratic hp h
  rw [h_loc_5449, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg] at h_loc_25190
  rcases h_loc_25190 with e | e
  · left
    apply hinj
    dsimp only
    rw [Matrix.map_mul, Matrix.map_mul, h_loc_7959, ← coe_gl_quadratic_base_change]
    exact smul_right_injective _ has_matrix_derivative_at_ratio e
  · right
    apply hinj
    dsimp only
    rw [Matrix.map_neg _ fun a => map_neg _ a, Matrix.map_mul, Matrix.map_mul, h_loc_7959, ← coe_gl_quadratic_base_change]
    exact smul_right_injective _ has_matrix_derivative_at_ratio e

private lemma center_index_le_of_large_orbits (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (h0 : G)
    (h_loc_6981 : (h0 : GL (Fin 2) (ZMod p)) ∉ Subgroup.center (GL (Fin 2) (ZMod p)))
    (h_loc_16619 : ∀ J : idempotent_transform_condition G, 2 < (stabilizer G J).index) :
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
      ∀ g ∈ G, ∃ e ∈ Finset.Icc 1 5, g ^ e ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  have hrel : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G = (local_galois_subgroup G).index := rfl
  have h_loc_18854 := orbit_count_index_formula hp hG
  have hsum := sum_stabilizer_indices (G := G)
  have h_loc_15568 : ∀ J : idempotent_transform_condition G, (local_galois_subgroup G).relIndex (stabilizer G J) * (stabilizer G J).index =
      (local_galois_subgroup G).index := fun J => Subgroup.relIndex_mul_index (central_subgroup_le_stabilizer J)
  obtain ⟨c, _, h_loc_23654, _⟩ := noncentral_element_fixed_space hp hG h0 h_loc_6981
  set complex_block_matrix : idempotent_transform_condition G := ⟨_, h_loc_23654⟩
  have val_151 : 1 ≤ Fintype.card (orbitRel.Quotient G (idempotent_transform_condition G)) :=
    Fintype.card_pos_iff.mpr ⟨Quotient.mk _ complex_block_matrix⟩
  have h_loc_4302 : 3 * Fintype.card (orbitRel.Quotient G (idempotent_transform_condition G)) ≤ Fintype.card (idempotent_transform_condition G) := by
    rw [hsum, mul_comm, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun ω _ => h_loc_16619 ω.out
  have hP2 : 2 * Fintype.card (idempotent_transform_condition G) ≤
      Fintype.card (orbitRel.Quotient G (idempotent_transform_condition G)) * (local_galois_subgroup G).index := by
    rw [hsum, Finset.mul_sum, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ω _ => ?_
    have h1 := h_loc_15568 ω.out
    have h2 := two_le_stabilizer_index ω.out
    nlinarith
  set k := Fintype.card (orbitRel.Quotient G (idempotent_transform_condition G)) with hk
  set n := (local_galois_subgroup G).index with hn
  have prime_measure_eq_4 : k = 3 := by
    have : k ≤ 3 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul_of_nonneg_right hc (Nat.zero_le n)]
    interval_cases k <;> omega
  obtain ⟨x, y, z, hxy, hxz, hyz, huniv⟩ := Finset.card_eq_three.mp
    (by rw [Finset.card_univ]; exact prime_measure_eq_4 :
      (Finset.univ : Finset (orbitRel.Quotient G (idempotent_transform_condition G))).card = 3)
  have h_le_804 : Fintype.card (idempotent_transform_condition G) = (stabilizer G x.out).index + (stabilizer G y.out).index +
      (stabilizer G z.out).index := by
    rw [hsum, huniv, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
      Finset.sum_singleton, add_assoc]
  rw [prime_measure_eq_4] at h_loc_18854
  have hnum := exceptional_orbit_orders (by omega) (h_loc_15568 x.out) (h_loc_15568 y.out) (h_loc_15568 z.out)
    (two_le_stabilizer_index x.out) (two_le_stabilizer_index y.out) (two_le_stabilizer_index z.out)
    (h_loc_16619 x.out) (h_loc_16619 y.out) (h_loc_16619 z.out)
  have h_le_2983 : ∀ J : idempotent_transform_condition G, (local_galois_subgroup G).relIndex (stabilizer G J) ≤ 5 := by
    intro J
    have hmem : Quotient.mk _ J ∈ (Finset.univ : Finset (orbitRel.Quotient G (idempotent_transform_condition G))) :=
      Finset.mem_univ _
    rw [huniv] at hmem
    have blo_104 := h_loc_15568 J
    have h_loc_7523 := h_loc_16619 J
    rw [← stabilizer_index_out_eq J] at blo_104 h_loc_7523
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with e | e | e <;> rw [e] at blo_104 h_loc_7523
    · have := Nat.eq_of_mul_eq_mul_right (by omega) (blo_104.trans (h_loc_15568 x.out).symm)
      omega
    · have := Nat.eq_of_mul_eq_mul_right (by omega) (blo_104.trans (h_loc_15568 y.out).symm)
      omega
    · have := Nat.eq_of_mul_eq_mul_right (by omega) (blo_104.trans (h_loc_15568 z.out).symm)
      omega
  refine ⟨?_, fun g hg => ?_⟩
  · rw [hrel]
    rcases hnum.1 with h | h | h <;> simp [h]
  · by_cases h_lt_599 : g ∈ Subgroup.center (GL (Fin 2) (ZMod p))
    · exact ⟨1, by simp, by simpa using h_lt_599⟩
    · obtain ⟨c, _, h_loc_23654, hfix⟩ := noncentral_element_fixed_space hp hG ⟨g, hg⟩ h_lt_599
      set J : idempotent_transform_condition G := ⟨_, h_loc_23654⟩
      have blo_104 : (⟨g, hg⟩ : G) ∈ stabilizer G J := mem_stabilizer_iff.mpr ((hfix J).mpr (Or.inl rfl))
      refine ⟨(local_galois_subgroup G).relIndex (stabilizer G J),
        Finset.mem_Icc.mpr ⟨by have := two_le_stabilizer_index J; omega, h_le_2983 J⟩, ?_⟩
      exact pow_rel_index_mem_center J hg blo_104

end Count

theorem mod_prime_gl_subgroup_alternatives : prime_to_char_gl_two_subgroup_dichotomy := by
  intro p _ G five_le_prime_1 h_loc_3522
  have hp2 : p ≠ 2 := by omega
  by_cases center_eq_comap_1 : ∀ g ∈ G, g ∈ Subgroup.center (GL (Fin 2) (ZMod p))
  · exact Or.inl (exists_trace_zero_sign_commutant center_eq_comap_1)
  push Not at center_eq_comap_1
  obtain ⟨h0, h_loc_2623, h_loc_6981⟩ := center_eq_comap_1
  by_cases h_loc_18716 : ∃ J : idempotent_transform_condition G, (stabilizer G J).index ≤ 2
  · obtain ⟨J, blo_104⟩ := h_loc_18716
    exact Or.inl (exists_invertible_sign_commutant hp2 h_loc_3522 J blo_104)
  · push Not at h_loc_18716
    exact Or.inr (center_index_le_of_large_orbits hp2 h_loc_3522 ⟨h0, h_loc_2623⟩ h_loc_6981 h_loc_18716)

end Corollaries_1
