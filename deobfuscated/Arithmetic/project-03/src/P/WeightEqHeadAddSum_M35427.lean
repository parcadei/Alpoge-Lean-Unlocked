module
public import P.WeightedSimplexVolumeLeLatticeCount_M48432

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial MeasureTheory

private def symmetric_index (n : ℕ) (k : Fin (2 * n - 1)) : ℕ := if (k : ℕ) < n then k else k - n + 1

private theorem pair_exponent_lt (n : ℕ) (k : Fin (2 * n - 1)) : symmetric_index n k < n := by
  have := k.2
  unfold symmetric_index
  split_ifs <;> omega

private def constant_pair_term_equiv (n : ℕ) (hn : 1 ≤ n) : Option (Fin (2 * n - 1)) ≃ RelationTerm (constant_pair n) where
  toFun
    | none => ⟨(1, 0), by simp only [constant_pair]; omega⟩
    | some k => ⟨(if (k : ℕ) < n then 0 else 1, symmetric_index n k), pair_exponent_lt n k⟩
  invFun v :=
    if v.1.1 = 0 then some ⟨v.1.2, by have := v.2; simp only [constant_pair] at this; omega⟩
    else if v.1.2 = 0 then none
    else some ⟨v.1.2 + n - 1, by have := v.2; simp only [constant_pair] at this; omega⟩
  left_inv o := by
    rcases o with _ | k
    · simp
    · have := k.2
      by_cases h : (k : ℕ) < n
      · simp [h, symmetric_index]
      · have h2 : ¬ (k : ℕ) - n + 1 = 0 := by omega
        simp only [h, ite_false, symmetric_index, one_ne_zero, h2]
        congr 1
        ext
        simp only
        omega
  right_inv v := by
    obtain ⟨⟨l, j⟩, hj⟩ := v
    simp only [constant_pair] at hj
    fin_cases l
    · simp [symmetric_index, hj]
      rfl
    · rcases j with _ | j
      · simp
        rfl
      · simp only [Fin.mk_one, one_ne_zero, ite_false, Nat.add_one_ne_zero]
        have h1 : ¬ j + 1 + n - 1 < n := by omega
        simp only [h1, ite_false, symmetric_index]
        congr 2
        omega

private theorem sum_constant_pair_terms (n : ℕ) (hn : 1 ≤ n) (f : RelationTerm (constant_pair n) → ℝ) :
    ∑ v, f v = f (constant_pair_term_equiv n hn none) + ∑ k, f (constant_pair_term_equiv n hn (some k)) := by
  rw [← (constant_pair_term_equiv n hn).sum_comp, Fintype.sum_option]

private theorem weight_eq_support_sum_1 (p n : ℕ) (ω : Fin 2 → ℝ) (a : Mat_100 (constant_pair n)) :
    finrank_adjoin_le_card_of_galois_labels p ω a = ∑ v, ω v.1.1 * exists_monic_division_degree_bound p v * a v := by
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [nsmul_eq_mul, mul_comm]

private def paired_index_set (n : ℕ) : Finset (Fin (2 * n - 1)) := {k | (k : ℕ) < n}

private theorem card_selected_indices (n : ℕ) (hn : 1 ≤ n) : (paired_index_set n).card = n := by
  rw [paired_index_set, Fin.card_filter_val_lt]
  omega

private theorem pair_weight_eq_pow_mul_base (p n : ℕ) (hn : 1 ≤ n) (k : Fin (2 * n - 1)) :
    exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some k)) = (p : ℝ) ^ symmetric_index n k * exists_monic_division_degree_bound p (constant_pair_term_equiv n hn none) := by
  simp only [exists_monic_division_degree_bound, constant_pair_term_equiv, Equiv.coe_fn_mk, constant_pair]
  ring

private theorem base_weight_mul_pow_eq_one (p n : ℕ) (hn : 1 ≤ n) (hp : (0 : ℝ) < p) :
    exists_monic_division_degree_bound p (constant_pair_term_equiv n hn none) * (p : ℝ) ^ (n - 1) = 1 := by
  have h : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  simp only [exists_monic_division_degree_bound, constant_pair_term_equiv, Equiv.coe_fn_mk, constant_pair, zero_add, pow_one, h]
  field_simp

private theorem pair_term_weight_some (p n : ℕ) (hn : 1 ≤ n) (hp : (0 : ℝ) < p)
    (k : Fin (2 * n - 1)) :
    exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some k)) = (p : ℝ)⁻¹ ^ (n - 1 - symmetric_index n k) := by
  have hl := pair_exponent_lt n k
  have h : (p : ℝ) ^ n = p ^ (symmetric_index n k + 1) * p ^ (n - 1 - symmetric_index n k) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [exists_monic_division_degree_bound, constant_pair_term_equiv, Equiv.coe_fn_mk, constant_pair]
  rw [h, inv_pow]
  field_simp

private theorem weight_eq_head_add_sum (p n : ℕ) (hn : 1 ≤ n) (a : Mat_100 (constant_pair n)) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = exists_monic_division_degree_bound p (constant_pair_term_equiv n hn none) * a (constant_pair_term_equiv n hn none) +
      ∑ k, exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some k)) * a (constant_pair_term_equiv n hn (some k)) := by
  rw [weight_eq_support_sum_1, sum_constant_pair_terms n hn]
  simp

private theorem binary_weight_eq_selected_sum (p n : ℕ) (hn : 1 ≤ n) (a : Mat_100 (constant_pair n)) :
    finrank_adjoin_le_card_of_galois_labels p binary_weights a = ∑ k ∈ paired_index_set n,
      exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some k)) * a (constant_pair_term_equiv n hn (some k)) := by
  rw [weight_eq_support_sum_1, sum_constant_pair_terms n hn, paired_index_set, Finset.sum_filter]
  simp [binary_weights, constant_pair_term_equiv]

private theorem sum_inv_pow_le_two (p : ℝ) (hp : 2 ≤ p) (T : Finset ℕ) : ∑ i ∈ T, p⁻¹ ^ i ≤ 2 := by
  have hq : p⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos hp
  calc ∑ i ∈ T, p⁻¹ ^ i ≤ ∑ i ∈ T, (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) hq i
    _ ≤ ∑ i ∈ Finset.range (T.sup id + 1), (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))
          (fun _ _ _ => by positivity)
    _ ≤ 2 := sum_geometric_two_le _

private theorem sum_pair_weights_le_two (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k ∈ paired_index_set n, exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some k)) ≤ 2 := by
  rw [Finset.sum_congr rfl fun k _ => pair_term_weight_some p n hn (by linarith) k,
    ← Finset.sum_image (g := fun k => n - 1 - symmetric_index n k)]
  · exact sum_inv_pow_le_two _ hp _
  · intro k hk k' hk' h
    simp only [paired_index_set, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hk hk'
    simp only [symmetric_index, hk, hk', ite_true] at h
    ext
    omega

private theorem sum_complement_weights_le_two (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k ∈ (paired_index_set n)ᶜ, exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some k)) ≤ 2 := by
  rw [Finset.sum_congr rfl fun k _ => pair_term_weight_some p n hn (by linarith) k,
    ← Finset.sum_image (g := fun k => n - 1 - symmetric_index n k)]
  · exact sum_inv_pow_le_two _ hp _
  · intro k hk k' hk' h
    simp only [paired_index_set, Finset.coe_compl, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_compl_iff, Set.mem_ofPred_eq] at hk hk'
    have := k.2
    have := k'.2
    simp only [symmetric_index, hk, hk', ite_false] at h
    ext
    omega

private theorem row_and_column_sum_bounds (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k, exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some k)) ≤ 4 := by
  rw [← Finset.sum_add_sum_compl (paired_index_set n)]
  linarith [sum_pair_weights_le_two p n hn hp, sum_complement_weights_le_two p n hn hp]

private def adjoint_monomial (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ) :
    Mat_100 (constant_pair n) :=
  Finsupp.equivFunOnFinite.symm fun v =>
    ((constant_pair_term_equiv n hn).symm v).elim (e * p ^ (n - 1) - ∑ k, p ^ symmetric_index n k * m k) m

private theorem pair_exponent_apply_some (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ)
    (k : Fin (2 * n - 1)) : adjoint_monomial p n hn e m (constant_pair_term_equiv n hn (some k)) = m k := by
  simp [adjoint_monomial]

private theorem constant_pair_none_coordinate (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ) :
    adjoint_monomial p n hn e m (constant_pair_term_equiv n hn none) =
      e * p ^ (n - 1) - ∑ k, p ^ symmetric_index n k * m k := by
  simp [adjoint_monomial]

private theorem weighted_pair_sum_eq (p n : ℕ) (hn : 1 ≤ n) (m : Fin (2 * n - 1) → ℕ) :
    ∑ k, exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some k)) * (m k : ℝ) =
      exists_monic_division_degree_bound p (constant_pair_term_equiv n hn none) * ((∑ k, p ^ symmetric_index n k * m k : ℕ) : ℝ) := by
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pair_weight_eq_pow_mul_base]
  ring

private theorem weighted_multiindex_count (p : ℕ) [Fact p.Prime] (n e ν : ℕ) (hn : 1 ≤ n)
    (hfin : {m : Fin (2 * n - 1) → ℕ |
      ∑ j, exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.Finite) :
    {m : Fin (2 * n - 1) → ℕ |
        ∑ j, exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.ncard ≤
      (bounded_weight_indices p n e).ncard ∧
    (adjoint_approximation_set p n e ν).ncard ≤ {m : Fin (2 * n - 1) → ℕ |
        ∑ j, exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) ∧
        ∑ j ∈ paired_index_set n, exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some j)) * (m j : ℝ) < (ν : ℝ)}.ncard := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hw0 : 0 < exists_monic_division_degree_bound p (constant_pair_term_equiv n hn none) := by
    have := base_weight_mul_pow_eq_one p n hn hp
    have : 0 < (p : ℝ) ^ (n - 1) := by positivity
    nlinarith
  have hw : ∀ k, 0 ≤ exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some k)) := fun k => by
    rw [pair_weight_eq_pow_mul_base]
    positivity
  have h_mem_2241 : ∀ a ∈ bounded_weight_indices p n e,
      ∑ j, exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some j)) * (a (constant_pair_term_equiv n hn (some j)) : ℝ) ≤ (e : ℝ) := by
    intro a ha
    have ha' : finrank_adjoin_le_card_of_galois_labels p 1 a = e := ha
    rw [weight_eq_head_add_sum p n hn a] at ha'
    have : 0 ≤ exists_monic_division_degree_bound p (constant_pair_term_equiv n hn none) * (a (constant_pair_term_equiv n hn none) : ℝ) := by positivity
    linarith
  have h_loc_10820 : Set.InjOn (fun a : Mat_100 (constant_pair n) => fun k => a (constant_pair_term_equiv n hn (some k)))
      (bounded_weight_indices p n e) := by
    intro a ha b hb hab
    have hk : ∀ k, a (constant_pair_term_equiv n hn (some k)) = b (constant_pair_term_equiv n hn (some k)) :=
      fun k => congrFun hab k
    have hsum : ∑ k, exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some k)) * (a (constant_pair_term_equiv n hn (some k)) : ℝ) =
        ∑ k, exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some k)) * (b (constant_pair_term_equiv n hn (some k)) : ℝ) :=
      Finset.sum_congr rfl fun k _ => by rw [hk k]
    have ha' : finrank_adjoin_le_card_of_galois_labels p 1 a = e := ha
    have hb' : finrank_adjoin_le_card_of_galois_labels p 1 b = e := hb
    rw [weight_eq_head_add_sum p n hn] at ha' hb'
    have h0 : (a (constant_pair_term_equiv n hn none) : ℝ) = b (constant_pair_term_equiv n hn none) := by
      rw [hsum] at ha'
      exact mul_left_cancel₀ hw0.ne' (add_right_cancel (ha'.trans hb'.symm))
    ext v
    obtain ⟨o, rfl⟩ := (constant_pair_term_equiv n hn).surjective v
    rcases o with _ | k
    · exact_mod_cast h0
    · exact hk k
  have hG : ∀ m ∈ {m : Fin (2 * n - 1) → ℕ |
      ∑ j, exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)},
      adjoint_monomial p n hn e m ∈ bounded_weight_indices p n e := by
    intro m hm
    have hm' : ∑ j, exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) := hm
    show finrank_adjoin_le_card_of_galois_labels p 1 _ = e
    have hT : (e : ℝ) = exists_monic_division_degree_bound p (constant_pair_term_equiv n hn none) * ((e * p ^ (n - 1) : ℕ) : ℝ) := by
      push_cast
      linear_combination (e : ℝ) * (base_weight_mul_pow_eq_one p n hn hp).symm
    rw [weighted_pair_sum_eq] at hm'
    have hle : ∑ k, p ^ symmetric_index n k * m k ≤ e * p ^ (n - 1) := by
      rw [hT] at hm'
      exact_mod_cast le_of_mul_le_mul_left hm' hw0
    rw [weight_eq_head_add_sum p n hn, constant_pair_none_coordinate]
    simp only [pair_exponent_apply_some]
    rw [weighted_pair_sum_eq, Nat.cast_sub hle, hT]
    ring
  have hmono : (bounded_weight_indices p n e).Finite := by
    refine Set.Finite.of_finite_image (hfin.subset ?_) h_loc_10820
    rintro _ ⟨a, ha, rfl⟩
    exact h_mem_2241 a ha
  refine ⟨Set.ncard_le_ncard_of_injOn (adjoint_monomial p n hn e) hG ?_ hmono,
    Set.ncard_le_ncard_of_injOn (fun a : Mat_100 (constant_pair n) => fun k => a (constant_pair_term_equiv n hn (some k)))
      ?_ (h_loc_10820.mono fun a ha => ha.1) (hfin.subset fun m hm => hm.1)⟩
  · intro m _ m' _ h
    funext k
    have := congrArg (fun a : Mat_100 (constant_pair n) => a (constant_pair_term_equiv n hn (some k))) h
    simpa [pair_exponent_apply_some] using this
  · intro a ha
    refine ⟨h_mem_2241 a ha.1, ?_⟩
    have := ha.2
    rw [binary_weight_eq_selected_sum p n hn] at this
    exact this

private theorem weighted_simplex_estimate (h1 : weighted_simplex_volume_le_lattice_count) (h2 : weighted_simplex_volume_and_ridout_bound) (n d e ν : ℕ)
    (w : Fin (2 * n - 1) → ℝ) (X : Finset (Fin (2 * n - 1))) (hn : 1 ≤ n) (hw : ∀ j, 0 < w j)
    (hX : X.card = n) (hsum : ∑ j, w j ≤ 4) (h_loc_24567 : ∑ j ∈ X, w j ≤ 2) (he : 0 < e)
    (hν : 2 * (ν + 2) ≤ e + 4)
    (h_loc_3471 : (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) *
      ridout_bound n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1) :
    {m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.Finite ∧
    (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
        ∑ j, w j * (m j : ℝ) ≤ (e : ℝ) ∧ ∑ j ∈ X, w j * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ) <
      ({m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := by
  obtain ⟨hS, hL⟩ := h1 (2 * n - 1) w X e ν hw
  have lie_bracket_eq_zero_of_ne : (0 : ℝ) < e := by exact_mod_cast he
  have h_loc_9382 : (ν : ℝ) + 2 ≤ (e : ℝ) + 4 := by
    have : (2 * (ν + 2) : ℝ) ≤ e + 4 := by exact_mod_cast hν
    have : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
    linarith
  obtain ⟨hB, hC⟩ := h2 n w X ((e : ℝ) + 4) ((ν : ℝ) + 2) hn hw hX (by positivity)
    (by positivity) h_loc_9382
  obtain ⟨-, hA⟩ := h2 n w X (e : ℝ) 0 hn hw hX lie_bracket_eq_zero_of_ne le_rfl lie_bracket_eq_zero_of_ne.le
  have hc : 0 < ((2 * n - 1).factorial : ℝ) * ∏ j, w j := by
    have := Finset.prod_pos fun j (_ : j ∈ Finset.univ) => hw j
    positivity
  have hfin : volume {u : Fin (2 * n - 1) → ℝ |
      (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ (e : ℝ) + 4} ≠ ⊤ := by
    have : (volume {u : Fin (2 * n - 1) → ℝ |
        (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ (e : ℝ) + 4}).toReal ≠ 0 := by
      rw [hC]
      positivity
    exact (ENNReal.toReal_ne_zero.mp this).2
  have hmono : (volume {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧
        ∑ j, w j * u j ≤ (e : ℝ) + ∑ j, w j ∧ ∑ j ∈ X, w j * u j < (ν : ℝ) + ∑ j ∈ X, w j}).toReal
      ≤ (volume {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧
        ∑ j, w j * u j ≤ (e : ℝ) + 4 ∧ ∑ j ∈ X, w j * u j < (ν : ℝ) + 2}).toReal := by
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (measure_mono fun u hu => ⟨hu.1, hu.2.1⟩))
      (measure_mono fun u hu => ⟨hu.1, ?_, ?_⟩)
    · linarith [hu.2.1]
    · linarith [hu.2.2]
  have hpos : 0 < (e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j) := by
    positivity
  have key : ((e : ℝ) + 4) ^ (2 * n - 1) =
      (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * (e : ℝ) ^ (2 * n - 1) := by
    rw [← mul_pow]
    congr 1
    field_simp
  refine ⟨Set.finite_of_ncard_pos ?_, ?_⟩
  · have : (0 : ℝ) < ({m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := by
      linarith
    exact_mod_cast this
  calc (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
        ∑ j, w j * (m j : ℝ) ≤ (e : ℝ) ∧ ∑ j ∈ X, w j * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ)
      ≤ (d : ℝ) * (((e : ℝ) + 4) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j) *
          ridout_bound n (((ν : ℝ) + 2) / ((e : ℝ) + 4))) :=
        mul_le_mul_of_nonneg_left (hL.trans (hmono.trans hB.le)) (Nat.cast_nonneg d)
    _ = ((d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * ridout_bound n (((ν : ℝ) + 2) / ((e : ℝ) + 4))) *
          ((e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j)) := by
        rw [key]
        ring
    _ < 1 * ((e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j)) :=
        mul_lt_mul_of_pos_right h_loc_3471 hpos
    _ ≤ _ := by
        rw [one_mul, ← hA]
        exact hS

theorem prime_estimate_of_volume_bounds (h1 : weighted_simplex_volume_le_lattice_count) (h2 : weighted_simplex_volume_and_ridout_bound) : adjoint_approximation_count_lt_weight_count := by
  intro p _ n d e ν hn he hν h_loc_3471
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h_loc_10126 : ∀ k, 0 < exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some k)) := fun k => by
    rw [pair_term_weight_some p n hn (by linarith)]
    have : (0 : ℝ) < p := by linarith
    positivity
  obtain ⟨hfin, hlt⟩ := weighted_simplex_estimate h1 h2 n d e ν (fun k => exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some k)))
    (paired_index_set n) hn h_loc_10126 (card_selected_indices n hn) (row_and_column_sum_bounds p n hn hp)
    (sum_pair_weights_le_two p n hn hp) he hν h_loc_3471
  obtain ⟨hA, hB⟩ := weighted_multiindex_count p n e ν hn hfin
  have : (d : ℝ) * ((adjoint_approximation_set p n e ν).ncard : ℝ) < ((bounded_weight_indices p n e).ncard : ℝ) := by
    calc (d : ℝ) * ((adjoint_approximation_set p n e ν).ncard : ℝ)
        ≤ (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
            ∑ j, exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) ∧
            ∑ j ∈ paired_index_set n, exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some j)) * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hB) (Nat.cast_nonneg d)
      _ < ({m : Fin (2 * n - 1) → ℕ |
            ∑ j, exists_monic_division_degree_bound p (constant_pair_term_equiv n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := hlt
      _ ≤ ((bounded_weight_indices p n e).ncard : ℝ) := by exact_mod_cast hA
  exact_mod_cast this

end w_arith.Roth_1
