import P.ExistsRationalShiftDiagonal_M83051
import P.ResidueCongrMul_M50120

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem order_add_of_higher_order (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (P : Place_1 k F) {u w : F} {m : ℤ}
    (hu : u ≠ 0) (hum : P.valuation_pow_degree_le_of_total_degree_le u = m) (hw : P.finrank_le_sum_local_contributions (m + 1) w) :
    u + w ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (u + w) = m := by
  have key : ¬ P.finrank_le_sum_local_contributions (m + 1) (u + w) := by
    intro h
    have h2 : P.finrank_le_sum_local_contributions (m + 1) (u + w - w) := P.local_bound_sub hM hA h hw
    rw [add_sub_cancel_right] at h2
    rcases h2 with h2 | h2
    · exact hu h2
    · omega
  have eva_108 : u + w ≠ 0 := fun h => key (Or.inl h)
  refine ⟨eva_108, ?_⟩
  have has_independent_restrictions : P.finrank_le_sum_local_contributions m (u + w) := hA k F P m u w (Or.inr hum.ge) (P.place_order_antitone (by omega) hw)
  have h1 := (P.filtration_iff_le_valuation eva_108).mp has_independent_restrictions
  have h3 : ¬ (m + 1 ≤ P.valuation_pow_degree_le_of_total_degree_le (u + w)) := fun h => key (Or.inr h)
  omega

private theorem place_condition_pow (hM : intermediate_field_polynomial_condition_52) (hC : place_order_of_nonzero_constant_eq_zero) (P : Place_1 k F) {t : F}
    (ht : P.finrank_le_sum_local_contributions 0 t) (n : ℕ) : P.finrank_le_sum_local_contributions 0 (t ^ n) := by
  induction n with
  | zero => simpa using P.constant_regular_at_place hC 1
  | succ n ih => simpa [pow_succ] using P.place_bound_const_mul hM ih ht

private theorem local_order_aeval (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (P : Place_1 k F) {x : F}
    (hx : P.finrank_le_sum_local_contributions 0 x) (q : k[X]) : P.finrank_le_sum_local_contributions 0 (aeval x q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hA k F P 0 _ _ hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    simpa using P.place_bound_const_mul hM (P.constant_regular_at_place hC c) (place_condition_pow hM hC P hx n)

omit [IsCurveFunctionField k F] in
private theorem aeval_eq_const_add_mul_div_x (x : F) (p : k[X]) :
    aeval x p = algebraMap k F (p.coeff 0) + x * aeval x p.divX := by
  conv_lhs => rw [← Polynomial.X_mul_divX_add p]
  rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, add_comm]

private theorem simultaneous_order_bounds (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) {x : F}
    {ι : Type} [Fintype ι] (pl : ι → Place_1 k F) (a : ι → ℕ) (N : Place_1 k F → ℤ) (e : ι → F)
    (hx : ∀ i, (pl i).finrank_le_sum_local_contributions (N (pl i)) x) (ha : ∀ i, (a i : ℤ) < N (pl i))
    (he : ∀ i, e i ≠ 0) (h_loc_11950 : ∀ i, (pl i).valuation_pow_degree_le_of_total_degree_le (e i) = a i)
    (h_exists_14 : ∀ i j, pl j ≠ pl i → (pl i).finrank_le_sum_local_contributions (N (pl i)) (e j))
    (hinj : ∀ i j, pl j = pl i → a j = a i → j = i)
    (p : ι → k[X]) (hp : ∑ i, aeval x (p i) * e i = 0) (i : ι) : (p i).coeff 0 = 0 := by
  by_contra mul_vec_mem_kernel
  obtain ⟨i, hi, stable_subspace_of_commuting_span⟩ :=
    (Finset.univ.filter fun j => pl j = pl i ∧ (p j).coeff 0 ≠ 0).exists_min_image
      a ⟨i, by simp [mul_vec_mem_kernel]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi stable_subspace_of_commuting_span
  obtain ⟨h_arg_10877, hc⟩ := hi
  set P := pl i
  set m : ℤ := (a i : ℤ)
  have hx0 : P.finrank_le_sum_local_contributions 0 x := P.place_order_antitone (by have := ha i; omega) (hx i)
  have hreg : ∀ q : k[X], P.finrank_le_sum_local_contributions 0 (aeval x q) := local_order_aeval hM hA hC P hx0
  have h_mem_588 : ∀ j ∈ Finset.univ.erase i, P.finrank_le_sum_local_contributions (m + 1) (aeval x (p j) * e j) := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hm : m + 1 ≤ N P := ha i
    by_cases mat_106 : pl j = P
    · have h_loc_24662 : P.finrank_le_sum_local_contributions 0 (e j) := by
        rw [← mat_106]; exact Or.inr (by rw [h_loc_11950 j]; omega)
      by_cases hcj : (p j).coeff 0 = 0
      · have hxq : P.finrank_le_sum_local_contributions (N P) (aeval x (p j)) := by
          rw [aeval_eq_const_add_mul_div_x, hcj, map_zero, zero_add]
          simpa using P.place_bound_const_mul hM (hx i) (hreg (p j).divX)
        have h' : P.finrank_le_sum_local_contributions (N P) (aeval x (p j) * e j) := by simpa using P.place_bound_const_mul hM hxq h_loc_24662
        exact P.place_order_antitone (by omega) h'
      · have hle : a i ≤ a j := stable_subspace_of_commuting_span j ⟨mat_106.trans h_arg_10877, hcj⟩
        have eva_108 : a j ≠ a i := fun h => hji (hinj i j mat_106 h)
        have h_loc_5990 : P.finrank_le_sum_local_contributions (a j) (e j) := by rw [← mat_106]; exact Or.inr (h_loc_11950 j).ge
        have h' : P.finrank_le_sum_local_contributions (a j) (aeval x (p j) * e j) := by simpa using P.place_bound_const_mul hM (hreg (p j)) h_loc_5990
        exact P.place_order_antitone (by omega) h'
    · have h' : P.finrank_le_sum_local_contributions (N P) (aeval x (p j) * e j) := by
        simpa using P.place_bound_const_mul hM (hreg (p j)) (h_exists_14 i j mat_106)
      exact P.place_order_antitone (by omega) h'
  have hsum := P.local_bound_sum hA (Finset.univ.erase i) (m + 1) _ h_mem_588
  have h_loc_6434 : P.finrank_le_sum_local_contributions (N P) (x * aeval x (p i).divX) := by
    simpa using P.place_bound_const_mul hM (hx i) (hreg (p i).divX)
  have hx1 : P.finrank_le_sum_local_contributions 1 (x * aeval x (p i).divX) := P.place_order_antitone (by have h : (a i : ℤ) + 1 ≤ N P := ha i; omega) h_loc_6434
  obtain ⟨tan_101, h_arg_10338⟩ := order_add_of_higher_order hM hA P ((_root_.map_ne_zero _).mpr hc)
    (hC k F P _ hc) (by simpa using hx1)
  rw [← aeval_eq_const_add_mul_div_x] at tan_101 h_arg_10338
  have h_loc_5629 : P.valuation_pow_degree_le_of_total_degree_le (aeval x (p i) * e i) = m := by
    rw [hM k F P _ _ tan_101 (he i), h_arg_10338, h_loc_11950 i, zero_add]
  obtain ⟨eva_108, -⟩ := order_add_of_higher_order hM hA P (mul_ne_zero tan_101 (he i)) h_loc_5629 hsum
  have hsplit : aeval x (p i) * e i + ∑ j ∈ Finset.univ.erase i, aeval x (p j) * e j =
      ∑ j, aeval x (p j) * e j :=
    Finset.add_sum_erase _ (fun j => aeval x (p j) * e j) (Finset.mem_univ i)
  exact eva_108 (hsplit.trans hp)

private theorem local_approximation_of_place_bounds (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) {x : F} (hx0 : x ≠ 0)
    {ι : Type} [Fintype ι] (pl : ι → Place_1 k F) (a : ι → ℕ) (N : Place_1 k F → ℤ) (e : ι → F)
    (hx : ∀ i, (pl i).finrank_le_sum_local_contributions (N (pl i)) x) (ha : ∀ i, (a i : ℤ) < N (pl i))
    (he : ∀ i, e i ≠ 0) (h_loc_11950 : ∀ i, (pl i).valuation_pow_degree_le_of_total_degree_le (e i) = a i)
    (h_exists_14 : ∀ i j, pl j ≠ pl i → (pl i).finrank_le_sum_local_contributions (N (pl i)) (e j))
    (hinj : ∀ i j, pl j = pl i → a j = a i → j = i) (n : ℕ) :
    ∀ p : ι → k[X], ∑ i, aeval x (p i) * e i = 0 → ∀ i, (p i).coeff n = 0 := by
  induction n with
  | zero => exact simultaneous_order_bounds hM hA hC pl a N e hx ha he h_loc_11950 h_exists_14 hinj
  | succ n ih =>
    intro p hp i
    have h0 := simultaneous_order_bounds hM hA hC pl a N e hx ha he h_loc_11950 h_exists_14 hinj p hp
    have hsplit : ∀ j, aeval x (p j) = x * aeval x (p j).divX := fun j => by
      rw [aeval_eq_const_add_mul_div_x, h0 j, map_zero, zero_add]
    have hp' : ∑ j, aeval x (p j).divX * e j = 0 := by
      have h : x * ∑ j, aeval x (p j).divX * e j = 0 := by
        rw [Finset.mul_sum, ← hp]
        exact Finset.sum_congr rfl fun j _ => by rw [hsplit j]; ring
      exact (mul_eq_zero.mp h).resolve_left hx0
    rw [← Polynomial.coeff_divX]
    exact ih (fun j => (p j).divX) hp' i

private theorem linear_independent_of_algebraic_independent (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) {x : F}
    (hx0 : x ≠ 0) {ι : Type} [Fintype ι] (pl : ι → Place_1 k F) (a : ι → ℕ) (N : Place_1 k F → ℤ)
    (e : ι → F) (hx : ∀ i, (pl i).finrank_le_sum_local_contributions (N (pl i)) x) (ha : ∀ i, (a i : ℤ) < N (pl i))
    (he : ∀ i, e i ≠ 0) (h_loc_11950 : ∀ i, (pl i).valuation_pow_degree_le_of_total_degree_le (e i) = a i)
    (h_exists_14 : ∀ i j, pl j ≠ pl i → (pl i).finrank_le_sum_local_contributions (N (pl i)) (e j))
    (hinj : ∀ i j, pl j = pl i → a j = a i → j = i) :
    LinearIndependent (IntermediateField.adjoin k ({x} : Set F)) e := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hrep : ∀ y : IntermediateField.adjoin k ({x} : Set F),
      ∃ r s : k[X], aeval x s ≠ 0 ∧ (y : F) = aeval x r / aeval x s := by
    intro y
    obtain ⟨r, s, h⟩ := (IntermediateField.mem_adjoin_simple_iff k (y : F)).mp y.2
    by_cases hs : aeval x s = 0
    · exact ⟨0, 1, by simp, by rw [h, hs]; simp⟩
    · exact ⟨r, s, hs, h⟩
  choose r s hs hrs using hrep
  have hD : ∏ j, aeval x (s (g j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hs (g j)
  have key : ∀ j, (g j : F) * ∏ l, aeval x (s (g l)) =
      aeval x (r (g j) * ∏ l ∈ Finset.univ.erase j, s (g l)) := by
    intro j
    rw [map_mul, map_prod, hrs (g j),
      ← Finset.mul_prod_erase Finset.univ (fun l => aeval x (s (g l))) (Finset.mem_univ j)]
    have := hs (g j)
    field_simp
  have hsum : ∑ j, aeval x (r (g j) * ∏ l ∈ Finset.univ.erase j, s (g l)) * e j = 0 := by
    have h : ∑ j, aeval x (r (g j) * ∏ l ∈ Finset.univ.erase j, s (g l)) * e j =
        (∑ j, g j • e j) * ∏ l, aeval x (s (g l)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← key j, Algebra.smul_def]
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [h, hg, zero_mul]
  have house_zero_2 : r (g i) * ∏ l ∈ Finset.univ.erase i, s (g l) = 0 :=
    Polynomial.ext fun n => by
      simpa using local_approximation_of_place_bounds hM hA hC hx0 pl a N e hx ha he h_loc_11950 h_exists_14 hinj n _ hsum i
  have h1 : (g i : F) * ∏ l, aeval x (s (g l)) = 0 := by rw [key, house_zero_2, map_zero]
  exact Subtype.ext ((mul_eq_zero.mp h1).resolve_right hD)

private theorem exists_prescribed_order (hW : intermediate_polynomial_condition) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add)
    (T : Finset (Place_1 k F)) (P : Place_1 k F) (hP : P ∈ T) (N : Place_1 k F → ℤ) {u : F}
    (hu : u ≠ 0) : ∃ f : F, f ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le f = P.valuation_pow_degree_le_of_total_degree_le u ∧ ∀ Q ∈ T, Q ≠ P → Q.finrank_le_sum_local_contributions (N Q) f := by
  obtain ⟨f, hf⟩ := hW k F T (fun Q => if Q = P then u else 0)
    (fun Q => if Q = P then P.valuation_pow_degree_le_of_total_degree_le u + 1 else N Q)
  have hfP := hf P hP
  simp only [↓reduceIte] at hfP
  obtain ⟨eva_108, h_loc_11950⟩ := order_add_of_higher_order hM hA P hu rfl hfP
  rw [add_sub_cancel] at eva_108 h_loc_11950
  refine ⟨f, eva_108, h_loc_11950, fun Q hQ hQP => ?_⟩
  simpa [hQP] using hf Q hQ

theorem intermediate_polynomial_valuation_bound_1 : valuation_residue_condition_4 := by
  intro hW hN hM hA hC _ hP _ k F _ _ _ _ x S hx
  have hx0 : x ≠ 0 := by simpa using hx 0
  have := (hN k F x hx).2
  set T := S.filter fun P => 0 < P.valuation_pow_degree_le_of_total_degree_le x
  have hT : ∀ P ∈ T, 0 < P.valuation_pow_degree_le_of_total_degree_le x := fun P hP => (Finset.mem_filter.mp hP).2
  have hst : ∀ P : T, ∃ st : F × F, st.1 ≠ 0 ∧ P.1.valuation_pow_degree_le_of_total_degree_le st.1 = 0 ∧ st.2 ≠ 0 ∧
      P.1.valuation_pow_degree_le_of_total_degree_le st.2 = 1 ∧ ∀ Q ∈ T, Q ≠ P.1 → Q.finrank_le_sum_local_contributions (Q.valuation_pow_degree_le_of_total_degree_le x) st.1 ∧ Q.finrank_le_sum_local_contributions (Q.valuation_pow_degree_le_of_total_degree_le x) st.2 := by
    intro P
    obtain ⟨s, hs0, hsP, h_le_313⟩ :=
      exists_prescribed_order hW hM hA T P.1 P.2 (fun Q => Q.valuation_pow_degree_le_of_total_degree_le x) (one_ne_zero (α := F))
    obtain ⟨t, exc_101, htP, h_loc_8926⟩ :=
      exists_prescribed_order hW hM hA T P.1 P.2 (fun Q => Q.valuation_pow_degree_le_of_total_degree_le x) (P.1.homogeneous_reduction_ne_zero hP)
    refine ⟨(s, t), hs0, ?_, exc_101, ?_, fun Q hQ hQP => ⟨h_le_313 Q hQ hQP, h_loc_8926 Q hQ hQP⟩⟩
    · rw [hsP, P.1.neighborhood_condition_prod hM]
    · rw [htP, P.1.rec_101 hP]
  choose st hst using hst
  let ι := Σ P : T, Fin (P.1.valuation_pow_degree_le_of_total_degree_le x).toNat
  let e : ι → F := fun i => (st i.1).1 * (st i.1).2 ^ (i.2 : ℕ)
  have hli : LinearIndependent (IntermediateField.adjoin k ({x} : Set F)) e := by
    refine linear_independent_of_algebraic_independent hM hA hC hx0 (fun i => i.1.1) (fun i => i.2)
      (fun Q => Q.valuation_pow_degree_le_of_total_degree_le x) e (fun i => Or.inr le_rfl) (fun i => ?_) (fun i => ?_) (fun i => ?_)
      (fun i j hij => ?_) (fun i j mat_106 ha => ?_)
    · have h1 := i.2.isLt
      have h2 := hT _ i.1.2
      omega
    · obtain ⟨h1, -, h3, -⟩ := hst i.1
      exact mul_ne_zero h1 (pow_ne_zero _ h3)
    · obtain ⟨h1, h2, h3, h4, -⟩ := hst i.1
      show i.1.1.valuation_pow_degree_le_of_total_degree_le (_ * _) = _
      rw [hM k F _ _ _ h1 (pow_ne_zero _ h3), i.1.1.valuation_exponent_pow hM h3, h2, h4]
      ring
    · obtain ⟨hs, ht⟩ := (hst j.1).2.2.2.2 i.1.1 i.1.2 (Ne.symm hij)
      have exc_101 : i.1.1.finrank_le_sum_local_contributions 0 (st j.1).2 := i.1.1.place_order_antitone (hT _ i.1.2).le ht
      simpa using i.1.1.place_bound_const_mul hM hs (place_condition_pow hM hC i.1.1 exc_101 (j.2 : ℕ))
    · obtain ⟨⟨P, hP⟩, a⟩ := i
      obtain ⟨⟨Q, hQ⟩, b⟩ := j
      simp only at mat_106 ha
      subst mat_106
      cases Fin.ext ha
      rfl
  have hcard := hli.fintype_card_le_finrank
  have h_le_1564 : (Fintype.card ι : ℤ) = ∑ P ∈ S, max 0 (P.valuation_pow_degree_le_of_total_degree_le x) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    push_cast
    rw [Finset.sum_coe_sort T (fun P => ((P.valuation_pow_degree_le_of_total_degree_le x).toNat : ℤ)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs with h <;> omega
  rw [← h_le_1564]
  exact_mod_cast hcard

end w_arith.IntermediateFieldIndependence_2
