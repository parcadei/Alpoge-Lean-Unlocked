import P.AdmissibleHeightIndexOfAdaptedBasis_M21329

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V.EffectiveForm_1
open Fintype (card)

namespace uniform_growth_of_height_and_specialization

private theorem add_le_double_exp_succ (h k x : ℕ) : tower_1 (h + k) x = tower_1 h (tower_1 k x) := by
  induction h with
  | zero => simp [AbcStatement_1.tower_1]
  | succ h ih => rw [Nat.add_right_comm, AbcStatement_1.tower_1, ih, AbcStatement_1.tower_1]

private theorem tower_monotone (h : ℕ) : Monotone (tower_1 h) := by
  induction h with
  | zero => exact fun _ _ hab => hab
  | succ h ih => exact fun _ _ hab => Nat.pow_le_pow_right (by norm_num) (ih hab)

private theorem self_le_tower (h x : ℕ) : x ≤ tower_1 h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

private theorem tower_succ_lower_bound (h x : ℕ) : tower_1 h x + 1 ≤ tower_1 h (x + 1) := by
  induction h with
  | zero => simp [AbcStatement_1.tower_1]
  | succ h ih =>
    rw [AbcStatement_1.tower_1, AbcStatement_1.tower_1]
    calc 2 ^ tower_1 h x + 1 ≤ 2 ^ tower_1 h x * 2 := by have := Nat.one_le_two_pow (n := tower_1 h x); omega
      _ = 2 ^ (tower_1 h x + 1) := (pow_succ _ _).symm
      _ ≤ 2 ^ tower_1 h (x + 1) := Nat.pow_le_pow_right   (by norm_num) ih

private theorem two_mul_tower_le_succ (h x : ℕ) : 2 * tower_1 (h + 1) x ≤ tower_1 (h + 1) (x + 1) := by
  rw [AbcStatement_1.tower_1, AbcStatement_1.tower_1]
  calc 2 * 2 ^ tower_1 h x = 2 ^ (tower_1 h x + 1) := by rw [pow_succ, mul_comm]
    _ ≤ 2 ^ tower_1 h (x + 1) := Nat.pow_le_pow_right (by norm_num) (tower_succ_lower_bound h x)

private def top (n d β : ℕ) : ℕ := 10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)

private theorem degree_growth_le_tower (n d β : ℕ) : degree_growth_bound (n + d) β ≤ tower_1 5 (top n d β) := by
  unfold degree_growth_bound top
  rw [show (5 : ℕ) = 4 + 1 from rfl, add_le_double_exp_succ]
  refine tower_monotone 4 ?_
  calc 2 ^ (10 ^ 4 * (n + d + 1) ^ 3) * (β + 1) ≤ 2 ^ (10 ^ 4 * (n + d + 1) ^ 3) * 2 ^ (β + 1) :=
        Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)) := (pow_add _ _ _).symm
    _ = tower_1 1 (10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)) := rfl

private theorem top_add_two_le_cubic {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    top n d (2 * (g + 1)) + 2 ≤ 10 ^ 8 * (g + 1) ^ 3 := by
  have h1 : (n + d + 1) ^ 3 ≤ 8 * (g + 1) ^ 3 := by
    calc (n + d + 1) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (g + 1) ^ 3 := by ring
  have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  unfold top
  nlinarith

private theorem degree_growth_le_dimension_bound {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    degree_growth_bound (n + d) (2 * (g + 1)) ≤ arithmetic_dimension_bound g :=
  (degree_growth_le_tower n d _).trans (tower_monotone 5 (by have := top_add_two_le_cubic hn hd; omega))

private theorem lift_growth_bound {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    2 * (d * (n + 1) + degree_growth_bound (n + d) (2 * (g + 1))) ≤ arithmetic_dimension_bound g := by
  set A := top n d (2 * (g + 1)) with hA
  have hT := degree_growth_le_tower n d (2 * (g + 1))
  rw [← hA] at hT
  have h_loc_18716 : d * (n + 1) ≤ tower_1 5 A := by
    have : d * (n + 1) ≤ A := by
      rw [hA]; unfold top
      have h1 : d * (n + 1) ≤ (n + d + 1) ^ 3 :=
        calc d * (n + 1) ≤ (n + d + 1) * (n + d + 1) := Nat.mul_le_mul (by omega) (by omega)
          _ = (n + d + 1) ^ 2 := by ring
          _ ≤ (n + d + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    exact this.trans (self_le_tower 5 A)
  have h4 : 4 * tower_1 5 A ≤ tower_1 5 (A + 2) := by
    have h1 := two_mul_tower_le_succ 4 A
    have h2 := two_mul_tower_le_succ 4 (A + 1)
    have h3 : 2 * tower_1 5 A ≤ tower_1 5 (A + 1) := h1
    have h_loc_24669 : 2 * tower_1 5 (A + 1) ≤ tower_1 5 (A + 2) := h2
    omega
  have hB : tower_1 5 (A + 2) ≤ arithmetic_dimension_bound g := tower_monotone 5 (top_add_two_le_cubic hn hd)
  set T := tower_1 5 A
  set S := degree_growth_bound (n + d) (2 * (g + 1))
  omega

private theorem coe_107 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have key : ∀ (R : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)), R.support ⊆ s →
      ∑ a ∈ R.support, (R.coeff a).natAbs = ∑ a ∈ s, (R.coeff a).natAbs := fun R s h =>
    Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]
  rw [key (P + Q) (P.support ∪ Q.support) support_add, key P _ Finset.subset_union_left,
    key Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [AddMonoidAlgebra.coeff_add]; exact Int.natAbs_add_le _ _

private theorem sum_nat_abs_coeff_neg {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (-P).support, ((-P).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  simp [support_neg]

private theorem coeff_norm_one_add_sum_variables {σ : Type} {n : ℕ} (f : Fin n → σ) :
    ∑ a ∈ (1 + ∑ i, X (f i) : MvPolynomial σ ℤ).support,
      ((1 + ∑ i, X (f i) : MvPolynomial σ ℤ).coeff a).natAbs ≤ n + 1 := by
  classical
  let c : MvPolynomial σ ℤ → ℕ := fun P => ∑ a ∈ P.support, (P.coeff a).natAbs
  have hsum : c (∑ i, X (f i)) ≤ ∑ i, c (X (f i)) :=
    Finset.le_sum_of_subadditive c (by simp [c]) (coe_107) _ _
  have hX : ∀ i, c (X (f i)) = 1 := fun i => by simp [c, support_X]
  have h1 : c 1 = 1 := by simp [c]
  calc c (1 + ∑ i, X (f i)) ≤ c 1 + c (∑ i, X (f i)) := coe_107 _ _
    _ ≤ 1 + ∑ i, c (X (f i)) := by rw [h1]; exact Nat.add_le_add_left hsum 1
    _ = n + 1 := by simp [hX, add_comm]

private theorem total_degree_one_add_sum_vars_le {σ : Type} {n : ℕ} (f : Fin n → σ) :
    (1 + ∑ i, X (f i) : MvPolynomial σ ℤ).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [totalDegree_X]

private theorem bounded_one_add_sum_vars {σ : Type} {n b : ℕ} (hb : n + 1 ≤ b) (f : Fin n → σ) :
    Bounded_1 b (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) :=
  ⟨(total_degree_one_add_sum_vars_le f).trans (by omega),
    (coeff_norm_one_add_sum_variables f).trans (hb.trans (Nat.lt_two_pow_self).le)⟩

private theorem degree_coeff_bound_variable {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded_1 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X i).le.trans hb, ?_⟩
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem one_add_sum_var_ne_zero {σ : Type} {n : ℕ} (f : Fin n → σ) :
    (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) ≠ 0 := by
  classical
  intro h
  have := congrArg (fun P : MvPolynomial σ ℤ => P.coeff 0) h
  simp [coeff_zero_X] at this

private def augmented_coordinate_polynomial (n : ℕ) (k : Option (Fin n)) : MvPolynomial (Option (Fin n)) ℤ :=
  k.elim (1 + ∑ i, X (some i)) fun i => X (some i)

private def alg_hom_eq_of_separable_pow (n : ℕ) (k : Option (Fin n)) : MvPolynomial (Option (Fin n)) ℤ := X none - augmented_coordinate_polynomial n k

private theorem bounded_augmented_coordinate {n b : ℕ} (hb : n + 2 ≤ b) (k : Option (Fin n)) : Bounded_1 b (alg_hom_eq_of_separable_pow n k) := by
  classical
  have exists_weighted_homogeneous_monic_relation : (augmented_coordinate_polynomial n k).totalDegree ≤ 1 := by
    cases k with
    | none => exact total_degree_one_add_sum_vars_le _
    | some i => exact (totalDegree_X _).le
  have hc : ∑ a ∈ (augmented_coordinate_polynomial n k).support, ((augmented_coordinate_polynomial n k).coeff a).natAbs ≤ n + 1 := by
    cases k with
    | none => exact coeff_norm_one_add_sum_variables _
    | some i => simp [augmented_coordinate_polynomial, support_X]
  refine ⟨(totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) (by omega)), ?_⟩
  unfold alg_hom_eq_of_separable_pow
  rw [sub_eq_add_neg]
  refine (coe_107 _ _).trans ?_
  rw [sum_nat_abs_coeff_neg]
  have hX : ∑ a ∈ (X none : MvPolynomial (Option (Fin n)) ℤ).support,
      ((X none : MvPolynomial (Option (Fin n)) ℤ).coeff a).natAbs = 1 := by simp [support_X]
  rw [hX]
  exact le_trans (b := b) (by omega) (Nat.lt_two_pow_self).le

private def valuation_monomial_lt_comparison {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (k : Option (Fin n)) : F :=
  k.elim (1 + ∑ i, x i) x

private def optional_coordinate_index {n : ℕ} (k : Option (Fin n)) (t : Fin n) : Option (Fin n) :=
  if some t = k then none else some t

private def augmented_coordinate_entry {F : Type} [Field F] {n : ℕ} (s : Fin n) (k : Option (Fin n)) : F :=
  k.elim 1 fun i => if s = i then 1 else 0

private theorem det_augmented_eq_one {F : Type} [Field F] {n : ℕ} (k : Option (Fin n)) :
    (Matrix.of fun s t : Fin n => (augmented_coordinate_entry s (optional_coordinate_index k t) : F)).det = 1 := by
  cases k with
  | none =>
    have : (Matrix.of fun s t : Fin n => (augmented_coordinate_entry s (optional_coordinate_index none t) : F)) = 1 := by
      ext s t
      simp [augmented_coordinate_entry, optional_coordinate_index, Matrix.one_apply]
    rw [this, Matrix.det_one]
  | some j =>
    have : (Matrix.of fun s t : Fin n => (augmented_coordinate_entry s (optional_coordinate_index (some j) t) : F)) =
        1 + Matrix.replicateCol Unit (fun s => if s = j then (0 : F) else 1) *
          Matrix.replicateRow Unit (Pi.single j (1 : F)) := by
      ext s t
      by_cases ht : t = j
      · subst ht
        by_cases hs : s = t
        · subst hs; simp [augmented_coordinate_entry, optional_coordinate_index, Matrix.mul_apply]
        · simp [augmented_coordinate_entry, optional_coordinate_index, Matrix.mul_apply, hs]
      · simp [augmented_coordinate_entry, optional_coordinate_index, Matrix.one_apply, Matrix.mul_apply, ht]
    rw [this]
    exact (Matrix.det_one_add_replicateCol_mul_replicateRow _ _).trans (by simp)

private theorem augmented_minor_eq_div {F : Type} [Field F] {n : ℕ} (z : Option (Fin n) → F) (hz : ∀ k, z k ≠ 0)
    (k : Option (Fin n)) : coordinate_minor z augmented_coordinate_entry (optional_coordinate_index k) = z k / ∏ k', z k' := by
  have hM : (Matrix.of fun s t => augmented_coordinate_entry s (optional_coordinate_index k t) / z (optional_coordinate_index k t)) =
      (Matrix.of fun s t : Fin n => (augmented_coordinate_entry s (optional_coordinate_index k t) : F)) *
        Matrix.diagonal fun t => (z (optional_coordinate_index k t))⁻¹ := by
    ext s t
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [coordinate_minor, hM, Matrix.det_mul, det_augmented_eq_one, Matrix.det_diagonal, one_mul,
    Finset.prod_inv_distrib, Fintype.prod_option]
  have hP : ∏ t, z (some t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hz _
  cases k with
  | none =>
    simp only [optional_coordinate_index, reduceCtorEq, ite_false]
    field_simp [hz none]
  | some j =>
    have h1 : ∏ t, z (optional_coordinate_index (some j) t) = z none * ∏ t ∈ Finset.univ.erase j, z (some t) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp [optional_coordinate_index]
      · exact Finset.prod_congr rfl fun t ht => by simp [optional_coordinate_index, Finset.ne_of_mem_erase ht]
    have h2 : ∏ t, z (some t) = z (some j) * ∏ t ∈ Finset.univ.erase j, z (some t) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have hE : ∏ t ∈ Finset.univ.erase j, z (some t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hz _
    rw [h1, h2]
    field_simp [hz none, hz (some j), hE]

private theorem log_height_signed_eq_zero {F ι : Type} [Field F] [NumberField F] [Finite ι] (y : ι → F)
    (hy : ∀ e, y e = 0 ∨ y e = 1 ∨ y e = -1) (e₀ : ι) (he₀ : y e₀ = 1) : logHeight y = 0 := by
  have eva_108 : y ≠ 0 := fun h => one_ne_zero (he₀.symm.trans (congrFun h e₀))
  have wed_100 : ∀ v : AbsoluteValue F ℝ, ⨆ e, v (y e) = 1 := by
    intro v
    have : Nonempty ι := ⟨e₀⟩
    refine le_antisymm (ciSup_le fun e => ?_) (le_ciSup_of_le (Finite.bddAbove_range _) e₀ (by simp [he₀]))
    rcases hy e with h | h | h <;> simp [h]
  rw [logHeight_eq_log_mulHeight, Height.mulHeight_eq eva_108]
  simp [wed_100]

private def augmented_matrix_entry_2 {F : Type} [Field F] (n : ℕ) (e : Fin (n + 1) × Option (Fin n)) : F :=
  if e.1 = 0 then e.2.elim 1 fun _ => -1 else e.2.elim 0 fun i => if e.1 = i.succ then 1 else 0

private theorem log_height_cons_one_le_1 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) :
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ finrank ℚ F * Real.log (n + 1) + logHeight (valuation_monomial_lt_comparison x) := by
  have hA : logHeight (augmented_matrix_entry_2 (F := F) n) = 0 := by
    refine log_height_signed_eq_zero _ (fun e => ?_) (0, none) (by simp [augmented_matrix_entry_2])
    rcases e with ⟨j, _ | i⟩
    · by_cases hj : j = 0 <;> simp [augmented_matrix_entry_2, hj]
    · by_cases hj : j = 0
      · simp [augmented_matrix_entry_2, hj]
      · by_cases h : j = i.succ <;> simp [augmented_matrix_entry_2, hj, h]
  have hy : (fun j => ∑ k, augmented_matrix_entry_2 n (j, k) * valuation_monomial_lt_comparison x k) = (Fin.cons 1 x : Fin (n + 1) → F) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [augmented_matrix_entry_2, valuation_monomial_lt_comparison, Fintype.sum_option]
    | succ i => simp [augmented_matrix_entry_2, valuation_monomial_lt_comparison, Fintype.sum_option, Fin.succ_ne_zero]
  have h := logHeight_linearMap_apply_le (augmented_matrix_entry_2 (F := F) n) (valuation_monomial_lt_comparison x)
  rw [hy, hA, totalWeight_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at h
  push_cast at h
  linarith

private theorem log_residue_norm_nonneg {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : 0 ≤ AffineRatioCover.log_residue_norm w := by
  have hn : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)

private theorem finite_places_ne_one_on_one_add_sum_or_coords {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, valuation_monomial_lt_comparison x k ≠ 0) : {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}.Finite := by
  refine (Set.finite_iUnion fun k => Set.finite_coe_iff.mp (FinitePlace.hasFiniteMulSupport (hz k))).subset ?_
  rintro w (h | ⟨i, h⟩)
  · exact Set.mem_iUnion.2 ⟨none, h⟩
  · exact Set.mem_iUnion.2 ⟨some i, h⟩

private theorem exists_finite_derivation_family {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, valuation_monomial_lt_comparison x k ≠ 0) :
    ∃ (a : InfinitePlace F → Fin n → Option (Fin n)) (b : FinitePlace F → Fin n → Option (Fin n)),
      (∀ w, coordinate_minor (valuation_monomial_lt_comparison x) augmented_coordinate_entry (a w) ≠ 0) ∧ (∀ w, coordinate_minor (valuation_monomial_lt_comparison x) augmented_coordinate_entry (b w) ≠ 0) ∧
      logHeight (valuation_monomial_lt_comparison x) - ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
        AffineRatioCover.log_residue_norm w ≤ adelic_height (coordinate_minor (valuation_monomial_lt_comparison x) augmented_coordinate_entry) (fun I s => valuation_monomial_lt_comparison x (I s)) a b := by
  set z := valuation_monomial_lt_comparison x with h_arg_1171
  set P := ∏ k, z k with h_loc_20177
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hz k
  set J : Option (Fin n) → F := fun k => z k / P with h_loc_2352
  have blo_104 : ∀ k, J k ≠ 0 := fun k => div_ne_zero (hz k) hP
  have hJ' : ∀ k, coordinate_minor z augmented_coordinate_entry (optional_coordinate_index k) = J k := augmented_minor_eq_div z hz
  choose kronecker_mul_vec_apply_1 hkv using fun v : InfinitePlace F => exists_eq_ciSup_of_finite (f := fun k => v (J k))
  choose kw h_le_3285 using fun w : FinitePlace F => exists_eq_ciSup_of_finite (f := fun k => w (J k))
  refine ⟨fun v => optional_coordinate_index (kronecker_mul_vec_apply_1 v), fun w => optional_coordinate_index (kw w), fun v => by rw [hJ']; exact blo_104 _,
    fun w => by rw [hJ']; exact blo_104 _, ?_⟩
  have hfin := finite_places_ne_one_on_one_add_sum_or_coords x hz
  set S := hfin.toFinset with hS
  have hN : ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), AffineRatioCover.log_residue_norm w =
      ∑ w ∈ S, AffineRatioCover.log_residue_norm w := finsum_mem_eq_finite_toFinset_sum _ hfin
  have hlo_168 : ∀ w ∉ S, ∀ k, w (z k) = 1 := by
    intro w hw k
    rw [hS, Set.Finite.mem_toFinset] at hw
    simp only [Set.mem_ofPred_eq, not_or, not_exists, not_not] at hw
    cases k with
    | none => exact hw.1
    | some i => exact hw.2 i
  have h_loc_4243 : ∀ w ∉ S, ⨆ k, w (J k) = 1 := by
    intro w hw
    have hwP : w P = 1 := by rw [h_loc_20177, map_prod]; exact Finset.prod_eq_one fun k _ => hlo_168 w hw k
    simp [h_loc_2352, map_div₀, hlo_168 w hw, hwP]
  have h_loc_6915 : ∀ v : InfinitePlace F, 0 < ⨆ k, v (J k) := fun v =>
    (v.pos_iff.2 (blo_104 none)).trans_le (le_ciSup (f := fun k => v (J k)) (Finite.bddAbove_range _) none)
  have h_loc_77 : ∀ w : FinitePlace F, 0 < ⨆ k, w (J k) := fun w =>
    (FinitePlace.pos_iff.2 (blo_104 none)).trans_le (le_ciSup (f := fun k => w (J k)) (Finite.bddAbove_range _) none)
  have hH : logHeight z = ∑ v : InfinitePlace F, v.mult * Real.log (⨆ k, v (J k)) +
      ∑ w ∈ S, Real.log (⨆ k, w (J k)) := by
    have h_loc_7022 : J = P⁻¹ • z := funext fun k => by simp [h_loc_2352, div_eq_inv_mul]
    have h_loc_16021 : J ≠ 0 := fun h => blo_104 none (congrFun h none)
    rw [← logHeight_smul_eq_logHeight z (inv_ne_zero hP), ← h_loc_7022, logHeight_eq_log_mulHeight,
      NumberField.mulHeight_eq h_loc_16021, finprod_eq_prod_of_mulSupport_subset _ (s := S) ?_,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (h_loc_6915 v).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (h_loc_77 w).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (h_loc_6915 v).ne'), Real.log_prod (fun w _ => (h_loc_77 w).ne')]
    · simp only [Real.log_pow]
    · intro w hw
      by_contra h_loc_23872
      exact hw (h_loc_4243 w h_loc_23872)
  have main : ∀ c : FinitePlace F → ℝ, (∀ w, c w ≤ AffineRatioCover.log_residue_norm w) → (∀ w ∉ S, c w = 0) →
      logHeight z - ∑ w ∈ S, AffineRatioCover.log_residue_norm w ≤
        ∑ v : InfinitePlace F, v.mult * Real.log (⨆ k, v (J k)) + ∑ᶠ w, (Real.log (⨆ k, w (J k)) - c w) := by
    intro c hc hc0
    rw [finsum_eq_sum_of_support_subset _ (s := S) ?_, hH, Finset.sum_sub_distrib]
    · linarith [Finset.sum_le_sum fun w (_ : w ∈ S) => hc w]
    · intro w hw
      by_contra h_loc_23872
      exact hw (by simp [h_loc_4243 w h_loc_23872, hc0 w h_loc_23872])
  rw [adelic_height]
  simp only [hJ', hkv, h_le_3285]
  rw [hN]
  refine main _ (fun w => ?_) (fun w hw => ?_)
  · split_ifs
    · exact le_rfl
    · exact log_residue_norm_nonneg w
  · simp [hlo_168 w hw]

private theorem log_height_coord_le_cons {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) (i : Fin n) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
  have h : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
    funext j
    fin_cases j <;> simp
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _


private theorem relation_polynomial_eq_sub {n : ℕ} (k : Option (Fin n)) : collapse_dual_numbers (alg_hom_eq_of_separable_pow n) k =
    X (Sum.inr k) - k.elim (1 + ∑ i, X (Sum.inl i)) (fun i => X (Sum.inl i)) := by
  cases k <;> simp [collapse_dual_numbers, alg_hom_eq_of_separable_pow, augmented_coordinate_polynomial, map_sum]

private theorem tangent_augmented_graph {F : Type} [Field F] {n : ℕ} (x : Fin n → F) :
    Tangent_1 (collapse_dual_numbers (alg_hom_eq_of_separable_pow n)) (Sum.elim x (valuation_monomial_lt_comparison x))
      (fun s => Sum.elim (fun t => if s = t then (1 : F) else 0) fun k => augmented_coordinate_entry s k) := by
  classical
  refine ⟨fun k => ?_, ?_, fun s t => rfl, fun s k => ?_⟩
  · cases k <;> simp [relation_polynomial_eq_sub, valuation_monomial_lt_comparison, map_sum]
  · have hM : (Matrix.of fun i j : Option (Fin n) =>
        aeval (Sum.elim x (valuation_monomial_lt_comparison x)) (pderiv (Sum.inr j) (collapse_dual_numbers (alg_hom_eq_of_separable_pow n) i))) = 1 := by
      ext i j
      cases i <;> simp [relation_polynomial_eq_sub, pderiv_X, Pi.single_apply, Matrix.one_apply, map_sum, eq_comm]
    rw [hM, Matrix.det_one]
    exact one_ne_zero
  · cases k <;> simp [relation_polynomial_eq_sub, pderiv_X, Pi.single_apply, map_sum, Fintype.sum_sum_type,
      augmented_coordinate_entry, Finset.sum_ite_eq, Finset.filter_eq']

private theorem effective_form_bound_mono {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : Bounded_1 e H) (he : e ≤ e') :
    Bounded_1 e' H :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩


private theorem fac_100 {g n d : ℕ} {Y N L S T FS s c : ℝ} (hY : 0 ≤ Y) (hS1 : S ≤ n * Y)
    (hc : Y ≤ d * Real.log (n + 1) + T) (hei_109 : T - N ≤ FS)
    (height_linear_forms_le : FS ≤ (1 / 2 ^ (2 * (g + 1)) : ℝ) * S + (L + s)) (h_le_6746 : (n : ℝ) * (g + 2) ≤ 2 ^ (2 * (g + 1)))
    (hs : 0 ≤ s) (hC : 2 * ((d : ℝ) * (n + 1) + s) ≤ c) :
    Y ≤ (1 + 1 / (g + 1 : ℝ)) * (N + L) + c := by
  have exh_100 : Real.log (n + 1) ≤ n + 1 := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  set α : ℝ := 1 / 2 ^ (2 * (g + 1)) with h_loc_7181
  have hα0 : 0 ≤ α := by positivity
  have h_le_4205 : α * n ≤ 1 / (g + 2) := by
    rw [h_loc_7181, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h_le_481 : α * S ≤ 1 / (g + 2) * Y :=
    (mul_le_mul_of_nonneg_left hS1 hα0).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h_le_4205 hY)
  set K : ℝ := d * Real.log (n + 1) + s with h_loc_10744
  have hle_124 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hK0 : 0 ≤ K := by positivity
  have h_le_5877 : Y - 1 / (g + 2) * Y ≤ (N + L) + K := by linarith
  have h_le_5311 : Y ≤ (1 + 1 / (g + 1 : ℝ)) * ((N + L) + K) := by
    have local_valuation_transfer_of_variable_family : Y = (1 + 1 / (g + 1 : ℝ)) * (Y - 1 / (g + 2) * Y) := by
      field_simp
      ring
    rw [local_valuation_transfer_of_variable_family]
    exact mul_le_mul_of_nonneg_left h_le_5877 (by positivity)
  have h_loc_1026 : (d : ℝ) * Real.log (n + 1) ≤ d * (n + 1) := mul_le_mul_of_nonneg_left exh_100 (Nat.cast_nonneg d)
  have h2 : (1 + 1 / (g + 1 : ℝ)) * K ≤ c := by
    have h_loc_6483 : 1 / (g + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    calc (1 + 1 / (g + 1 : ℝ)) * K ≤ 2 * K := mul_le_mul_of_nonneg_right (by linarith) hK0
      _ ≤ 2 * ((d : ℝ) * (n + 1) + s) := by rw [h_loc_10744]; linarith
      _ ≤ c := hC
  rw [mul_add] at h_le_5311
  linarith

end uniform_growth_of_height_and_specialization

open uniform_growth_of_height_and_specialization in
theorem number_field_valuation_of_dimension_bound : uniform_growth_of_height_and_specialization := by
  intro _ hD g n hn F _ _ h_loc_10630 x
  have h_loc_20745 : g + 2 ≤ arithmetic_dimension_bound g := by
    unfold arithmetic_dimension_bound
    have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    exact (show g + 2 ≤ 10 ^ 8 * (g + 1) ^ 3 by linarith).trans (self_le_tower 5 _)
  by_cases hz : ∃ k, valuation_monomial_lt_comparison x k = 0
  · left
    obtain ⟨k, hk⟩ := hz
    generalize arithmetic_dimension_bound g = c at h_loc_20745
    cases k with
    | none =>
      refine ⟨1 + ∑ i, X i, one_add_sum_var_ne_zero id, bounded_one_add_sum_vars (by omega) id, ?_⟩
      simpa [valuation_monomial_lt_comparison] using hk
    | some i =>
      exact ⟨X i, X_ne_zero i, degree_coeff_bound_variable (by omega) i, by simpa [valuation_monomial_lt_comparison] using hk⟩
  push Not at hz
  clear h_loc_20745
  have hg1 : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  have hsq : 2 ^ (2 * (g + 1)) = 2 ^ (g + 1) * 2 ^ (g + 1) := by rw [two_mul, pow_add]
  have h_le_6746 : n * (g + 2) ≤ 2 ^ (2 * (g + 1)) := by rw [hsq]; nlinarith
  have hn2 : n + 2 ≤ 2 ^ (2 * (g + 1)) := by rw [hsq]; nlinarith
  have hQ := hD n (2 * (g + 1)) (Fin n) (Option (Fin n)) (alg_hom_eq_of_separable_pow n) (by simp) (by simp; omega) (bounded_augmented_coordinate hn2) F
    (Sum.elim x (valuation_monomial_lt_comparison x)) _ (tangent_augmented_graph x)
  clear hD
  rcases hQ with hE | szp_100
  · left
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := hE
    exact ⟨H, h_ne_zero_173, effective_form_bound_mono h_loc_24104 (degree_growth_le_dimension_bound hn h_loc_10630), h_loc_17913⟩
  right
  obtain ⟨a, b, ha, hb, hei_109⟩ := exists_finite_derivation_family x hz
  have height_linear_forms_le := szp_100 (fun w => Sum.inr ∘ a w) (fun w => Sum.inr ∘ b w) ha hb
  clear szp_100
  change adelic_height (coordinate_minor (valuation_monomial_lt_comparison x) augmented_coordinate_entry) (fun I s => valuation_monomial_lt_comparison x (I s)) a b ≤
    (1 / 2 ^ (2 * (g + 1)) : ℝ) * ∑ i, logHeight₁ (x i) +
      (Real.log |(discr F : ℝ)| + (degree_growth_bound (n + finrank ℚ F) (2 * (g + 1)) : ℝ)) at height_linear_forms_le
  have hC := lift_growth_bound hn h_loc_10630
  generalize degree_growth_bound (n + finrank ℚ F) (2 * (g + 1)) = s at hC height_linear_forms_le
  generalize arithmetic_dimension_bound g = c at hC ⊢
  have hS1 : ∑ i, logHeight₁ (x i) ≤ n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => log_height_coord_le_cons x i
  exact fac_100 (logHeight_nonneg _) hS1 (log_height_cons_one_le_1 x) hei_109 height_linear_forms_le (by exact_mod_cast h_le_6746)
    (Nat.cast_nonneg _) (by exact_mod_cast hC)

end w_arith.V.number_field_polynomial_2
