import P.IterateUpperBound_M49271

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open NumberField Height MvPolynomial Module w_arith.V
open w_arith.V.EffectiveForm_1 (Num_100 Lift Bounded_1 Exceptional_1 Tangent_1 coordinate_minor)
open Fintype (card)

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

private theorem bounded_one_add_sum_vars {σ : Type} {n b : ℕ} (hb : n + 1 ≤ b) (f : Fin n → σ) :
    Bounded_1 b (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) := by
  refine ⟨?_, (coeff_norm_one_add_sum_variables f).trans (hb.trans (Nat.lt_two_pow_self).le)⟩
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [totalDegree_X]; omega

private theorem degree_coeff_bound_variable {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded_1 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X i).le.trans hb, ?_⟩
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem bounded_of_variable_or_constant {σ : Type} (b : ℕ) : Bounded_1 b (1 : MvPolynomial σ ℤ) := by
  exact ⟨by simp, by simpa using Nat.one_le_two_pow⟩

private theorem one_add_sum_var_ne_zero {σ : Type} {n : ℕ} (f : Fin n → σ) :
    (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) ≠ 0 := by
  classical
  intro h
  have := congrArg (fun P : MvPolynomial σ ℤ => P.coeff 0) h
  simp [coeff_zero_X] at this

private theorem self_le_of_prime_power_window_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem iterate_le_iterate_of_le_2 {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  refine (hG.1.iterate i) ?_
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (ih (Nat.le_add_right i m)).trans (self_le_of_prime_power_window_1 hG _)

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

private theorem effective_form_bound_mono {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : Bounded_1 e H) (he : e ≤ e') :
    Bounded_1 e' H :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩

private theorem degree_growth_le_dimension_bound {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : G ((g + 2) ^ 2) ≤ G' g := by
  have h1 : (g + 2) ^ 2 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hL.1.2 g)
  calc G ((g + 2) ^ 2) ≤ G^[2] g := hL.1.1 h1
    _ ≤ G^[99] g := iterate_le_iterate_of_le_2 hL.1 (by norm_num) g
    _ ≤ G' g := hL.2 g

private theorem log_height_coord_le_cons {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) (i : Fin n) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
  have h : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
    funext j
    fin_cases j <;> simp
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _


private theorem four_mul_apply_sq_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 4 * G ((g + 2) ^ 2) ≤ G' g := by
  have hG := hL.1
  have h1 : (g + 2) ^ 2 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h2 : G ((g + 2) ^ 2) ≤ G (G g) := hG.1 h1
  have h4 : ∀ c, 4 * c ≤ G c := fun c =>
    le_trans (by nlinarith) ((Nat.pow_le_pow_right (by omega) (by omega) : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2)).trans
      (hG.2 c))
  calc 4 * G ((g + 2) ^ 2) ≤ G (G (G g)) := (Nat.mul_le_mul_left 4 h2).trans (h4 _)
    _ = G^[3] g := rfl
    _ ≤ G^[99] g := iterate_le_iterate_of_le_2 hG (by norm_num) g
    _ ≤ G' g := hL.2 g

private theorem log_add_complexity_le_lift (hT : dedekind_factorial_bound_context_condition) {G G' : ℕ → ℕ} (hL : Lift G G') {g n : ℕ}
    (hn : n ≤ g) (F : Type) [Field F] [NumberField F] :
    2 * Real.log (n + 1) + 2 * recursive_complexity_bound (G ((g + 2) ^ 2)) F ≤ recursive_complexity_bound (G' g) F := by
  obtain ⟨-, hmono, homogeneous_component_eq_self_1, -, hmul⟩ := hT F
  set c := G ((g + 2) ^ 2)
  have mem_bot_of_is_algebraic : g + 1 ≤ c :=
    le_trans (by nlinarith) (self_le_of_prime_power_window_1 hL.1 ((g + 2) ^ 2))
  have exh_100 : Real.log (n + 1) ≤ c := by
    have h1 : Real.log (n + 1) ≤ n + 1 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h2 : ((n : ℝ) + 1) ≤ c := by exact_mod_cast (Nat.succ_le_succ hn).trans mem_bot_of_is_algebraic
    linarith
  have hc : (c : ℝ) ≤ recursive_complexity_bound c F := homogeneous_component_eq_self_1 c
  have h4 := hmul c 4
  have hm := hmono (4 * c) (G' g) (four_mul_apply_sq_le_lift hL g)
  push_cast at h4
  linarith

theorem exponent_growth_of_polynomial_lift_1 : exponent_growth_of_polynomial_lift := by
  intro hT G G' hL hQ g n hn F _ _ x
  have hG := hL.1
  have h_le_7478 : g + 2 ≤ G' g := by
    have h1 : g + 2 ≤ G g := (Nat.le_self_pow (by omega) _).trans (hG.2 g)
    exact h1.trans ((iterate_le_iterate_of_le_2 hG (by norm_num : 1 ≤ 99) g).trans (hL.2 g))
  by_cases hz : ∃ k, valuation_monomial_lt_comparison x k = 0
  · left
    obtain ⟨k, hk⟩ := hz
    cases k with
    | none =>
      refine ⟨1 + ∑ i, X i, one_add_sum_var_ne_zero id, bounded_one_add_sum_vars (by omega) id, ?_⟩
      simpa [valuation_monomial_lt_comparison] using hk
    | some i =>
      exact ⟨X i, X_ne_zero i, degree_coeff_bound_variable (by omega) i, by simpa [valuation_monomial_lt_comparison] using hk⟩
  push Not at hz
  have hQ' := hQ ((g + 2) ^ 2) (Fin n) Empty (Option (Fin n)) (fun e => e.elim)
    (fun k => k.elim (1 + ∑ i, X (Sum.inl i)) fun i => X (Sum.inl i)) (fun _ => 1)
    (by simp; nlinarith) (fun e => e.elim)
    (fun k => by
      cases k with
      | none => exact ⟨bounded_one_add_sum_vars (by nlinarith) _, bounded_of_variable_or_constant _⟩
      | some i => exact ⟨degree_coeff_bound_variable (by nlinarith) _, bounded_of_variable_or_constant _⟩)
    F (Sum.elim x fun e => e.elim) (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim)
    (valuation_monomial_lt_comparison x) augmented_coordinate_entry
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun k => by cases k <;> simp [valuation_monomial_lt_comparison])
    (fun s k => by
      cases k with
      | none => simp [augmented_coordinate_entry, Fintype.sum_sum_type, pderiv_X, Pi.single_apply, Finset.filter_eq']
      | some i => simp [augmented_coordinate_entry, pderiv_X, Pi.single_apply])
  rcases hQ' with hE | szp_100
  · left
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := hE
    exact ⟨H, h_ne_zero_173, effective_form_bound_mono h_loc_24104 (degree_growth_le_dimension_bound hL g), h_loc_17913⟩
  right
  obtain ⟨a, b, ha, hb, hei_109⟩ := exists_finite_derivation_family x hz
  have height_linear_forms_le := szp_100 a b ha hb
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at height_linear_forms_le
  set Y := logHeight (Fin.cons 1 x : Fin (n + 1) → F)
  set N := ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), AffineRatioCover.log_residue_norm w
  set d := finrank ℚ F
  set T₀ := recursive_complexity_bound (G ((g + 2) ^ 2)) F
  set T := recursive_complexity_bound (G' g) F
  have hY : 0 ≤ Y := logHeight_nonneg _
  have hN : 0 ≤ N := finsum_nonneg fun w => finsum_nonneg fun _ => log_residue_norm_nonneg w
  have hS1 : ∑ i, logHeight₁ (x i) ≤ n * Y := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => log_height_coord_le_cons x i
  have hc := log_height_cons_one_le_1 x
  set α : ℝ := 1 / ((((g + 2) ^ 2 : ℕ) : ℝ) + 1) with h_loc_7181
  have hα0 : 0 ≤ α := by positivity
  have h_le_4205 : α * n ≤ 1 / (g + 2) := by
    have hng : (n : ℝ) * (g + 2) ≤ (((g + 2) ^ 2 : ℕ) : ℝ) + 1 := by
      have : n * (g + 2) ≤ (g + 2) ^ 2 + 1 := by nlinarith
      exact_mod_cast this
    rw [h_loc_7181, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h_le_481 : α * ∑ i, logHeight₁ (x i) ≤ 1 / (g + 2) * Y :=
    (mul_le_mul_of_nonneg_left hS1 hα0).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h_le_4205 hY)
  have hle_124 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hT₀ : 0 ≤ T₀ := (Nat.cast_nonneg _).trans ((hT F).2.2.1 _)
  set K : ℝ := d * Real.log (n + 1) + d * T₀ with h_loc_10744
  have hK0 : 0 ≤ K := by positivity
  have h_le_5877 : Y - 1 / (g + 2) * Y ≤ N + K := by
    have := hc
    linarith
  have h_le_5311 : Y ≤ (1 + 1 / (g + 1 : ℝ)) * (N + K) := by
    have local_valuation_transfer_of_variable_family : Y = (1 + 1 / (g + 1 : ℝ)) * (Y - 1 / (g + 2) * Y) := by
      field_simp
      ring
    rw [local_valuation_transfer_of_variable_family]
    exact mul_le_mul_of_nonneg_left h_le_5877 (by positivity)
  have hB := log_add_complexity_le_lift hT hL hn F
  have h2 : (1 + 1 / (g + 1 : ℝ)) * K ≤ d * T := by
    have hg1 : 1 / (g + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    calc (1 + 1 / (g + 1 : ℝ)) * K ≤ 2 * K := mul_le_mul_of_nonneg_right (by linarith) hK0
      _ = d * (2 * Real.log (n + 1) + 2 * T₀) := by rw [h_loc_10744]; ring
      _ ≤ d * T := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg d)
  nlinarith

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
