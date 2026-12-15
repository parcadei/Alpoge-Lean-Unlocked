import P.PolynomialLogHeightBound_M33156

noncomputable section
namespace w_arith.FieldPointFunctor.fueter_polya_assertion
open NumberField Height MvPolynomial Module w_arith.V w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open w_arith.V.EffectiveForm_1 (Bounded_1 Exceptional_1 Tangent_1 coordinate_minor)
open Fintype (card)

def valuation_monomial_lt_comparison {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (k : Option (Fin n)) : F :=
  k.elim (1 + ∑ i, x i) x

def optional_coordinate_index {n : ℕ} (k : Option (Fin n)) (t : Fin n) : Option (Fin n) :=
  if some t = k then none else some t

def augmented_coordinate_entry {F : Type} [Field F] {n : ℕ} (s : Fin n) (k : Option (Fin n)) : F :=
  k.elim 1 fun i => if s = i then 1 else 0

theorem det_augmented_eq_one {F : Type} [Field F] {n : ℕ} (k : Option (Fin n)) :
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

theorem augmented_minor_eq_div {F : Type} [Field F] {n : ℕ} (z : Option (Fin n) → F) (hz : ∀ k, z k ≠ 0)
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

theorem log_height_signed_eq_zero {F ι : Type} [Field F] [NumberField F] [Finite ι] (y : ι → F)
    (hy : ∀ e, y e = 0 ∨ y e = 1 ∨ y e = -1) (e₀ : ι) (he₀ : y e₀ = 1) : logHeight y = 0 := by
  have eva_108 : y ≠ 0 := fun h => one_ne_zero (he₀.symm.trans (congrFun h e₀))
  have wed_100 : ∀ v : AbsoluteValue F ℝ, ⨆ e, v (y e) = 1 := by
    intro v
    have : Nonempty ι := ⟨e₀⟩
    refine le_antisymm (ciSup_le fun e => ?_) (le_ciSup_of_le (Finite.bddAbove_range _) e₀ (by simp [he₀]))
    rcases hy e with h | h | h <;> simp [h]
  rw [logHeight_eq_log_mulHeight, Height.mulHeight_eq eva_108]
  simp [wed_100]

def augmented_matrix_entry_2 {F : Type} [Field F] (n : ℕ) (e : Fin (n + 1) × Option (Fin n)) : F :=
  if e.1 = 0 then e.2.elim 1 fun _ => -1 else e.2.elim 0 fun i => if e.1 = i.succ then 1 else 0

theorem log_height_cons_one_le_1 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) :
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

theorem log_residue_norm_nonneg {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : 0 ≤ AffineRatioCover.log_residue_norm w := by
  have hn : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)

theorem finite_places_ne_one_on_one_add_sum_or_coords {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, valuation_monomial_lt_comparison x k ≠ 0) : {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}.Finite := by
  refine (Set.finite_iUnion fun k => Set.finite_coe_iff.mp (FinitePlace.hasFiniteMulSupport (hz k))).subset ?_
  rintro w (h | ⟨i, h⟩)
  · exact Set.mem_iUnion.2 ⟨none, h⟩
  · exact Set.mem_iUnion.2 ⟨some i, h⟩

theorem exists_finite_derivation_family {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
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

theorem log_height_coord_le_cons {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) (i : Fin n) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
  have h : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
    funext j
    fin_cases j <;> simp
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

end w_arith.FieldPointFunctor.fueter_polya_assertion
