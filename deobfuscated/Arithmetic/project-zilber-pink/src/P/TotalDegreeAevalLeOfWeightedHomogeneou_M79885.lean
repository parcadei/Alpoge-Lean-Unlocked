module

public import P.WittSimpleRootLiftModTruncation_M20604

@[expose] public section

open Polynomial

namespace w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc

section h_arg_6557

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem coeff_iterate_verschiebung (c : WittVector p S) (j i : ℕ) :
    ((WittVector.verschiebung)^[j] c).coeff i = if j ≤ i then c.coeff (i - j) else 0 := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => simp [WittVector.verschiebung_coeff_zero]
    | succ i =>
      rw [WittVector.verschiebung_coeff_succ, ih]
      by_cases h : j ≤ i
      · rw [if_pos h, if_pos (by omega), Nat.add_sub_add_right]
      · rw [if_neg h, if_neg (by omega)]

theorem teichmuller_coeff (t : S) (i : ℕ) :
    (WittVector.teichmuller p t).coeff i = if i = 0 then t else 0 := by
  cases i with
  | zero => simp [WittVector.teichmuller_coeff_zero]
  | succ i => simp [WittVector.teichmuller_coeff_pos p t (i + 1) (Nat.succ_pos i)]

theorem truncate_eq_of_coeff_eq {x y : WittVector p S} {j : ℕ} (h : ∀ i ≤ j, x.coeff i = y.coeff i) :
    WittVector.truncate (j + 1) x = WittVector.truncate (j + 1) y := by
  apply TruncatedWittVector.ext
  intro i
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  exact h i (Nat.lt_succ_iff.mp i.2)

theorem coeff_eq_of_truncate_eq_1 {x y : WittVector p S} {j : ℕ}
    (h : WittVector.truncate (j + 1) x = WittVector.truncate (j + 1) y) : x.coeff j = y.coeff j := by
  have h' := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) h
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h'

theorem eval_coeff_congr (g : (WittVector p S)[X]) {x y : WittVector p S} {j : ℕ}
    (h : ∀ i ≤ j, x.coeff i = y.coeff i) : (g.eval x).coeff j = (g.eval y).coeff j := by
  apply coeff_eq_of_truncate_eq_1
  rw [← eval₂_at_apply, ← eval₂_at_apply, truncate_eq_of_coeff_eq h]

theorem coeff_add_shifted_teichmuller (x : WittVector p S) (t : S) (j i : ℕ) :
    (WittVector.mk p (fun k => if k < j then x.coeff k else 0) +
        (WittVector.verschiebung)^[j] (WittVector.teichmuller p t)).coeff i =
      if i < j then x.coeff i else if i = j then t else 0 := by
  rw [WittVector.coeff_add_of_disjoint]
  · rw [coeff_iterate_verschiebung, teichmuller_coeff, WittVector.coeff_mk]
    by_cases h : i < j
    · rw [if_pos h, if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_neg h, if_pos (by omega), zero_add]
      by_cases h' : i = j
      · rw [if_pos (by omega), if_pos h']
      · rw [if_neg (by omega), if_neg h']
  · intro k
    rw [coeff_iterate_verschiebung, WittVector.coeff_mk]
    by_cases h : k < j
    · exact Or.inr (if_neg (by omega))
    · exact Or.inl (if_neg h)

theorem coeff_add_iterate_verschiebung (x c : WittVector p S) (j : ℕ) :
    (x + (WittVector.verschiebung)^[j] c).coeff j = x.coeff j + c.coeff 0 := by
  set y := WittVector.mk p (fun k => if k < j then x.coeff k else 0)
  set V := (WittVector.verschiebung : WittVector p S →+ WittVector p S)
  have hx : WittVector.truncate (j + 1) x =
      WittVector.truncate (j + 1) (y + V^[j] (WittVector.teichmuller p (x.coeff j))) := by
    apply truncate_eq_of_coeff_eq
    intro i hi
    rw [coeff_add_shifted_teichmuller]
    by_cases h : i < j
    · rw [if_pos h]
    · rw [if_neg h, if_pos (by omega), show i = j by omega]
  have hV : ∀ c : WittVector p S, WittVector.truncate (j + 1) (V^[j] c) =
      WittVector.truncate (j + 1) (V^[j] (WittVector.teichmuller p (c.coeff 0))) := by
    intro c
    apply truncate_eq_of_coeff_eq
    intro i hi
    rw [coeff_iterate_verschiebung, coeff_iterate_verschiebung]
    by_cases h : j ≤ i
    · rw [if_pos h, if_pos h, show i - j = 0 by omega, WittVector.teichmuller_coeff_zero]
    · rw [if_neg h, if_neg h]
  have hs : WittVector.truncate (j + 1) (V^[j] (WittVector.teichmuller p (x.coeff j) +
      WittVector.teichmuller p (c.coeff 0))) =
      WittVector.truncate (j + 1) (V^[j] (WittVector.teichmuller p (x.coeff j + c.coeff 0))) := by
    rw [hV, WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  have trace_bound_of_entry_bounds : WittVector.truncate (j + 1) (x + V^[j] c) =
      WittVector.truncate (j + 1) (y + V^[j] (WittVector.teichmuller p (x.coeff j + c.coeff 0))) := by
    rw [map_add, hx, hV c, map_add, add_assoc, ← map_add (WittVector.truncate (j + 1)),
      ← iterate_map_add, hs, ← map_add]
  rw [coeff_eq_of_truncate_eq_1 trace_bound_of_entry_bounds, coeff_add_shifted_teichmuller, if_neg (lt_irrefl j), if_pos rfl]

theorem iterate_verschiebung_mul_1 (x w : WittVector p S) (j : ℕ) :
    (WittVector.verschiebung)^[j] x * w =
      (WittVector.verschiebung)^[j] (x * (WittVector.frobenius)^[j] w) := by
  induction j generalizing x w with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← WittVector.verschiebung_mul_frobenius, ih,
      ← Function.iterate_succ_apply (⇑WittVector.frobenius), Function.iterate_succ_apply' (⇑WittVector.verschiebung)]

theorem iterate_frobenius_coeff_zero [CharP S p] (w : WittVector p S) (j : ℕ) :
    ((WittVector.frobenius)^[j] w).coeff 0 = w.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem eval_coeff_truncation [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ} (hj : 0 < j) :
    (g.eval θ).coeff j = (g.eval (WittVector.mk p fun i => if i < j then θ.coeff i else 0)).coeff j +
      θ.coeff j * ((derivative (g.map WittVector.constantCoeff)).eval (θ.coeff 0)) ^ p ^ j := by
  set y := WittVector.mk p fun i => if i < j then θ.coeff i else 0 with hy
  set h := (WittVector.verschiebung)^[j] (WittVector.teichmuller p (θ.coeff j)) with hh
  have h1 : (g.eval θ).coeff j = (g.eval (y + h)).coeff j := by
    apply eval_coeff_congr
    intro i hi
    rw [hy, hh, coeff_add_shifted_teichmuller]
    by_cases hij : i < j
    · rw [if_pos hij]
    · rw [if_neg hij, if_pos (by omega), show i = j by omega]
  obtain ⟨k, hk⟩ := binomExpansion g y h
  have hV : (derivative g).eval y * h + k * h ^ 2 = (WittVector.verschiebung)^[j]
      (WittVector.teichmuller p (θ.coeff j) * (WittVector.frobenius)^[j] ((derivative g).eval y) +
        WittVector.teichmuller p (θ.coeff j) * (WittVector.frobenius)^[j] (h * k)) := by
    rw [iterate_map_add, ← iterate_verschiebung_mul_1, ← iterate_verschiebung_mul_1]
    ring
  have log_height_linear_family : h.coeff 0 = 0 := by
    rw [hh, coeff_iterate_verschiebung, if_neg (by omega)]
  have hd : ((derivative g).eval y).coeff 0 = (derivative (g.map WittVector.constantCoeff)).eval (θ.coeff 0) := by
    rw [← WittVector.constantCoeff_apply, ← eval₂_at_apply, derivative_map, eval_map,
      WittVector.constantCoeff_apply, hy, WittVector.coeff_mk, if_pos hj]
  rw [h1, hk, add_assoc, hV, coeff_add_iterate_verschiebung, WittVector.add_coeff_zero,
    WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero,
    iterate_frobenius_coeff_zero, iterate_frobenius_coeff_zero, WittVector.mul_coeff_zero, log_height_linear_family, zero_mul, hd,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero, add_zero]

end h_arg_6557


section Weights

open MvPolynomial

variable (p : ℕ) [Fact p.Prime]

theorem weighted_homogeneous_of_recurrence {σ : Type} (w : σ → ℕ) (e : ℕ)
    (F R : ℕ → MvPolynomial σ ℤ) (hF : ∀ n, bind₁ F (wittPolynomial p ℤ n) = R n)
    (hR : ∀ n, IsWeightedHomogeneous w (R n) (e * p ^ n)) (n : ℕ) :
    IsWeightedHomogeneous w (F n) (e * p ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hsum : bind₁ F (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ F), bind₁_X_right]
  rw [hF, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hsum
  have hei_109 : IsWeightedHomogeneous w (∑ i ∈ Finset.range n, MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i)) (e * p ^ n) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul ((ih i hi').pow (p ^ (n - i)))
    convert h using 1
    rw [zero_add, smul_eq_mul, mul_left_comm, ← pow_add, Nat.sub_add_cancel hi'.le]
  have heq : MvPolynomial.C ((p : ℤ) ^ n) * F n = R n - ∑ i ∈ Finset.range n, MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i) := by
    rw [hsum]
    ring
  have htop : MvPolynomial.C ((p : ℤ) ^ n) * F n ∈ weightedHomogeneousSubmodule ℤ w (e * p ^ n) := by
    rw [heq]
    exact Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule ℤ w _ _).mpr (hR n))
      ((mem_weightedHomogeneousSubmodule ℤ w _ _).mpr hei_109)
  intro m hm
  apply (mem_weightedHomogeneousSubmodule ℤ w _ _).mp htop
  rw [MvPolynomial.coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm

def pair_weight (δ ε : ℕ) : Fin 2 × ℕ → ℕ := fun x => (if x.1 = 0 then δ else ε) * p ^ x.2

omit [Fact p.Prime] in
theorem weighted_homogeneous_renamed_witt_polynomial (δ ε : ℕ) (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (pair_weight p δ ε) (rename (Prod.mk b) (wittPolynomial p ℤ n))
      ((if b = 0 then δ else ε) * p ^ n) := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, rename_C, map_pow (rename (Prod.mk b)), rename_X]
  have h := (isWeightedHomogeneous_C (pair_weight p δ ε) ((p : ℤ) ^ i)).mul
    ((isWeightedHomogeneous_X ℤ (pair_weight p δ ε) (b, i)).pow (p ^ (n - i)))
  convert h using 1
  simp only [pair_weight]
  rw [zero_add, smul_eq_mul, mul_left_comm, ← pow_add, Nat.sub_add_cancel hi']

theorem witt_add_weighted_homogeneous (δ n : ℕ) :
    IsWeightedHomogeneous (pair_weight p δ δ) (WittVector.wittAdd p n) (δ * p ^ n) := by
  refine weighted_homogeneous_of_recurrence p (pair_weight p δ δ) δ (WittVector.wittAdd p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) + rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 + X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_add, bind₁_X_right, bind₁_X_right]
  · have h0 := weighted_homogeneous_renamed_witt_polynomial p δ δ 0 n
    have h1 := weighted_homogeneous_renamed_witt_polynomial p δ δ 1 n
    rw [ite_self] at h0 h1
    exact h0.add h1

theorem witt_mul_weighted_homogeneous (δ ε n : ℕ) :
    IsWeightedHomogeneous (pair_weight p δ ε) (WittVector.wittMul p n) ((δ + ε) * p ^ n) := by
  refine weighted_homogeneous_of_recurrence p (pair_weight p δ ε) (δ + ε) (WittVector.wittMul p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 * X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_mul, bind₁_X_right, bind₁_X_right]
  · have h0 := weighted_homogeneous_renamed_witt_polynomial p δ ε 0 n
    have h1 := weighted_homogeneous_renamed_witt_polynomial p δ ε 1 n
    rw [if_pos rfl] at h0
    rw [if_neg (by decide)] at h1
    rw [add_mul]
    exact h0.mul h1

theorem total_degree_aeval_le_of_weighted_homogeneous {τ σ k : Type} [CommRing k] (F : MvPolynomial τ ℤ) (f : τ → MvPolynomial σ k)
    (w : τ → ℕ) {D : ℕ} (hF : IsWeightedHomogeneous w F D) (hf : ∀ v, (f v).totalDegree ≤ w v) :
    (aeval f F).totalDegree ≤ D := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [eq_intCast, ← map_intCast (C : k →+* MvPolynomial σ k), totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (f i ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i * w i :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))
    _ = D := by
        rw [← hF (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
        simp only [smul_eq_mul]

variable {p} {σ k : Type} [CommRing k]

def witt_degree_condition (δ : ℕ) (x : WittVector p (MvPolynomial σ k)) : Prop := ∀ i, (x.coeff i).totalDegree ≤ δ * p ^ i

omit [Fact p.Prime] in
theorem witt_degree_condition.mono {δ δ' : ℕ} {x : WittVector p (MvPolynomial σ k)} (h : witt_degree_condition δ x) (hδ : δ ≤ δ') :
    witt_degree_condition δ' x :=
  fun i => (h i).trans (Nat.mul_le_mul_right _ hδ)

theorem witt_degree_condition.add {δ : ℕ} {x y : WittVector p (MvPolynomial σ k)} (hx : witt_degree_condition δ x) (hy : witt_degree_condition δ y) :
    witt_degree_condition δ (x + y) := by
  intro i
  rw [WittVector.add_coeff]
  refine total_degree_aeval_le_of_weighted_homogeneous _ _ (pair_weight p δ δ) (witt_add_weighted_homogeneous p δ i) ?_
  rintro ⟨b, l⟩
  fin_cases b
  · simpa [pair_weight] using hx l
  · simpa [pair_weight] using hy l

theorem witt_degree_condition.mul {δ ε : ℕ} {x y : WittVector p (MvPolynomial σ k)} (hx : witt_degree_condition δ x) (hy : witt_degree_condition ε y) :
    witt_degree_condition (δ + ε) (x * y) := by
  intro i
  rw [WittVector.mul_coeff]
  refine total_degree_aeval_le_of_weighted_homogeneous _ _ (pair_weight p δ ε) (witt_mul_weighted_homogeneous p δ ε i) ?_
  rintro ⟨b, l⟩
  fin_cases b
  · simpa [pair_weight] using hx l
  · simpa [pair_weight] using hy l

theorem witt_degree_zero : witt_degree_condition 0 (0 : WittVector p (MvPolynomial σ k)) := by
  intro i
  simp [WittVector.zero_coeff]

theorem witt_degree_one : witt_degree_condition 0 (1 : WittVector p (MvPolynomial σ k)) := by
  intro i
  cases i with
  | zero => simp [WittVector.one_coeff_zero]
  | succ i => simp

theorem witt_degree_condition.pow {δ : ℕ} {x : WittVector p (MvPolynomial σ k)} (hx : witt_degree_condition δ x) (m : ℕ) :
    witt_degree_condition (m * δ) (x ^ m) := by
  induction m with
  | zero => simpa using witt_degree_one
  | succ m ih =>
    rw [pow_succ, add_mul, one_mul]
    exact ih.mul hx

theorem witt_degree_sum {ι : Type} (s : Finset ι) (x : ι → WittVector p (MvPolynomial σ k)) {δ : ℕ}
    (hx : ∀ l ∈ s, witt_degree_condition δ (x l)) : witt_degree_condition δ (∑ l ∈ s, x l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_degree_zero.mono (Nat.zero_le δ)
  | insert l s hl ih =>
    rw [Finset.sum_insert hl]
    exact (hx l (Finset.mem_insert_self l s)).add (ih fun l' hl' => hx l' (Finset.mem_insert_of_mem hl'))

end Weights


section Universal

variable (p : ℕ) [Fact p.Prime] (r n : ℕ)

noncomputable def universal_witt_vector (l : ℕ) : WittVector p (MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p)) :=
  WittVector.mk p fun i => if h : l < r ∧ i < n then MvPolynomial.X (some (some (⟨l, h.1⟩, ⟨i, h.2⟩))) else 0

noncomputable def universal_witt_polynomial : (WittVector p (MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p)))[X] :=
  X ^ r + ∑ l ∈ Finset.range r, C (universal_witt_vector p r n l) * X ^ l

noncomputable def recursive_witt_coordinate_polynomial : ℕ → MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p)
  | 0 => MvPolynomial.X (some none)
  | j + 1 => -MvPolynomial.X none ^ p ^ (j + 1) *
      ((universal_witt_polynomial p r n).eval (WittVector.mk p fun i => if i < j + 1 then recursive_witt_coordinate_polynomial i else 0)).coeff (j + 1)
termination_by j => j
decreasing_by all_goals assumption

noncomputable def polynomial_witt_vector (j : ℕ) : WittVector p (MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p)) :=
  WittVector.mk p fun i => if i < j then recursive_witt_coordinate_polynomial p r n i else 0

theorem witt_eval_coeff_succ (j : ℕ) :
    recursive_witt_coordinate_polynomial p r n (j + 1) = -MvPolynomial.X none ^ p ^ (j + 1) *
      ((universal_witt_polynomial p r n).eval (polynomial_witt_vector p r n (j + 1))).coeff (j + 1) := by
  rw [recursive_witt_coordinate_polynomial, polynomial_witt_vector]

theorem witt_degree_universal_coeff (l : ℕ) : witt_degree_condition 1 (universal_witt_vector p r n l) := by
  intro i
  rw [universal_witt_vector, WittVector.coeff_mk]
  split_ifs
  · rw [MvPolynomial.totalDegree_X, one_mul]
    exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  · simp

theorem witt_degree_eval {B : ℕ} {y : WittVector p (MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p))}
    (hy : witt_degree_condition B y) : witt_degree_condition (r * B + 1) ((universal_witt_polynomial p r n).eval y) := by
  rw [universal_witt_polynomial, eval_add, eval_pow, eval_X, eval_finset_sum]
  refine ((hy.pow r).mono (Nat.le_succ _)).add (witt_degree_sum _ _ fun l hl => ?_)
  rw [eval_mul, eval_C, eval_pow, eval_X]
  refine ((witt_degree_universal_coeff p r n l).mul (hy.pow l)).mono ?_
  have := Finset.mem_range.mp hl
  have : l * B ≤ r * B := Nat.mul_le_mul_right _ this.le
  omega

theorem total_degree_witt_coordinate_le (j : ℕ) : (recursive_witt_coordinate_polynomial p r n j).totalDegree ≤ (2 * r + 2) ^ (j + 1) * p ^ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  cases j with
  | zero =>
    rw [recursive_witt_coordinate_polynomial, MvPolynomial.totalDegree_X]
    simp
  | succ j =>
    set B := (2 * r + 2) ^ (j + 1) with hB
    have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
    have hT : witt_degree_condition B (polynomial_witt_vector p r n (j + 1)) := by
      intro i
      rw [polynomial_witt_vector, WittVector.coeff_mk]
      split_ifs with hi
      · refine (ih i hi).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
      · simp
    have hc := witt_degree_eval p r n hT (j + 1)
    rw [witt_eval_coeff_succ, neg_mul, MvPolynomial.totalDegree_neg]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X_pow]
    have hlo_102 : r * B + 2 ≤ (2 * r + 2) * B := by nlinarith
    calc p ^ (j + 1) + (((universal_witt_polynomial p r n).eval (polynomial_witt_vector p r n (j + 1))).coeff (j + 1)).totalDegree
        ≤ p ^ (j + 1) + (r * B + 1) * p ^ (j + 1) := Nat.add_le_add_left hc _
      _ = (r * B + 2) * p ^ (j + 1) := by ring
      _ ≤ (2 * r + 2) * B * p ^ (j + 1) := Nat.mul_le_mul_right _ hlo_102
      _ = (2 * r + 2) ^ (j + 1 + 1) * p ^ (j + 1) := by rw [hB, pow_succ]; ring

end Universal


section Lift

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem witt_lift_of_derivative_unit {S : Type} [CommRing S] [Algebra (ZMod p) S] [CharP S p]
    (g : (WittVector p S)[X]) (a u : S) (Θ : WittVector p S) (hg : g.Monic) (hr : g.natDegree = r)
    (hu : u * (derivative (g.map WittVector.constantCoeff)).eval a = 1) (ha : Θ.coeff 0 = a)
    (wed_100 : ∀ j < n, (g.eval Θ).coeff j = 0) (j : ℕ) (hj : j < n) :
    Θ.coeff j = MvPolynomial.aeval (fun o : Option (Option (Fin r × Fin n)) =>
        o.elim u fun o' => o'.elim a fun li => (g.coeff li.1).coeff li.2) (recursive_witt_coordinate_polynomial p r n j) := by
  set φ := MvPolynomial.aeval (R := ZMod p) (fun o : Option (Option (Fin r × Fin n)) =>
    o.elim u fun o' => o'.elim a fun li => (g.coeff li.1).coeff li.2) with hφ
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  cases j with
  | zero => simp [hφ, recursive_witt_coordinate_polynomial, ha]
  | succ j =>
    set y := WittVector.mk p fun i => if i < j + 1 then Θ.coeff i else 0 with hy
    have is_unit_of_matrix_base_change : WittVector.map φ.toRingHom (polynomial_witt_vector p r n (j + 1)) = y := by
      apply WittVector.ext
      intro i
      rw [WittVector.map_coeff, polynomial_witt_vector, WittVector.coeff_mk, hy, WittVector.coeff_mk]
      split_ifs with hi
      · exact (ih i hi (by omega)).symm
      · exact map_zero _
    have h_loc_14253 : ∀ l ∈ Finset.range r, WittVector.truncate (j + 2) (WittVector.map φ.toRingHom (universal_witt_vector p r n l)) =
        WittVector.truncate (j + 2) (g.coeff l) := by
      intro l hl
      apply truncate_eq_of_coeff_eq
      intro i hi
      rw [WittVector.map_coeff, universal_witt_vector, WittVector.coeff_mk, dif_pos ⟨Finset.mem_range.mp hl, by omega⟩]
      simp [hφ]
    have hU : (universal_witt_polynomial p r n).map (WittVector.map φ.toRingHom) =
        X ^ r + ∑ l ∈ Finset.range r, C (WittVector.map φ.toRingHom (universal_witt_vector p r n l)) * X ^ l := by
      simp [universal_witt_polynomial, Polynomial.map_sum]
    have hgs := hg.as_sum
    rw [hr] at hgs
    have trace_bound_of_entry_bounds : WittVector.truncate (j + 2) (((universal_witt_polynomial p r n).map (WittVector.map φ.toRingHom)).eval y) =
        WittVector.truncate (j + 2) (g.eval y) := by
      rw [hU, hgs]
      simp only [eval_add, eval_pow, eval_X, eval_finset_sum, eval_mul, eval_C, map_add, map_pow, map_sum, map_mul]
      congr 1
      exact Finset.sum_congr rfl fun l hl => by rw [h_loc_14253 l hl]
    have hG : φ (((universal_witt_polynomial p r n).eval (polynomial_witt_vector p r n (j + 1))).coeff (j + 1)) = (g.eval y).coeff (j + 1) := by
      change φ.toRingHom _ = _
      rw [← WittVector.map_coeff, ← eval₂_at_apply, is_unit_of_matrix_base_change, ← eval_map]
      exact coeff_eq_of_truncate_eq_1 trace_bound_of_entry_bounds
    have h_loc_9143 := eval_coeff_truncation g Θ (j := j + 1) (Nat.succ_pos j)
    rw [wed_100 (j + 1) hj, ha] at h_loc_9143
    have hq : u ^ p ^ (j + 1) * ((derivative (g.map WittVector.constantCoeff)).eval a) ^ p ^ (j + 1) = 1 := by
      rw [← mul_pow, hu, one_pow]
    rw [witt_eval_coeff_succ, map_mul, map_neg, map_pow, hG]
    have hX : φ (MvPolynomial.X none) = u := by simp [hφ]
    rw [hX]
    linear_combination (-u ^ p ^ (j + 1)) * h_loc_9143 - Θ.coeff (j + 1) * hq

end Lift

theorem polynomial_comparison_theorem : polynomial_degree_condition_113 := by
  intro p _ r n
  refine ⟨recursive_witt_coordinate_polynomial p r n, total_degree_witt_coordinate_le p r n, ?_⟩
  intro S _ _ g a u Θ hg hr hu ha wed_100 j hj
  cases subsingleton_or_nontrivial S with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (ZMod p) S).injective p
    exact witt_lift_of_derivative_unit g a u Θ hg hr hu ha wed_100 j hj

end w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc
