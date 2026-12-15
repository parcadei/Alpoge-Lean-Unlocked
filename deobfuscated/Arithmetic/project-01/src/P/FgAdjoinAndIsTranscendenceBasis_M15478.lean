module
public import P.FgAdjoinAndIsTranscendenceBasis_M46863

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Polynomial

section h_arg_7016

variable {σ : Type*}

def coefficient_complexity_1 (P : (MvPolynomial σ ℤ)[X]) : ℕ := ∑ n ∈ P.support, coefficient_bound (P.coeff n)

def bounded_polynomial_over_mv_polynomials (D B : ℕ) (P : (MvPolynomial σ ℤ)[X]) : Prop :=
  P.natDegree ≤ D ∧ (∀ n, (P.coeff n).totalDegree ≤ D) ∧ coefficient_complexity_1 P ≤ B

private theorem coefficient_complexity_eq_sum_2 {P : (MvPolynomial σ ℤ)[X]} {s : Finset ℕ}
    (h : P.support ⊆ s) : coefficient_complexity_1 P = ∑ n ∈ s, coefficient_bound (P.coeff n) := by
  unfold coefficient_complexity_1
  refine Finset.sum_subset h fun n _ hn => ?_
  rw [notMem_support_iff.mp hn, coefficient_bound_zero]

theorem coefficient_bound_le_complexity (P : (MvPolynomial σ ℤ)[X]) (n : ℕ) :
    coefficient_bound (P.coeff n) ≤ coefficient_complexity_1 P := by
  by_cases hn : n ∈ P.support
  · exact Finset.single_le_sum (f := fun n => coefficient_bound (P.coeff n)) (fun _ _ => Nat.zero_le _) hn
  · rw [notMem_support_iff.mp hn, coefficient_bound_zero]
    exact Nat.zero_le _

theorem coefficient_complexity_add_le_1 (P Q : (MvPolynomial σ ℤ)[X]) :
    coefficient_complexity_1 (P + Q) ≤ coefficient_complexity_1 P + coefficient_complexity_1 Q := by
  classical
  rw [coefficient_complexity_eq_sum_2 (s := P.support ∪ Q.support) support_add,
    coefficient_complexity_eq_sum_2 (s := P.support ∪ Q.support) Finset.subset_union_left,
    coefficient_complexity_eq_sum_2 (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [coeff_add]; exact coefficient_bound_add _ _

@[simp] theorem coefficient_complexity_neg_2 (P : (MvPolynomial σ ℤ)[X]) : coefficient_complexity_1 (-P) = coefficient_complexity_1 P := by
  simp [coefficient_complexity_1, support_neg]

theorem coefficient_complexity_sum_le_1 {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X]) :
    coefficient_complexity_1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coefficient_complexity_1 (f i) := by
  classical
  refine Finset.induction_on s (by simp [coefficient_complexity_1]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (coefficient_complexity_add_le_1 _ _).trans (Nat.add_le_add_left ih _)

theorem coefficient_complexity_const_mul_x_pow (p : MvPolynomial σ ℤ) (n : ℕ) :
    coefficient_complexity_1 (C p * X ^ n) = coefficient_bound p := by
  rw [coefficient_complexity_eq_sum_2 (support_C_mul_X_pow_subset n p), Finset.sum_singleton,
    coeff_C_mul_X_pow]
  simp

theorem coefficient_complexity_mul_le_1 (P Q : (MvPolynomial σ ℤ)[X]) :
    coefficient_complexity_1 (P * Q) ≤ coefficient_complexity_1 P * coefficient_complexity_1 Q := by
  classical
  have hP := P.as_sum_support_C_mul_X_pow
  have hQ := Q.as_sum_support_C_mul_X_pow
  calc coefficient_complexity_1 (P * Q)
      = coefficient_complexity_1 ((∑ i ∈ P.support, C (P.coeff i) * X ^ i) *
          ∑ j ∈ Q.support, C (Q.coeff j) * X ^ j) := by rw [← hP, ← hQ]
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support,
          coefficient_complexity_1 (C (P.coeff i) * X ^ i * (C (Q.coeff j) * X ^ j)) := by
        rw [Finset.sum_mul_sum]
        exact (coefficient_complexity_sum_le_1 _ _).trans (Finset.sum_le_sum fun i _ => coefficient_complexity_sum_le_1 _ _)
    _ = ∑ i ∈ P.support, ∑ j ∈ Q.support, coefficient_bound (P.coeff i * Q.coeff j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [show C (P.coeff i) * X ^ i * (C (Q.coeff j) * X ^ j) =
          C (P.coeff i * Q.coeff j) * X ^ (i + j) by rw [C_mul, pow_add]; ring,
          coefficient_complexity_const_mul_x_pow]
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support, coefficient_bound (P.coeff i) * coefficient_bound (Q.coeff j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => coefficient_bound_mul_le _ _
    _ = coefficient_complexity_1 P * coefficient_complexity_1 Q := by rw [coefficient_complexity_1, coefficient_complexity_1, Finset.sum_mul_sum]

end h_arg_7016

namespace bounded_polynomial_over_mv_polynomials

variable {σ : Type*} {D D' B B' : ℕ} {P Q : (MvPolynomial σ ℤ)[X]}

theorem mono (h : bounded_polynomial_over_mv_polynomials D B P) (hD : D ≤ D') (hB : B ≤ B') : bounded_polynomial_over_mv_polynomials D' B' P :=
  ⟨h.1.trans hD, fun n => (h.2.1 n).trans hD, h.2.2.trans hB⟩

theorem coeff (h : bounded_polynomial_over_mv_polynomials D B P) (n : ℕ) : bounded_mv_polynomial D B (P.coeff n) := by
  exact ⟨h.2.1 n, (coefficient_bound_le_complexity P n).trans h.2.2⟩

private theorem bounded_constant_mul_x_pow {p : MvPolynomial σ ℤ} (h : bounded_mv_polynomial D B p) (n : ℕ) :
    bounded_polynomial_over_mv_polynomials (max D n) B (Polynomial.C p * Polynomial.X ^ n) := by
  refine ⟨(natDegree_C_mul_X_pow_le p n).trans (le_max_right _ _), fun m => ?_, ?_⟩
  · rw [coeff_C_mul_X_pow]
    split_ifs
    · exact h.1.trans (le_max_left _ _)
    · simp
  · rw [coefficient_complexity_const_mul_x_pow]
    exact h.2

theorem exists_bounded_local_ideal_expansion (D B : ℕ) : bounded_polynomial_over_mv_polynomials D B (0 : (MvPolynomial σ ℤ)[X]) := by
  exact ⟨by simp, fun n => by simp, by simp [coefficient_complexity_1]⟩

theorem tendsto_of_flat_valuation_transfer (D : ℕ) : bounded_polynomial_over_mv_polynomials D 1 (1 : (MvPolynomial σ ℤ)[X]) := by
  simpa using bounded_constant_mul_x_pow (bounded_mv_polynomial.tendsto_of_flat_valuation_transfer (σ := σ) D) 0

theorem C {p : MvPolynomial σ ℤ} (h : bounded_mv_polynomial D B p) : bounded_polynomial_over_mv_polynomials D B (Polynomial.C p) := by
  simpa using bounded_constant_mul_x_pow h 0

theorem power_series_condition_map (D : ℕ) (c : ℤ) : bounded_polynomial_over_mv_polynomials D c.natAbs (c : (MvPolynomial σ ℤ)[X]) := by
  rw [← map_intCast (Polynomial.C (R := MvPolynomial σ ℤ)) c]
  simpa using bounded_constant_mul_x_pow (bounded_mv_polynomial.power_series_condition_map (σ := σ) D c) 0

theorem X : bounded_polynomial_over_mv_polynomials 1 1 (Polynomial.X : (MvPolynomial σ ℤ)[X]) := by
  simpa using bounded_constant_mul_x_pow (bounded_mv_polynomial.tendsto_of_flat_valuation_transfer (σ := σ) 1) 1

theorem bounded_const_mul_x_pow {p : MvPolynomial σ ℤ} (h : bounded_mv_polynomial D B p) (n : ℕ) :
    bounded_polynomial_over_mv_polynomials (max D n) B (Polynomial.C p * Polynomial.X ^ n) := by
  exact bounded_constant_mul_x_pow h n

theorem add (hP : bounded_polynomial_over_mv_polynomials D B P) (hQ : bounded_polynomial_over_mv_polynomials D' B' Q) :
    bounded_polynomial_over_mv_polynomials (max D D') (B + B') (P + Q) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le_max hP.1 hQ.1), fun n => ?_,
    (coefficient_complexity_add_le_1 _ _).trans (Nat.add_le_add hP.2.2 hQ.2.2)⟩
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max (hP.2.1 n) (hQ.2.1 n))

theorem exi_106 (hP : bounded_polynomial_over_mv_polynomials D B P) : bounded_polynomial_over_mv_polynomials D B (-P) := by
  refine ⟨by rw [natDegree_neg]; exact hP.1, fun n => ?_, by rw [coefficient_complexity_neg_2]; exact hP.2.2⟩
  rw [coeff_neg, MvPolynomial.totalDegree_neg]
  exact hP.2.1 n

theorem fg_adjoin_and_is_transcendence_basis (hP : bounded_polynomial_over_mv_polynomials D B P) (hQ : bounded_polynomial_over_mv_polynomials D' B' Q) :
    bounded_polynomial_over_mv_polynomials (max D D') (B + B') (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.exi_106

theorem mul (hP : bounded_polynomial_over_mv_polynomials D B P) (hQ : bounded_polynomial_over_mv_polynomials D' B' Q) :
    bounded_polynomial_over_mv_polynomials (D + D') (B * B') (P * Q) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hP.1 hQ.1), fun n => ?_,
    (coefficient_complexity_mul_le_1 _ _).trans (Nat.mul_le_mul hP.2.2 hQ.2.2)⟩
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hP.2.1 _) (hQ.2.1 _))

theorem pow (hP : bounded_polynomial_over_mv_polynomials D B P) (n : ℕ) : bounded_polynomial_over_mv_polynomials (n * D) (B ^ n) (P ^ n) := by
  induction n with
  | zero => simpa using tendsto_of_flat_valuation_transfer (σ := σ) 0
  | succ n ih =>
    rw [pow_succ, pow_succ, add_mul, one_mul]
    exact ih.mul hP

theorem pol_100 {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X])
    (h : ∀ i ∈ s, bounded_polynomial_over_mv_polynomials D B (f i)) : bounded_polynomial_over_mv_polynomials D (s.card * B) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exists_bounded_local_ideal_expansion (σ := σ) D 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by simp) (by rw [add_mul, one_mul, add_comm])

theorem witt_filtration_finset_prod {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X])
    (h : ∀ i ∈ s, bounded_polynomial_over_mv_polynomials D B (f i)) :
    bounded_polynomial_over_mv_polynomials (s.card * D) (B ^ s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_of_flat_valuation_transfer (σ := σ) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by rw [add_mul, one_mul, add_comm]) (by rw [pow_succ, mul_comm])

private theorem bounded_polynomial_sum_1 {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X]) (b : ι → ℕ)
    (h : ∀ i ∈ s, bounded_polynomial_over_mv_polynomials D (b i) (f i)) : bounded_polynomial_over_mv_polynomials D (∑ i ∈ s, b i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exists_bounded_local_ideal_expansion (σ := σ) D 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).mono (by simp) le_rfl

private theorem polynomial_bounds_finset_prod {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X])
    (d b : ι → ℕ) (h : ∀ i ∈ s, bounded_polynomial_over_mv_polynomials (d i) (b i) (f i)) :
    bounded_polynomial_over_mv_polynomials (∑ i ∈ s, d i) (∏ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_of_flat_valuation_transfer (σ := σ) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem bounded_mv_polynomial_coeff (hP : bounded_polynomial_over_mv_polynomials D B P) (n : ℕ) :
    bounded_mv_polynomial D (coefficient_bound (P.coeff n)) (P.coeff n) :=
  ⟨hP.2.1 n, le_rfl⟩

theorem derivative_coeff_bound (hP : bounded_polynomial_over_mv_polynomials D B P) : bounded_polynomial_over_mv_polynomials D (D * B) (Polynomial.derivative P) := by
  have h_loc_5629 : ∀ n ∈ P.support, bounded_polynomial_over_mv_polynomials D (D * coefficient_bound (P.coeff n))
      (Polynomial.C (P.coeff n * (n : MvPolynomial σ ℤ)) * Polynomial.X ^ (n - 1)) := by
    intro n hn
    have h_le_3980 : n ≤ D := (le_natDegree_of_mem_supp n hn).trans hP.1
    have hcast : bounded_mv_polynomial 0 n ((n : ℤ) : MvPolynomial σ ℤ) := by
      simpa using bounded_mv_polynomial.power_series_condition_map (σ := σ) 0 (n : ℤ)
    have hm : bounded_mv_polynomial D (coefficient_bound (P.coeff n) * n) (P.coeff n * (n : MvPolynomial σ ℤ)) := by
      have := (bounded_mv_polynomial_coeff hP n).mul hcast
      simpa using this
    refine (bounded_const_mul_x_pow hm (n - 1)).mono (by omega) ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ h_le_3980
  have hs := bounded_polynomial_sum_1 _ _ _ h_loc_5629
  rw [Polynomial.derivative_apply, Polynomial.sum_def]
  refine hs.mono le_rfl ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ hP.2.2

theorem comp (hP : bounded_polynomial_over_mv_polynomials D B P) (hQ : bounded_polynomial_over_mv_polynomials D' B' Q) :
    bounded_polynomial_over_mv_polynomials (D + D * D') (B * (B' + 1) ^ D) (P.comp Q) := by
  have h_loc_5629 : ∀ e ∈ P.support, bounded_polynomial_over_mv_polynomials (D + D * D') (coefficient_bound (P.coeff e) * (B' + 1) ^ D)
      (Polynomial.C (P.coeff e) * Q ^ e) := by
    intro e he
    have h_le_3369 : e ≤ D := (le_natDegree_of_mem_supp e he).trans hP.1
    refine ((C (bounded_mv_polynomial_coeff hP e)).mul (hQ.pow e)).mono ?_ ?_
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h_le_3369) _
    · exact Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (Nat.le_succ B') e).trans
          (Nat.pow_le_pow_right (Nat.succ_pos B') h_le_3369))
  have hs := bounded_polynomial_sum_1 _ _ _ h_loc_5629
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
  refine hs.mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ hP.2.2

private theorem mod_by_monic_eq_sub_coeff_mul {c q : (MvPolynomial σ ℤ)[X]} (hc : c.Monic)
    (hq : q.natDegree ≤ c.natDegree) :
    q %ₘ c = q - Polynomial.C (q.coeff c.natDegree) * c := by
  refine (Polynomial.div_modByMonic_unique (Polynomial.C (q.coeff c.natDegree)) _ hc
    ⟨by ring, ?_⟩).2
  rw [Polynomial.degree_eq_natDegree hc.ne_zero, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  rcases hm.eq_or_lt with h | h
  · subst h; rw [hc.coeff_natDegree, mul_one, sub_self]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt h),
      Polynomial.coeff_eq_zero_of_natDegree_lt h, mul_zero, sub_zero]

private theorem power_remainder_coefficient_complexity {c : (MvPolynomial σ ℤ)[X]} (hc : c.Monic) (hc1 : c ≠ 1)
    (hcs : bounded_polynomial_over_mv_polynomials D' B' c) (n : ℕ) :
    (Polynomial.X ^ n %ₘ c).natDegree ≤ D' ∧
      (∀ k, ((Polynomial.X ^ n %ₘ c).coeff k).totalDegree ≤ n * D') ∧
      coefficient_complexity_1 (Polynomial.X ^ n %ₘ c) ≤ (B' + 1) ^ n := by
  have exists_weighted_homogeneous_monic_relation : ∀ p : (MvPolynomial σ ℤ)[X], (p %ₘ c).natDegree ≤ D' :=
    fun p => (Polynomial.natDegree_modByMonic_le p hc).trans hcs.1
  induction n with
  | zero =>
    have hpos : 0 < c.natDegree := by
      rcases Nat.eq_zero_or_pos c.natDegree with h | h
      · exact absurd (Polynomial.eq_one_of_monic_natDegree_zero hc h) hc1
      · exact h
    have h1 : (1 : (MvPolynomial σ ℤ)[X]) %ₘ c = 1 := by
      rw [Polynomial.modByMonic_eq_self_iff hc, Polynomial.degree_one,
        Polynomial.degree_eq_natDegree hc.ne_zero]
      exact_mod_cast hpos
    rw [pow_zero, h1]
    refine ⟨by simp, fun k => ?_, by simpa using (tendsto_of_flat_valuation_transfer (σ := σ) 0).2.2⟩
    rw [Polynomial.coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    obtain ⟨_, h_loc_15080, h_arg_8346⟩ := ih
    set r := Polynomial.X ^ n %ₘ c with hr
    have hlt : r.natDegree < c.natDegree := Polynomial.natDegree_modByMonic_lt _ hc hc1
    have hxr : (Polynomial.X * r).natDegree ≤ c.natDegree := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have : (Polynomial.X : (MvPolynomial σ ℤ)[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
      omega
    have exists_square_parameter_configuration : Polynomial.X ^ (n + 1) %ₘ c = (Polynomial.X * r) %ₘ c := by
      have height_ratio_le := Polynomial.modByMonic_add_div (Polynomial.X ^ n) c
      rw [← hr] at height_ratio_le
      have hx : Polynomial.X ^ (n + 1) =
          Polynomial.X * r + c * (Polynomial.X * (Polynomial.X ^ n /ₘ c)) := by
        linear_combination (-Polynomial.X : (MvPolynomial σ ℤ)[X]) * height_ratio_le
      rw [hx, Polynomial.add_modByMonic,
        (Polynomial.modByMonic_eq_zero_iff_dvd hc).2 (dvd_mul_right _ _), add_zero]
    have hxc : ∀ k, ((Polynomial.X * r).coeff k).totalDegree ≤ n * D' := by
      intro k
      rcases k with _ | k
      · simp
      · rw [Polynomial.coeff_X_mul]; exact h_loc_15080 k
    have hxs : coefficient_complexity_1 (Polynomial.X * r) ≤ (B' + 1) ^ n := by
      refine (coefficient_complexity_mul_le_1 _ _).trans ?_
      have := (X (σ := σ)).2.2
      calc coefficient_complexity_1 Polynomial.X * coefficient_complexity_1 r ≤ 1 * coefficient_complexity_1 r := Nat.mul_le_mul_right _ this
        _ ≤ (B' + 1) ^ n := by rw [one_mul]; exact h_arg_8346
    have hq := mod_by_monic_eq_sub_coeff_mul hc hxr
    set q := Polynomial.X * r
    set a := q.coeff c.natDegree
    have ha : coefficient_bound a ≤ (B' + 1) ^ n := (coefficient_bound_le_complexity q _).trans hxs
    refine ⟨exists_weighted_homogeneous_monic_relation _, fun k => ?_, ?_⟩
    · rw [exists_square_parameter_configuration, hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (hxc k).trans (Nat.mul_le_mul_right _ (Nat.le_succ n))
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := hcs.2.1 k
        have h2 : a.totalDegree ≤ n * D' := hxc _
        rw [Nat.succ_mul]; omega
    · rw [exists_square_parameter_configuration, hq]
      refine (coefficient_complexity_add_le_1 _ _).trans ?_
      rw [sub_eq_add_neg] at *
      rw [coefficient_complexity_neg_2]
      have h_mem_1968 : coefficient_complexity_1 (Polynomial.C a) ≤ coefficient_bound a :=
        (C (σ := σ) (D := a.totalDegree) ⟨le_rfl, le_rfl⟩).2.2
      have hmul := (coefficient_complexity_mul_le_1 (Polynomial.C a) c).trans
        (Nat.mul_le_mul (h_mem_1968.trans ha) hcs.2.2)
      calc coefficient_complexity_1 q + coefficient_complexity_1 (Polynomial.C a * c)
          ≤ (B' + 1) ^ n + (B' + 1) ^ n * B' := Nat.add_le_add hxs hmul
        _ = (B' + 1) ^ (n + 1) := by ring

theorem submodule_limit_model_mod_by_monic {c : (MvPolynomial σ ℤ)[X]} (hc : c.Monic) (hcs : bounded_polynomial_over_mv_polynomials D' B' c)
    (hP : bounded_polynomial_over_mv_polynomials D B P) :
    bounded_polynomial_over_mv_polynomials ((D + 1) * (D' + 1)) (B * (B' + 1) ^ D) (P %ₘ c) := by
  by_cases hc1 : c = 1
  · subst hc1; rw [Polynomial.modByMonic_one]; exact exists_bounded_local_ideal_expansion _ _
  have h_loc_5629 : ∀ n ∈ P.support, bounded_polynomial_over_mv_polynomials ((D + 1) * (D' + 1))
      (coefficient_bound (P.coeff n) * (B' + 1) ^ D)
      (Polynomial.C (P.coeff n) * (Polynomial.X ^ n %ₘ c)) := by
    intro n hn
    have h_le_3980 : n ≤ D := (le_natDegree_of_mem_supp n hn).trans hP.1
    obtain ⟨h1, h2, h3⟩ := power_remainder_coefficient_complexity hc hc1 hcs n
    have hr : bounded_polynomial_over_mv_polynomials (max D' (n * D')) ((B' + 1) ^ n) (Polynomial.X ^ n %ₘ c) :=
      ⟨h1.trans (le_max_left _ _), fun k => (h2 k).trans (le_max_right _ _), h3⟩
    refine ((C (bounded_mv_polynomial_coeff hP n)).mul hr).mono ?_ ?_
    · have : n * D' ≤ D * D' := Nat.mul_le_mul_right _ h_le_3980
      have : max D' (n * D') ≤ D * D' + D' := max_le (by omega) (by omega)
      nlinarith
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos B') h_le_3980)
  have hs := bounded_polynomial_sum_1 _ _ _ h_loc_5629
  have hsum : P %ₘ c = ∑ n ∈ P.support, Polynomial.C (P.coeff n) * (Polynomial.X ^ n %ₘ c) := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow P]
    induction P.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih,
        Polynomial.C_mul', Polynomial.C_mul', Polynomial.smul_modByMonic]
  rw [hsum]
  refine hs.mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ hP.2.2

theorem aeval {τ : Type*} [Finite τ] (G : MvPolynomial τ ℤ) (x : τ → (MvPolynomial σ ℤ)[X])
    (hx : ∀ v, bounded_polynomial_over_mv_polynomials D B (x v)) :
    bounded_polynomial_over_mv_polynomials (G.totalDegree * D) (coefficient_bound G * (B + 1) ^ G.totalDegree)
      (MvPolynomial.aeval x G) := by
  classical
  have := Fintype.ofFinite τ
  have h_loc_5629 : ∀ m ∈ G.support, bounded_polynomial_over_mv_polynomials (G.totalDegree * D)
      ((G.coeff m).natAbs * (B + 1) ^ G.totalDegree)
      (algebraMap ℤ (MvPolynomial σ ℤ)[X] (G.coeff m) * ∏ v, x v ^ m v) := by
    intro m hm
    have exists_weighted_homogeneous_monic_relation : (∑ v, m v) ≤ G.totalDegree := by
      have := MvPolynomial.le_totalDegree hm
      rwa [Finsupp.sum_fintype _ _ (by simp)] at this
    have height_bound_prod := polynomial_bounds_finset_prod Finset.univ (fun v => x v ^ m v) (fun v => m v * D)
      (fun v => B ^ m v) (fun v _ => (hx v).pow (m v))
    rw [← Finset.sum_mul, Finset.prod_pow_eq_pow_sum] at height_bound_prod
    have hc : bounded_polynomial_over_mv_polynomials 0 (G.coeff m).natAbs
        (algebraMap ℤ (MvPolynomial σ ℤ)[X] (G.coeff m)) := by
      rw [eq_intCast]; exact power_series_condition_map 0 _
    refine (hc.mul height_bound_prod).mono ?_ ?_
    · simpa using Nat.mul_le_mul_right D exists_weighted_homogeneous_monic_relation
    · exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ B) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos B) exists_weighted_homogeneous_monic_relation))
  have hs := bounded_polynomial_sum_1 _ _ _ h_loc_5629
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine hs.mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact le_rfl

end bounded_polynomial_over_mv_polynomials

end w_arith.AbelianHeights_1
