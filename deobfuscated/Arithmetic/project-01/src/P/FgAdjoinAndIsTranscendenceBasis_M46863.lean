module
public import P.ExistsAlgClosedValuationExtension_M90671

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

section h_arg_80

variable {σ : Type*}

def coefficient_bound (p : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

def bounded_mv_polynomial (D B : ℕ) (p : MvPolynomial σ ℤ) : Prop := p.totalDegree ≤ D ∧ coefficient_bound p ≤ B

theorem coefficient_bound_eq_sum {p : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : coefficient_bound p = ∑ m ∈ s, (p.coeff m).natAbs := by
  unfold coefficient_bound
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, Int.natAbs_zero]

theorem nat_abs_coeff_le_bound (p : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    (p.coeff m).natAbs ≤ coefficient_bound p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => (p.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm, Int.natAbs_zero]
    exact Nat.zero_le _

@[simp] theorem coefficient_bound_zero : coefficient_bound (0 : MvPolynomial σ ℤ) = 0 := by
  simp [coefficient_bound]

theorem coefficient_bound_monomial_1 (m : σ →₀ ℕ) (c : ℤ) :
    coefficient_bound (monomial m c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, coefficient_bound]
  · simp [coefficient_bound, support_monomial, hc]

theorem coefficient_bound_add (p q : MvPolynomial σ ℤ) :
    coefficient_bound (p + q) ≤ coefficient_bound p + coefficient_bound q := by
  classical
  rw [coefficient_bound_eq_sum (s := p.support ∪ q.support) support_add,
    coefficient_bound_eq_sum (s := p.support ∪ q.support) Finset.subset_union_left,
    coefficient_bound_eq_sum (s := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (p.coeff m) (q.coeff m)

@[simp] theorem coefficient_bound_neg (p : MvPolynomial σ ℤ) : coefficient_bound (-p) = coefficient_bound p := by
  simp [coefficient_bound, support_neg]

theorem coefficient_bound_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coefficient_bound (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coefficient_bound (f i) := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (coefficient_bound_add _ _).trans (Nat.add_le_add_left ih _)

theorem coefficient_bound_mul_le (p q : MvPolynomial σ ℤ) :
    coefficient_bound (p * q) ≤ coefficient_bound p * coefficient_bound q := by
  classical
  have hp := p.as_sum
  have hq := q.as_sum
  calc coefficient_bound (p * q)
      = coefficient_bound ((∑ i ∈ p.support, monomial i (p.coeff i)) *
          ∑ j ∈ q.support, monomial j (q.coeff j)) := by rw [← hp, ← hq]
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support,
          coefficient_bound (monomial i (p.coeff i) * monomial j (q.coeff j)) := by
        rw [Finset.sum_mul_sum]
        exact (coefficient_bound_sum_le _ _).trans (Finset.sum_le_sum fun i _ => coefficient_bound_sum_le _ _)
    _ = ∑ i ∈ p.support, ∑ j ∈ q.support, (p.coeff i).natAbs * (q.coeff j).natAbs := by
        simp [coefficient_bound_monomial_1, Int.natAbs_mul]
    _ = coefficient_bound p * coefficient_bound q := by rw [coefficient_bound, coefficient_bound, Finset.sum_mul_sum]

theorem card_support_le_of_homogeneous [Fintype σ] (p : MvPolynomial σ ℤ) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ := by
  classical
  calc p.support.card
      ≤ (Fintype.piFinset fun _ : σ => Finset.range (p.totalDegree + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => ⇑m) (fun m hm => ?_)
          (fun m _ m' _ h => DFunLike.coe_injective h)
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_range]
        dsimp only
        have h2 := le_totalDegree (Finset.mem_coe.mp hm)
        have h1 : m i ≤ m.sum fun _ e => e := by
          by_cases hi : i ∈ m.support
          · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hi
          · rw [Finsupp.notMem_support_iff.mp hi]
            exact Nat.zero_le _
        omega
    _ = (p.totalDegree + 1) ^ Fintype.card σ := by simp [Fintype.card_piFinset]

end h_arg_80

namespace bounded_mv_polynomial

variable {σ : Type*} {D D' B B' : ℕ} {p q : MvPolynomial σ ℤ}

theorem mono (h : bounded_mv_polynomial D B p) (hD : D ≤ D') (hB : B ≤ B') : bounded_mv_polynomial D' B' p :=
  ⟨h.1.trans hD, h.2.trans hB⟩

theorem minpoly_coeff_le_exp (h : bounded_mv_polynomial D B p) (m : σ →₀ ℕ) : |p.coeff m| ≤ B := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (nat_abs_coeff_le_bound p m).trans h.2

theorem exists_bounded_local_ideal_expansion (D B : ℕ) : bounded_mv_polynomial D B (0 : MvPolynomial σ ℤ) := by
  exact ⟨by simp, by simp⟩

theorem tendsto_of_flat_valuation_transfer (D : ℕ) : bounded_mv_polynomial D 1 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, C_apply, coefficient_bound_monomial_1]
  rfl

theorem power_series_condition_map (D : ℕ) (c : ℤ) : bounded_mv_polynomial D c.natAbs (c : MvPolynomial σ ℤ) := by
  rw [← eq_intCast (C : ℤ →+* MvPolynomial σ ℤ) c]
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  rw [C_apply, coefficient_bound_monomial_1]

theorem X (i : σ) : bounded_mv_polynomial 1 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  have : (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 := rfl
  rw [this, coefficient_bound_monomial_1]
  rfl

theorem add (hp : bounded_mv_polynomial D B p) (hq : bounded_mv_polynomial D' B' q) :
    bounded_mv_polynomial (max D D') (B + B') (p + q) := by
  exact ⟨(totalDegree_add _ _).trans (max_le_max hp.1 hq.1),
    (coefficient_bound_add _ _).trans (Nat.add_le_add hp.2 hq.2)⟩

theorem exi_106 (hp : bounded_mv_polynomial D B p) : bounded_mv_polynomial D B (-p) := by
  exact ⟨by rw [totalDegree_neg]; exact hp.1, by rw [coefficient_bound_neg]; exact hp.2⟩

theorem fg_adjoin_and_is_transcendence_basis (hp : bounded_mv_polynomial D B p) (hq : bounded_mv_polynomial D' B' q) :
    bounded_mv_polynomial (max D D') (B + B') (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.exi_106

theorem mul (hp : bounded_mv_polynomial D B p) (hq : bounded_mv_polynomial D' B' q) :
    bounded_mv_polynomial (D + D') (B * B') (p * q) := by
  exact ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hp.1 hq.1),
    (coefficient_bound_mul_le _ _).trans (Nat.mul_le_mul hp.2 hq.2)⟩

theorem pow (hp : bounded_mv_polynomial D B p) (n : ℕ) : bounded_mv_polynomial (n * D) (B ^ n) (p ^ n) := by
  induction n with
  | zero => simpa using tendsto_of_flat_valuation_transfer (σ := σ) 0
  | succ n ih =>
    rw [pow_succ, pow_succ, add_mul, one_mul]
    exact ih.mul hp

theorem pol_100 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, bounded_mv_polynomial D B (f i)) : bounded_mv_polynomial D (s.card * B) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exists_bounded_local_ideal_expansion (σ := σ) D 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by simp) (by rw [add_mul, one_mul, add_comm])

theorem witt_filtration_finset_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, bounded_mv_polynomial D B (f i)) :
    bounded_mv_polynomial (s.card * D) (B ^ s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_of_flat_valuation_transfer (σ := σ) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by rw [add_mul, one_mul, add_comm]) (by rw [pow_succ, mul_comm])

theorem det {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial σ ℤ))
    (h : ∀ i j, bounded_mv_polynomial D B (M i j)) :
    bounded_mv_polynomial (Fintype.card n * D) ((Fintype.card n).factorial * B ^ Fintype.card n) M.det := by
  rw [Matrix.det_apply']
  have h_loc_5629 : ∀ s : Equiv.Perm n, bounded_mv_polynomial (Fintype.card n * D) (B ^ Fintype.card n)
      (((Equiv.Perm.sign s : ℤ) : MvPolynomial σ ℤ) * ∏ i, M (s i) i) := by
    intro s
    have h1 := (power_series_condition_map (σ := σ) 0 (Equiv.Perm.sign s : ℤ)).mul
      (witt_filtration_finset_prod Finset.univ (fun i => M (s i) i) fun i _ => h (s i) i)
    simpa [Int.units_natAbs] using h1
  have h2 := pol_100 Finset.univ _ fun s _ => h_loc_5629 s
  simpa [Fintype.card_perm] using h2

theorem bounded_polynomial_of_coeff_bound [Fintype σ] (hD : p.totalDegree ≤ D) (hB : ∀ m, |p.coeff m| ≤ B) :
    bounded_mv_polynomial D ((D + 1) ^ Fintype.card σ * B) p := by
  refine ⟨hD, ?_⟩
  calc coefficient_bound p ≤ ∑ _m ∈ p.support, B := Finset.sum_le_sum fun m _ => by
          have := hB m
          rw [Int.abs_eq_natAbs] at this
          exact_mod_cast this
    _ = p.support.card * B := by simp
    _ ≤ (p.totalDegree + 1) ^ Fintype.card σ * B := Nat.mul_le_mul_right _ (card_support_le_of_homogeneous p)
    _ ≤ (D + 1) ^ Fintype.card σ * B :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

end bounded_mv_polynomial

section h_arg_1075

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

theorem multiindex_size_le_total (m : ι →₀ ℕ) : multiindex_size T m ≤ m.sum fun _ e => e := by
  unfold multiindex_size Finsupp.sum
  exact Finset.sum_le_sum fun i _ => by dsimp only; split_ifs <;> omega

theorem degree_in_variables_le_total_degree (E : MvPolynomial ι ℤ) :
    degree_in_variables T E ≤ E.totalDegree := by
  unfold degree_in_variables
  exact Finset.sup_le fun m hm => (multiindex_size_le_total T m).trans (le_totalDegree hm)

theorem bounded_mv_polynomial.polynomial_bound_succ_1 {D B : ℕ} {E : MvPolynomial ι ℤ} (h : bounded_mv_polynomial D B E) (n : ι) (K : ℕ) :
    bounded_mv_polynomial (D + K) B (polynomial_bound_succ_1 T n K E) := by
  refine ⟨?_, ?_⟩
  · unfold w_arith.AbelianHeights_1.polynomial_bound_succ_1
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_add_index' (by simp) (by intros; rfl), Finsupp.sum_single_index rfl]
    have h1 := le_totalDegree hm
    have h2 := h.1
    have h3 : (m.sum fun _ => id) = m.sum fun _ e => e := rfl
    have h4 : id (K - multiindex_size T m) = K - multiindex_size T m := rfl
    omega
  · unfold w_arith.AbelianHeights_1.polynomial_bound_succ_1
    refine (coefficient_bound_sum_le _ _).trans ?_
    simp only [coefficient_bound_monomial_1]
    exact h.2

theorem bounded_mv_polynomial.polynomial_condition_succ {D B : ℕ} {E : MvPolynomial ι ℤ} (h : bounded_mv_polynomial D B E) (n : ι) :
    bounded_mv_polynomial (2 * D) B (polynomial_condition_succ T n E) := by
  have h1 := h.polynomial_bound_succ_1 T n (degree_in_variables T E)
  have h2 := degree_in_variables_le_total_degree T E
  have h3 := h.1
  exact h1.mono (by omega) le_rfl

end h_arg_1075

end w_arith.AbelianHeights_1

