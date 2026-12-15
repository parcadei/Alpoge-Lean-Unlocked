module

public import P.LieWordBoundOfInjectiveSumElim_M49933

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteAverages_2
variable {A B : Type} [Fintype A] [Fintype B] {n : ℕ}

theorem log_nat_mono_1 {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases a.eq_zero_or_pos with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

omit [Fintype A] in
theorem exists_perm_of_counts_eq {a b : Fin n → A} (h : lie_102 (fun x => x) a = lie_102 (fun x => x) b) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k, a (σ k) = b k := by
  classical
  have hc (l : A) : Fintype.card {k // b k = l} = Fintype.card {k // a k = l} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    convert (congrFun h l).symm using 1 <;> simp only [lie_102]
  exact ⟨Equiv.ofFiberEquiv fun l => Fintype.equivOfCardEq (hc l), fun k => Equiv.ofFiberEquiv_map _ k⟩

omit [Fintype A] [Fintype B] in
theorem disjoint_embedding_bound_congr {L L' : Type} {c : A → L} {c' : B → L'} {a : Fin n → A} {b : Fin n → B} {l : L} {l' : L'}
    (h : ∀ k, c (a k) = l ↔ c' (b k) = l') : lie_102 c a l = lie_102 c' b l' := by
  classical
  exact card_equiv (Equiv.refl _) (by simpa using h)

omit [Fintype A] in
theorem counts_comp_perm {L : Type} (c : A → L) (a : Fin n → A) (σ : Equiv.Perm (Fin n)) :
    lie_102 c (fun k => a (σ k)) = lie_102 c a := by
  classical
  funext l
  exact card_equiv σ (by simp)

theorem sum_lift_eq (a : Fin n → A) : ∑ l, lie_102 (fun x => x) a l = n := by
  have h := sum_eq_sum_mul_multiplicity_1 (fun x => x) a fun _ => 1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul] at h
  exact_mod_cast h.symm

def mem_and_valuation_lt_one_of_specialization (r : Fin n → A) (i : Fin n → B) (a : A) (b : B) : ℕ := lie_102 (fun x => x) (fun k => (r k, i k)) (a, b)

theorem sum_eq_sum_mul_multiplicity (r : Fin n → A) (i : Fin n → B) (f : A → B → ℝ) :
    ∑ k, f (r k) (i k) = ∑ a, ∑ b, f a b * mem_and_valuation_lt_one_of_specialization r i a b := by
  rw [sum_eq_sum_mul_multiplicity_1 (fun x => x) (fun k => (r k, i k)) fun p => f p.1 p.2, Fintype.sum_prod_type]
  rfl

omit [Fintype A] [Fintype B] in
theorem pair_count_eq_zero_iff {r : Fin n → A} {i : Fin n → B} {a : A} {b : B} :
    mem_and_valuation_lt_one_of_specialization r i a b = 0 ↔ ∀ k, r k = a → i k ≠ b := by
  simp [mem_and_valuation_lt_one_of_specialization, lie_102]

omit [Fintype A] in
theorem sum_multiplicity_eq_fiber_card (r : Fin n → A) (i : Fin n → B) (a : A) : ∑ b, mem_and_valuation_lt_one_of_specialization r i a b = lie_102 (fun x => x) r a := by
  classical
  rw [lie_102, card_eq_sum_card_fiberwise (f := i) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun b _ => ?_
  rw [mem_and_valuation_lt_one_of_specialization, lie_102]
  congr 1
  ext k
  simp

omit [Fintype B] in
theorem sum_pair_count_eq_count (r : Fin n → A) (i : Fin n → B) (b : B) : ∑ a, mem_and_valuation_lt_one_of_specialization r i a b = lie_102 (fun x => x) i b := by
  classical
  rw [lie_102, card_eq_sum_card_fiberwise (f := r) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun a _ => ?_
  rw [mem_and_valuation_lt_one_of_specialization, lie_102]
  congr 1
  ext k
  simp [and_comm]

omit [Fintype A] in
theorem sum_prod_subprob_le_one (p : A → B → ℝ) (hp : ∀ a b, 0 ≤ p a b) (h1 : ∀ a, ∑ b, p a b ≤ 1) (r : Fin n → A)
    (W : Finset (Fin n → B)) : ∑ i ∈ W, ∏ k, p (r k) (i k) ≤ 1 := by
  classical
  calc ∑ i ∈ W, ∏ k, p (r k) (i k) ≤ ∑ i : Fin n → B, ∏ k, p (r k) (i k) :=
        sum_le_univ_sum_of_nonneg fun i => prod_nonneg fun k _ => hp _ _
    _ = ∏ k, ∑ b, p (r k) b := (Fintype.prod_sum fun k b => p (r k) b).symm
    _ ≤ 1 := prod_le_one₀ (fun k _ => sum_nonneg fun b _ => hp _ _) fun k _ => h1 _

def weighted_multiplicity_sum (w : A → B → ℝ) (n : ℕ) (π : A → B → ℕ) : ℝ :=
  n * (∑ a, ∑ b, (π a b / n * Real.log (w a b) + Real.negMulLog (π a b / n)) -
    ∑ a, Real.negMulLog ((∑ b, π a b : ℕ) / n))

theorem weighted_entropy_eq (w : A → B → ℝ) (hn : 0 < n) (π : A → B → ℕ) : weighted_multiplicity_sum w n π =
    ∑ a, ∑ b, Real.log (w a b) * π a b - ∑ a, ∑ b, Real.log (π a b / (∑ b, π a b : ℕ)) * π a b := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [weighted_multiplicity_sum, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  set m : ℕ := ∑ b, π a b with hm
  have height_bihomogeneous_le : n * Real.negMulLog (m / n) = ∑ b, -(Real.log (m / n) * π a b) := by
    rw [sum_neg_distrib, ← mul_sum, ← Nat.cast_sum, ← hm, Real.negMulLog]
    field_simp
  rw [mul_sub, height_bihomogeneous_le, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases eq_or_ne (π a b) 0 with h0 | h0
  · simp [h0]
  have hp : (π a b : ℝ) ≠ 0 := by exact_mod_cast h0
  have hm0 : (m : ℝ) ≠ 0 := by
    have : π a b ≤ m := single_le_sum (f := π a) (fun _ _ => Nat.zero_le _) (mem_univ b)
    exact_mod_cast (by omega : m ≠ 0)
  rw [Real.negMulLog, Real.log_div hp hn', Real.log_div hp hm0, Real.log_div hm0 hn']
  field_simp
  ring

theorem sum_prod_le_exp_weight (w : A → B → ℝ) (hn : 0 < n) (r : Fin n → A) (π : A → B → ℕ) (W : Finset (Fin n → B))
    (hπ : ∀ i ∈ W, mem_and_valuation_lt_one_of_specialization r i = π) (hw : ∀ i ∈ W, ∀ k, 0 < w (r k) (i k)) :
    ∑ i ∈ W, ∏ k, w (r k) (i k) ≤ Real.exp (weighted_multiplicity_sum w n π) := by
  set p : A → B → ℝ := fun a b => π a b / (∑ b, π a b : ℕ) with hp
  have h_loc_5629 : ∀ i ∈ W, ∏ k, w (r k) (i k) = Real.exp (weighted_multiplicity_sum w n π) * ∏ k, p (r k) (i k) := fun i hi => by
    have hpos (k : Fin n) : 0 < p (r k) (i k) := by
      have h0 : π (r k) (i k) ≠ 0 := fun h => pair_count_eq_zero_iff.1 (hπ i hi ▸ h) k rfl rfl
      have h1 : π (r k) (i k) ≤ ∑ b, π (r k) b :=
        single_le_sum (f := π (r k)) (fun _ _ => Nat.zero_le _) (mem_univ _)
      exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero h0) (by exact_mod_cast (by omega : 0 < ∑ b, π (r k) b))
    have hsum : ∑ k, Real.log (w (r k) (i k)) = weighted_multiplicity_sum w n π + ∑ k, Real.log (p (r k) (i k)) := by
      rw [sum_eq_sum_mul_multiplicity r i fun a b => Real.log (w a b), sum_eq_sum_mul_multiplicity r i fun a b => Real.log (p a b),
        hπ i hi, weighted_entropy_eq w hn, sub_add_cancel]
    rw [← prod_congr rfl fun k _ => Real.exp_log (hw i hi k), ← prod_congr rfl fun k _ => Real.exp_log (hpos k),
      ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, hsum]
  rw [sum_congr rfl h_loc_5629, ← mul_sum]
  refine mul_le_of_le_one_right (Real.exp_pos _).le (sum_prod_subprob_le_one p (fun _ _ => by positivity) (fun a => ?_) r W)
  rw [← sum_div, ← Nat.cast_sum]
  exact div_self_le_one _

theorem card_type_class_le_exp_entropy (hn : 0 < n) (ν : B → ℕ) (W : Finset (Fin n → B)) (hν : ∀ u ∈ W, lie_102 (fun x => x) u = ν) :
    (#W : ℝ) ≤ Real.exp (n * ∑ b, Real.negMulLog (ν b / n)) := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨u₀, h_mem_1062⟩
  · simpa using (Real.exp_pos _).le
  have hsum : ∑ b, ν b = n := hν u₀ h_mem_1062 ▸ sum_lift_eq u₀
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := sum_prod_le_exp_weight (fun (_ : Unit) (_ : B) => 1) hn (fun _ => ()) (fun _ => ν) W
    (fun u hu => funext fun a => funext fun b => by rw [← hν u hu, ← sum_pair_count_eq_count fun _ => ()]; simp)
    fun _ _ _ => one_pos
  simpa [weighted_multiplicity_sum, hsum, hn'] using h

theorem sum_le_joint_type_bound (r : Fin n → A) (W : Finset (Fin n → B)) (f : (Fin n → B) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ W, open Classical in ∑ i' ∈ W with mem_and_valuation_lt_one_of_specialization r i' = mem_and_valuation_lt_one_of_specialization r i, f i' ≤ M) :
    ∑ i ∈ W, f i ≤ (n + 1) ^ (Fintype.card A * Fintype.card B) * M := by
  classical
  let cl : (Fin n → B) → A → B → Fin (n + 1) := fun i a b => ⟨mem_and_valuation_lt_one_of_specialization r i a b, label_count_lt_successor ..⟩
  have nonvanishing_on_closed_ball_of_frequently (i i' : Fin n → B) : cl i = cl i' ↔ mem_and_valuation_lt_one_of_specialization r i = mem_and_valuation_lt_one_of_specialization r i' := by simp only [cl, funext_iff, Fin.ext_iff]
  rw [← sum_fiberwise W cl]
  refine (sum_le_card_nsmul _ _ M fun π _ => ?_).trans_eq ?_
  · rcases (W.filter fun i => cl i = π).eq_empty_or_nonempty with h0 | ⟨i, hi⟩
    · simpa [h0] using hM
    · obtain ⟨h_loc_15840, rfl⟩ := mem_filter.1 hi
      simpa only [nonvanishing_on_closed_ball_of_frequently] using h i h_loc_15840
  · simp [← pow_mul, mul_comm]

end Ari_102.FiniteConfigurations.FiniteAverages_2
