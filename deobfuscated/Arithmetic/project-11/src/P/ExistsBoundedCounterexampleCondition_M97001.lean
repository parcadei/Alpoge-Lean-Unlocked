import Q.ArithmeticAction_M54411

noncomputable section

namespace ExplicitBounds_1

open MultivariatePolynomial_2

def filtered_witt_bound (p : ℕ) {S : Type} [CommRing S] (Φ : Mri_100 S) (α : ℕ) (γ : ℤ) (m : ℕ)
    (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F ((γ + α * j) * (p : ℤ) ^ j)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : Mri_100 S} {α m : ℕ} {γ δ : ℤ}
  {a b : WittVector p S}

omit [Fact p.Prime] in
private theorem filtered_witt_bound.witt_coefficient_of_filtered_bound (hΦ : Monotone Φ.F) (ha : filtered_witt_bound p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    witt_coefficient_condition Φ (γ + α * j) j a := fun i hi =>
  hΦ (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)) (ha i (hi.trans hj))

omit [Fact p.Prime] in
theorem filtered_witt_bound.mono (hΦ : Monotone Φ.F) (ha : filtered_witt_bound p Φ α γ m a) (h : γ ≤ δ) :
    filtered_witt_bound p Φ α δ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem filtered_witt_bound.exists_bounded_local_ideal_expansion : filtered_witt_bound p Φ α γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]
  exact zero_mem _

theorem filtered_witt_bound.add (hΦ : Monotone Φ.F) (ha : filtered_witt_bound p Φ α γ m a) (hb : filtered_witt_bound p Φ α γ m b) :
    filtered_witt_bound p Φ α γ m (a + b) :=
  fun j hj => (witt_coefficient_condition.add (ha.witt_coefficient_of_filtered_bound hΦ hj) (hb.witt_coefficient_of_filtered_bound hΦ hj)) j le_rfl

private theorem filtered_witt_bound.exi_106 (hΦ : Monotone Φ.F) (ha : filtered_witt_bound p Φ α γ m a) :
    filtered_witt_bound p Φ α γ m (-a) :=
  fun j hj => (witt_coefficient_condition.exi_106 (ha.witt_coefficient_of_filtered_bound hΦ hj)) j le_rfl

theorem filtered_witt_bound.pol_100 (hΦ : Monotone Φ.F) {ι : Type} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, filtered_witt_bound p Φ α γ m (c i)) : filtered_witt_bound p Φ α γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact filtered_witt_bound.exists_bounded_local_ideal_expansion
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hΦ
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

omit [Fact p.Prime] in
theorem filtered_witt_bound.filtered_witt_bound_of_monotone (hΦ : Monotone Φ.F) (ha : witt_coefficient_condition Φ γ m a) : filtered_witt_bound p Φ α γ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (by positivity)) (ha j hj)

omit [Fact p.Prime] in
theorem filtered_witt_bound.filtered_witt_bound_of_constant_zero (hΦ : Monotone Φ.F) (ha : witt_coefficient_condition Φ γ m a) (h0 : a.coeff 0 = 0) :
    filtered_witt_bound p Φ α (γ - α) m a := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [h0]
    exact zero_mem _
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha j hj)
    have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
    nlinarith [mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg α)]

private theorem filtered_witt_bound.filtered_prime_power_witt_bound {i : ℕ} {x : S}
    (hx : x ∈ Φ.F ((γ + α * i) * (p : ℤ) ^ i)) : filtered_witt_bound p Φ α γ m (MultivariateRelations_1.filtered_prime_power_condition p i x) := by
  intro j _
  rw [MultivariateRelations_1.filtered_prime_power_coeff]
  split_ifs with h
  · exact h ▸ hx
  · exact zero_mem _

private theorem filtered_witt_bound.congr (ha : filtered_witt_bound p Φ α γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : filtered_witt_bound p Φ α γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  exact this ▸ ha j hj

theorem filtered_witt_bound.mul [CharP S p] (hΦ : Monotone Φ.F) (ha : filtered_witt_bound p Φ α γ m a)
    (hb : filtered_witt_bound p Φ α δ m b) : filtered_witt_bound p Φ α (γ + δ) m (a * b) := by
  refine filtered_witt_bound.congr (a := (∑ i ∈ Finset.range (m + 1), MultivariateRelations_1.filtered_prime_power_condition p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m + 1), MultivariateRelations_1.filtered_prime_power_condition p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine filtered_witt_bound.pol_100 hΦ fun i hi => filtered_witt_bound.pol_100 hΦ fun l hl => ?_
    rw [MultivariateRelations_1.filtered_prime_power_mul]
    apply filtered_witt_bound.filtered_prime_power_witt_bound
    have h1 := Φ.pow (ha i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (p ^ l)
    have h2 := Φ.pow (hb l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))) (p ^ i)
    convert Φ.mul h1 h2 using 2
    push_cast
    ring
  · rw [map_mul, map_mul, ← MultivariateRelations_1.truncate_eq_truncate_sum, ← MultivariateRelations_1.truncate_eq_truncate_sum]

private theorem witt_add_coeff_sub_eq_truncated (j : ℕ) (a b : WittVector p S) :
    (a + b).coeff j - a.coeff j - b.coeff j
      = (WittVector.select (· < j) a + WittVector.select (· < j) b).coeff j := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have complexity_select_option : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l
    simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  set a2 := WittVector.select (fun i => ¬P i) a
  set blm_100 := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ x : WittVector p S, ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl
    simp [complexity_select_option, P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + blm_100)) := by
    have complex_linear_part_basis : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have antilinear_part_eq : WittVector.select P b + blm_100 = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -complex_linear_part_basis - antilinear_part_eq
  have hab := OrderedFamilyIso.witt_coeff_add_of_lower_zero (hi a) (hi b)
  have hcab := OrderedFamilyIso.witt_coeff_add_of_lower_zero (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · simp only [c2, complexity_select_option, P, lt_irrefl, not_false_eq_true, ↓reduceIte]
    ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left
      simp [complexity_select_option, P, hl]

omit [Fact p.Prime] in
private theorem filtered_witt_bound.witt_coefficient_select_lt (hΦ : Monotone Φ.F) (ha : filtered_witt_bound p Φ α γ m a) {j : ℕ}
    (hj : j ≤ m) : witt_coefficient_condition Φ (γ - α + α * j) j (WittVector.select (· < j) a) := by
  intro l hl
  have complexity_select_option : (WittVector.select (· < j) a).coeff l = if l < j then a.coeff l else 0 := by
    simp [WittVector.select]
  rw [complexity_select_option]
  split_ifs with h
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha l (hl.trans hj))
    have h1 : (l : ℤ) + 1 ≤ j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg α)]
  · exact zero_mem _

private theorem filtered_witt_bound.witt_add_error_mem_filtration (hΦ : Monotone Φ.F) (ha : filtered_witt_bound p Φ α γ m a)
    (hb : filtered_witt_bound p Φ α γ m b) {j : ℕ} (hj : j ≤ m) :
    (a + b).coeff j - a.coeff j - b.coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  rw [witt_add_coeff_sub_eq_truncated]
  exact (witt_coefficient_condition.add (ha.witt_coefficient_select_lt hΦ hj) (hb.witt_coefficient_select_lt hΦ hj)) j le_rfl

theorem filtered_witt_bound.coeff_sum_sub_sum_coeff_mem (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι) (c : ι → WittVector p S)
    (h : ∀ i ∈ t, filtered_witt_bound p Φ α γ m (c i)) {j : ℕ} (hj : j ≤ m) :
    (∑ i ∈ t, c i).coeff j - ∑ i ∈ t, (c i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, WittVector.zero_coeff, sub_self]
    exact zero_mem _
  | insert i t hi ih =>
    have hmem : ∀ l ∈ t, filtered_witt_bound p Φ α γ m (c l) := fun l hl => h l (Finset.mem_insert_of_mem hl)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have e : (c i + ∑ l ∈ t, c l).coeff j - ((c i).coeff j + ∑ l ∈ t, (c l).coeff j)
        = ((c i + ∑ l ∈ t, c l).coeff j - (c i).coeff j - (∑ l ∈ t, c l).coeff j)
          + ((∑ l ∈ t, c l).coeff j - ∑ l ∈ t, (c l).coeff j) := by ring
    rw [e]
    exact add_mem (filtered_witt_bound.witt_add_error_mem_filtration hΦ (h i (Finset.mem_insert_self _ _))
      (filtered_witt_bound.pol_100 hΦ hmem) hj) (ih hmem)

variable (p) in
def scaled_witt_filtration [CharP S p] (hΦ : Monotone Φ.F) (α m : ℕ) : Mri_100 (WittVector p S) where
  F γ :=
    { carrier := {a | filtered_witt_bound p Φ α γ m a}
      add_mem' := filtered_witt_bound.add hΦ
      zero_mem' := filtered_witt_bound.exists_bounded_local_ideal_expansion
      neg_mem' := filtered_witt_bound.exi_106 hΦ }
  one := filtered_witt_bound.filtered_witt_bound_of_monotone hΦ witt_coefficient_condition.tendsto_of_flat_valuation_transfer
  mul := filtered_witt_bound.mul hΦ

theorem mem_witt_filtration_iff [CharP S p] (hΦ : Monotone Φ.F) :
    a ∈ (scaled_witt_filtration p hΦ α m).F γ ↔ filtered_witt_bound p Φ α γ m a :=
  Iff.rfl

theorem witt_filtration_monotone_1 [CharP S p] (hΦ : Monotone Φ.F) :
    Monotone (scaled_witt_filtration p hΦ α m).F :=
  fun _ _ h _ ha => filtered_witt_bound.mono hΦ ha h

end ExplicitBounds_1
