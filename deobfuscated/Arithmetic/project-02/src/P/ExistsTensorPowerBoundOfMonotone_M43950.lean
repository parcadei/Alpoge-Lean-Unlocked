import P.ModelLiftingPrinciples_M72197
import P.RemainingEdgesSublist_M56982
import P.RelationOfSameCycle_M34835
import P.IntertwinerBranchEq_M63507

open Equiv Equiv.Perm Function Finset w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.bou_100.FiniteIndexOrder

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds



section Core
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma unique_negative_column {col : Fin (d + 2) → ℕ} :
    card_le_of_derivative_lower_bound ({j | col j < 0} : Finset (Fin (d + 2))) = 1 := by
  have h : ({j | col j < 0} : Finset (Fin (d + 2))) = ∅ := by
    ext j
    simp
  rw [h, index_weight_empty]

omit [Fintype V] in
private lemma orbit_power_intertwining {ε : Fin (d + 2) → Sym2 V} {col : Fin (d + 2) → ℕ} {v : V}
    (hno : ∀ n t : ℕ, ¬uniform_polynomial_criterion ε univ v (card_le_of_derivative_lower_bound univ ^ n * card_le_of_derivative_lower_bound ({j | col j ≤ t} : Finset (Fin (d + 2)))))
    (n t : ℕ) : ∃ m : ℤ, exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound univ ^ n * card_le_of_derivative_lower_bound ({j | col j < t} : Finset (Fin (d + 2)))) =
      exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound univ ^ m) := by
  rcases t with _ | s
  · refine ⟨n, ?_⟩
    rw [unique_negative_column, mul_one, zpow_natCast]
  · have h := hno n s
    unfold uniform_polynomial_criterion at h
    push Not at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    convert hm using 4
    ext j
    simp only [mem_filter, mem_univ, true_and]
    omega

private lemma exists_tensor_power_bound_of_monotone (hW : finite_norm_bound_2) {ε : Fin (d + 2) → Sym2 V} (hr : edge_family_condition ε) {col : Fin (d + 2) → ℕ}
    (hcol : Monotone col) {v : V}
    (hno : ∀ n t : ℕ, ¬uniform_polynomial_criterion ε univ v (card_le_of_derivative_lower_bound univ ^ n * card_le_of_derivative_lower_bound ({j | col j ≤ t} : Finset (Fin (d + 2)))))
    (w : V) (t : ℕ) : ∃ m : ℤ, exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound ({j | col j = t} : Finset (Fin (d + 2)))) =
      exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^ m) := by
  obtain ⟨n, hn⟩ := hr.2 v (paired_branch_step ε w (card_le_of_derivative_lower_bound ({j | col j < t} : Finset (Fin (d + 2))))⁻¹)
  obtain ⟨m₀, h₀⟩ := orbit_power_intertwining hno n t
  obtain ⟨m₁, h₁⟩ := orbit_power_intertwining hno n (t + 1)
  have hw : paired_branch_step ε v (card_le_of_derivative_lower_bound univ ^ n * card_le_of_derivative_lower_bound ({j | col j < t} : Finset (Fin (d + 2)))) = w := by
    rw [paired_branch_step_mul_1 hW, hn, ← paired_branch_step_mul_1 hW, inv_mul_cancel, paired_branch_step_one hW]
  have hw₀ : paired_branch_step ε v (card_le_of_derivative_lower_bound univ ^ m₀) = w := by
    rw [← intertwiner_branch_eq hW, ← h₀, intertwiner_branch_eq hW, hw]
  refine ⟨m₁ - m₀, ?_⟩
  have e1 := h₁
  rw [index_weight_lt_succ hcol, ← mul_assoc, intertwiner_cocycle_1 hW, h₀, hw] at e1
  have e2 : exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound univ ^ m₁) =
      exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound univ ^ m₀) * exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^ (m₁ - m₀)) := by
    rw [← hw₀, ← intertwiner_cocycle_1 hW, ← zpow_add]
    congr 2
    omega
  rw [e2] at e1
  exact mul_left_cancel e1

private lemma monotone_column_chain_bound (hW : finite_norm_bound_2) (hC : ProjectiveKobayashiChain) {ε : Fin (d + 2) → Sym2 V} (hr : edge_family_condition ε)
    {v : V} (wed_100 : ¬Closed_1 ε univ v) {col : Fin (d + 2) → ℕ} (hcol : Monotone col) {T : ℕ} (hT : ∀ j, col j < T)
    (M : V → ℕ → ℤ)
    (hM : ∀ w t, exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound ({j | col j = t} : Finset (Fin (d + 2)))) = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^ M w t)) :
    ∑ t ∈ range T, ∑ u, M u t = Fintype.card V := by
  have hinj : ∀ w, Function.Injective fun m : ℤ => exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^ m) :=
    fun w => ((hC d V ε univ w).1 (not_closed_of_not_closed hW hr wed_100 w)).1
  have h_mem_1115 : ∀ w t, exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound ({j | col j < t} : Finset (Fin (d + 2)))) =
      exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^ ∑ s ∈ range t, M (paired_branch_step ε w (card_le_of_derivative_lower_bound ({j | col j < s} : Finset (Fin (d + 2))))) s) := by
    intro w t
    induction t with
    | zero => rw [unique_negative_column, range_zero, sum_empty, zpow_zero]
    | succ t ih =>
      have hd : paired_branch_step ε w (card_le_of_derivative_lower_bound univ ^ ∑ s ∈ range t,
          M (paired_branch_step ε w (card_le_of_derivative_lower_bound ({j | col j < s} : Finset (Fin (d + 2))))) s) =
          paired_branch_step ε w (card_le_of_derivative_lower_bound ({j | col j < t} : Finset (Fin (d + 2)))) := by
        rw [← intertwiner_branch_eq hW, ← ih, intertwiner_branch_eq hW]
      rw [index_weight_lt_succ hcol, intertwiner_cocycle_1 hW, ih, hM, sum_range_succ, zpow_add,
        intertwiner_cocycle_1 hW _ w (card_le_of_derivative_lower_bound univ ^ _), hd]
  have h1 : ∀ w, ∑ s ∈ range T, M (paired_branch_step ε w (card_le_of_derivative_lower_bound ({j | col j < s} : Finset (Fin (d + 2))))) s = 1 := by
    intro w
    apply hinj w
    simp only
    rw [← h_mem_1115, filtered_columns_eq_univ_of_lt hT, zpow_one]
  calc ∑ t ∈ range T, ∑ u, M u t
      = ∑ t ∈ range T, ∑ w, M (paired_branch_step ε w (card_le_of_derivative_lower_bound ({j | col j < t} : Finset (Fin (d + 2))))) t := by
        refine sum_congr rfl fun t _ => ?_
        exact (Equiv.sum_comp (paired_branch_perm hW ε (card_le_of_derivative_lower_bound ({j | col j < t} : Finset (Fin (d + 2)))))
          (fun u => M u t)).symm
    _ = ∑ w, ∑ t ∈ range T, M (paired_branch_step ε w (card_le_of_derivative_lower_bound ({j | col j < t} : Finset (Fin (d + 2))))) t := sum_comm
    _ = ∑ _w : V, (1 : ℤ) := sum_congr rfl fun w _ => h1 w
    _ = Fintype.card V := by simp

private lemma branch_step_pow (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S) = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^ M w)) (w : V) (n : ℕ) :
    exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ n) = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^
      ∑ j ∈ range n, M ((paired_branch_perm hW ε (card_le_of_derivative_lower_bound S))^[j] w)) := by
  induction n with
  | zero => simp [intertwiner_one_2 hW]
  | succ n ih =>
    have hx : paired_branch_step ε w (card_le_of_derivative_lower_bound univ ^ ∑ j ∈ range n, M ((paired_branch_perm hW ε (card_le_of_derivative_lower_bound S))^[j] w)) =
        (paired_branch_perm hW ε (card_le_of_derivative_lower_bound S))^[n] w := by
      rw [← intertwiner_branch_eq hW ε w (card_le_of_derivative_lower_bound univ ^ _), ← ih, intertwiner_branch_eq hW, paired_branch_perm_iterate hW]
    rw [pow_succ, intertwiner_cocycle_1 hW, ih, ← paired_branch_perm_iterate hW ε (card_le_of_derivative_lower_bound S) n w, hM, Finset.sum_range_succ,
      zpow_add, intertwiner_cocycle_1 hW, hx]

private lemma closed_edge_set_property (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S) = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^ M w)) (w : V) :
    exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ minimalPeriod (paired_branch_perm hW ε (card_le_of_derivative_lower_bound S)) w) = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^
      ∑ j ∈ range (minimalPeriod (paired_branch_perm hW ε (card_le_of_derivative_lower_bound S)) w), M ((paired_branch_perm hW ε (card_le_of_derivative_lower_bound S))^[j] w)) :=
  branch_step_pow hW ε S M hM w _

omit [DecidableEq V] in
private lemma minimal_period_perm_pos (τ : Perm V) (v : V) : 0 < minimalPeriod τ v := by
  have h : IsPeriodicPt τ (orderOf τ) v := by
    show τ^[orderOf τ] v = v
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl
  exact h.minimalPeriod_pos (orderOf_pos τ)

private lemma branch_period_eq_self (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (w : V) : paired_branch_step ε w (card_le_of_derivative_lower_bound S ^ minimalPeriod (paired_branch_perm hW ε (card_le_of_derivative_lower_bound S)) w) = w := by
  rw [← paired_branch_perm_iterate hW]
  exact isPeriodicPt_minimalPeriod _ w

private lemma subset_product_identity (hW : finite_norm_bound_2) (hC : ProjectiveKobayashiChain) {ε : Fin (d + 2) → Sym2 V} (hr : edge_family_condition ε)
    {v : V} (wed_100 : ¬Closed_1 ε univ v) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S) = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^ M w)) (w : V) :
    ∑ j ∈ range (minimalPeriod (paired_branch_perm hW ε (card_le_of_derivative_lower_bound S)) w), M ((paired_branch_perm hW ε (card_le_of_derivative_lower_bound S))^[j] w) = 0 ↔
      Closed_1 ε S w := by
  set ℓ := minimalPeriod (paired_branch_perm hW ε (card_le_of_derivative_lower_bound S)) w
  set s := ∑ j ∈ range ℓ, M ((paired_branch_perm hW ε (card_le_of_derivative_lower_bound S))^[j] w)
  have hℓ : 0 < ℓ := minimal_period_perm_pos _ w
  have h_loc_15107 := branch_period_eq_self hW ε S w
  have hγ : exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ ℓ) = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^ s) := closed_edge_set_property hW ε S M hM w
  have hds : paired_branch_step ε w (card_le_of_derivative_lower_bound univ ^ s) = w := by
    rw [← intertwiner_branch_eq hW ε w (card_le_of_derivative_lower_bound univ ^ s), ← hγ, intertwiner_branch_eq hW, h_loc_15107]
  have hinj := ((hC d V ε univ w).1 (not_closed_of_not_closed hW hr wed_100 w)).1
  constructor
  · intro h0
    refine ⟨ℓ, hℓ, ?_⟩
    rw [hγ, h0, zpow_zero, intertwiner_one_2 hW]
  · rintro ⟨n, hn, h1⟩
    have hdn : paired_branch_step ε w (card_le_of_derivative_lower_bound S ^ n) = w := by rw [← intertwiner_branch_eq hW, h1, paired_branch_step_one hW]
    have e1 : exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ (ℓ * n)) = (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^ s)) ^ n := by
      rw [pow_mul, intertwiner_pow hW ε _ w h_loc_15107, hγ]
    have e2 : exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ (ℓ * n)) = 1 := by
      rw [mul_comm, pow_mul, intertwiner_pow hW ε _ w hdn, h1, one_pow]
    have spe_100 : (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^ s)) ^ n = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^ (s * (n : ℤ))) := by
      rw [← intertwiner_pow hW ε _ w hds, zpow_mul, zpow_natCast]
    have h3 : exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^ (s * (n : ℤ))) = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^ (0 : ℤ)) := by
      rw [← spe_100, ← e1, e2, zpow_zero, intertwiner_one_2 hW]
    rcases mul_eq_zero.1 (hinj h3) with h | h
    · exact h
    · exact absurd h (by exact_mod_cast hn.ne')

private lemma branch_action_intertwining (hB : PolynomialIdentityWitness) (hW : finite_norm_bound_2) (hC : ProjectiveKobayashiChain) {ε : Fin (d + 2) → Sym2 V}
    (hr : edge_family_condition ε) {v : V} (wed_100 : ¬Closed_1 ε univ v) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S) = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^ M w)) (w : V) :
    ∑ j ∈ range (minimalPeriod (paired_branch_perm hW ε (card_le_of_derivative_lower_bound S)) w), M ((paired_branch_perm hW ε (card_le_of_derivative_lower_bound S))^[j] w) = 0 ∨
      (Fintype.card V : ℤ) ≤ ∑ j ∈ range (minimalPeriod (paired_branch_perm hW ε (card_le_of_derivative_lower_bound S)) w),
        M ((paired_branch_perm hW ε (card_le_of_derivative_lower_bound S))^[j] w) := by
  have hiff := subset_product_identity hW hC hr wed_100 S M hM w
  set ℓ := minimalPeriod (paired_branch_perm hW ε (card_le_of_derivative_lower_bound S)) w
  set s := ∑ j ∈ range ℓ, M ((paired_branch_perm hW ε (card_le_of_derivative_lower_bound S))^[j] w)
  have hℓ : 0 < ℓ := minimal_period_perm_pos _ w
  have h_loc_15107 := branch_period_eq_self hW ε S w
  have hγ : exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ ℓ) = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^ s) := closed_edge_set_property hW ε S M hM w
  have hds : paired_branch_step ε w (card_le_of_derivative_lower_bound univ ^ s) = w := by
    rw [← intertwiner_branch_eq hW ε w (card_le_of_derivative_lower_bound univ ^ s), ← hγ, intertwiner_branch_eq hW, h_loc_15107]
  rcases lt_trichotomy s 0 with hs | hs | hs
  · exfalso
    have hnS : ¬Closed_1 ε S w := fun h => hs.ne (hiff.2 h)
    set γ := exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^ s) with h_arg_3359
    have hS2 := ((hC d V ε S w).1 hnS).2 (ℓ : ℤ) ((2 * ℓ : ℕ) : ℤ) (by push_cast; omega)
      (Or.inl (by exact_mod_cast hℓ))
    have a1 : exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ (ℓ : ℤ)) = γ := by rw [zpow_natCast, hγ]
    have a2 : exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ ((2 * ℓ : ℕ) : ℤ)) = γ ^ 2 := by
      rw [zpow_natCast, mul_comm, pow_mul, intertwiner_pow hW ε _ w h_loc_15107, hγ]
    have hU := ((hC d V ε univ w).1 (not_closed_of_not_closed hW hr wed_100 w)).2 (2 * s) s (by omega) (Or.inr hs)
    have evr_100 : exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^ (2 * s)) = γ ^ 2 := by
      have : (card_le_of_derivative_lower_bound univ ^ (2 * s) : Order.DirectionalValuationData (d + 2)) = (card_le_of_derivative_lower_bound univ ^ s) ^ 2 := by
        rw [pow_two, ← zpow_add, two_mul]
      rw [this, intertwiner_pow hW ε _ w hds]
    rw [a1, a2] at hS2
    rw [evr_100, ← h_arg_3359] at hU
    unfold exists_involution_transversal at hS2 hU
    have ist_101 : γ⁻¹ * γ ^ 2 = γ := by group
    have ite_101 : (γ ^ 2)⁻¹ * γ = γ⁻¹ := by group
    rw [ist_101] at hS2
    rw [ite_101, (hB (d + 2)).2.2.1] at hU
    omega
  · exact Or.inl hs
  · right
    obtain ⟨k, hk⟩ : ∃ k : ℕ, s = k := ⟨s.toNat, (Int.toNat_of_nonneg hs.le).symm⟩
    rw [hk, zpow_natCast] at hds
    rw [hk]
    exact_mod_cast card_le_of_period hW hr w k (by omega) hds

omit [DecidableEq V] in
private lemma same_cycle_iff_iterate_lt_period (τ : Perm V) (v w : V) :
    SameCycle τ v w ↔ ∃ j < minimalPeriod τ v, τ^[j] v = w := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨n % minimalPeriod τ v, Nat.mod_lt _ (minimal_period_perm_pos τ v), ?_⟩
    rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hn]
  · rintro ⟨j, -, rfl⟩
    exact ⟨j, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩

open scoped Classical in
private lemma sum_eq_sum_cycles (τ : Perm V) (f : V → ℤ) :
    ∑ v, f v = ∑ q : Quotient (SameCycle.setoid τ), ∑ j ∈ range (minimalPeriod τ q.out), f (τ^[j] q.out) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun v => (⟦v⟧ : Quotient (SameCycle.setoid τ))) f]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h_loc_4613 : Finset.univ.filter (fun v => (⟦v⟧ : Quotient (SameCycle.setoid τ)) = q) =
      (Finset.range (minimalPeriod τ q.out)).image (τ^[·] q.out) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    rw [← (same_cycle_iff_iterate_lt_period τ q.out v)]
    conv_lhs => rw [← Quotient.out_eq q]
    rw [Quotient.eq]
    exact ⟨fun wed_100 => wed_100.symm, fun wed_100 => wed_100.symm⟩
  rw [h_loc_4613, Finset.sum_image fun a ha b hb e => iterate_injOn_Iio_minimalPeriod (by simpa using ha)
    (by simpa using hb) e]

private lemma column_chain_polynomial_identity (hB : PolynomialIdentityWitness) (hW : finite_norm_bound_2) (hC : ProjectiveKobayashiChain) {ε : Fin (d + 2) → Sym2 V}
    (hr : edge_family_condition ε) {v : V} (wed_100 : ¬Closed_1 ε univ v) {col : Fin (d + 2) → ℕ} (hcol : Monotone col) {T : ℕ}
    (hT : ∀ j, col j < T) (M : V → ℕ → ℤ)
    (hM : ∀ w t, exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound ({j | col j = t} : Finset (Fin (d + 2)))) = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^ M w t)) :
    ∃ t₀ < T, ∃ u₀, ∑ j ∈ range (minimalPeriod (paired_branch_perm hW ε (card_le_of_derivative_lower_bound ({j | col j = t₀} : Finset (Fin (d + 2))))) u₀),
        M ((paired_branch_perm hW ε (card_le_of_derivative_lower_bound ({j | col j = t₀} : Finset (Fin (d + 2)))))^[j] u₀) t₀ = Fintype.card V ∧
      ∀ t < T, ∀ w, ¬Closed_1 ε ({j | col j = t} : Finset (Fin (d + 2))) w →
        t = t₀ ∧ SameCycle (paired_branch_perm hW ε (card_le_of_derivative_lower_bound ({j | col j = t₀} : Finset (Fin (d + 2))))) u₀ w := by
  classical
  set τ : ℕ → Perm V := fun t => paired_branch_perm hW ε (card_le_of_derivative_lower_bound ({j | col j = t} : Finset (Fin (d + 2)))) with hτ
  set coordinate_sublattice_2 : ℕ → V → ℤ := fun t w => ∑ j ∈ range (minimalPeriod (τ t) w), M ((τ t)^[j] w) t with hCS
  have hnn : ∀ t w, 0 ≤ coordinate_sublattice_2 t w := fun t w => by
    rcases branch_action_intertwining hB hW hC hr wed_100 _ (M · t) (hM · t) w with h | h
    · exact h.ge
    · exact le_trans (by positivity) h
  have has_independent_restrictions : ∀ t w, coordinate_sublattice_2 t w ≠ 0 → (Fintype.card V : ℤ) ≤ coordinate_sublattice_2 t w := fun t w h0 =>
    (branch_action_intertwining hB hW hC hr wed_100 _ (M · t) (hM · t) w).resolve_left h0
  have house_zero_2 : ∀ t w, coordinate_sublattice_2 t w = 0 ↔ Closed_1 ε ({j | col j = t} : Finset (Fin (d + 2))) w := fun t w =>
    subset_product_identity hW hC hr wed_100 _ (M · t) (hM · t) w
  have hsum := monotone_column_chain_bound hW hC hr wed_100 hcol hT M hM
  have hcyc : ∀ t, ∑ u, M u t = ∑ q : Quotient (SameCycle.setoid (τ t)), coordinate_sublattice_2 t q.out := fun t =>
    sum_eq_sum_cycles (τ t) (M · t)
  simp only [hcyc] at hsum
  have hcard : (0 : ℤ) < Fintype.card V := by
    have : Nonempty V := ⟨v⟩
    exact_mod_cast Fintype.card_pos
  obtain ⟨t₀, ht₀, q₀, hq₀⟩ : ∃ t₀ ∈ range T, ∃ q₀ : Quotient (SameCycle.setoid (τ t₀)), coordinate_sublattice_2 t₀ q₀.out ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun q _ => h t ht q] at hsum
    omega
  have hF : ∀ t, 0 ≤ ∑ q : Quotient (SameCycle.setoid (τ t)), coordinate_sublattice_2 t q.out := fun t =>
    Finset.sum_nonneg fun q _ => hnn t q.out
  rw [← Finset.add_sum_erase _ _ ht₀, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₀)] at hsum
  have h_loc_20845 := Finset.sum_nonneg fun t (_ : t ∈ (range T).erase t₀) => hF t
  have h_loc_21041 := Finset.sum_nonneg fun q (_ : q ∈ (Finset.univ : Finset (Quotient (SameCycle.setoid (τ t₀)))).erase q₀) =>
    hnn t₀ q.out
  have h_loc_5393 := has_independent_restrictions t₀ q₀.out hq₀
  have hr1 : ∑ t ∈ (range T).erase t₀, ∑ q : Quotient (SameCycle.setoid (τ t)), coordinate_sublattice_2 t q.out = 0 := by linarith
  have rea_104 : ∑ q ∈ (Finset.univ : Finset (Quotient (SameCycle.setoid (τ t₀)))).erase q₀, coordinate_sublattice_2 t₀ q.out = 0 := by
    linarith
  have hout : ∀ t (w : V), Closed_1 ε ({j | col j = t} : Finset (Fin (d + 2)))
      (⟦w⟧ : Quotient (SameCycle.setoid (τ t))).out → Closed_1 ε ({j | col j = t} : Finset (Fin (d + 2))) w := by
    intro t w h
    have hs : SameCycle (τ t) (⟦w⟧ : Quotient (SameCycle.setoid (τ t))).out w := Quotient.mk_out (s := SameCycle.setoid (τ t)) w
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    rw [← hk, ← Equiv.Perm.iterate_eq_pow]
    clear hk hs
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact closed_paired_branch_step hW ε _ _ ih
  refine ⟨t₀, Finset.mem_range.1 ht₀, q₀.out, by linarith, fun t ht w hw => ?_⟩
  have eva_108 : coordinate_sublattice_2 t (⟦w⟧ : Quotient (SameCycle.setoid (τ t))).out ≠ 0 := fun h0 => hw (hout t w ((house_zero_2 t _).1 h0))
  have h_loc_16547 : t = t₀ := by
    by_contra h_loc_16547
    have hmem : t ∈ (range T).erase t₀ := Finset.mem_erase.2 ⟨h_loc_16547, Finset.mem_range.2 ht⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hF t).1 hr1 t hmem
    exact eva_108 ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => hnn t q.out).1 h1 _ (Finset.mem_univ _))
  subst h_loc_16547
  refine ⟨rfl, ?_⟩
  have hq : (⟦w⟧ : Quotient (SameCycle.setoid (τ t))) = q₀ := by
    by_contra hq
    exact eva_108 ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => hnn t q.out).1 rea_104 _
      (Finset.mem_erase.2 ⟨hq, Finset.mem_univ _⟩))
  rw [← hq]
  exact Quotient.mk_out (s := SameCycle.setoid (τ t)) w

omit [DecidableEq V] in
private lemma cycle_sum_iterate_eq (τ : Perm V) (f : V → ℤ) (w : V) (m : ℕ) :
    ∑ j ∈ range (minimalPeriod τ (τ^[m] w)), f (τ^[j] (τ^[m] w)) =
      ∑ j ∈ range (minimalPeriod τ w), f (τ^[j] w) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih, Function.iterate_succ_apply']
    generalize τ^[m] w = x
    have hx : x ∈ periodicPts τ := mk_mem_periodicPts (minimal_period_perm_pos τ x) (isPeriodicPt_minimalPeriod τ x)
    rw [minimalPeriod_apply hx]
    obtain ⟨k, hk⟩ : ∃ k, minimalPeriod τ x = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (minimal_period_perm_pos τ x).ne'
    have h2 : τ^[k + 1] x = x := by rw [← hk]; exact isPeriodicPt_minimalPeriod τ x
    rw [hk]
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ']
    have h1 : ∀ j, τ^[j] (τ x) = τ^[j + 1] x := fun j => (Function.iterate_succ_apply τ j x).symm
    simp only [h1, h2, Function.iterate_zero_apply]

private lemma closed_orbit_of_period_power (hN : BoundedIntegralPolynomialData) (hB : PolynomialIdentityWitness) (hW : finite_norm_bound_2) (hBC : finite_norm_condition_3)
    {ε : Fin (d + 2) → Sym2 V} (hr : edge_family_condition ε) {v : V} (wed_100 : ¬Closed_1 ε univ v) (S : Finset (Fin (d + 2))) (u₀ : V)
    (h_mem_1062 : exists_real_invertible_intertwiner ε u₀ (card_le_of_derivative_lower_bound S ^ minimalPeriod (paired_branch_perm hW ε (card_le_of_derivative_lower_bound S)) u₀) =
      exists_real_invertible_intertwiner ε u₀ (card_le_of_derivative_lower_bound univ ^ Fintype.card V))
    (hnc : ¬Closed_1 ε S u₀)
    (nonvanishing_on_closed_ball_of_frequently : ∀ w, ¬SameCycle (paired_branch_perm hW ε (card_le_of_derivative_lower_bound S)) u₀ w →
      exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ minimalPeriod (paired_branch_perm hW ε (card_le_of_derivative_lower_bound S)) w) = 1) :
    S.card + selected_edge_count ε S = d + 3 := by
  classical
  set τ := paired_branch_perm hW ε (card_le_of_derivative_lower_bound S) with hτ
  set σ := paired_branch_perm hW ε (card_le_of_derivative_lower_bound (univ : Finset (Fin (d + 2)))) with hσ
  set integer_component_hom : V → ℤ := fun w => ((exists_extension_matrix_data (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S))).length : ℤ) with h_mem_802
  set h_loc_11046 : V → ℤ := fun w => ((exists_extension_matrix_data (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound (univ : Finset (Fin (d + 2)))))).length : ℤ) with h_mem_1392
  have eva_108 : ∀ i, ∃ x, x ∈ ε i := fun i => Sym2.ind (fun a b => ⟨a, Sym2.mem_mk_left a b⟩) (ε i)
  have h_loc_5342 : ∑ w, integer_component_hom w = 2 * S.card := by
    have h := (hBC d V ε S).2 hr.1 univ (fun _ _ _ _ => mem_univ _)
    have hf : ({i ∈ S | ∃ x ∈ (univ : Finset V), x ∈ ε i} : Finset _) = S := by
      ext i
      simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
      exact fun _ => eva_108 i
    rw [hf] at h
    simp only [h_mem_802]
    exact_mod_cast h
  have h_loc_1684 : ∑ w, h_loc_11046 w = 2 * (d + 2) := by
    have h := (hBC d V ε univ).2 hr.1 univ (fun _ _ _ _ => mem_univ _)
    have hf : ({i ∈ (univ : Finset (Fin (d + 2))) | ∃ x ∈ (univ : Finset V), x ∈ ε i} : Finset _) = univ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, iff_true]
      exact eva_108 i
    rw [hf, card_univ, Fintype.card_fin] at h
    simp only [h_mem_1392]
    exact_mod_cast h
  have h_lt_616 : 0 < minimalPeriod τ u₀ := minimal_period_perm_pos τ u₀
  obtain ⟨n, hn⟩ : ∃ n, minimalPeriod τ u₀ = n + 1 := ⟨minimalPeriod τ u₀ - 1, by omega⟩
  have h_loc_23872 := (hBC d V ε S).1 u₀ n (fun j hj h1 => hnc ⟨j, by simp at hj; omega, h1⟩)
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
  have h_loc_6260 := not_closed_of_not_closed hW hr wed_100 u₀
  have h_mem_1579 := (hBC d V ε univ).1 u₀ m (fun j hj h1 => h_loc_6260 ⟨j, by simp at hj; omega, h1⟩)
  rw [← hn, h_mem_1062, hm] at h_loc_23872
  rw [h_loc_23872] at h_mem_1579
  have hp : Fintype.card V ≤ minimalPeriod σ u₀ := by
    apply card_le_of_period hW hr u₀ _ (minimal_period_perm_pos σ u₀)
    rw [← paired_branch_perm_iterate hW]
    exact isPeriodicPt_minimalPeriod σ u₀
  have hinj : ∀ a ∈ range (Fintype.card V), ∀ b ∈ range (Fintype.card V), σ^[a] u₀ = σ^[b] u₀ → a = b := by
    intro a ha b hb e
    simp only [mem_range] at ha hb
    exact iterate_injOn_Iio_minimalPeriod (by simp; omega) (by simp; omega) e
  have h_loc_2541 : (range (Fintype.card V)).image (fun j => σ^[j] u₀) = univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn (fun a ha b hb e => hinj a ha b hb e), card_range]
  have hU : ∑ j ∈ range (m + 1), h_loc_11046 (paired_branch_step ε u₀ (card_le_of_derivative_lower_bound univ ^ j)) = 2 * (d + 2) := by
    rw [← hm, ← h_loc_1684, ← h_loc_2541, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [paired_branch_perm_iterate hW]
  have hL : ∑ j ∈ range (minimalPeriod τ u₀), integer_component_hom (τ^[j] u₀) =
      2 * (d + 2) - 2 * (Fintype.card V : ℤ) + 2 * (minimalPeriod τ u₀ : ℤ) := by
    have e : ∑ j ∈ range (minimalPeriod τ u₀), integer_component_hom (τ^[j] u₀) =
        ∑ j ∈ range (n + 1), ((exists_extension_matrix_data (exists_real_invertible_intertwiner ε (paired_branch_step ε u₀ (card_le_of_derivative_lower_bound S ^ j)) (card_le_of_derivative_lower_bound S))).length : ℤ) := by
      rw [hn]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [h_mem_802, hτ, paired_branch_perm_iterate hW]
    rw [e, hn, hm]
    rw [hn] at h_mem_1579
    simp only [h_mem_1392] at hU
    push_cast
    linarith
  have hcyc : ∀ w, ¬SameCycle τ u₀ w →
      ∑ j ∈ range (minimalPeriod τ w), integer_component_hom (τ^[j] w) = 2 * (minimalPeriod τ w : ℤ) - 2 := by
    intro w hw
    have stable_subspace_of_commuting_span : ∀ j, 0 < j → j < minimalPeriod τ w → exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ j) ≠ 1 := by
      intro j hj h_le_4657 h
      have hd : τ^[j] w = w := by
        rw [hτ, paired_branch_perm_iterate hW, ← intertwiner_branch_eq hW, h, paired_branch_step_one hW]
      exact absurd ((IsPeriodicPt.minimalPeriod_le hj hd)) (by omega)
    have h := w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.card_eq_iff_closed.FiniteOrderedBasis.integral_polynomial_graph_bound hN hB hW hBC ε S w
      (minimalPeriod τ w) (minimal_period_perm_pos τ w) (nonvanishing_on_closed_ball_of_frequently w hw) stable_subspace_of_commuting_span
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h_mem_802, hτ, paired_branch_perm_iterate hW]
  set c : ℤ := 2 * (d + 2) - 2 * (Fintype.card V : ℤ) + 2 with hc
  set f : V → ℤ := fun w => integer_component_hom w - 2 - if w = u₀ then c else 0 with hf
  have hfc : ∀ w, ∑ j ∈ range (minimalPeriod τ w), f (τ^[j] w) = -2 := by
    intro w
    by_cases h : SameCycle τ u₀ w
    · obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      rw [← Equiv.Perm.iterate_eq_pow] at hk
      rw [← hk, cycle_sum_iterate_eq]
      simp only [hf, Finset.sum_sub_distrib, hL, Finset.sum_const, card_range, nsmul_eq_mul]
      have bounded_field_representation_one : ∑ j ∈ range (minimalPeriod τ u₀), (if τ^[j] u₀ = u₀ then c else 0) = c := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j hj hj0
          rw [ite_eq_right_iff]
          intro e
          simp only [mem_range] at hj
          exact absurd (IsPeriodicPt.minimalPeriod_le (Nat.pos_of_ne_zero hj0) e) (by omega)
        · intro h0
          simp at h0
          omega
      rw [bounded_field_representation_one, hc]
      ring
    · have hz : ∀ j, (if τ^[j] w = u₀ then c else 0) = 0 := by
        intro j
        rw [ite_eq_right_iff]
        intro e
        exact (h ⟨-(j : ℤ), by rw [← e, zpow_neg, zpow_natCast, Equiv.Perm.iterate_eq_pow]; simp⟩).elim
      simp only [hf, Finset.sum_sub_distrib, hcyc w h, hz, Finset.sum_const_zero, Finset.sum_const, card_range,
        nsmul_eq_mul]
      ring
  have h_le_3987 := w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.card_eq_iff_closed.FinitePartition_1.sum_eq_cycle_count_mul τ f (-2) hfc
  have hcc : selected_edge_count ε S = w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.card_eq_iff_closed.FinitePartition_1.permutation_weight τ :=
    w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.card_eq_iff_closed.FinitePartition_1.card_orbit_quotient_eq_cycle_count τ
  simp only [hf, Finset.sum_sub_distrib, h_loc_5342, Finset.sum_const, card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', mem_univ, ite_true] at h_le_3987
  rw [hcc]
  have : (S.card : ℤ) + (w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.card_eq_iff_closed.FinitePartition_1.permutation_weight τ : ℤ) = d + 3 := by
    rw [hc] at h_le_3987
    linarith
  exact_mod_cast this

private lemma closed_of_reachable_branch (hW : finite_norm_bound_2) (hC : ProjectiveKobayashiChain) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (u₀ : V) (nonvanishing_on_closed_ball_of_frequently : ∀ w, ¬SameCycle (paired_branch_perm hW ε (card_le_of_derivative_lower_bound S)) u₀ w → Closed_1 ε S w) (w : V)
    (g : Order.DirectionalValuationData (d + 2)) (hg : g ∈ fg_adjoin_and_is_transcendence_basis S) : ∃ n : ℕ, paired_branch_step ε w g = paired_branch_step ε w (card_le_of_derivative_lower_bound S ^ n) := by
  have hA : ∀ x, Closed_1 ε S x → ∀ h ∈ fg_adjoin_and_is_transcendence_basis S, SameCycle (paired_branch_perm hW ε (card_le_of_derivative_lower_bound S)) x (paired_branch_step ε x h) := by
    intro x hx h hh
    have h_loc_18913 : ¬uniform_polynomial_criterion ε S x h := fun hoff => ((hC d V ε S x).2 h hh hoff).1 hx
    simp only [uniform_polynomial_criterion, not_forall, not_not] at h_loc_18913
    obtain ⟨n, hn⟩ := h_loc_18913
    refine ⟨n, ?_⟩
    rw [paired_branch_perm_zpow_apply, ← intertwiner_branch_eq hW ε x h, hn, intertwiner_branch_eq hW]
  have aev_102 : SameCycle (paired_branch_perm hW ε (card_le_of_derivative_lower_bound S)) w (paired_branch_step ε w g) := by
    by_cases hw : Closed_1 ε S w
    · exact hA w hw g hg
    have hw' : SameCycle (paired_branch_perm hW ε (card_le_of_derivative_lower_bound S)) u₀ w := by
      by_contra h
      exact hw (nonvanishing_on_closed_ball_of_frequently w h)
    by_cases hx : Closed_1 ε S (paired_branch_step ε w g)
    · have h := hA _ hx g⁻¹ (inv_mem hg)
      rw [← paired_branch_step_mul_1 hW, mul_inv_cancel, paired_branch_step_one hW] at h
      exact h.symm
    · have hx' : SameCycle (paired_branch_perm hW ε (card_le_of_derivative_lower_bound S)) u₀ (paired_branch_step ε w g) := by
        by_contra h
        exact hx (nonvanishing_on_closed_ball_of_frequently _ h)
      exact hw'.symm.trans hx'
  obtain ⟨n, hn⟩ := aev_102.exists_nat_pow_eq
  exact ⟨n, by rw [← hn, paired_branch_perm_pow]⟩

end Core

theorem finite_orbit_bound : prime_absolute_value_hypothesis := by
  intro hN hB hW hC hBC d V _ _ ε col v hr hcol wed_100
  classical
  by_cases hoff : ∃ n t : ℕ, uniform_polynomial_criterion ε univ v (card_le_of_derivative_lower_bound univ ^ n * card_le_of_derivative_lower_bound ({j | col j ≤ t} : Finset (Fin (d + 2))))
  · exact Or.inl hoff
  right
  push Not at hoff
  choose M hM using exists_tensor_power_bound_of_monotone hW hr hcol hoff
  set T := (univ : Finset (Fin (d + 2))).sup col + 1 with h_arg_14208
  have hT : ∀ j, col j < T := fun j => Nat.lt_succ_of_le (le_sup (mem_univ j))
  obtain ⟨t₀, ht₀, u₀, h_mem_1062, huniq⟩ := column_chain_polynomial_identity hB hW hC hr wed_100 hcol hT M hM
  set B : Finset (Fin (d + 2)) := {j | col j = t₀} with h_arg_4920
  have adm_100 : ∀ w, exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound B) = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound univ ^ M w t₀) := fun w => hM w t₀
  have : Nonempty V := ⟨v⟩
  have h_le_1258 : Fintype.card V ≠ 0 := Fintype.card_ne_zero
  have hnc : ¬Closed_1 ε B u₀ := by
    rw [← subset_product_identity hW hC hr wed_100 B (M · t₀) adm_100 u₀, h_mem_1062]
    exact_mod_cast h_le_1258
  have nonvanishing_on_closed_ball_of_frequently : ∀ w, ¬SameCycle (paired_branch_perm hW ε (card_le_of_derivative_lower_bound B)) u₀ w → Closed_1 ε B w := by
    intro w hw
    by_contra h
    exact hw (huniq t₀ ht₀ w h).2
  obtain ⟨i, hi⟩ : ∃ i, col i = t₀ := by
    by_contra h
    push Not at h
    have hB0 : B = ∅ := by
      ext j
      simp [h_arg_4920, h j]
    have : Closed_1 ε B u₀ := ⟨1, one_pos, by rw [hB0, index_weight_empty, one_pow, intertwiner_one_2 hW]⟩
    exact hnc this
  have h_loc_3813 : bal_100 col i = B := by
    ext j
    simp [bal_100, h_arg_4920, hi]
  refine ⟨i, ?_, ?_, ?_⟩
  · intro j hj w
    by_contra h
    have hj' : bal_100 col j = ({j' | col j' = col j} : Finset (Fin (d + 2))) := rfl
    rw [hj'] at h
    exact hj ((huniq (col j) (hT j) w h).1.trans hi.symm)
  · rw [h_loc_3813]
    refine closed_orbit_of_period_power hN hB hW hBC hr wed_100 B u₀ ?_ hnc ?_
    · rw [closed_edge_set_property hW ε B (M · t₀) adm_100 u₀, h_mem_1062, zpow_natCast]
    · intro w hw
      have h0 := (subset_product_identity hW hC hr wed_100 B (M · t₀) adm_100 w).2 (nonvanishing_on_closed_ball_of_frequently w hw)
      rw [closed_edge_set_property hW ε B (M · t₀) adm_100 w, h0, zpow_zero, intertwiner_one_2 hW]
  · rw [h_loc_3813]
    exact closed_of_reachable_branch hW hC ε B u₀ nonvanishing_on_closed_ball_of_frequently

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
