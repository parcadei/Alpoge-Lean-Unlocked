import P.ModelLiftingPrinciples_M72197
import P.RelationOfSameCycle_M34835
import P.RemainingEdgesSublist_M06300

open Equiv Equiv.Perm Function

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
open _root_.w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.card_eq_iff_closed.FinitePartition_1
  w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.card_eq_iff_closed.FiniteOrderBasis

section Walk
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V)
include hW

private theorem paired_branch_step_mul_2 (v : V) (g h : Order.DirectionalValuationData (d + 2)) : paired_branch_step ε v (g * h) = paired_branch_step ε (paired_branch_step ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem directional_derivative_mul (v : V) (g h : Order.DirectionalValuationData (d + 2)) :
    exists_real_invertible_intertwiner ε v (g * h) = exists_real_invertible_intertwiner ε v g * exists_real_invertible_intertwiner ε (paired_branch_step ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem paired_branch_step_one_1 (v : V) : paired_branch_step ε v 1 = v := (hW d V ε v).2.1

private theorem intertwiner_one (v : V) : exists_real_invertible_intertwiner ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem paired_branch_step_gen (v : V) (i : Fin (d + 2)) : paired_branch_step ε v (gen i) = flat_condition_transpose (ε i) v :=
  ((hW d V ε v).2.2.2.1 i).1

private theorem branch_restriction_gen (v : V) (i : Fin (d + 2)) : exists_real_invertible_intertwiner ε v (gen i) = if v ∈ ε i then gen i else 1 :=
  ((hW d V ε v).2.2.2.1 i).2

private noncomputable def paired_branch_perm (g : Order.DirectionalValuationData (d + 2)) : Perm V where
  toFun v := paired_branch_step ε v g
  invFun v := paired_branch_step ε v g⁻¹
  left_inv v := by
    change paired_branch_step ε (paired_branch_step ε v g) g⁻¹ = v
    rw [← paired_branch_step_mul_2 hW, mul_inv_cancel, paired_branch_step_one_1 hW]
  right_inv v := by
    change paired_branch_step ε (paired_branch_step ε v g⁻¹) g = v
    rw [← paired_branch_step_mul_2 hW, inv_mul_cancel, paired_branch_step_one_1 hW]

private theorem branch_perm_apply (g : Order.DirectionalValuationData (d + 2)) (v : V) : paired_branch_perm hW ε g v = paired_branch_step ε v g := rfl

private theorem paired_branch_coboundary (S : Finset (Fin (d + 2))) (ρ : V → Order.DirectionalValuationData (d + 2))
    (hρ : ∀ i ∈ S, ∀ v, exists_real_invertible_intertwiner ε v (gen i) = (ρ v)⁻¹ * ρ (paired_branch_step ε v (gen i))) :
    ∀ g ∈ fg_adjoin_and_is_transcendence_basis S, ∀ v, exists_real_invertible_intertwiner ε v g = (ρ v)⁻¹ * ρ (paired_branch_step ε v g) := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hρ i hi
  | one => intro v; rw [intertwiner_one hW, paired_branch_step_one_1 hW, inv_mul_cancel]
  | mul x y _ _ hx hy => intro v; rw [directional_derivative_mul hW, paired_branch_step_mul_2 hW, hx, hy]; group
  | inv x _ hx =>
    intro v
    have h1 : paired_branch_step ε (paired_branch_step ε v x⁻¹) x = v := by rw [← paired_branch_step_mul_2 hW, inv_mul_cancel, paired_branch_step_one_1 hW]
    have h2 := directional_derivative_mul hW ε v x⁻¹ x
    rw [inv_mul_cancel, intertwiner_one hW, hx, h1] at h2
    rw [eq_inv_of_mul_eq_one_left h2.symm]
    group

end Walk

private theorem gen_mul_self {n : ℕ} (i : Fin n) : (gen i : Order.DirectionalValuationData n) * gen i = 1 :=
  PresentedGroup.one_of_mem (x := FreeGroup.of i * FreeGroup.of i) ⟨i, rfl⟩

private theorem generator_inv {n : ℕ} (i : Fin n) : (gen i : Order.DirectionalValuationData n)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_right (gen_mul_self i)

private theorem transpose_pair_eq_swap {V : Type} [DecidableEq V] (x y : V) : flat_condition_transpose s(x, y) = swap x y := rfl

private theorem distinguished_index_mem {n : ℕ} (S : Finset (Fin n)) : card_le_of_derivative_lower_bound S ∈ fg_adjoin_and_is_transcendence_basis S := by
  unfold card_le_of_derivative_lower_bound exists_eventual_affine_exponent fg_adjoin_and_is_transcendence_basis
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

private theorem empty_product_eq_one {n : ℕ} : card_le_of_derivative_lower_bound (∅ : Finset (Fin n)) = 1 := by
  simp [card_le_of_derivative_lower_bound, exists_eventual_affine_exponent]

private theorem ordered_product_insert_max {n : ℕ} (a : Fin n) (S : Finset (Fin n)) (h : ∀ x ∈ S, x < a) :
    card_le_of_derivative_lower_bound (insert a S) = card_le_of_derivative_lower_bound S * gen a := by
  have hs : ∀ P : Finset (Fin n), ((List.finRange n).filter (· ∈ P)).Pairwise (· < ·) :=
    fun P => (List.pairwise_lt_finRange n).filter _
  have hl : (List.finRange n).filter (· ∈ insert a S) = (List.finRange n).filter (· ∈ S) ++ [a] := by
    symm
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => absurd (h1.trans h2) (lt_irrefl _))
      ?_ (hs _) ?_
    · rw [List.pairwise_append]
      refine ⟨hs S, by simp, ?_⟩
      intro x hx y hy
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
      simp only [List.mem_singleton] at hy
      exact hy ▸ h x hx
    · rw [List.perm_ext_iff_of_nodup _ ((hs _).imp ne_of_lt)]
      · intro x
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_insert,
          List.mem_append, List.mem_singleton]
        tauto
      · refine List.Pairwise.imp ne_of_lt ?_
        rw [List.pairwise_append]
        refine ⟨hs S, by simp, ?_⟩
        intro x hx y hy
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
        simp only [List.mem_singleton] at hy
        exact hy ▸ h x hx
  simp only [card_le_of_derivative_lower_bound, hl, exists_eventual_affine_exponent, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]

section Induction
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V)

private def Num_100 (S : Finset (Fin (d + 2))) : Prop :=
  (∃ ρ : V → Order.DirectionalValuationData (d + 2), ∀ i ∈ S, ∀ v, exists_real_invertible_intertwiner ε v (gen i) = (ρ v)⁻¹ * ρ (paired_branch_step ε v (gen i))) ∧
    ∀ i ∈ S, ∀ v, (paired_branch_perm hW ε (card_le_of_derivative_lower_bound S)).SameCycle v (paired_branch_step ε v (gen i))

private theorem subset_index_eq_perm_index (S : Finset (Fin (d + 2))) : selected_edge_count ε S = permutation_weight (paired_branch_perm hW ε (card_le_of_derivative_lower_bound S)) := by
  unfold selected_edge_count
  exact card_orbit_quotient_eq_cycle_count (paired_branch_perm hW ε (card_le_of_derivative_lower_bound S))

private theorem paired_branch_insert_swap (a : Fin (d + 2)) (S : Finset (Fin (d + 2))) (h : ∀ x ∈ S, x < a) (x y : V)
    (hxy : ε a = s(x, y)) : paired_branch_perm hW ε (card_le_of_derivative_lower_bound (insert a S)) = swap x y * paired_branch_perm hW ε (card_le_of_derivative_lower_bound S) := by
  ext v
  rw [Perm.mul_apply, branch_perm_apply, branch_perm_apply, ordered_product_insert_max a S h, paired_branch_step_mul_2 hW, paired_branch_step_gen hW, hxy,
    transpose_pair_eq_swap]

private theorem closed_of_prime_power_window (S : Finset (Fin (d + 2))) (hG : Num_100 hW ε S) (v : V) : Closed_1 ε S v := by
  obtain ⟨ρ, hρ⟩ := hG.1
  refine ⟨(Fintype.card V).factorial, Nat.factorial_pos _, ?_⟩
  have hc : card_le_of_derivative_lower_bound S ^ (Fintype.card V).factorial ∈ fg_adjoin_and_is_transcendence_basis S := Subgroup.pow_mem _ (distinguished_index_mem S) _
  rw [paired_branch_coboundary hW ε S ρ hρ _ hc v, ((hW d V ε v).2.2.2.2 (card_le_of_derivative_lower_bound S)).2.2.2.2.1, inv_mul_cancel]

private theorem card_bound_and_equality_case (hε : ∀ i, ¬(ε i).IsDiag) (S : Finset (Fin (d + 2))) :
    Fintype.card V ≤ S.card + selected_edge_count ε S ∧ (S.card + selected_edge_count ε S = Fintype.card V → Num_100 hW ε S) := by
  induction S using Finset.induction_on_max with
  | empty =>
    have h1 : paired_branch_perm hW ε (card_le_of_derivative_lower_bound ∅) = 1 := by
      ext v
      rw [branch_perm_apply, empty_product_eq_one, paired_branch_step_one_1 hW, Perm.one_apply]
    rw [subset_index_eq_perm_index hW, h1, cycle_count_one_eq_card]
    exact ⟨by simp, fun _ => ⟨⟨1, by simp⟩, by simp⟩⟩
  | insert a S ha ih =>
    have haS : a ∉ S := fun h => lt_irrefl a (ha a h)
    obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (ε a)
    have hxy' : ε a = s(x, y) := hxy.symm
    have eva_108 : x ≠ y := by
      have := hε a
      rw [hxy', Sym2.mk_isDiag_iff] at this
      exact this
    have hP := paired_branch_insert_swap hW ε a S ha x y hxy'
    rw [Finset.card_insert_of_notMem haS, subset_index_eq_perm_index hW, hP]
    rw [subset_index_eq_perm_index hW] at ih
    set τ := paired_branch_perm hW ε (card_le_of_derivative_lower_bound S) with hτ
    by_cases h : τ.SameCycle x y
    · have h2 := cycle_count_swap_of_not_same_cycle (not_same_cycle_after_swap eva_108 h)
      rw [swap_mul_self_mul] at h2
      refine ⟨by omega, fun h3 => ?_⟩
      omega
    · have h2 := cycle_count_swap_of_not_same_cycle h
      refine ⟨by omega, fun h3 => ?_⟩
      obtain ⟨⟨ρ, hρ⟩, hcomp⟩ := ih.2 (by omega)
      have hyx : ¬τ.SameCycle y x := fun h' => h h'.symm
      have hgen : ∀ v, paired_branch_step ε v (gen a) = swap x y v := fun v => by rw [paired_branch_step_gen hW, hxy', transpose_pair_eq_swap]
      refine ⟨⟨fun w => if τ.SameCycle y w then ρ x * gen a * (ρ y)⁻¹ * ρ w else ρ w, ?_⟩, ?_⟩
      · intro i hi v
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [branch_restriction_gen hW, hgen, hxy']
          beta_reduce
          by_cases hvx : v = x
          · subst hvx
            simp [swap_apply_left, hyx, SameCycle.refl]
          by_cases hvy : v = y
          · subst hvy
            simp [swap_apply_right, hyx, SameCycle.refl, generator_inv]
          · have wed_100 : v ∉ s(x, y) := by simp [hvx, hvy]
            rw [swap_apply_of_ne_of_ne hvx    hvy, ite_eq_right wed_100, inv_mul_cancel]
        · have hc := hcomp i hi v
          have hiff : τ.SameCycle y v ↔ τ.SameCycle y (paired_branch_step ε v (gen i)) :=
            ⟨fun h' => h'.trans hc, fun h' => h'.trans hc.symm⟩
          rw [hρ i hi v]
          beta_reduce
          by_cases hyv : τ.SameCycle y v
          · rw [ite_eq_left hyv, ite_eq_left (hiff.1 hyv)]
            group
          · rw [ite_eq_right hyv, ite_eq_right (fun h' => hyv (hiff.2 h'))]
      · intro i hi v
        rw [hP]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [hgen]
          by_cases hvx : v = x
          · subst hvx
            rw [swap_apply_left]
            exact same_cycle_swap_mul_1 h
          by_cases hvy : v = y
          · subst hvy
            rw [swap_apply_right]
            exact (same_cycle_swap_mul_1 h).symm
          · rw [swap_apply_of_ne_of_ne hvx hvy]
        · exact same_cycle_swap_mul h (hcomp i hi v)

end Induction

theorem finite_transposition_result : combinatorial_hypothesis := by
  intro hN hB hW _ hC d V _ _ ε S hε
  constructor
  · intro h
    exact closed_of_prime_power_window hW ε S ((card_bound_and_equality_case hW ε hε S).2 h)
  · intro nonvanishing_on_closed_ball_of_frequently
    set σ := paired_branch_perm hW ε (card_le_of_derivative_lower_bound S) with hσ
    have key := sum_eq_cycle_count_mul σ
      (fun v => ((exists_extension_matrix_data (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S))).length : ℤ) - 2) (-2) (fun v => by
        rw [Finset.sum_sub_distrib]
        have := sum_orbit_lengths_eq hN hB hW hC ε hε S v (nonvanishing_on_closed_ball_of_frequently v)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [show (⇑σ) = fun w => paired_branch_step ε w (card_le_of_derivative_lower_bound S) from rfl, this]
        ring)
    have hsum := (hC d V ε S).2 hε Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
    have hS : ({i ∈ S | ∃ v ∈ (Finset.univ : Finset V), v ∈ ε i} : Finset _) = S := by
      apply Finset.filter_true_of_mem
      intro i _
      induction ε i using Sym2.ind with
      | h p q => exact ⟨p, Finset.mem_univ _, Sym2.mem_mk_left p q⟩
    rw [hS] at hsum
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
    rw [subset_index_eq_perm_index hW, ← hσ]
    have hsum' : ∑ v : V, ((exists_extension_matrix_data (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S))).length : ℤ) = 2 * S.card := by exact_mod_cast hsum
    rw [hsum'] at key
    omega

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
