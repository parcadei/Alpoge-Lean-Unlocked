import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.IntegralDifferentialTensorLattice_M98769
import P.IdealSetUnitSubgroup_M98714
import P.NonemptyKernelQuotientPiEquiv_M23252
import P.NonemptyKernelQuotientEquiv_M20016
import P.ValuationSubLeOfSuccessiveBounds_M38205
import P.IntegerEndApply_M94297

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace ScaleSeparationBounds

open NumberField NumberField.InfinitePlace FiniteGroupCounting_1

private lemma permute_integer_functions_pow {X : Type*} (π : Equiv.Perm X) (k : ℕ) (f : X → ℤ) :
    (permute_integer_functions π ^ k) f = f ∘ ⇑(π ^ k) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    show (permute_integer_functions π ^ k) (permute_integer_functions π f) = _
    rw [ih]
    funext x
    simp only [Function.comp_apply, pow_succ', Equiv.Perm.mul_apply]
    rfl

private lemma invariant_under_perm_pow {X ι : Type*} (π : Equiv.Perm X) (c : X → ι) (hc : ∀ x, c (π x) = c x)
    (k : ℕ) (x : X) : c ((π ^ k) x) = c x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hc, ih]

private lemma endomorphism_coefficient_invariant {A B : Type*} [AddCommGroup A] [AddCommGroup B] (σA : AddMonoid.End A)
    (h_loc_21290 : AddMonoid.End B) (n : ℕ) (e : A ≃+ B) (he : ∀ a, e (σA a) = h_loc_21290 (e a)) :
    (endomorphism_level_condition h_loc_21290 n → endomorphism_level_condition σA n) ∧ endomorphism_coefficient σA n = endomorphism_coefficient h_loc_21290 n := by
  obtain ⟨⟨inverse_matrix_relations⟩, ⟨decode_assignment⟩⟩ := Deduction_1.two_operator_vanishing_principle.FiniteGroupCounting_1.iterate_fixed_points_add_equiv σA h_loc_21290 n e he
  refine ⟨fun h => ?_, ?_⟩
  · have := h.1
    have := h.2
    exact ⟨Finite.of_equiv _ inverse_matrix_relations.toEquiv.symm, Finite.of_equiv _ decode_assignment.toEquiv.symm⟩
  · unfold endomorphism_coefficient
    rw [Nat.card_congr inverse_matrix_relations.toEquiv, Nat.card_congr decode_assignment.toEquiv]

private lemma identity_endomorphism_coefficient (d n : ℕ) (hd : 0 < d) (hn : 0 < n) (hdn : d ∣ n) :
    endomorphism_level_condition (coordinate_endomorphism (1 : AddMonoid.End ℤ) d) n ∧
      endomorphism_coefficient (coordinate_endomorphism (1 : AddMonoid.End ℤ) d) n = (n : ℚ) / d := by
  obtain ⟨e, rfl⟩ := hdn
  have he : 0 < e := Nat.pos_of_mul_pos_left hn
  obtain ⟨_, ⟨inverse_matrix_relations⟩, ⟨decode_assignment⟩⟩ :=
    Deduction_1.two_operator_vanishing_principle.FiniteGroupCounting_1.coordinate_iterate_fixed_points_nonempty (1 : AddMonoid.End ℤ) d e hd (one_pow e)
  obtain ⟨⟨pair_eq_code_of_equality, f1⟩, hq⟩ := Deduction_1.two_operator_vanishing_principle.FiniteGroupCounting_1.integer_end_apply e he
  refine ⟨⟨Finite.of_equiv _ inverse_matrix_relations.toEquiv.symm, Finite.of_equiv _ decode_assignment.toEquiv.symm⟩, ?_⟩
  unfold endomorphism_coefficient
  rw [Nat.card_congr inverse_matrix_relations.toEquiv, Nat.card_congr decode_assignment.toEquiv]
  rw [show ((Nat.card (integral_differential_tensor_lattice (1 : AddMonoid.End ℤ) e) : ℚ) / Nat.card (iterate_fixed_points (1 : AddMonoid.End ℤ) e))
    = endomorphism_coefficient (1 : AddMonoid.End ℤ) e from rfl, hq]
  have : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp

theorem cyclic_orbit_count {X ι : Type*} [Finite X] [Fintype ι] (π : Equiv.Perm X) (n : ℕ)
    (hn : 0 < n) (hπ : π ^ n = 1) (c : X → ι) (hc : ∀ x, c (π x) = c x)
    (hsurj : Function.Surjective c) (h_loc_5323 : ∀ x y, c x = c y → ∃ i : ℕ, (π ^ i) x = y) :
    permute_integer_functions π ^ n = 1 ∧ endomorphism_level_condition (permute_integer_functions π) n ∧
      endomorphism_coefficient (permute_integer_functions π) n = ∏ i : ι, ((n : ℚ) / Nat.card {x // c x = i}) := by
  have ten_101 : permute_integer_functions π ^ n = 1 := by
    ext f x
    rw [permute_integer_functions_pow, hπ]
    rfl
  refine ⟨ten_101, ?_⟩
  set x₀ : ι → X := Function.surjInv hsurj with h_arg_10955
  have hx₀ : ∀ i, c (x₀ i) = i := Function.surjInv_eq hsurj
  set p : ι → ℕ := fun i => Function.minimalPeriod (⇑π) (x₀ i) with h_loc_5588
  have hper : ∀ i, Function.IsPeriodicPt (⇑π) n (x₀ i) := by
    intro i
    show (⇑π)^[n] (x₀ i) = x₀ i
    rw [Equiv.Perm.iterate_eq_pow, hπ]
    rfl
  have hp_pos : ∀ i, 0 < p i := fun i => (hper i).minimalPeriod_pos hn
  have h_loc_9912 : ∀ i, p i ∣ n := fun i => (hper i).minimalPeriod_dvd
  have h_loc_21279 : ∀ i, (π ^ p i) (x₀ i) = x₀ i := fun i => Function.iterate_minimalPeriod
  have orbit_height : ∀ i k, (π ^ (k % p i)) (x₀ i) = (π ^ k) (x₀ i) := fun i k =>
    Function.iterate_mod_minimalPeriod_eq
  have hinj : ∀ i (j j' : ℕ), j < p i → j' < p i → (π ^ j) (x₀ i) = (π ^ j') (x₀ i) → j = j' :=
    fun i j j' hj hj' h => Function.iterate_injOn_Iio_minimalPeriod hj hj' h
  have hlo_133 : ∀ i, Nat.card {x // c x = i} = p i := by
    intro i
    let g : Fin (p i) → {x // c x = i} := fun j =>
      ⟨(π ^ (j : ℕ)) (x₀ i), by rw [invariant_under_perm_pow π c hc, hx₀]⟩
    have hg : Function.Bijective g := by
      constructor
      · intro j j' h
        exact Fin.ext (hinj i j j' j.2 j'.2 (congrArg Subtype.val h))
      · rintro ⟨x, hx⟩
        obtain ⟨k, hk⟩ := h_loc_5323 (x₀ i) x (by rw [hx₀, hx])
        refine ⟨⟨k % p i, Nat.mod_lt _ (hp_pos i)⟩, ?_⟩
        apply Subtype.ext
        show (π ^ (k % p i)) (x₀ i) = x
        rw [orbit_height, hk]
    rw [← Nat.card_eq_of_bijective g hg, Nat.card_eq_fintype_card, Fintype.card_fin]
  let ψ : (Σ i, Fin (p i)) → X := fun s => (π ^ (s.2 : ℕ)) (x₀ s.1)
  have hψ : Function.Bijective ψ := by
    constructor
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h
      have hii : i = i' := by
        have := congrArg c h
        simp only [ψ, invariant_under_perm_pow π c hc, hx₀] at this
        exact this
      subst hii
      have := Fin.ext (hinj i j j' j.2 j'.2 h)
      subst this
      rfl
    · intro x
      obtain ⟨k, hk⟩ := h_loc_5323 (x₀ (c x)) x (by rw [hx₀])
      exact ⟨⟨c x, ⟨k % p (c x), Nat.mod_lt _ (hp_pos _)⟩⟩, by
        show (π ^ (k % p (c x))) (x₀ (c x)) = x
        rw [orbit_height, hk]⟩
  let Ψ := Equiv.ofBijective ψ hψ
  let E : (X → ℤ) ≃+ (∀ i, Fin (p i) → ℤ) :=
    { toFun := fun f i j => f (ψ ⟨i, j⟩)
      invFun := fun g x => g (Ψ.symm x).1 (Ψ.symm x).2
      left_inv := fun f => by
        funext x
        show f (Ψ (Ψ.symm x)) = f x
        rw [Ψ.apply_symm_apply]
      right_inv := fun g => by
        funext i j
        show g (Ψ.symm (Ψ ⟨i, j⟩)).1 (Ψ.symm (Ψ ⟨i, j⟩)).2 = g i j
        rw [Ψ.symm_apply_apply]
      map_add' := fun f g => rfl }
  let τ : AddMonoid.End (∀ i, Fin (p i) → ℤ) :=
    { toFun := fun f i => coordinate_endomorphism (1 : AddMonoid.End ℤ) (p i) (f i)
      map_zero' := by funext i; simp
      map_add' := fun f g => by funext i; simp }
  have hE : ∀ f, E (permute_integer_functions π f) = τ (E f) := by
    intro f
    funext i j
    show f (π ((π ^ (j : ℕ)) (x₀ i))) =
      coordinate_endomorphism (1 : AddMonoid.End ℤ) (p i) (fun j => f ((π ^ (j : ℕ)) (x₀ i))) j
    show _ = if h : (j : ℕ) + 1 < p i then f ((π ^ ((j : ℕ) + 1)) (x₀ i))
      else (1 : AddMonoid.End ℤ) (f ((π ^ (0 : ℕ)) (x₀ i)))
    split_ifs with h
    · rw [← Equiv.Perm.mul_apply, ← pow_succ']
    · have hj : (j : ℕ) + 1 = p i := by have := j.2; omega
      rw [← Equiv.Perm.mul_apply, ← pow_succ', hj, h_loc_21279]
      rfl
  obtain ⟨h_arg_11471, hτ⟩ := endomorphism_level_transfer (fun i => coordinate_endomorphism (1 : AddMonoid.End ℤ) (p i)) τ
    (fun f i => rfl) n (fun i => (identity_endomorphism_coefficient (p i) n (hp_pos i) hn (h_loc_9912 i)).1)
  obtain ⟨hlo_120, heq⟩ := endomorphism_coefficient_invariant (permute_integer_functions π) τ n E hE
  refine ⟨hlo_120 h_arg_11471, ?_⟩
  rw [heq, hτ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(identity_endomorphism_coefficient (p i) n (hp_pos i) hn (h_loc_9912 i)).2, hlo_133]

theorem permute_integer_functions_mem {X : Type*} [Fintype X] (π : Equiv.Perm X) :
    ∀ f ∈ integer_relation_subgroup X, permute_integer_functions π f ∈ integer_relation_subgroup X := by
  intro f hf
  rw [integer_relation_subgroup, AddMonoidHom.mem_ker] at hf ⊢
  simp only [AddMonoidHom.mk'_apply] at hf ⊢
  show ∑ x, f (π x) = 0
  rw [Equiv.sum_comp π f]
  exact hf

end ScaleSeparationBounds

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
