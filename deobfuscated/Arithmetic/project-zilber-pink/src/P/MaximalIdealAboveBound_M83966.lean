import Mathlib
import P.EncardGeOfShortVector_M51919
import P.IntegralDifferentialTensorLattice_M98769
import P.AddHomExactSequenceBound_M74996
import P.LevelAndCoeffOfPowEqOne_M49573
import P.IdealSetUnitSubgroup_M98714
import P.PermuteIntegerFunctionsMem_M49829
import P.ExistsGaloisPrimePermutation_M92409
import P.ValuationPowDegreeLeOfTotalDegreeLe_M73507
import P.BoundedDoubledCoordinates_M36727

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace Local_1

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

open Deduction_1.two_operator_vanishing_principle.FiniteGroupCounting_1

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma subgroup_pow_apply {B : Type*} [AddCommGroup B] (ψ : AddMonoid.End B)
    (H : AddSubgroup B) (h : ∀ x ∈ H, ψ x ∈ H) (n : ℕ) (a : H) :
    (((Deduction_1.two_operator_vanishing_principle.submodule_group_condition_8.ScaleSeparationBounds.restrict_add_end ψ H h) ^ n) a : B) = (ψ ^ n) a := by
  induction n generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    show (((Deduction_1.two_operator_vanishing_principle.submodule_group_condition_8.ScaleSeparationBounds.restrict_add_end ψ H h) ^ m)
      (Deduction_1.two_operator_vanishing_principle.submodule_group_condition_8.ScaleSeparationBounds.restrict_add_end ψ H h a) : B) = (ψ ^ m) (ψ a)
    rw [ih]
    rfl

theorem maximal_ideal_above_bound (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (W : Subgroup Mˣ)
    (h_loc_11551 : ∀ w ∈ W, Units.map (σ : M →* M) w ∈ W)
    (h_ne_zero_699 : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p → W ≤ prime_congruence_subgroup M Q 0)
    (h_le_2487 : ∃ k : ℕ,
      (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), prime_congruence_subgroup M Q k) ≤ W) :
    endomorphism_level_condition (to_additive_end (QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => h_loc_11551 w hw))
        (orderOf σ) ∧
      endomorphism_coefficient (to_additive_end (QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => h_loc_11551 w hw))
        (orderOf σ) = ((orderOf σ / ideal_index_1 K M p : ℕ) : ℚ) := by
  obtain ⟨π, hπ, h_loc_10858, trace_bound_of_entry_bounds, hfin, h_lt_593, h_arg_444⟩ := NumberRingIntegrals.exists_galois_prime_permutation σ hσ p hp
  obtain ⟨φ, h_surj_15, h_loc_3979, h_ne_zero_604⟩ := NumberRingIntegrals.exists_equivariant_valuation_hom σ p hp π hπ
  obtain ⟨k, hk⟩ := h_le_2487
  set n := orderOf σ with h_arg_13580
  have hn : 0 < n := orderOf_pos σ
  set h_loc_13699 : Mˣ ⧸ W →* Mˣ ⧸ W := QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => h_loc_11551 w hw
    with h_loc_2950
  have h_loc_6150 : W ≤ φ.ker := by
    intro w hw
    rw [MonoidHom.mem_ker, h_loc_3979]
    intro Q
    exact h_ne_zero_699 Q.1 Q.2.1 Q.2.2 hw
  set L : Mˣ ⧸ W →* Multiplicative ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    QuotientGroup.lift W φ h_loc_6150 with hL
  let chart_repr_eventually_eq_comp : Additive (Mˣ ⧸ W) →+ ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    { toFun := fun x => Multiplicative.toAdd (L (Additive.toMul x))
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have hgB : ∀ x : Mˣ, chart_repr_eventually_eq_comp (Additive.ofMul (QuotientGroup.mk x)) = Multiplicative.toAdd (φ x) := by
    intro x
    rfl
  have h_ne_zero_707 : ∀ x : Mˣ, to_additive_end h_loc_13699 (Additive.ofMul (QuotientGroup.mk x)) =
      Additive.ofMul (QuotientGroup.mk (Units.map (σ : M →* M) x)) := fun x => rfl
  have h_loc_11490 : ∀ (m : ℕ) (x : Mˣ), ((to_additive_end h_loc_13699) ^ m) (Additive.ofMul (QuotientGroup.mk x)) =
      Additive.ofMul (QuotientGroup.mk (Units.map (((σ ^ m : Gal(M/K)) : M →* M)) x)) := by
    intro m
    induction m with
    | zero =>
      intro x
      have : Units.map (((σ ^ 0 : Gal(M/K)) : M →* M)) x = x := by
        ext
        simp
      rw [this]
      rfl
    | succ m ih =>
      intro x
      rw [pow_succ]
      show ((to_additive_end h_loc_13699) ^ m) (to_additive_end h_loc_13699 (Additive.ofMul (QuotientGroup.mk x))) = _
      rw [h_ne_zero_707, ih]
      congr 2
  have hB : (to_additive_end h_loc_13699) ^ n = 1 := by
    ext b
    induction b using QuotientGroup.induction_on with
    | H x =>
      show ((to_additive_end h_loc_13699) ^ n) (Additive.ofMul (QuotientGroup.mk x)) = Additive.ofMul (QuotientGroup.mk x)
      rw [h_loc_11490]
      congr 2
      ext
      simp [h_arg_13580, pow_orderOf_eq_one]
  have h_loc_12568 : ∀ b, chart_repr_eventually_eq_comp (to_additive_end h_loc_13699 b) = Deduction_1.two_operator_vanishing_principle.submodule_group_condition_8.ScaleSeparationBounds.permute_integer_functions π (chart_repr_eventually_eq_comp b) := by
    intro b
    induction b using QuotientGroup.induction_on with
    | H x =>
      show chart_repr_eventually_eq_comp (to_additive_end h_loc_13699 (Additive.ofMul (QuotientGroup.mk x))) =
        Deduction_1.two_operator_vanishing_principle.submodule_group_condition_8.ScaleSeparationBounds.permute_integer_functions π (chart_repr_eventually_eq_comp (Additive.ofMul (QuotientGroup.mk x)))
      rw [h_ne_zero_707, hgB, hgB, h_ne_zero_604]
      rfl
  set A : AddSubgroup (Additive (Mˣ ⧸ W)) := chart_repr_eventually_eq_comp.ker with h_arg_13123
  have h_loc_2928 : ∀ a ∈ A, to_additive_end h_loc_13699 a ∈ A := by
    intro a ha
    rw [AddMonoidHom.mem_ker] at ha ⊢
    rw [h_loc_12568, ha, map_zero]
  set σA := Deduction_1.two_operator_vanishing_principle.submodule_group_condition_8.ScaleSeparationBounds.restrict_add_end (to_additive_end h_loc_13699) A h_loc_2928 with h_loc_12459
  have hA : σA ^ n = 1 := by
    refine AddMonoidHom.ext fun a => Subtype.ext ?_
    have h := subgroup_pow_apply (to_additive_end h_loc_13699) A h_loc_2928 n a
    rw [hB] at h
    exact h
  have h_loc_13898 : Finite A := by
    have := NumberRingIntegrals.finite_index_prime_congruence_intersection (K := K) (M := M) p hp k
    let U := ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), prime_congruence_subgroup M Q 0
    let V := ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), prime_congruence_subgroup M Q k
    let psi_cast_add : U →* Mˣ ⧸ W := (QuotientGroup.mk' W).comp U.subtype
    have hV : V.subgroupOf U ≤ psi_cast_add.ker := by
      intro u hu
      rw [Subgroup.mem_subgroupOf] at hu
      rw [MonoidHom.mem_ker]
      exact (QuotientGroup.eq_one_iff _).mpr (hk hu)
    let psi_middle_block := QuotientGroup.lift (V.subgroupOf U) psi_cast_add hV
    have hrange : (Additive.ofMul '' Set.range psi_middle_block).Finite := (Set.finite_range psi_middle_block).image _
    have hsub : (A : Set (Additive (Mˣ ⧸ W))) ⊆ Additive.ofMul '' Set.range psi_middle_block := by
      intro a ha
      induction a using QuotientGroup.induction_on with
      | H x =>
        have h0 : chart_repr_eventually_eq_comp (Additive.ofMul (QuotientGroup.mk x)) = 0 := AddMonoidHom.mem_ker.mp ha
        rw [hgB] at h0
        have h1 : φ x = 1 := h0
        have hx : x ∈ U := by
          rw [Subgroup.mem_iInf]
          intro Q
          rw [Subgroup.mem_iInf]
          intro hQ
          exact (h_loc_3979 x).mp h1 ⟨Q, hQ⟩
        exact ⟨QuotientGroup.mk x, ⟨QuotientGroup.mk ⟨x, hx⟩, rfl⟩, rfl⟩
    exact (hrange.subset hsub).to_subtype
  have := h_loc_13898
  have := hfin
  have eva_108 : Nonempty {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    (Nat.card_pos_iff.mp h_lt_593).1
  have h_finite_10 := Deduction_1.two_operator_vanishing_principle.FiniteGroupCounting_1.level_and_coeff_of_pow_eq_one σA n hA
  have h_le_562 := Deduction_1.two_operator_vanishing_principle.submodule_group_condition_8.ScaleSeparationBounds.cyclic_orbit_count π n hn h_loc_10858 (fun _ => ())
    (fun _ => rfl) (fun _ => ⟨eva_108.some, rfl⟩) (fun x y _ => trace_bound_of_entry_bounds x y)
  have hgsurj : Function.Surjective chart_repr_eventually_eq_comp := by
    intro v
    obtain ⟨x, hx⟩ := h_surj_15 (Multiplicative.ofAdd v)
    exact ⟨Additive.ofMul (QuotientGroup.mk x), by rw [hgB, hx]; rfl⟩
  have h_loc_22401 : Function.Exact A.subtype chart_repr_eventually_eq_comp := by
    intro y
    constructor
    · intro h
      exact ⟨⟨y, h⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.2
  have hex := (Deduction_1.two_operator_vanishing_principle.FiniteGroupCounting_1.add_hom_exact_sequence_bound σA (to_additive_end h_loc_13699) (Deduction_1.two_operator_vanishing_principle.submodule_group_condition_8.ScaleSeparationBounds.permute_integer_functions π)
    n A.subtype chart_repr_eventually_eq_comp Subtype.val_injective hgsurj h_loc_22401 (fun a => rfl) h_loc_12568 hA hB h_le_562.1).1
    h_finite_10.1 h_le_562.2.1
  refine ⟨hex.1, ?_⟩
  rw [hex.2, h_finite_10.2, h_le_562.2.2, one_mul, Fintype.prod_unique]
  have hc : Nat.card {x : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} //
      (fun _ => ()) x = (default : Unit)} = ideal_index_1 K M p :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => rfl))
  rw [hc, Nat.cast_div h_arg_444 (by exact_mod_cast h_lt_593.ne')]

end Local_1

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
