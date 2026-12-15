module

public import P.FiniteGroupNormCondition_M55825
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open scoped Classical

open Module MulAction

namespace FiniteGroupCounting

variable {G : Type*} [Group G] [Fintype G]

theorem card_mul_character_eq_sum (S : Subgroup G) (g : G) :
    (Nat.card S : ℂ) * subgroup_character_value_1 S 1 g = ∑ x : G, if x⁻¹ * g * x ∈ S then 1 else 0 := by
  have hS : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [subgroup_character_value_1, induced_function_condition, MonoidHom.one_apply, Units.val_one, dite_eq_ite]
  rw [← mul_assoc, mul_inv_cancel₀ hS, one_mul]

theorem sum_quotient_fibers (S : Subgroup G) (f : G ⧸ S → ℂ) :
    ∑ a : G, f (a : G ⧸ S) = (Nat.card S : ℂ) * ∑ q, f q := by
  rw [← Finset.sum_fiberwise Finset.univ (fun a : G => (a : G ⧸ S)) (fun a => f (a : G ⧸ S)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hcard : (Finset.univ.filter fun a : G => (a : G ⧸ S) = q).card = Nat.card S := by
    have h := QuotientGroup.card_preimage_mk S {q}
    rw [Nat.card_unique (α := ({q} : Set (G ⧸ S))), mul_one] at h
    rw [← h, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    exact Fintype.card_congr' rfl
  rw [Finset.sum_congr rfl (g := fun _ => f q) (fun a ha => by rw [(Finset.mem_filter.mp ha).2]),
    Finset.sum_const, hcard, nsmul_eq_mul]

omit [Fintype G] in
theorem smul_coset_eq_iff (S : Subgroup G) (g a : G) :
    g • (a : G ⧸ S) = a ↔ a⁻¹ * g * a ∈ S := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, eq_comm, QuotientGroup.eq, mul_assoc]

theorem trivial_induction_eq_fixed_count (S : Subgroup G) (g : G) :
    subgroup_character_value_1 S 1 g = ∑ q : G ⧸ S, if g • q = q then 1 else 0 := by
  have hS : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  apply mul_left_cancel₀ hS
  rw [card_mul_character_eq_sum, ← sum_quotient_fibers S (fun q => if g • q = q then (1 : ℂ) else 0)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [smul_coset_eq_iff]

variable {X : Type*} [MulAction G X] [Fintype X]

theorem fixed_sum_eq_orbit_sum {r : orbitRel.Quotient G X → X}
    (hr : Function.LeftInverse Quotient.mk'' r) (g : G) :
    (∑ x : X, if g • x = x then (1 : ℂ) else 0) =
      ∑ ω, ∑ q : G ⧸ stabilizer G (r ω), if g • q = q then 1 else 0 := by
  let e := selfEquivSigmaOrbitsQuotientStabilizer' G X hr
  rw [← e.symm.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun q _ => ?_
  induction q using QuotientGroup.induction_on with
  | H a =>
    have he : (e.symm ⟨ω, (a : G ⧸ stabilizer G (r ω))⟩ : X) = a • r ω := rfl
    rw [he]
    have hiff : g • a • r ω = a • r ω ↔ g • (a : G ⧸ stabilizer G (r ω)) = a := by
      rw [smul_coset_eq_iff, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
    exact if_congr hiff rfl rfl

end FiniteGroupCounting

open FiniteGroupCounting in
theorem mul_subgroup_character {G : Type*} [Group G] [Fintype G] (H K : Subgroup G) :
    ∃ (ι : Type) (_ : Fintype ι) (L : ι → Subgroup G), (∀ i, L i ≤ H) ∧
      ∀ g : G, subgroup_character_value_1 H 1 g * subgroup_character_value_1 K 1 g = ∑ i, subgroup_character_value_1 (L i) 1 g := by
  let r : orbitRel.Quotient G ((G ⧸ H) × (G ⧸ K)) → (G ⧸ H) × (G ⧸ K) :=
    fun ω => (ω.out.1.out)⁻¹ • ω.out
  have hr : Function.LeftInverse Quotient.mk'' r := by
    intro ω
    have h : r ω ∈ orbit G ω.out := mem_orbit _ _
    exact (Quotient.sound' h).trans (Quotient.out_eq' ω)
  have hL : ∀ ω, stabilizer G (r ω) ≤ H := by
    intro ω s hs
    rw [mem_stabilizer_iff] at hs
    have h1 := congrArg Prod.fst hs
    have hfst : (r ω).1 = ((1 : G) : G ⧸ H) := by
      have hq : ∀ p : G ⧸ H, (p.out)⁻¹ • p = ((1 : G) : G ⧸ H) := by
        intro p
        conv_lhs => arg 2; rw [← QuotientGroup.out_eq' p]
        rw [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel]
      simp only [r, Prod.smul_fst]
      exact hq _
    rw [Prod.smul_fst, hfst, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq,
      inv_one, one_mul] at h1
    exact h1
  let e := Finite.equivFin (orbitRel.Quotient G ((G ⧸ H) × (G ⧸ K)))
  refine ⟨Fin (Nat.card (orbitRel.Quotient G ((G ⧸ H) × (G ⧸ K)))), inferInstance,
    fun i => stabilizer G (r (e.symm i)), fun i => hL _, fun g => ?_⟩
  have height_bound_prod : subgroup_character_value_1 H 1 g * subgroup_character_value_1 K 1 g =
      ∑ x : (G ⧸ H) × (G ⧸ K), if g • x = x then (1 : ℂ) else 0 := by
    rw [trivial_induction_eq_fixed_count, trivial_induction_eq_fixed_count, Finset.sum_mul_sum,
      ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ite_zero_mul_ite_zero, one_mul]
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd]
  rw [height_bound_prod]
  refine (Eq.trans ?_ (fixed_sum_eq_orbit_sum hr g)).trans ?_
  · exact Finset.sum_congr rfl fun x _ => by congr
  · rw [← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun i _ => (trivial_induction_eq_fixed_count _ g).symm

end ExtendedRiemannHypothesis_1
