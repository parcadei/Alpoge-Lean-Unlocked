module

public import P.FiniteGroupNormCondition_M55825
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open scoped Classical

open Module

namespace FiniteSubset

variable {H Q : Type*} [Group H] [Fintype H] [Group Q] [Fintype Q]

theorem sum_comp_surjective_hom (π : H →* Q) (hπ : Function.Surjective π) (F : Q → ℂ) :
    ∑ x : H, F (π x) = (Nat.card π.ker : ℂ) * ∑ y : Q, F y := by
  rw [← Finset.sum_fiberwise Finset.univ π (fun x => F (π x)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hlo_133 : ∀ x ∈ Finset.univ.filter (fun x => π x = y), F (π x) = F y :=
    fun x hx => by rw [(Finset.mem_filter.1 hx).2]
  rw [Finset.sum_congr rfl hlo_133, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hk : Nat.card π.ker = (Finset.univ.filter fun x => π x = 1).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => MonoidHom.mem_ker)
  rw [hk, MonoidHom.card_fiber_eq_of_mem_range π (hπ y) ⟨1, map_one π⟩]

theorem card_subgroup_comap (π : H →* Q) (hπ : Function.Surjective π) (K : Subgroup Q) :
    Nat.card (K.comap π) = Nat.card K * Nat.card π.ker := by
  have h1 := (K.comap π).index_mul_card
  have h2 := K.index_mul_card
  rw [Subgroup.index_comap_of_surjective K hπ] at h1
  have h3 : Nat.card H = Nat.card Q * Nat.card π.ker := by
    rw [π.ker.card_eq_card_quotient_mul_card_subgroup,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ).toEquiv]
  have hidx : K.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  rw [h3, ← h2, mul_assoc] at h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hidx) h1

theorem subgroup_character_comap (π : H →* Q) (hπ : Function.Surjective π) (K : Subgroup Q)
    (ψ : K →* ℂˣ) (h : H) :
    subgroup_character_value_1 (K.comap π) (ψ.comp (π.subgroupComap K)) h = subgroup_character_value_1 K ψ (π h) := by
  obtain ⟨G, hG⟩ : ∃ G : Q → ℂ, ∀ y, G y =
      if hy : y⁻¹ * π h * y ∈ K then (ψ ⟨y⁻¹ * π h * y, hy⟩ : ℂ) else 0 :=
    ⟨_, fun _ => rfl⟩
  have key : ∀ x : H, (if hx : x⁻¹ * h * x ∈ K.comap π then
      ((ψ.comp (π.subgroupComap K)) ⟨x⁻¹ * h * x, hx⟩ : ℂ) else 0) = G (π x) := by
    intro x
    rw [hG]
    have hmem : π (x⁻¹ * h * x) = (π x)⁻¹ * π h * π x := by simp only [map_mul, map_inv]
    by_cases hx : x⁻¹ * h * x ∈ K.comap π
    · have hy : (π x)⁻¹ * π h * π x ∈ K := by rw [← hmem]; exact hx
      rw [dif_pos hx, dif_pos hy, MonoidHom.comp_apply]
      exact congrArg (fun k => ((ψ k : ℂˣ) : ℂ)) (Subtype.ext hmem)
    · have hy : (π x)⁻¹ * π h * π x ∉ K := by rw [← hmem]; exact hx
      rw [dif_neg hx, dif_neg hy]
  have hS : ∑ y : Q, G y =
      ∑ y : Q, (if hy : y⁻¹ * π h * y ∈ K then (ψ ⟨y⁻¹ * π h * y, hy⟩ : ℂ) else 0) :=
    Finset.sum_congr rfl fun y _ => hG y
  have hN : (Nat.card π.ker : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  simp only [subgroup_character_value_1, induced_function_condition]
  rw [Finset.sum_congr rfl fun x _ => key x, sum_comp_surjective_hom π hπ G, ← hS,
    card_subgroup_comap π hπ K]
  push_cast
  rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ hN]

end FiniteSubset

theorem representation_quotient_estimate {H : Type} [Group H] [Fintype H] {W : Type}
    [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ H W) (hτ : ¬ Function.Injective τ) :
    ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (π : H →* Q) (τ' : Representation ℂ Q W),
      Function.Surjective π ∧ Fintype.card Q < Fintype.card H ∧ τ = τ'.comp π := by
  refine ⟨H ⧸ τ.ker, inferInstance, Fintype.ofFinite _, QuotientGroup.mk' τ.ker,
    QuotientGroup.lift τ.ker τ le_rfl, QuotientGroup.mk'_surjective _, ?_, ?_⟩
  · have eva_108 : τ.ker ≠ ⊥ := fun hb => hτ ((MonoidHom.ker_eq_bot_iff τ).1 hb)
    have h1 : 1 < Nat.card τ.ker := (Subgroup.one_lt_card_iff_ne_bot _).2 eva_108
    have hQ : 0 < Nat.card (H ⧸ τ.ker) := Nat.card_pos
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
      τ.ker.card_eq_card_quotient_mul_card_subgroup]
    exact lt_mul_of_one_lt_right hQ h1
  · exact MonoidHom.ext fun h => (QuotientGroup.lift_mk (N := τ.ker) (φ := τ) le_rfl h).symm

theorem finite_group_norm_condition.finite_group_norm_condition_comp {H Q : Type*} [Group H] [Fintype H] [Group Q] [Fintype Q]
    (π : H →* Q) (hπ : Function.Surjective π) {f : Q → ℂ} (hf : finite_group_norm_condition f) :
    finite_group_norm_condition (fun h => f (π h)) := by
  obtain ⟨ι, hι, K, ψ, n, hf⟩ := hf
  refine ⟨ι, hι, fun i => (K i).comap π, fun i => (ψ i).comp (π.subgroupComap (K i)), n,
    fun h => ?_⟩
  show f (π h) = _
  rw [hf]
  exact Finset.sum_congr rfl fun i _ => by
    rw [FiniteSubset.subgroup_character_comap π hπ]

end ExtendedRiemannHypothesis_1
