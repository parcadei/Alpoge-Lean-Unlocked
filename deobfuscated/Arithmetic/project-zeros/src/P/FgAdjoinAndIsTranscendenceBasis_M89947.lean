module

public import P.ExLeExpMul_M76178

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1.WeightedIrreducibilityBounds
variable {H : FinitelyIndexedTypes} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def homogeneous_span_bound_of_nullstellensatz (K : Type) [Fintype K] (P : WeightedIrreducibilityBounds H K') : WeightedIrreducibilityBounds H K where
  O := P.O
  Z := (P.Z × K') × K
  T a b k x := if b.2 = k then P.T a b.1.1 b.1.2 x else 0
  w := P.w

@[reducible] def fg_adjoin_and_is_transcendence_basis (Y : WeightedIrreducibilityBounds H K) {ι : Type} [Fintype ι] (J : ι → Y.O) : WeightedIrreducibilityBounds H K where
  O := ι
  Z := Y.Z
  T i := Y.T (J i)
  w i := Y.w (J i)

theorem homogeneous_span_add (P P' : WeightedIrreducibilityBounds H K') : ((P ⊞ P').homogeneous_span_bound_of_nullstellensatz K).BasedComparisonFamily (P.homogeneous_span_bound_of_nullstellensatz K ⊞ P'.homogeneous_span_bound_of_nullstellensatz K) := by
  refine .based_comparison_of_weight_le id (fun ((b, k), k') => b.map (fun z => ((z, k), k')) fun z => ((z, k), k'))
    (fun a b => ?_) fun _ => le_rfl
  rcases a with a | a <;> rcases b with ⟨⟨b | b, _⟩, _⟩ <;> funext k x <;> simp [WeightedIrreducibilityBounds.add]

variable (Y : WeightedIrreducibilityBounds H K) {ι : Type} [Fintype ι] (J : ι → Y.O)

@[reducible] def exi_200 : WeightedIrreducibilityBounds H K where
  O := Y.O ⊕ ι
  Z := Y.Z ⊕ (Y.Z × K) × K
  T | .inl a, .inl b => Y.T a b
    | .inl a, .inr b => (Y.homogeneous_span_bound_of_nullstellensatz K).T a b
    | .inr _, .inl _ => 0
    | .inr i, .inr b => ((Y.fg_adjoin_and_is_transcendence_basis J).homogeneous_span_bound_of_nullstellensatz K).T i b
  w := Sum.elim Y.w (Y.fg_adjoin_and_is_transcendence_basis J).w

theorem based_comparison_family_sup : (exi_200 Y J).BasedComparisonFamily (Y.homogeneous_span_bound_of_nullstellensatz K ⊞ Y.fg_adjoin_and_is_transcendence_basis J) := by
  classical
  refine ⟨Sum.elim (fun a a' => if a' = .inl a then 1 else 0)
      fun i a' => (if a' = .inl (J i) then 1 else 0) - if a' = .inr i then 1 else 0,
    Sum.elim (fun b => Sum.elim (fun c => if c.1.1 = b ∧ c.1.2 = c.2 then 1 else 0)
      fun b' => if b' = b then 1 else 0) fun c => Sum.elim (fun c' => if c' = c then 1 else 0) 0,
    fun a b k x => ?_, fun a a' h => ?_⟩
  · simp only [Fintype.sum_sum_type, mul_assoc, ← mul_sum]
    rcases a with a | i <;> rcases b with b | c <;> simp [exi_200, WeightedIrreducibilityBounds.add] <;>
      first
      | rw [sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]; simp
      | rw [sum_eq_single ((b, k), k) (fun ⟨⟨_, _⟩, _⟩ _ _ => by grind) (by simp)]; simp
  · rcases a with a | i <;> rcases a' with a' | a' <;> simp_all [exi_200, WeightedIrreducibilityBounds.add]

variable {F : Flat} {h s G : ℝ}

theorem based_comparison_family_restrict (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.fg_adjoin_and_is_transcendence_basis J).homogeneous_span_bound_of_nullstellensatz K) (exi_200 Y J) := fun Z => by
  rw [one_mul]
  refine (restricted_ex_le F (exi_200 Y J ⊞ Z) (Sum.elim (Sum.elim 1 0) 1) (Sum.elim (Sum.elim 0 1) 0) 1
      (fun a b k x hx => ?_) hG).trans'
    (BasedComparisonFamily.ex_le_exp_mul F (.based_comparison_of_weight_le id id (fun a b => ?_) fun _ => le_rfl) hG) <;>
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> (try funext k x) <;>
    simp_all [exi_200, WeightedIrreducibilityBounds.add]

theorem frobenius_scaling_of_pow_mem_subring (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.fg_adjoin_and_is_transcendence_basis J).homogeneous_span_bound_of_nullstellensatz K) (Y.homogeneous_span_bound_of_nullstellensatz K ⊞ Y.fg_adjoin_and_is_transcendence_basis J) :=
  (based_comparison_family_restrict Y J hG).comparison_trans_of_based_1 (based_comparison_family_sup Y J) zero_le_one hG

end Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1.WeightedIrreducibilityBounds
