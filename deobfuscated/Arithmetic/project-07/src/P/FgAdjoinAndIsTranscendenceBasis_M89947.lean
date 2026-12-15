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
  refine .based_comparison_of_weight_le id (fun b => b.1.1.map (fun c => ((c, b.1.2), b.2)) fun c => ((c, b.1.2), b.2)) ?_ fun _ => le_rfl
  rintro (a | a) ⟨⟨b | b, k'⟩, k''⟩ <;> funext k x <;> simp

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
  refine ⟨Sum.elim (fun a => Sum.elim (fun a' => if a' = a then 1 else 0) 0)
      fun i => Sum.elim (fun a' => if a' = J i then 1 else 0) fun i' => if i' = i then -1 else 0,
    Sum.elim (fun b => Sum.elim (fun c => if c.1.1 = b then if c.1.2 = c.2 then 1 else 0 else 0)
      fun b' => if b' = b then 1 else 0) fun c => Sum.elim (fun c' => if c' = c then 1 else 0) 0, ?_, ?_⟩
  · intro a b k x
    simp only [Fintype.sum_sum_type]
    rcases a with a | a <;> rcases b with b | b
    · simp [Fintype.sum_prod_type]
    · simp [-mul_ite]
    · simp [Fintype.sum_prod_type]
    · simp [-mul_ite]
  · rintro (a | i) (a' | i') h
    · exact (congrArg Y.w (ite_ne_right_iff.1 h).1).ge
    · exact absurd rfl h
    · exact (congrArg Y.w (ite_ne_right_iff.1 h).1).ge
    · exact (congrArg (Y.fg_adjoin_and_is_transcendence_basis J).w (ite_ne_right_iff.1 h).1).ge

variable {F : Flat} {h s G : ℝ}

theorem based_comparison_family_restrict (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.fg_adjoin_and_is_transcendence_basis J).homogeneous_span_bound_of_nullstellensatz K) (exi_200 Y J) := by
  intro Z
  let α : (exi_200 Y J ⊞ Z).O → ℕ := Sum.elim (Sum.elim 1 0) 1
  let β : (exi_200 Y J ⊞ Z).Z → ℕ := Sum.elim (Sum.elim 0 1) 0
  rw [one_mul]
  refine le_trans (BasedComparisonFamily.ex_le_exp_mul F ?_ hG) (restricted_ex_le F (exi_200 Y J ⊞ Z) α β 1 ?_ hG)
  · refine .based_comparison_of_weight_le id id ?_ fun _ => le_rfl
    rintro ((a | a) | a) ((b | b) | b) <;> funext k x <;> simp [α, β]
  · rintro ((a | a) | a) ((b | b) | b) k x hx <;> first | exact absurd rfl hx | simp [α, β]

theorem frobenius_scaling_of_pow_mem_subring (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.fg_adjoin_and_is_transcendence_basis J).homogeneous_span_bound_of_nullstellensatz K) (Y.homogeneous_span_bound_of_nullstellensatz K ⊞ Y.fg_adjoin_and_is_transcendence_basis J) :=
  (based_comparison_family_restrict Y J hG).comparison_trans_of_based_1 (based_comparison_family_sup Y J) zero_le_one hG

end Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1.WeightedIrreducibilityBounds
