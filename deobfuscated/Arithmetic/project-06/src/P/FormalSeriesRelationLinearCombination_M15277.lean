module
public import P.PlaceBoundPow_M37285

@[expose] public section
namespace w_arith.MonotoneChainCompleteness.local_valuation_of_absolute_value_extension
open ProperIntegralVariety w_arith.V.SchemeSetting_1

theorem formal_series_relation_linear_combination (hL : AbsoluteValueExtensionLaws) (hB : number_field_valuation_condition_115) {k : Type} [Field k] [NumberField k]
    {V : ProperIntegralVariety k} {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : HomogeneousVanishingPoint U t) {n : ℕ}
    (g c : Fin n → V.K) (hg : ∀ a, ∀ y ∈ U.1, formal_series_relation y (g a)) (hc : ∀ a, ∀ y ∈ U.1, formal_series_relation y (c a))
    (mem_bot_of_is_algebraic : ∑ a, c a * g a = 1) (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (w : Place_1 F), P.pt ∈ U.1 →
      (∀ j, w.norm (P.value_1 (t j)) ≤ w.bound N) → ∃ a, 1 ≤ w.bound M * w.norm (P.value_1 (g a)) := by
  classical
  have hreg : ∀ y ∈ U.1, ∀ j, formal_series_relation y (t j) := fun y hy j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  choose N' hN' using fun a => hB k V (Fin s) t (c a) ((ht (c a)).1 (hc a)) N
  refine ⟨2 ^ n * ∏ a, N' a, ?_⟩
  intro F _ _ _ P w hP noe_100
  have hcg : ∀ a, formal_series_relation P.pt (c a * g a) := fun a => (localRing_1 P.pt).mul_mem (hc a _ hP) (hg a _ hP)
  have hsum : ∑ a, P.value_1 (c a) * P.value_1 (g a) = 1 := by
    have h1 : P.value_1 (∑ a, c a * g a) = 1 := by
      rw [mem_bot_of_is_algebraic, ← map_one (algebraMap k V.K), P.stalk_closed_point_to_apply, map_one]
    rw [function_field_specialization P _ hcg] at h1
    simpa only [P.theta_eq_base_mul_eval (hc _ _ hP) (hg _ _ hP)] using h1
  obtain ⟨a, ha⟩ := exists_large_summand_of_sum_eq_one hL w _ hsum
  refine ⟨a, ?_⟩
  obtain ⟨hmul, -, -, -, -⟩ := (hL F).1 w (P.value_1 (c a)) (P.value_1 (g a))
  have hg0 : 0 ≤ w.norm (P.value_1 (g a)) := ((hL F).1 w (P.value_1 (g a)) 0).2.2.1
  have h2 : 1 ≤ w.bound (2 ^ n) := ((hL F).2.1 w (2 ^ n) 1).1
  have hc' : w.norm (P.value_1 (c a)) ≤ w.bound (∏ b, N' b) :=
    ((hN' a F P w (hreg _ hP) noe_100).2).trans (bound_le_bound_prod hL w N' a)
  rw [((hL F).2.1 w (2 ^ n) (∏ b, N' b)).2.1, mul_assoc]
  rw [hmul] at ha
  calc 1 ≤ w.bound (2 ^ n) * (w.norm (P.value_1 (c a)) * w.norm (P.value_1 (g a))) := ha
    _ ≤ w.bound (2 ^ n) * (w.bound (∏ b, N' b) * w.norm (P.value_1 (g a))) := by
      gcongr

end w_arith.MonotoneChainCompleteness.local_valuation_of_absolute_value_extension
