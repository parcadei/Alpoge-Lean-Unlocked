module
public import P.PlaceBoundPow_M37285

@[expose] public section
namespace w_arith.MonotoneChainCompleteness.local_valuation_of_absolute_value_extension
open ProperIntegralVariety w_arith.V.SchemeSetting_1

private theorem norm_pow_eq_norm_combine (hL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, place_norm_one hL]
  | succ n ih => rw [pow_succ, pow_succ, ((hL F).1 w _ _).1, ih]

theorem formal_relation_at_vanishing_point (hL : AbsoluteValueExtensionLaws) (hB : number_field_valuation_condition_115) {k : Type} [Field k] [NumberField k]
    {V : ProperIntegralVariety k} {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : HomogeneousVanishingPoint U t) {g h : V.K} {e : ℕ}
    (hg : ∀ y ∈ U.1, formal_series_relation y g) (hgh : ∀ y ∈ U.1, formal_series_relation y (g ^ e * h)) (N M : ℕ+) :
    ∃ N' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (w : Place_1 F), P.pt ∈ U.1 →
      formal_series_relation P.pt h → (∀ j, w.norm (P.value_1 (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.value_1 g) →
        w.norm (P.value_1 h) ≤ w.bound N' := by
  have h_mem_609 : g ^ e * h ∈ Algebra.adjoin k (Set.range t) := (ht _).1 hgh
  obtain ⟨N₁, hN₁⟩ := hB k V (Fin s) t (g ^ e * h) h_mem_609 N
  refine ⟨N₁ * M ^ e, fun F _ _ _ P w hP hh h_loc_4764 h_le_8841 => ?_⟩
  have hreg : ∀ j, formal_series_relation P.pt (t j) := fun j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt hP
  have hle := (hN₁ F P w hreg h_loc_4764).2
  have h_loc_5630 : formal_series_relation P.pt g := hg _ hP
  rw [P.theta_eq_base_mul_eval ((localRing_1 P.pt).pow_mem h_loc_5630 e) hh, theta_evaluation_formula P h_loc_5630] at hle
  have hnorm := (hL F).1 w
  have hbound := (hL F).2.1 w
  rw [(hnorm _ _).1, norm_pow_eq_norm_combine hL] at hle
  rw [(hbound N₁ (M ^ e)).2.1, place_bound_pow hL]
  have hM : 0 ≤ w.bound M := zero_le_one.trans (hbound M 1).1
  have bounded_field_representation_one : 1 ≤ w.bound M ^ e * w.norm (P.value_1 g) ^ e := by
    rw [← mul_pow]
    exact one_le_pow₀ h_le_8841
  calc w.norm (P.value_1 h) ≤ w.bound M ^ e * w.norm (P.value_1 g) ^ e * w.norm (P.value_1 h) :=
        le_mul_of_one_le_left (hnorm _ 0).2.2.1 bounded_field_representation_one
    _ = w.bound M ^ e * (w.norm (P.value_1 g) ^ e * w.norm (P.value_1 h)) := mul_assoc _ _ _
    _ ≤ w.bound M ^ e * w.bound N₁ := mul_le_mul_of_nonneg_left hle (pow_nonneg hM e)
    _ = w.bound N₁ * w.bound M ^ e := mul_comm _ _

end w_arith.MonotoneChainCompleteness.local_valuation_of_absolute_value_extension
