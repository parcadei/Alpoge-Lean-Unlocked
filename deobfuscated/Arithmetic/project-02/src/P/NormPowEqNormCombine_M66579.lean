module
public import P.NumberFieldValuationHypothesis_M79652
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.number_field_valuation_product_condition
open NumberField Module TopologicalSpace w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness ProperIntegralVariety

private theorem theta_evaluation_formula {k F : Type} [Field k] [Field F] [Algebra k F] {V : ProperIntegralVariety k} (P : V.FieldValuedPoint F) {f : V.K}
    (hf : formal_series_relation P.pt f) (n : ℕ) : P.value_1 (f ^ n) = P.value_1 f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), P.stalk_closed_point_to_apply, map_one]
  | succ n ih => rw [pow_succ, pow_succ, P.theta_eq_base_mul_eval ((localRing_1 P.pt).pow_mem hf n) hf, ih]

private theorem norm_pow_eq_norm_combine (hL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F) (x : F) (n : ℕ) :
    w.norm (x ^ n) = w.norm x ^ n := by
  induction n with
  | zero =>
    have h := (hL F).1 w 1 1
    have h1 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero (h.2.2.2.1.1 h0)
    have h2 := h.1
    rw [one_mul] at h2
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ h1 (h2.symm.trans (mul_one _).symm)
  | succ n ih => rw [pow_succ, pow_succ, ((hL F).1 w _ _).1, ih]

private theorem place_norm_positive (hL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F) {x : F} (hx : x ≠ 0) :
    0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x x).2.2.1 fun h => hx ((((hL F).1 w x x).2.2.2.1).1 h.symm)

private theorem place_bound_le_prod (hL : AbsoluteValueExtensionLaws) {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    (w : Place_1 F) (N : ι → ℕ+) (i : ι) : w.bound (N i) ≤ w.bound (∏ j, N j) := by
  rw [← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ i), ((hL F).2.1 w _ _).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w (N i) 1).1) ((hL F).2.1 w _ 1).1

theorem affine_regular_section_bound (hL : AbsoluteValueExtensionLaws) (hP : number_field_valuation_condition_115) {k : Type} [Field k] [NumberField k]
    {V : ProperIntegralVariety k} {q s : ℕ} (𝒜 : V.PolynomialReconstructionConditions q s) (A : V.CartierDivisor) (a : Fin (q + 1) → V.K)
    (ha : ∀ i, A.regular_on_affine (𝒜.U i) (a i)) (m : ℕ) (σ₀ : V.K) (hσ : A.Wei_100 m σ₀) (N : ℕ+) :
    ∃ N'' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (c : Place_1 F → Fin (q + 1)),
      (∀ w, P.pt ∈ (𝒜.U (c w)).1) → P.pt ∉ A.log_has_finite_support_of_finite_ne_one → is_unit_at P.pt σ₀ →
      (∀ (w : Place_1 F) j, w.norm (P.value_1 (𝒜.t (c w) j)) ≤ w.bound N) →
        (fun w : Place_1 F ↦ -Real.log (w.norm (P.value_1 (a (c w))))).support.Finite ∧
          -(2 * finrank ℚ F * Real.log (N'' : ℕ)) ≤ m * ∑ᶠ w : Place_1 F, -Real.log (w.norm (P.value_1 (a (c w)))) := by
  classical
  have hmem : ∀ i, σ₀ * a i ^ m ∈ Algebra.adjoin k (Set.range (𝒜.t i)) := fun i =>
    (𝒜.exists_derivation_test_family i _).1 fun x hx => by
      have he := A.cartier_eqn_ne_zero x
      have h : σ₀ * a i ^ m = σ₀ * A.eqn x ^ m * (a i / A.eqn x) ^ m := by
        rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m he)]
      rw [h]
      exact (localRing_1 x).mul_mem (hσ x) ((localRing_1 x).pow_mem (ha i x hx).2.1 m)
  choose N' hN' using fun i => hP k V (Fin s) (𝒜.t i) _ (hmem i) N
  refine ⟨∏ i, N' i, fun F _ _ _ P c hc hA h_loc_19612 ht => ?_⟩
  have hunit : ∀ w, is_unit_at P.pt (a (c w)) := fun w => by
    have h2 : is_unit_at P.pt (A.eqn P.pt) := by
      by_contra h
      exact hA h
    have h3 := (ha (c w) P.pt (hc w)).mul h2
    rwa [div_mul_cancel₀ _ (A.cartier_eqn_ne_zero _)] at h3
  have hx0 : P.value_1 σ₀ ≠ 0 := P.value_ne_zero_iff_is_unit_at_1.2 h_loc_19612
  have key : ∀ w : Place_1 F, Real.log (w.norm (P.value_1 σ₀)) - Real.log (w.bound (∏ i, N' i)) ≤
      m * -Real.log (w.norm (P.value_1 (a (c w)))) := fun w => by
    have hreg : ∀ j, formal_series_relation P.pt (𝒜.t (c w) j) := fun j =>
      (𝒜.exists_derivation_test_family (c w) _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) _ (hc w)
    obtain ⟨-, hle⟩ := hN' (c w) F P w hreg (ht w)
    rw [P.theta_eq_base_mul_eval h_loc_19612.2.1 ((localRing_1 P.pt).pow_mem (hunit w).2.1 m), theta_evaluation_formula P (hunit w).2.1,
      ((hL F).1 w _ _).1, norm_pow_eq_norm_combine hL] at hle
    have hx := place_norm_positive hL w hx0
    have hy := place_norm_positive hL w (P.value_ne_zero_iff_is_unit_at_1.2 (hunit w))
    have h := Real.log_le_log (by positivity) (hle.trans (place_bound_le_prod hL w N' (c w)))
    rw [Real.log_mul hx.ne' (by positivity), Real.log_pow] at h
    rw [mul_neg]
    linarith
  have h_loc_8839 : ∀ i, {w : Place_1 F | P.value_1 (a i) ≠ 0 ∧ w.norm (P.value_1 (a i)) ≠ 1}.Finite := fun i => by
    by_cases h : P.value_1 (a i) = 0
    · exact Set.finite_empty.subset fun w hw => hw.1 h
    · exact ((hL F).2.2.1 _ h).1.subset fun w hw => hw.2
  have hfin : (fun w : Place_1 F ↦ -Real.log (w.norm (P.value_1 (a (c w))))).support.Finite := by
    refine (Set.finite_iUnion h_loc_8839).subset fun w hw => Set.mem_iUnion.2 ⟨c w, ?_⟩
    refine ⟨P.value_ne_zero_iff_is_unit_at_1.2 (hunit w), fun h1 => hw ?_⟩
    simp [h1]
  have h1 : (fun w : Place_1 F ↦ Real.log (w.norm (P.value_1 σ₀))).support.Finite :=
    ((hL F).2.2.1 _ hx0).1.subset fun w hw h => hw (by simp [h])
  have lie_103 : (((∏ i, N' i : ℕ+) : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (PNat.ne_zero _)
  have h2 : (fun w : Place_1 F ↦ Real.log (w.bound (∏ i, N' i))).support.Finite :=
    ((hL F).2.2.1 _ lie_103).1.subset fun w hw h => hw (by simp only [Place_1.bound, h, inv_one, max_self, Real.log_one])
  have hsum := finsum_le_finsum ((h1.union h2).subset (Function.support_sub _ _))
    (hfin.subset (Function.support_mul_subset_right _ _)) key
  rw [finsum_sub_distrib h1 h2, ((hL F).2.2.1 _ hx0).2, (hL F).2.2.2.1, ← mul_finsum] at hsum
  exact ⟨hfin, by linarith⟩

end w_arith.MonotoneChainCompleteness.number_field_valuation_product_condition
