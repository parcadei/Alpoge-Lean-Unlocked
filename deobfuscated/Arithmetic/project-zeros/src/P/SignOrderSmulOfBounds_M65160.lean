module
public import P.SignOrderOfBounds_M93675
public import P.FlatUltrafilterModel_M04735
public import P.LocalComponentLifting_M51577
public import P.HomogeneousSpanEqCoreRelation_M00286
public import P.FinsetSumMemCone_M24116
public import P.ConeOfNonnegativeFamily_M90789
public import P.MatrixFactorZero_M50049

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeModulus_1

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem sign_order_smul_of_bounds {n r : ℕ} (a : ℝ≥0) {b c : ℕ → ℝ → ℝ≥0} (hb : com_125.nonnegative_function_family_bound n b) (hc : com_125.nonnegative_function_family_bound n c) :
    sign_order_condition_1 n (a • sign_order_of_bounds r b c) := by
  intro i
  obtain ⟨dedekind_bound_of_eliminant, ⟨B₁, hB₁⟩, hba, hbz⟩ := hb
  obtain ⟨commute_adjoin_of_commute_pow, ⟨B₂, hB₂⟩, hca, hcz⟩ := hc
  refine ⟨fun m => ?_, ⟨a * (r * B₁ + B₂), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · have h1 := dedekind_bound_of_eliminant m
    have h2 := commute_adjoin_of_commute_pow m
    show Measurable fun μ => a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b m μ + c m μ)
    fun_prop
  · simp only [Pi.smul_apply, smul_eq_mul, sign_order_of_bounds]
    have hr : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r i
    gcongr
    · exact hB₁ m μ
    · exact hB₂ m μ
  · simp only [Pi.smul_apply, smul_eq_mul, sign_order_of_bounds]
    gcongr
    · exact hba m μ
    · exact hca m μ
  · funext μ
    simp [sign_order_of_bounds, hbz m hm, hcz m hm]

theorem sign_order_of_binary_support {n r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : com_125.nonnegative_function_family_bound n b)
    (hc : com_125.nonnegative_function_family_bound n c) (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) :
    sign_order_condition_1 n ((3 * a) • sign_order_of_profiles r a b c) := by
  intro i
  obtain ⟨dedekind_bound_of_eliminant, -, hba, hbz⟩ := hb
  obtain ⟨commute_adjoin_of_commute_pow, ⟨B₂, hB₂⟩, hca, hcz⟩ := hc
  refine ⟨fun m => ?_, ⟨3 * a * (B₂ + ((r : ℝ) / 2 + |lie_representation_of_adjoint_generation r i|).toNNReal), fun m μ => ?_⟩, fun m μ => ?_,
    fun m hm => ?_⟩
  · have h1 := dedekind_bound_of_eliminant m
    have h2 := commute_adjoin_of_commute_pow m
    show Measurable fun μ => 3 * a * (c m μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * (a : ℝ))) * lie_representation_of_adjoint_generation r i).toNNReal * b m μ)
    fun_prop
  · simp only [Pi.smul_apply, smul_eq_mul, sign_order_of_profiles]
    gcongr
    · exact hB₂ m μ
    · rcases hb01 m μ with h0 | h1
      · simp [h0]
      · rw [h1, mul_one]
        obtain ⟨hl, hu⟩ := hbs m μ (by rw [h1]; exact one_ne_zero)
        apply Real.toNNReal_le_toNNReal
        have ha' : (0 : ℝ) < a := by exact_mod_cast ha
        have hx0 : 0 ≤ 1 - 2 * μ / (3 * a) := by
          rw [sub_nonneg, div_le_one (by positivity)]
          linarith
        have hx1 : 1 - 2 * μ / (3 * a) ≤ 1 := by
          have : 0 ≤ 2 * μ / (3 * a) := by
            apply div_nonneg <;> linarith
          linarith
        have : (1 - 2 * μ / (3 * a)) * lie_representation_of_adjoint_generation r i ≤ |lie_representation_of_adjoint_generation r i| := by
          calc (1 - 2 * μ / (3 * a)) * lie_representation_of_adjoint_generation r i ≤ |(1 - 2 * μ / (3 * a)) * lie_representation_of_adjoint_generation r i| := le_abs_self _
            _ = |1 - 2 * μ / (3 * a)| * |lie_representation_of_adjoint_generation r i| := abs_mul _ _
            _ ≤ 1 * |lie_representation_of_adjoint_generation r i| := by
              gcongr
              rw [abs_of_nonneg hx0]
              exact hx1
            _ = |lie_representation_of_adjoint_generation r i| := one_mul _
        linarith
  · simp only [Pi.smul_apply, smul_eq_mul, sign_order_of_profiles]
    gcongr
    · exact hca m μ
    · exact hba m μ
  · funext μ
    simp [sign_order_of_profiles, hbz m hm, hcz m hm]

theorem uniform_sign_order_family (w : com_125.FlatUltrafilterModel) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} {𝔅 : Type}
    [Fintype 𝔅] [DecidableEq 𝔅] {Z : characteristic_locus → 𝔅 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (int_109 : siegel_uniformization_1 Z)
    (T : 𝔅 → SignOrderData r) (hT : ∀ β, sign_order_condition_1 n (T β)) (t : ℤ) :
    w.homogeneous_mem_span_of_degree_gt P n (fun x : 𝔅 × Fin (r + 1) => T x.1 x.2)
        (fun x ω => exists_unique_power_series_lift ((t : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2) =
      (w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ fun β => theta_signed_value (w.sys P h7) n (T β) (fun ω => Z ω β) t) := by
  classical
  rw [com_125.FlatUltrafilterModel.homogeneous_span_eq_core_relation w P h7]
  congr 1
  set F : characteristic_locus → 𝔅 × Fin (r + 1) → ZMod ((P : ℕ) ^ n) :=
    fun ω x => exists_unique_power_series_lift ((t : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2 with hF
  have h_mem_1520 : siegel_uniformization_1 F := by
    let f : (𝔅 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) →+ (𝔅 × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun g x => exists_unique_power_series_lift ((t : ℤ) : ZMod ((P : ℕ) ^ n)) (g x.1) x.2
        map_zero' := by
          funext x
          simp [exists_unique_power_series_lift]
        map_add' := fun g g' => by
          funext x
          simp [exists_unique_power_series_lift, Matrix.mulVec_add] }
    have hf : Function.Surjective f := fun g =>
      ⟨fun β => exists_unique_power_series_lift (-((t : ℤ) : ZMod ((P : ℕ) ^ n))) (fun i => g (β, i)), by
        funext x
        show exists_unique_power_series_lift _ (exists_unique_power_series_lift _ _) x.2 = g x
        rw [exists_unique_power_series_lift, exists_unique_power_series_lift, Matrix.mulVec_mulVec, matrix_family_mul, add_neg_cancel, matrix_factor_zero, Matrix.one_mulVec]⟩
    exact int_109.comp (PrimeLocalAnalysis.prime_condition_of_surjective f hf)
  obtain ⟨ℒ, hfl, hmem, -, -⟩ := (w.sys P h7).exists_additive_pairing_cone_2 (n := n) (E := fun x ω => F ω x) h_mem_1520
  unfold com_125.Cone.homogeneous_mem_span_of_degree_gt theta_signed_value com_125.Cone.homogeneous_mem_span_of_degree_gt
  rw [← Finset.univ_product_univ, com_125.Cone.LocalResidueMeasures.sum_character_product hfl]
  intro x
  exact hmem x _ (com_125.Cone.cone_of_nonnegative_family _ (hT x.1 x.2))

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeModulus_1
