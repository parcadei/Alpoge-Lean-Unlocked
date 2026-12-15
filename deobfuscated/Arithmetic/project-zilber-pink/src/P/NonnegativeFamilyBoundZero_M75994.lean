module
public import P.BaseChangeCompatibility_M95510
public import P.RationalScaleSumEstimate_M43166
public import P.UniformBoundOfGeneratedAlgebra_M14995
public import P.DistReductionZeroLeZero_M90451
public import P.MapToResidueFieldSmul_M56492
public import P.NonnegativeFamilyBoundZero_M90666

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace TranslatedFrame

private theorem nonnegative_family_bound_zero_1 {n : ℕ} : nonnegative_function_family_bound n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem nonnegative_family_bound_add_3 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b) : nonnegative_function_family_bound n (a + b) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  obtain ⟨shifted_commutator_sandwich_eq_zero, ⟨C, hC⟩, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := hb
  refine ⟨fun m => (h1 m).add (shifted_commutator_sandwich_eq_zero m), ⟨B + C, fun m μ => add_le_add (hB m μ) (hC m μ)⟩,
    fun m μ => add_le_add (h3 m μ) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection m μ), fun m hm => ?_⟩
  funext μ
  simp [h4 m hm, scaled_product_le_scaled_sq m hm]

private theorem nonnegative_family_list_sum {n : ℕ} (l : List (σ → ℕ → ℝ → ℝ≥0)) (hl : ∀ a ∈ l, ∀ α, nonnegative_function_family_bound n (a α)) (α : σ) :
    nonnegative_function_family_bound n (l.sum α) := by
  induction l with
  | nil => exact nonnegative_family_bound_zero_1
  | cons a l ih =>
    rw [List.sum_cons, Pi.add_apply]
    exact nonnegative_family_bound_add_3 (hl a (by simp) α) (ih fun b hb => hl b (by simp [hb]))

private theorem homogeneous_span_of_uniform (w : com_125.FlatUltrafilterModel) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} (l : List (σ → ℕ → ℝ → ℝ≥0))
    (hl : ∀ a ∈ l, ∀ α, nonnegative_function_family_bound n (a α)) {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun o α => E α o) :
    w.homogeneous_mem_span_of_degree_gt P n l.sum E = (l.map fun a => w.homogeneous_mem_span_of_degree_gt P n a E).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => rw [List.sum_nil, List.map_nil, List.foldr_nil]; exact w.cone_bound_zero P hP hE
  | cons a l ih =>
    have hl' : ∀ b ∈ l, ∀ α, nonnegative_function_family_bound n (b α) := fun b hb => hl b (by simp [hb])
    rw [List.sum_cons, w.weighted_construction_add P hP (hl a (by simp)) (nonnegative_family_list_sum l hl') hE, ih hl', List.map_cons,
      List.foldr_cons]

private theorem uniform_linear_family_bound (w : com_125.FlatUltrafilterModel) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} (s : Finset ι)
    (a : ι → σ → ℕ → ℝ → ℝ≥0) (ha : ∀ i ∈ s, ∀ α, nonnegative_function_family_bound n (a i α)) {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)}
    (hE : siegel_uniformization_1 fun o α => E α o) : w.homogeneous_mem_span_of_degree_gt P n (∑ i ∈ s, a i) E = prime_power_fiber_scaling_finset_sum s fun i => w.homogeneous_mem_span_of_degree_gt P n (a i) E := by
  have hl : ∀ b ∈ s.toList.map a, ∀ α, nonnegative_function_family_bound n (b α) := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    exact ha i (Finset.mem_toList.1 hi)
  rw [← Finset.sum_map_toList, homogeneous_span_of_uniform w P hP _ hl hE, List.map_map]
  rfl

private theorem mul_pow_le_pow_of_lt {S C : ℝ} (hS : 100 ≤ S) {k m : ℕ} (global_bound_of_local_estimates_1 : k ≤ m) (hC : C ≤ 100 ^ (m - k)) :
    C * S ^ k ≤ S ^ m := by
  have hS0 : 0 ≤ S := by linarith
  calc C * S ^ k ≤ 100 ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg hS0 k)
    _ ≤ S ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hS _) (pow_nonneg hS0 k)
    _ = S ^ m := by rw [← pow_add, Nat.sub_add_cancel global_bound_of_local_estimates_1]

private theorem growth_scale_inequalities {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : com_125.UltrafilterScale ω S G) :
    100 ≤ G ∧ 1 / G ≤ S⁻¹ ^ 9 ∧ S⁻¹ ^ 9 ≤ 1 ∧ S ^ 3 ≤ G ∧ S⁻¹ ^ 9 ≤ S⁻¹ ^ 2 ∧ G ^ 10 ≤ ω.Λ ∧
      G ^ 70 ≤ ω.Λ ∧ 0 ≤ Real.log G ∧ Real.log G ≤ S := by
  obtain ⟨hS, h_loc_22808, exh_100, hΛ⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_lt_1189 : (0 : ℝ) < S := by linarith
  have ten_101 : ∀ k : ℕ, k ≤ 50 → S ^ k ≤ G := fun k hk => (pow_le_pow_right₀ hS1 hk).trans h_loc_22808
  have hG : 100 ≤ G := by
    have := ten_101 1 (by norm_num)
    rw [pow_one] at this
    linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ G := by linarith
  have hinv : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
  have h_loc_2861 : 0 ≤ S⁻¹ := inv_nonneg.2 h_lt_1189.le
  refine ⟨hG, ?_, pow_le_one₀ h_loc_2861 hinv, ten_101 3 (by norm_num), pow_le_pow_of_le_one h_loc_2861 hinv (by norm_num),
    (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)).trans hΛ, (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)).trans hΛ,
    Real.log_nonneg continuous_matrix_eq, exh_100⟩
  rw [inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (pow_pos h_lt_1189 9) (ten_101 9 (by norm_num))


theorem prime_power_residue_four_mul {w : FlatUltrafilterModel L} {P : Nat.Primes} {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)}
    {V : σ → characteristic_locus → 𝓞 L} (h : w.prime_power_residue_condition_1 P n τ E V) : w.prime_power_residue_condition_1 P n (4 * τ) E V :=
  ⟨h.1, fun α => (h.2 α).trans (by linarith)⟩

private theorem local_component_lifting_nonneg_1 {S : ℝ} (hS : 0 ≤ S) : 0 ≤ local_component_lifting S := pow_nonneg (inv_nonneg.2 hS) _

private theorem extension_bound_le_scale {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) : w.extension_set_of_finset ≤ S :=
  (le_self_pow₀ (by linarith [w.radial_contraction.hundred]) (by norm_num)).trans hreg.2.2

private theorem residue_map_nnreal_smul {w : FlatUltrafilterModel L} {P : Nat.Primes} (c : ℝ≥0) (y : w.W.M.F) :
    w.dist_le_of_rare_residue_error P (c • y) = c • w.dist_le_of_rare_residue_error P y := by
  unfold FlatUltrafilterModel.dist_le_of_rare_residue_error
  split_ifs
  · exact GradedCoefficientSystem.map_to_residue_field_smul_2 _ c y
  · simp

end TranslatedFrame

open TranslatedFrame

theorem FlatUltrafilterModel.prime_weight_estimate_1.add {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → characteristic_locus → 𝓞 L} (ha : w.SublatticeShiftAndTailConditions ω S n a V) (hb : w.SublatticeShiftAndTailConditions ω S n b V)
    (hab : w.SublatticeShiftAndTailConditions ω S n (a + b) V) {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (he : e ≤ 1) (lie_bracket_eq_zero_of_ne : e' ≤ 1)
    (h : w.prime_weight_estimate_1 ω S n a V B e) (h' : w.prime_weight_estimate_1 ω S n b V B' e') :
    w.prime_weight_estimate_1 ω S n (a + b) V (B + B' + S ^ 30) (e + e' + 1 / S) := by
  obtain ⟨hG, h_le_337, hδ1, h_le_7309, hδ2, h_loc_3601, -, hle_124, h_le_6265⟩ := growth_scale_inequalities hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have h_mem_621 : w.extension_set_of_finset ≤ S := extension_bound_le_scale hreg
  have hc0 : (0 : ℝ) ≤ w.extension_set_of_finset := by linarith [w.radial_contraction.hundred]
  have h_loc_22808 : S ≤ G := (le_self_pow₀ (by linarith) (by norm_num)).trans h_le_7309
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, hfe, hf⟩ := h
  obtain ⟨y', f', hy', h_loc_6604, h_loc_7854, hf'⟩ := h'
  obtain ⟨z, hz, -, h_le_1494⟩ := uniform_bound_of_generated_algebra w ω hreg.2.1 hG (h_mem_621.trans h_loc_22808) h_le_337 hδ1 h_le_7309 h_le_7309 hB hB' h_loc_3601 hy hy'
  classical
  have h_loc_4299 : ∀ P ∈ ω.S, ∃ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_residue_condition_1 P n (local_component_lifting S) E V :=
    fun P hP => (hab.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → characteristic_locus → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (h_loc_4299 P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.prime_power_residue_condition_1 P n (local_component_lifting S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (h_loc_4299 P hP).choose_spec
  have root_relations : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ (by linarith)
  have hR : S ^ 3 + S ^ 3 + S⁻¹ ^ 9 ≤ S ^ 7 := by
    have := mul_pow_le_pow_of_lt (C := 3) hS (k := 3) (m := 7) (by norm_num) (by norm_num)
    linarith
  have h_loc_8553 : ω.hol_101 (S⁻¹ ^ 9) fun P =>
      dist (w.dist_le_of_rare_residue_error P z) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ((a + b) P) (E P)) ≤ (f P + f' P) + S⁻¹ ^ 2 := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω h_le_1494 le_rfl fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.seven_le_mem P hP
    have hsum : w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ((a + b) P) (E P) = w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (E P) ⊞₂ w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (b P) (E P) :=
      w.exists_derivation_over_algebraic_extension.weighted_construction_add P h7 (ha.2.2 P hP).1 (hb.2.2 P hP).1 (hE P hP).1
    rw [hsum]
    calc dist (w.dist_le_of_rare_residue_error P z) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (E P) ⊞₂ w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (b P) (E P))
        ≤ dist (w.dist_le_of_rare_residue_error P z) (w.dist_le_of_rare_residue_error P y ⊞₂ w.dist_le_of_rare_residue_error P y') +
            dist (w.dist_le_of_rare_residue_error P y ⊞₂ w.dist_le_of_rare_residue_error P y') (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (E P) ⊞₂ w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (b P) (E P)) :=
          dist_triangle _ _ _
      _ ≤ S⁻¹ ^ 9 + (f P + f' P) :=
          add_le_add hQ.1 ((MetricCone.dist_translate_scaled_sum _ _ _ _).trans
            (add_le_add (hf P hP _ (hE P hP)) (hf' P hP _ (hE P hP))))
      _ ≤ (f P + f' P) + S⁻¹ ^ 2 := by linarith
  have has_independent_restrictions : ∑ P ∈ ω.S, ω.w P * (f P + f' P) ≤ e + e' := by
    simp only [mul_add, Finset.sum_add_distrib]
    linarith
  obtain ⟨u, g, hu, hg0, h_loc_18139, hg⟩ := w.rational_scale_sum_estimate hreg hab hz hR E
    (fun P hP => prime_power_residue_four_mul (local_component_lifting_nonneg_1 hS0) (hE P hP)) (fun P => add_nonneg (eq_zero_of_rat_mul_integral P) (h_loc_6604 P))
    (by linarith) has_independent_restrictions h_loc_8553
  refine ⟨u, g, hu.mono le_rfl ?_, hg0, h_loc_18139, hg⟩
  have h_le_6153 := mul_pow_le_pow_of_lt (C := 30) hS (k := 5) (m := 30) (by norm_num) (by norm_num)
  have h1 : 10 * w.extension_set_of_finset * (S ^ 3 + S ^ 3 + 1) ≤ 10 * S * (3 * S ^ 3) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hmul : 10 * w.extension_set_of_finset * (S ^ 3 + S ^ 3 + 1) * Real.log G ≤ 10 * S * (3 * S ^ 3) * S :=
    mul_le_mul h1 h_le_6265 hle_124 (by rw [show 10 * S * (3 * S ^ 3) = 30 * S ^ 4 by ring]; positivity)
  have h_loc_16034 : 10 * S * (3 * S ^ 3) * S = 30 * S ^ 5 := by ring
  linarith

theorem FlatUltrafilterModel.prime_weight_estimate_1.smul {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → characteristic_locus → 𝓞 L} (ha : w.SublatticeShiftAndTailConditions ω S n a V) {c : ℝ≥0} (hc : (c : ℝ) ≤ S)
    (hca : w.SublatticeShiftAndTailConditions ω S n (c • a) V) {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1)
    (h : w.prime_weight_estimate_1 ω S n a V B e) :
    w.prime_weight_estimate_1 ω S n (c • a) V (c * B) (c * e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, hfe, hf⟩ := h
  classical
  have h_loc_4299 : ∀ P ∈ ω.S, ∃ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_residue_condition_1 P n (local_component_lifting S) E V :=
    fun P hP => (hca.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → characteristic_locus → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (h_loc_4299 P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.prime_power_residue_condition_1 P n (local_component_lifting S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (h_loc_4299 P hP).choose_spec
  have hR : (c : ℝ) * S ^ 3 ≤ S ^ 7 := by
    have h4 := mul_pow_le_pow_of_lt (C := 1) hS (k := 4) (m := 7) (by norm_num) (by norm_num)
    have : (c : ℝ) * S ^ 3 ≤ S * S ^ 3 := mul_le_mul_of_nonneg_right hc (pow_nonneg hS0 3)
    have h_loc_16034 : S * S ^ 3 = 1 * S ^ 4 := by ring
    linarith
  have h_loc_8553 : ω.hol_101 (S⁻¹ ^ 9) fun P =>
      dist (w.dist_le_of_rare_residue_error P (c • y)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ((c • a) P) (E P)) ≤ c * f P + S⁻¹ ^ 2 := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (indexed_polynomial_family_parameter_condition.holds_outside_small_exception_of_forall ω fun P hP => ?_) (by positivity) fun _ _ hQ => hQ
    have h7 : 7 ≤ (P : ℕ) := ω.seven_le_mem P hP
    rw [residue_map_nnreal_smul, show (c • a) P = c • a P from rfl,
      w.exists_derivation_over_algebraic_extension.weighted_span_nnreal_smul P h7 (ha.2.2 P hP).1 c (hE P hP).1]
    erw [MetricCone.dist_smul_smul]
    have := mul_le_mul_of_nonneg_left (hf P hP _ (hE P hP)) (NNReal.coe_nonneg c)
    have : (0 : ℝ) ≤ S⁻¹ ^ 2 := by positivity
    linarith
  have has_independent_restrictions : ∑ P ∈ ω.S, ω.w P * (c * f P) ≤ c * e := by
    have : ∑ P ∈ ω.S, ω.w P * (c * f P) = c * ∑ P ∈ ω.S, ω.w P * f P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hfe (NNReal.coe_nonneg c)
  exact w.rational_scale_sum_estimate hreg hca (hy.smul c) hR E (fun P hP => prime_power_residue_four_mul (local_component_lifting_nonneg_1 hS0) (hE P hP))
    (fun P => mul_nonneg (NNReal.coe_nonneg c) (eq_zero_of_rat_mul_integral P)) (by linarith) has_independent_restrictions h_loc_8553

theorem FlatUltrafilterModel.prime_weight_estimate_1.residue_estimate_smul_of_le_one {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} (hS : 0 ≤ S) (hω : w.GeneratedFunctionAlgebra ω) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : ∀ P ∈ ω.S, ∀ α, nonnegative_function_family_bound n (a P α)) {V : σ → characteristic_locus → 𝓞 L} {c : ℝ≥0}
    (hc : c ≤ 1) {B e : ℝ} (h : w.prime_weight_estimate_1 ω S n a V B e) :
    w.prime_weight_estimate_1 ω S n (c • a) V (c * B) (c * e) := by
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, hfe, hf⟩ := h
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  refine ⟨c • y, fun P => c * f P, (hy.smul c).mono ?_ le_rfl, fun P => mul_nonneg (NNReal.coe_nonneg c) (eq_zero_of_rat_mul_integral P),
    ?_, fun P hP E hE => ?_⟩
  · have := mul_le_mul_of_nonneg_right hc1 (pow_nonneg hS 3)
    linarith
  · have : ∑ P ∈ ω.S, ω.w P * (c * f P) = c * ∑ P ∈ ω.S, ω.w P * f P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hfe (NNReal.coe_nonneg c)
  · rw [residue_map_nnreal_smul, show (c • a) P = c • a P from rfl, w.exists_derivation_over_algebraic_extension.weighted_span_nnreal_smul P (ω.seven_le_mem P hP) (ha P hP) c hE.1]
    erw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left (hf P hP E hE) (NNReal.coe_nonneg c)

theorem FlatUltrafilterModel.prime_weight_estimate_1.pol_100 {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ} {ι : Type}
    (s : Finset ι) (hs : (s.card : ℝ) ≤ S) {a : ι → Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → characteristic_locus → 𝓞 L}
    (ha : ∀ i ∈ s, w.SublatticeShiftAndTailConditions ω S n (a i) V) (hsum : w.SublatticeShiftAndTailConditions ω S n (∑ i ∈ s, a i) V) {B e : ι → ℝ}
    (hB : ∀ i ∈ s, B i ≤ G) (hBs : ∑ i ∈ s, B i ≤ G) (he : ∀ i ∈ s, e i ≤ 1)
    (h : ∀ i ∈ s, w.prime_weight_estimate_1 ω S n (a i) V (B i) (e i)) :
    w.prime_weight_estimate_1 ω S n (∑ i ∈ s, a i) V (∑ i ∈ s, B i + S ^ 30) (∑ i ∈ s, e i + 1 / S) := by
  obtain ⟨hG, h_le_337, hδ1, h_le_7309, hδ2, -, h_arg_13863, hle_124, h_le_6265⟩ := growth_scale_inequalities hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have h_mem_621 : w.extension_set_of_finset ≤ S := extension_bound_le_scale hreg
  have hc0 : (0 : ℝ) ≤ w.extension_set_of_finset := by linarith [w.radial_contraction.hundred]
  have h_loc_22808 : S ≤ G := (le_self_pow₀ (by linarith) (by norm_num)).trans h_le_7309
  classical
  simp only [FlatUltrafilterModel.prime_weight_estimate_1, FlatUltrafilterModel.prime_weight_estimate] at h
  choose! y f hy eq_zero_of_rat_mul_integral hfe hf using h
  obtain ⟨z, hz, -, h_le_1494⟩ := simultaneous_rational_approximation w ω hreg.2.1 hG (h_mem_621.trans h_loc_22808) h_le_337 hδ1 s (hs.trans h_loc_22808)
    (R := fun _ => S ^ 3) hy (fun _ _ => h_le_7309) hB h_arg_13863
  have h_loc_4299 : ∀ P ∈ ω.S, ∃ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_residue_condition_1 P n (local_component_lifting S) E V :=
    fun P hP => (hsum.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → characteristic_locus → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (h_loc_4299 P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.prime_power_residue_condition_1 P n (local_component_lifting S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (h_loc_4299 P hP).choose_spec
  have hcard0 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  have h_le_804 : ∑ _i ∈ s, S ^ 3 = s.card * S ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
  have integral_polynomial_data_1 : s.card * S ^ 3 ≤ S ^ 4 := by
    have := mul_le_mul_of_nonneg_right hs (pow_nonneg hS0 3)
    have h_loc_16034 : S * S ^ 3 = S ^ 4 := by ring
    linarith
  have h_loc_17439 : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ (by linarith)
  have hR : ∑ _i ∈ s, S ^ 3 + S⁻¹ ^ 9 ≤ S ^ 7 := by
    have := mul_pow_le_pow_of_lt (C := 2) hS (k := 4) (m := 7) (by norm_num) (by norm_num)
    rw [h_le_804]
    linarith
  have h_loc_8553 : ω.hol_101 (S⁻¹ ^ 9) fun P =>
      dist (w.dist_le_of_rare_residue_error P z) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ((∑ i ∈ s, a i) P) (E P)) ≤ (∑ i ∈ s, f i P) + S⁻¹ ^ 2 := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω h_le_1494 le_rfl fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.seven_le_mem P hP
    rw [Finset.sum_apply, uniform_linear_family_bound w.exists_derivation_over_algebraic_extension P h7 s (fun i => a i P)
      (fun i hi => ((ha i hi).2.2 P hP).1) (hE P hP).1]
    calc dist (w.dist_le_of_rare_residue_error P z) (prime_power_fiber_scaling_finset_sum s fun i => w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a i P) (E P))
        ≤ dist (w.dist_le_of_rare_residue_error P z) (prime_power_fiber_scaling_finset_sum s fun i => w.dist_le_of_rare_residue_error P (y i)) +
            dist (prime_power_fiber_scaling_finset_sum s fun i => w.dist_le_of_rare_residue_error P (y i)) (prime_power_fiber_scaling_finset_sum s fun i => w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a i P) (E P)) :=
          dist_triangle _ _ _
      _ ≤ S⁻¹ ^ 9 + ∑ i ∈ s, f i P :=
          add_le_add hQ ((dist_finset_sum_le_sum_dist_1 s _ _).trans (Finset.sum_le_sum fun i hi => hf i hi P hP _ (hE P hP)))
      _ ≤ (∑ i ∈ s, f i P) + S⁻¹ ^ 2 := by linarith
  have has_independent_restrictions : ∑ P ∈ ω.S, ω.w P * ∑ i ∈ s, f i P ≤ ∑ i ∈ s, e i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i hi => hfe i hi
  have uniform_points_of_dehomogenization : ∑ i ∈ s, e i ≤ S + 1 := by
    have : ∑ i ∈ s, e i ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum he
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    linarith
  obtain ⟨u, g, hu, hg0, h_loc_18139, hg⟩ := w.rational_scale_sum_estimate hreg hsum hz hR E
    (fun P hP => prime_power_residue_four_mul (local_component_lifting_nonneg_1 hS0) (hE P hP)) (fun P => Finset.sum_nonneg fun i hi => eq_zero_of_rat_mul_integral i hi P)
    uniform_points_of_dehomogenization has_independent_restrictions h_loc_8553
  refine ⟨u, g, hu.mono le_rfl ?_, hg0, h_loc_18139, hg⟩
  have h_le_6153 := mul_pow_le_pow_of_lt (C := 400) hS (k := 7) (m := 30) (by norm_num) (by norm_num)
  have h_loc_24386 : (0 : ℝ) ≤ ∑ _i ∈ s, S ^ 3 + 1 := by
    rw [h_le_804]
    nlinarith [pow_nonneg hS0 3]
  have hA : (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) ≤ S * (2 * S ^ 4) := by
    rw [h_le_804]
    exact mul_le_mul hs (by linarith) (by positivity) hS0
  have h_subset_83 : 200 * w.extension_set_of_finset * (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) ≤ 200 * S * (S * (2 * S ^ 4)) := by
    have : 200 * w.extension_set_of_finset * (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) =
        (200 * w.extension_set_of_finset) * ((s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1)) := by ring
    rw [this]
    exact mul_le_mul (by linarith) hA (mul_nonneg hcard0 h_loc_24386) (by linarith)
  have hmul : 200 * w.extension_set_of_finset * (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) * Real.log G ≤
      200 * S * (S * (2 * S ^ 4)) * S :=
    mul_le_mul h_subset_83 h_le_6265 hle_124 (by rw [show 200 * S * (S * (2 * S ^ 4)) = 400 * S ^ 6 by ring]; positivity)
  have h_loc_16034 : 200 * S * (S * (2 * S ^ 4)) * S = 400 * S ^ 7 := by ring
  linarith

end com_125.Field.Quantitative_1
