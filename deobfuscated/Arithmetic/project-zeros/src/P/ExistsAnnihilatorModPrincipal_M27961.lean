module

public import P.PadicPointProximity_M70871
public import P.RationalScaleSumEstimate_M43166
public import P.BasisCardPos_M52681
public import P.ScaledProductLeSquare_M63187

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem PadicPointProximity.smul {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {y : w.W.M.F} {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : PadicPointProximity w ω y x e δ) {c : ℝ≥0} (hc : 1 ≤ c) :
    PadicPointProximity w ω (c • y) (fun P => c • x P) (c * e) (c * δ) := by
  obtain ⟨g, hg0, has_independent_restrictions, hm⟩ := h
  have hm' := hm
  unfold indexed_polynomial_family_parameter_condition.hol_101 at hm'
  have hδ : 0 ≤ δ := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hm'
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  refine ⟨fun P => c * g P, fun P => mul_nonneg hc0 (hg0 P), ?_, ?_⟩
  · have e1 : ∑ P ∈ ω.S, ω.w P * (c * g P) = c * ∑ P ∈ ω.S, ω.w P * g P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left has_independent_restrictions hc0
  · refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hm (by nlinarith) fun P _ hP => ?_
    show dist (w.dist_le_of_rare_residue_error P (c • y)) (c • x P) ≤ c * g P + c * δ
    rw [w.residue_algebra_map_mul P c y, MetricCone.dist_smul_smul]
    have := mul_le_mul_of_nonneg_left hP hc0
    linarith

theorem PadicPointProximity.padic_point_proximity_smul {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {y : w.W.M.F} {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : PadicPointProximity w ω y x e δ) (hδ : 0 ≤ δ) {c : ℝ≥0} (hc : c ≤ 1) :
    PadicPointProximity w ω (c • y) (fun P => c • x P) (c * e) δ := by
  obtain ⟨g, hg0, has_independent_restrictions, hm⟩ := h
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  refine ⟨fun P => c * g P, fun P => mul_nonneg hc0 (hg0 P), ?_, ?_⟩
  · have e1 : ∑ P ∈ ω.S, ω.w P * (c * g P) = c * ∑ P ∈ ω.S, ω.w P * g P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left has_independent_restrictions hc0
  · refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hm le_rfl fun P _ hP => ?_
    show dist (w.dist_le_of_rare_residue_error P (c • y)) (c • x P) ≤ c * g P + δ
    rw [w.residue_algebra_map_mul P c y, MetricCone.dist_smul_smul]
    have h1 := mul_le_mul_of_nonneg_left hP hc0
    have h2 : (c : ℝ) * δ ≤ δ := mul_le_of_le_one_left hδ hc1
    linarith

theorem PadicPointProximity.move {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {y : w.W.M.F} {x x' : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ η : ℝ} (h : PadicPointProximity w ω y x e δ) (hη : 0 ≤ η) (hx : ∀ P ∈ ω.S, dist (x P) (x' P) ≤ η) :
    PadicPointProximity w ω y x' (e + η) δ := by
  obtain ⟨g, hg0, has_independent_restrictions, hm⟩ := h
  refine ⟨fun P => g P + η, fun P => add_nonneg (hg0 P) hη, ?_, ?_⟩
  · have e1 : ∑ P ∈ ω.S, ω.w P * (g P + η) = ∑ P ∈ ω.S, ω.w P * g P + η := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.sum_fiber_eq_sum_sigma, one_mul]
    rw [e1]
    linarith
  · refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hm le_rfl fun P hP hd => ?_
    show dist (w.dist_le_of_rare_residue_error P y) (x' P) ≤ g P + η + δ
    have h1 := dist_triangle (w.dist_le_of_rare_residue_error P y) (x P) (x' P)
    have h2 := hx P hP
    have h3 : dist (w.dist_le_of_rare_residue_error P y) (x P) ≤ g P + δ := hd
    linarith

theorem PadicPointProximity.exists_annihilator_mod_principal {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {y : w.W.M.F}
    {R B : ℝ} (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) (hB : B ≤ G) {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : PadicPointProximity w ω y x e δ) (matrix_reindex_condition : FilteredNilpotentGenerators) (h_le_3745 : isi_100 (matrix_reindex_condition.top w.W) ^ 2 ≤ S ^ 2) {ϱ : ℝ≥0}
    (h_loc_1054 : (ϱ : ℝ) ≤ S) :
    ∃ y' : w.W.M.F, w.IsRat y' (R + S ^ 4) (B + S ^ 30) ∧
      PadicPointProximity w ω y' (fun P => ExtendedRiemannHypothesis_1.DiscreteScaleBounds.exists_annihilator_mod_principal (w.A.res P) matrix_reindex_condition ϱ (x P)) e (δ + S⁻¹ ^ 12) := by
  exact padic_proximity_estimate hreg hy hR hB h matrix_reindex_condition h_le_3745 h_loc_1054

theorem PadicPointProximity.padic_proximity_coordinate {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {y : w.W.M.F}
    {R B : ℝ} (hy : w.IsRat y R B) (hR : R ≤ S ^ 6) (hB : B ≤ G) {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : PadicPointProximity w ω y x e δ) (l : List (FilteredNilpotentGenerators × ℝ≥0)) (hl : (l.length : ℝ) ≤ S)
    (h_le_3745 : ∀ b ∈ l, isi_100 (b.1.top w.W) ^ 2 ≤ S ^ 2 ∧ (b.2 : ℝ) ≤ S)
    (h_loc_5694 : B + l.length * S ^ 30 ≤ G) :
    ∃ y' : w.W.M.F, w.IsRat y' (R + l.length * S ^ 4) (B + l.length * S ^ 30) ∧
      PadicPointProximity w ω y' (fun P => l.foldr (fun b z => ExtendedRiemannHypothesis_1.DiscreteScaleBounds.exists_annihilator_mod_principal (w.A.res P) b.1 b.2 z) (x P)) e
        (δ + l.length * S⁻¹ ^ 12) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  induction l with
  | nil =>
    refine ⟨y, ?_, ?_⟩
    · simpa using hy
    · simpa using h
  | cons b l ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hl h_loc_5694 ⊢
    have hlo_200 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have h_loc_23704 : (0 : ℝ) ≤ S ^ 30 := by positivity
    have e0 : ((l.length : ℝ) + 1) * S ^ 30 = l.length * S ^ 30 + S ^ 30 := by ring
    obtain ⟨mixed_anticommutator_eq_scaled_delta, hy1, hc1⟩ := ih (by linarith) (fun c hc => h_le_3745 c (List.mem_cons_of_mem b hc)) (by linarith)
    have hR1 : R + l.length * S ^ 4 ≤ S ^ 7 := by
      have h5 := mul_le_mul_of_nonneg_right (by linarith : (l.length : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 4)
      have integral_polynomial_hypothesis_of_aux_conditions : S * S ^ 4 = S ^ 5 := by ring
      have h_le_210 : S ^ 5 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
      have h_le_6345 := mul_le_mul_of_nonneg_right (by linarith [hreg.1.1] : (2 : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 6)
      have h_loc_14860 : S * S ^ 6 = S ^ 7 := by ring
      linarith
    obtain ⟨y2, hy2, nor_101⟩ := padic_proximity_estimate hreg hy1 hR1 (by linarith) hc1 b.1 (h_le_3745 b List.mem_cons_self).1
      (h_le_3745 b List.mem_cons_self).2
    refine ⟨y2, hy2.mono (le_of_eq (by ring)) (le_of_eq (by ring)), ?_⟩
    have spe_100 : δ + ((l.length : ℝ) + 1) * S⁻¹ ^ 12 = δ + l.length * S⁻¹ ^ 12 + S⁻¹ ^ 12 := by ring
    rw [spe_100]
    exact nor_101

theorem exists_rational_of_prime_weight_estimate {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → characteristic_locus → 𝓞 L} {B e : ℝ} (h : w.prime_weight_estimate_1 ω S n a V B e) :
    ∃ y : w.W.M.F, w.IsRat y (S ^ 3) B ∧
      ∀ E : (P : Nat.Primes) → σ → characteristic_locus → ZMod ((P : ℕ) ^ n), (∀ P ∈ ω.S, w.prime_power_residue_condition_1 P n (local_component_lifting S) (E P) V) →
        PadicPointProximity w ω y (fun P => w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (E P)) e 0 := by
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, hfe, hd⟩ := h
  refine ⟨y, hy, fun E hE => ⟨f, eq_zero_of_rat_mul_integral, hfe, indexed_polynomial_family_parameter_condition.holds_outside_small_exception_of_forall ω fun P hP => ?_⟩⟩
  show dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (E P)) ≤ f P + 0
  rw [add_zero]
  exact hd P hP (E P) (hE P hP)

private theorem residue_derivation_extension (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (y : w.A.M.F) :
    w.dist_le_of_rare_residue_error P (Ext.ArithmeticVolume_3.extend_derivation_fraction_field w.toExt y) = w.A.map_105 P y := by
  rw [w.residue_map_eq_of_prime hP]
  apply Mri_100.ext
  funext a
  simp only [MaskedCoefficientBounds.map_105, GradedCoefficientSystem.map_105, Mri_100.map_filtration_step, Ext.ArithmeticVolume_3.extend_derivation_fraction_field, DenseRationalPlaceSystem.map_to_residue_field_step]
  rw [w.residue_specialization_of_le, w.prime_set_condition (w.pair_of_node_eq_some P hP).1.P (w.pair_of_node_eq_some P hP).2 (w.pair_of_node_eq_some P hP).1.ι]
  rfl

theorem exists_prime_weight_approximation {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} (hω : w.GeneratedFunctionAlgebra ω) {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → characteristic_locus → ℤ} {B e : ℝ}
    (h : w.exists_derivation_over_algebraic_extension.prime_weight_estimate_1 ω S n a V B e) :
    ∃ y : w.W.M.F, w.IsRat y (S ^ 3) B ∧
      ∀ E : (P : Nat.Primes) → σ → characteristic_locus → ZMod ((P : ℕ) ^ n), (∀ P ∈ ω.S, com_125.prime_power_residue_condition_1 (local_component_lifting S) (E P) V) →
        PadicPointProximity w ω y (fun P => w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (E P)) e 0 := by
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, hfe, hd⟩ := h
  refine ⟨Ext.ArithmeticVolume_3.extend_derivation_fraction_field w.toExt y, ⟨Ext.ArithmeticVolume_3.weight_parity_of_derivation_extension w.toExt hy.fin, ?_, ?_, ?_⟩,
    fun E hE => ⟨f, eq_zero_of_rat_mul_integral, hfe, indexed_polynomial_family_parameter_condition.holds_outside_small_exception_of_forall ω fun P hP => ?_⟩⟩
  · rw [← hy.mean]
    exact Mri_100.map_filtration_value (w.ext Unit) (fun U => Ext.ArithmeticVolume_3.eventually_bounded_ratio_multiplier_1 w.toExt U)
      (Ext.ArithmeticVolume_3.extension_top w.toExt) y
  · exact (PrimeLocalAnalysis.scale_radius_pullback (w.ext Unit) (fun U => Ext.ArithmeticVolume_3.eventually_bounded_ratio_multiplier_1 w.toExt U)
      (Ext.ArithmeticVolume_3.extension_top w.toExt) (δ := 0)).1 hy.range
  · rw [Ext.ArithmeticVolume_3.height_extension_eq_degree w.toExt hy.fin]
    exact hy.ht
  · show dist (w.dist_le_of_rare_residue_error P (Ext.ArithmeticVolume_3.extend_derivation_fraction_field w.toExt y)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (E P)) ≤ f P + 0
    rw [add_zero]
    convert hd P hP (E P) (hE P hP) using 2
    congr 1
    exact residue_derivation_extension w (hω hP) y

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
