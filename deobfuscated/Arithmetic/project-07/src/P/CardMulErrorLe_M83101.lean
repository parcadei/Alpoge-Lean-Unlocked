import P.MeasureBoundOfPrimeDecomposition_M57609

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102
open Ari_102.Pri_101.prime_power_bound_condition (TranslatedThresholdFamily Ari_100 HomogeneousEliminationData polynomial_expression_bound_map_of_monomials elliptic_quotient_parameter measurable_fraction_generators)
open Ari_102.Pri_101.PolynomialElimination_2 (RelationTerm)

section h_arg_1154
variable {B : Type} (P : HomogeneousEliminationData)

private theorem second_coordinate_mem_half_open_interval {ω : Ari_100 B} (h : ω ∈ P.BoundedProductRing) (β : B) :
    P.y ω β - P.Δ ≤ (ω β).2 ∧ (ω β).2 < P.y ω β := by
  simp only [HomogeneousEliminationData.BoundedProductRing, HomogeneousEliminationData.prime_arithmetic_families, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  have wed_100 := (h.1 β)
  simp only [HomogeneousEliminationData.y, elliptic_quotient_parameter] at wed_100 ⊢
  constructor <;> linarith [wed_100.1, wed_100.2]

private theorem bounded_product_subset_uniformized_domain : (P.BoundedProductRing : Set (Ari_100 B)) ⊆ P.represents_uniformized_map := by
  intro ω h
  simp only [HomogeneousEliminationData.BoundedProductRing, HomogeneousEliminationData.prime_arithmetic_families, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  exact fun β => ⟨(h.1 β).1, (h.2 β).1⟩

private theorem measure_complexity_sublevel_bound [Finite B] (τ : B → ℝ) (r : ℝ) :
    MeasurableSet {ω : Ari_100 B | ∀ β, |P.y ω β - τ β| ≤ r} := by
  have := Fintype.ofFinite B
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β =>
    measurableSet_le (continuous_abs.measurable.comp
      (((measurable_pi_apply β).comp P.measurable_coordinates).sub_const _)) measurable_const

end h_arg_1154

variable {p : ℕ} {ι : Type} [Fintype ι] {dep : ι → ℕ}

private theorem relation_weight_one_eq_sum (t : RelationTerm dep → ℕ) : relation_term_multiplicity_weight p 1 t = ∑ β, relation_multiplicity_div_pow p t β := by
  simp [relation_term_multiplicity_weight]

private theorem card_mul_error_le [Fact p.Prime] [DecidableEq ι] {n : ℕ} {a e σ : ℝ} (scale : projective_bound_condition)
    (S : PrimeDepthApproximation p dep n a e σ) :
    3 * (Fintype.card (RelationTerm dep) : ℝ) +
        Fintype.card (RelationTerm dep) * (idempotent_glue_mul (Fintype.card (RelationTerm dep)) n a e σ).Δ ≤
      e * (idempotent_glue_mul (Fintype.card (RelationTerm dep)) n a e σ).N ∧
    0 ≤ (Fintype.card (RelationTerm dep) : ℝ) * (idempotent_glue_mul (Fintype.card (RelationTerm dep)) n a e σ).Δ ∧
    (idempotent_glue_mul (Fintype.card (RelationTerm dep)) n a e σ).N ≤ (idempotent_glue_mul (Fintype.card (RelationTerm dep)) n a e σ).R := by
  obtain ⟨h80, -, h2, h_loc_19667, -, -, h_loc_21473, -⟩ := scale _ n a e σ _ S.sizes rfl
  have hb : (1 : ℝ) ≤ Fintype.card (RelationTerm dep) := by exact_mod_cast S.sizes.blocks
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have hR : (idempotent_glue_mul (Fintype.card (RelationTerm dep)) n a e σ).R = σ ^ 2 := rfl
  have hΔ : 3 ≤ (idempotent_glue_mul (Fintype.card (RelationTerm dep)) n a e σ).Δ := by linarith
  have hσ : 1 ≤ σ := by nlinarith [one_le_mul_of_one_le_of_one_le hb hn]
  refine ⟨?_, by positivity, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hΔ (by linarith : (0 : ℝ) ≤ Fintype.card (RelationTerm dep))]
  · rw [hR]
    nlinarith

private theorem relation_weight_lower_bound {P : HomogeneousEliminationData} {t : RelationTerm dep → ℕ} {ω : Ari_100 (RelationTerm dep)} (hO : ω ∈ P.prime_function_set)
    (hg : ω ∈ P.BoundedProductRing) (hω : ∀ β, |P.y ω β - relation_multiplicity_div_pow p t β| ≤ 3) :
    P.N - 3 * Fintype.card (RelationTerm dep) ≤ relation_term_multiplicity_weight p 1 t := by
  obtain ⟨-, exists_linear_derivation_matrix⟩ := hO
  have hsum : P.N ≤ ∑ β, (ω β).2 := by
    rcases exists_linear_derivation_matrix with ⟨β, hβ⟩ | h
    · simp only [HomogeneousEliminationData.BoundedProductRing, HomogeneousEliminationData.prime_arithmetic_families, Set.mem_inter_iff, Set.mem_ofPred_eq] at hg
      exact absurd hβ (not_le.2 (hg.1 β).2)
    · exact h
  have key : ∑ β, ((ω β).2 - 3) ≤ ∑ β, relation_multiplicity_div_pow p t β := Finset.sum_le_sum fun β _ => by
    linarith [(second_coordinate_mem_half_open_interval P hg β).2, (abs_le.1 (hω β)).2]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  rw [relation_weight_one_eq_sum]
  linarith

theorem nonproportional_of_distinct_residues : polynomial_measure_convergence := by
  intro scale p _ ι _ _ dep n a e σ S
  obtain ⟨weight_difference_bound, h_arg_3566, h_loc_19003⟩ := card_mul_error_le scale S
  have he := S.sizes.field_tower_derivation_property_of_uniformity.1
  set P := idempotent_glue_mul (Fintype.card (RelationTerm dep)) n a e σ
  have hO : ∀ {t : RelationTerm dep → ℕ} {ω : Ari_100 (RelationTerm dep)}, ω ∈ P.prime_function_set → ω ∈ P.BoundedProductRing →
      (∀ β, |P.y ω β - relation_multiplicity_div_pow p t β| ≤ 3) → (1 - e) * P.N ≤ relation_term_multiplicity_weight p 1 t :=
    fun hO hg hω => by linarith [relation_weight_lower_bound (p := p) hO hg hω]
  have h_loc_6413 := P.measurable_set_arithmetic_family (B := RelationTerm dep)
  have h_loc_7541 := P.measurable_set_prime_functions (B := RelationTerm dep)
  have h_le_663 := P.measurable_set_bounded_product_ring (B := RelationTerm dep)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine S.X.C.cell_mono_of_ae_le (h_loc_6413.diff h_le_663) h_loc_7541
      (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
    by_contra h_loc_12522
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at h_loc_12522
    refine hg ⟨fun β => ⟨(hM β).1, h_loc_12522.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
    have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
    linarith [h_loc_12522.2]
  · exact S.X.C.cell_mono_of_ae_le h_loc_7541 h_loc_6413 Set.inter_subset_left.eventuallyLE
  · refine S.Z.G.functional_sub_le_of_replacement fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono ?_)
    refine S.X.C.cell_mono_of_ae_le (h_le_663.inter (measure_complexity_sublevel_bound _ _ _)) h_loc_7541
      (LE.le.eventuallySubset fun ω ⟨hg, hω⟩ => ⟨bounded_product_subset_uniformized_domain _ hg, .inr ?_⟩)
    have key : ∑ β, (relation_multiplicity_div_pow p t β - (3 + P.Δ)) ≤ ∑ β, (ω β).2 :=
      Finset.sum_le_sum fun β _ => by
        linarith [(second_coordinate_mem_half_open_interval _ hg β).1, (abs_le.1 (hω β)).1]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
    have ht' : (1 + e) * P.N ≤ ∑ β, relation_multiplicity_div_pow p t β := by
      simpa [relation_weight_one_eq_sum] using ht
    change P.N ≤ ∑ β, (ω β).2
    nlinarith
  · exact (S.Z.L.lift_le _ h_loc_7541).trans
      (S.Z.G.span_mono_of_nonzero_mem fun t ⟨ω, ⟨h_loc_12522, hg⟩, hω⟩ _ => hO h_loc_12522 hg hω)
  · intro w γ hw
    have coefficient_linear_map_3 : MeasurableSet {ω : Ari_100 (RelationTerm dep) | γ * P.N ≤ polynomial_expression_bound_map_of_monomials 0 (fun β => w β.1.1) ω} :=
      measurableSet_le measurable_const (measurable_fraction_generators _ _)
    have h_loc_24867 : thr_101 S.X.toTranslatedThresholdFamily P (.c w γ) =
        S.X.C.cell (P.represents_uniformized_map ∩ {ω | γ * P.N ≤ polynomial_expression_bound_map_of_monomials 0 (fun β => w β.1.1) ω} ∪ P.prime_function_set) := by
      rw [thr_101, S.X.value_zero_eq_one, TranslatedThresholdFamily.M, TranslatedThresholdFamily.Pol_101, ← S.X.C.cell_inter _ _ h_loc_6413 coefficient_linear_map_3,
        ← S.X.C.cell_union _ _ (h_loc_6413.inter coefficient_linear_map_3) h_loc_7541]
    rw [h_loc_24867]
    refine (S.Z.L.lift_le _ ((h_loc_6413.inter coefficient_linear_map_3).union h_loc_7541)).trans
      (S.Z.G.span_mono_of_nonzero_mem fun t ⟨ω, ⟨hE, hg⟩, hω⟩ _ => ?_)
    rcases hE with ⟨-, hγ⟩ | h_loc_12522
    · refine .inl ?_
      simp only [Set.mem_ofPred_eq, polynomial_expression_bound_map_of_monomials, Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add] at hγ
      have key : ∑ β, ((w β.1.1 : ℝ) * (ω β).2 - 3) ≤ ∑ β, (w β.1.1 : ℝ) * relation_multiplicity_div_pow p t β :=
        Finset.sum_le_sum fun β _ => by
          have h0 : (0 : ℝ) ≤ w β.1.1 := (w β.1.1).2
          have h1 : (w β.1.1 : ℝ) ≤ 1 := by exact_mod_cast hw β.1.1
          have hc : (ω β).2 - 3 ≤ relation_multiplicity_div_pow p t β := by
            linarith [(second_coordinate_mem_half_open_interval _ hg β).2, (abs_le.1 (hω β)).2]
          nlinarith [mul_le_mul_of_nonneg_left hc h0]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
      change _ ≤ relation_term_multiplicity_weight p (fun l => (w l : ℝ)) t
      simp only [relation_term_multiplicity_weight]
      nlinarith
    · exact .inr (hO h_loc_12522 hg hω)

end w_arith.PrimeSumEstimates
