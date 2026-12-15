module

public import P.Core_M03152
public import P.UltrascaleErrorBounds_M00077
public import P.ExistsAlgClosedValuationExtension_M88168
public import P.PadicPointProximityMono_M79457
public import P.HasDerivAtChartAffineLine_M60564
public import P.ModularScaleInduction_M74885
public import P.RegularFamilyCardBound_M57271
public import P.NumField_Measure_M68519
public import P.ScaledMeasureBound_M81092
public import P.MomentBoundAtLargeRank_M51770
public import P.ValuationComparisonOfLinearForms_M14891
public import P.DifferentialEliminationBound_M72007
public import P.PrimeMeshEstimate_M56030
public import P.WeightedFiberComparison_M05796

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def commute_or_bounded_common_multiple (n : ℕ) : ℕ := 50 * n

def eventual_branched_fiber_bound (N n M : ℕ) : ℝ≥0 := Real.toNNReal (((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))

def field_degree_cutoff (q g : ℕ) (S : ℝ) : ℕ := q * ⌈S ^ 20⌉₊ ^ (2 * g)

def auxiliary_dimension_bound_1 (q g : ℕ) (S m : ℝ) : ℕ := field_degree_cutoff q g S * ⌈m⌉₊ * ⌈m⌉₊

def extension_degree_bound_in_two_parameters (d n : ℕ) : ℕ := d * (commute_or_bounded_common_multiple n * (commute_or_bounded_common_multiple n + 1) / 2 + (commute_or_bounded_common_multiple n + 1) * n)

def auxiliary_error_bound (d n : ℕ) (c₀ valuation_extension_condition_22 S h ν has_scaled_derivative_denominators : ℝ) (eL : ℝ) : ℝ :=
  extension_degree_bound_in_two_parameters d n * (c₀ * valuation_extension_condition_22) + S ^ 30 + S ^ 31 +
    has_scaled_derivative_denominators * (h / c₀ * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) + S ^ 40

def degree_scale_bound (d n : ℕ) (h_loc_17020 S : ℝ) : ℝ := extension_degree_bound_in_two_parameters d n * (h_loc_17020 + 1 / S) + 1 / S + 1 / S + 1 / S + 1 / S

def height_bound (g : ℕ) (Θ c₀ local_basis_condition S : ℝ) : ℝ := (2 : ℝ) ^ g / Θ * (local_basis_condition + g * S ^ 46) / c₀

def field_scale_bound (g : ℕ) (Θ c₀ eL S ρ : ℝ) : ℝ := 3 * ((2 : ℝ) ^ g / Θ * (eL + 3 * g / S) + 1 / S) / c₀ + ρ + 1

open Classical in
def ultrafilter_element_weight (w₀ : FlatUltrafilterModel L) (ϖ : 𝓞 L) : ℝ :=
  if hϖ : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤ ∧ (∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) ∧
      ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L) then
    Classical.choose (has_100 w₀ hϖ.1 hϖ.2.1 hϖ.2.2)
  else 0

open Classical in
def algebraic_integer_scale (w₀ : FlatUltrafilterModel L) (ϖ : 𝓞 L) : ℝ :=
  if hϖ : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤ ∧ ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ then
    Classical.choose (modular_scale_induction w₀ hϖ.1 hϖ.2)
  else 0

abbrev extension_index_1 (n g : ℕ) : Type := {x : Fin (commute_or_bounded_common_multiple n + 1) × Fin (2 ^ g) // x ∈ threshold_index_pairs n (commute_or_bounded_common_multiple n) (2 ^ g) (64 * n)}

abbrev indexed_field_data (n g : ℕ) : Type := {x : Fin (commute_or_bounded_common_multiple n + 1) × Fin (2 ^ g) // x ∉ threshold_index_pairs n (commute_or_bounded_common_multiple n) (2 ^ g) (64 * n)}

def field_extension_bound_1 (N n M g : ℕ) : ℕ := Fintype.card ((Fin N × Fin n × Fin M) × extension_index_1 n g)

def extension_degree_bound_in_four_parameters (N n M g : ℕ) : ℕ := Fintype.card ((Fin N × Fin n × Fin M) × indexed_field_data n g)

def extension_degree_profile {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) : Fin (field_extension_bound_1 N n M g) → ℤ → ℕ := fun t k =>
  f ((Fintype.equivFin _).symm t).1.1 k - ((Fintype.equivFin _).symm t).1.2.1

def extended_index_family {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) (η x : ℝ) : Fin (extension_degree_bound_in_four_parameters N n M g) → Bool → ℤ → ℕ :=
  fun t b =>
    discretized_profile (slice (2 ^ g) (64 * n) (indexed_sign_order (n := n) f 1 η (commute_or_bounded_common_multiple n) 1 ((Fintype.equivFin _).symm t).1
        (if b then ((Fintype.equivFin _).symm t).2.1.1 else Fin.rev ((Fintype.equivFin _).symm t).2.1.1))
      ((Fintype.equivFin _).symm t).2.1.2) 1 η ⌈x⌉₊

structure ArithmeticScaleConditions (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (h : ℝ) (n N M : ℕ) (f : Fin N → ℤ → ℕ) (β₀ η : ℝ) (q g : ℕ)
    (S G : ℝ) (w₀ : FlatUltrafilterModel L) (ϖ : 𝓞 L) (m : ℝ) : Prop where
  host : w.toMaskedCoefficientBounds = w₀.toMaskedCoefficientBounds
  reg : w.UltrafilterScale sc.ω S G
  ST : S ≤ sc.T
  polynomial_filtration_condition_holds : sc.e ≤ S⁻¹ ^ 14
  bound_proof_eq : sc.τ ≤ local_component_lifting S
  strict_bound : w.extension_set_of_finset ≤ sc.T
  exists_group_factorization : NumberFieldApproximationData sc.ω sc.n n f β₀ h η
  hS : S ^ 12 ≤ h
  hG : h / (eventual_branched_fiber_bound N n M : ℝ) ≤ G
  card : ((N * n * M * (commute_or_bounded_common_multiple n + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ (g + 1) ≤ S
  image_mem_span : (2 : ℝ) ^ g ≤ S ^ ((1 : ℝ) / 4)
  le_add_left_1 : 10 ≤ g
  extension_eq : η ≤ 1 / (2 : ℝ) ^ g
  exi_138 : ContainsSpecialLinear_1 sc.ω S sc.n q
  polynomial_condition_5 : ∀ P ∈ sc.ω.S, (Fintype.card w.D : ℝ) * Real.log (auxiliary_dimension_bound_1 q g S m) ≤ S
  polynomial_compatibility_8 : ∀ P ∈ sc.ω.S, max (ultrafilter_element_weight w₀ ϖ) (algebraic_integer_scale w₀ ϖ) ≤ (P : ℝ) ∧ commute_or_bounded_common_multiple n < (P : ℕ)
  paired_bounds_eq : algebraic_integer_scale w₀ ϖ ^ commute_or_bounded_common_multiple n * S ^ 30 ≤ m ∧ (4 : ℝ) ^ commute_or_bounded_common_multiple n * S ^ 30 ≤ m
  gen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤
  conj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ
  node : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)

def extension_index_equiv (N n M g : ℕ) :
    ((Fin N × Fin n × Fin M) × Fin (commute_or_bounded_common_multiple n + 1)) × Fin (2 ^ g) ≃ Fin (field_extension_bound_1 N n M g) ⊕ Fin (extension_degree_bound_in_four_parameters N n M g) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _)
    (Equiv.sumCompl (· ∈ threshold_index_pairs n (commute_or_bounded_common_multiple n) (2 ^ g) (64 * n))).symm).trans
    ((Equiv.prodSumDistrib _ _ _).trans (Equiv.sumCongr (Fintype.equivFin ((Fin N × Fin n × Fin M) × extension_index_1 n g))
      (Fintype.equivFin ((Fin N × Fin n × Fin M) × indexed_field_data n g)))))

theorem finite_index_eq_inl {N n M g : ℕ} (y : ((Fin N × Fin n × Fin M) × Fin (commute_or_bounded_common_multiple n + 1)) × Fin (2 ^ g))
    (hy : (y.1.2, y.2) ∈ threshold_index_pairs n (commute_or_bounded_common_multiple n) (2 ^ g) (64 * n)) :
    extension_index_equiv N n M g y =
      Sum.inl (Fintype.equivFin ((Fin N × Fin n × Fin M) × extension_index_1 n g) (y.1.1, ⟨(y.1.2, y.2), hy⟩)) := by
  simp only [extension_index_equiv, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.sumCompl_symm_apply_of_pos (p := (· ∈ threshold_index_pairs n (commute_or_bounded_common_multiple n) (2 ^ g) (64 * n))) hy,
    Equiv.prodSumDistrib_apply_left, Equiv.sumCongr_apply, Sum.map_inl]
  rfl

theorem finite_encoding_eq_inr {N n M g : ℕ} (y : ((Fin N × Fin n × Fin M) × Fin (commute_or_bounded_common_multiple n + 1)) × Fin (2 ^ g))
    (hy : (y.1.2, y.2) ∉ threshold_index_pairs n (commute_or_bounded_common_multiple n) (2 ^ g) (64 * n)) :
    extension_index_equiv N n M g y =
      Sum.inr (Fintype.equivFin ((Fin N × Fin n × Fin M) × indexed_field_data n g) (y.1.1, ⟨(y.1.2, y.2), hy⟩)) := by
  simp only [extension_index_equiv, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.sumCompl_symm_apply_of_neg (p := (· ∈ threshold_index_pairs n (commute_or_bounded_common_multiple n) (2 ^ g) (64 * n))) hy,
    Equiv.prodSumDistrib_apply_right, Equiv.sumCongr_apply, Sum.map_inr]
  rfl

set_option maxHeartbeats 800000 in
open Classical in
theorem differential_membership_iff (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (h : ℝ) {n N M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η : ℝ} (q g : ℕ)
    [NeZero q] {S G : ℝ} (w₀ : FlatUltrafilterModel L) (ϖ : 𝓞 L) {m : ℝ}
    [NeZero (auxiliary_dimension_bound_1 q g S m)] (hr : ArithmeticScaleConditions w sc h n N M f β₀ η q g S G w₀ ϖ m) (τ : L ≃ₐ[ℚ] L)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hn : 1 ≤ n)
    {valuation_bound_apply_pair valuation_extension_condition_22 h_loc_17020 ν : ℝ} (matrix_submodule_condition_23 : valuation_bound_apply_pair ≤ S ^ 7) (projection_factor_idempotent : 0 ≤ h_loc_17020) (h_arg_10214 : h_loc_17020 ≤ 1) (h_loc_16574 : 0 ≤ valuation_extension_condition_22) (h_arg_10558 : valuation_extension_condition_22 ≤ G)
    (hν : 0 ≤ ν)
    (he : (2 : ℝ) ^ g * (degree_scale_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_loc_17020 S + 3 * g / S) ≤ 1)
    (h_lt_646 : auxiliary_error_bound (Fintype.card (L ≃ₐ[ℚ] L)) n (eventual_branched_fiber_bound N n M) valuation_extension_condition_22 S h ν (ultrafilter_element_weight w₀ ϖ)
        (degree_scale_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_loc_17020 S) + g * S ^ 46 ≤ G)
    (h_le_1164 : (2 : ℝ) ^ g / (64 * n) * (auxiliary_error_bound (Fintype.card (L ≃ₐ[ℚ] L)) n (eventual_branched_fiber_bound N n M) valuation_extension_condition_22 S h ν (ultrafilter_element_weight w₀ ϖ)
        (degree_scale_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_loc_17020 S) + g * S ^ 46) ≤ G)
    (h_loc_16993 : ∀ P ∈ sc.ω.S, ∀ (s : ZMod ((P : ℕ) ^ sc.n))
      (E : ((Fin N × Fin n × Fin M) × Fin (commute_or_bounded_common_multiple n + 1)) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n)),
      siegel_uniformization_1 (fun o i => E i o) →
        isi_100 (galois_residue_profile w P sc.n (fun β i => eventual_branched_fiber_bound N n M • local_section_transform_1 (n := n) f h η (commute_or_bounded_common_multiple n) β i) (fun _ => s) E) ≤ ν)
    (sc' : RationalUltrascale) (h_loc_10146 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hT' : S ≤ sc'.T) (lie_bracket_eq_zero_of_ne : sc'.e ≤ S⁻¹ ^ 14)
    (hτ' : sc'.τ ≤ local_component_lifting S)
    (h_loc_21504 : ∀ J : ∀ α : Fin N × Fin n × Fin M, w.exists_derivation_over_algebraic_extension.InvariantPairApproximation sc' (auxiliary_dimension_bound_1 q g S m)
        (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f α.1 k - α.2.1) h η),
      w.exists_derivation_over_algebraic_extension.uniform_pair_approximation J valuation_bound_apply_pair valuation_extension_condition_22 h_loc_17020)
    (eva_108 : Nonempty (∀ α : Fin N × Fin n × Fin M, w.exists_derivation_over_algebraic_extension.InvariantPairApproximation sc' (auxiliary_dimension_bound_1 q g S m)
        (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f α.1 k - α.2.1) h η)))
    (x : ℝ) (hnx : sc.n = ⌈x⌉₊)
    (J : ∀ ν : Fin (field_extension_bound_1 N n M g) ⊕ Fin (extension_degree_bound_in_four_parameters N n M g),
      w.scaled_measure_family sc q fun τ' => RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (ExtendedRiemannHypothesis_1.extend_galois_weights L (extension_degree_profile f g) (extended_index_family f g η x) τ ν τ')) h η) :
    scaled_measure_bound w J (S ^ 3 / eventual_branched_fiber_bound N n M)
      (height_bound g (64 * n) (eventual_branched_fiber_bound N n M)
        (auxiliary_error_bound (Fintype.card (L ≃ₐ[ℚ] L)) n (eventual_branched_fiber_bound N n M) valuation_extension_condition_22 S h ν (ultrafilter_element_weight w₀ ϖ) (degree_scale_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_loc_17020 S))
        S)
      (field_scale_bound g (64 * n) (eventual_branched_fiber_bound N n M) (degree_scale_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_loc_17020 S) S
          (Real.sqrt (N * n * M * (commute_or_bounded_common_multiple n + 1) * Fintype.card (L ≃ₐ[ℚ] L) * 4 * n)) /
        Real.sqrt (field_extension_bound_1 N n M g + extension_degree_bound_in_four_parameters N n M g)) := by
  classical
  obtain ⟨log_height_linear_family, hlt_103, h_arg_6764, h_arg_4610, h_arg_2159, hβ₀, h_le_3732, h_arg_11941⟩ := hr.exists_group_factorization
  have h_loc_2220 : (100 : ℝ) ≤ S := hr.reg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have h_loc_20897 : (0 : ℝ) ≤ 1 / S := div_nonneg zero_le_one hS0.le
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
  have h_le_2598 : Fintype.card w.D = Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [← Nat.card_eq_fintype_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank,
      Module.finrank_eq_card_basis w.b]
  have exists_normalized_moment_derivative : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_loc_19548 : ultrafilter_element_weight w₀ ϖ = Classical.choose (has_100 w₀ hr.gen hr.conj hr.node) := by
    rw [ultrafilter_element_weight, dif_pos ⟨hr.gen, hr.conj, hr.node⟩]
  have extension_size_le : algebraic_integer_scale w₀ ϖ = Classical.choose (modular_scale_induction w₀ hr.gen hr.conj) := by
    rw [algebraic_integer_scale, dif_pos ⟨hr.gen, hr.conj⟩]
  have h_le_7157 : 0 ≤ ultrafilter_element_weight w₀ ϖ := by rw [h_loc_19548]; exact (Classical.choose_spec (has_100 w₀ hr.gen hr.conj hr.node)).1.le
  have h3 : auxiliary_dimension_bound_1 q g S m ≠ 0 := NeZero.ne _
  have h1 : field_degree_cutoff q g S ≠ 0 := fun h0 => h3 (by simp [auxiliary_dimension_bound_1, h0])
  have hm0 : ⌈m⌉₊ ≠ 0 := fun h0 => h3 (by simp [auxiliary_dimension_bound_1, h0])
  haveI : NeZero (field_degree_cutoff q g S) := ⟨h1⟩
  haveI : NeZero ⌈m⌉₊ := ⟨hm0⟩
  haveI : NeZero (q * ⌈S ^ 20⌉₊ ^ (2 * g)) := ⟨h1⟩
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hc1 : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) ^ (2 * g) :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h0 => h1 (by simp [field_degree_cutoff, h0, zero_pow (show 2 * g ≠ 0 by have := hr.le_add_left_1; omega)])))
  have hm1 : (1 : ℝ) ≤ (⌈m⌉₊ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
  have h_loc_4927 : ((field_degree_cutoff q g S : ℕ) : ℝ) = q * (⌈S ^ 20⌉₊ : ℝ) ^ (2 * g) := by simp [field_degree_cutoff]
  have h_loc_14240 : ((auxiliary_dimension_bound_1 q g S m : ℕ) : ℝ) = (field_degree_cutoff q g S : ℝ) * ⌈m⌉₊ * ⌈m⌉₊ := by simp [auxiliary_dimension_bound_1]
  have h_loc_6485 : (q : ℝ) ≤ field_degree_cutoff q g S := by rw [h_loc_4927]; nlinarith
  have h_le_2058 : (field_degree_cutoff q g S : ℝ) ≤ auxiliary_dimension_bound_1 q g S m := by
    rw [h_loc_14240]; have : (0 : ℝ) ≤ field_degree_cutoff q g S := Nat.cast_nonneg _; nlinarith [mul_le_mul hm1 hm1 zero_le_one (by linarith)]
  have h_loc_21331 := hr.polynomial_condition_5 P₀ hP₀
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by rw [h_le_2598]; exact_mod_cast exists_normalized_moment_derivative
  have h_le_733 : Real.log (auxiliary_dimension_bound_1 q g S m) ≤ S := by
    have : 0 ≤ Real.log (auxiliary_dimension_bound_1 q g S m) := Real.log_nonneg (by linarith)
    nlinarith
  have h_loc_21928 : (Fintype.card w.D : ℝ) * Real.log (field_degree_cutoff q g S) ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h_le_2058) (by linarith)) h_loc_21331
  have h_loc_21846 : 4 * S ^ 20 ≤ S ^ 80 := by
    have : (4 : ℝ) ≤ S ^ 60 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_loc_2220 60)
    have h_le_6587 : 0 ≤ S ^ 20 := by positivity
    calc 4 * S ^ 20 ≤ S ^ 60 * S ^ 20 := mul_le_mul_of_nonneg_right this h_le_6587
      _ = S ^ 80 := by ring
  have h_loc_23314 : ContainsSpecialLinear_1 sc.ω S sc.n (field_degree_cutoff q g S) := fun P hP => le_trans (hr.exi_138 P hP) h_loc_6485
  have h_lt_137 : ∀ P ∈ sc.ω.S, 4 * ((P : ℕ) : ℝ) ^ sc.n * S ^ 20 ≤ auxiliary_dimension_bound_1 q g S m := by
    intro P hP
    have h_mem_1963 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have := hr.exi_138 P hP
    calc 4 * ((P : ℕ) : ℝ) ^ sc.n * S ^ 20 = ((P : ℕ) : ℝ) ^ sc.n * (4 * S ^ 20) := by ring
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * S ^ 80 := mul_le_mul_of_nonneg_left h_loc_21846 h_mem_1963
      _ ≤ q := this
      _ ≤ field_degree_cutoff q g S := h_loc_6485
      _ ≤ auxiliary_dimension_bound_1 q g S m := h_le_2058
  have h_loc_14930 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.mul_pos (Nat.mul_pos hN hn) hM)
  have h_loc_11061 : ((eventual_branched_fiber_bound N n M : ℝ≥0) : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h_le_2190 : 0 < eventual_branched_fiber_bound N n M := by
    have : (0 : ℝ) < (eventual_branched_fiber_bound N n M : ℝ) := by rw [h_loc_11061]; exact Real.rpow_pos_of_pos (by linarith) _
    exact_mod_cast this
  have h_le_3147 : eventual_branched_fiber_bound N n M ≤ 1 := by
    have : (eventual_branched_fiber_bound N n M : ℝ) ≤ 1 := by
      rw [h_loc_11061]; exact Real.rpow_le_one_of_one_le_of_nonpos h_loc_14930 (by norm_num)
    exact_mod_cast this
  have h_loc_24189 : (eventual_branched_fiber_bound N n M : ℝ)⁻¹ ≤ ((N * n * M : ℕ) : ℝ) := by
    rw [h_loc_11061, ← Real.rpow_neg (by linarith), neg_neg]
    calc ((N * n * M : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h_loc_14930 (by norm_num)
      _ = _ := Real.rpow_one _
  have hX : ((N * n * M * (commute_or_bounded_common_multiple n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * (2 ^ g * 2 ^ (g + 1)) ≤ S := by
    have e : ((N * n * M * (commute_or_bounded_common_multiple n + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) =
        ((N * n * M * (commute_or_bounded_common_multiple n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ g := by push_cast; ring
    have := hr.card
    rw [e] at this
    calc _ = ((N * n * M * (commute_or_bounded_common_multiple n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ g * 2 ^ (g + 1) := by ring
      _ ≤ S := this
  have hgg : (26 : ℝ) ≤ 2 ^ g * 2 ^ (g + 1) := by
    have a : (2 : ℝ) ^ 10 ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hr.le_add_left_1
    have b : (1 : ℝ) ≤ 2 ^ (g + 1) := one_le_pow₀ (by norm_num)
    calc (26 : ℝ) ≤ 2 ^ 10 * 1 := by norm_num
      _ ≤ 2 ^ g * 2 ^ (g + 1) := mul_le_mul a b (by norm_num) (by positivity)
  have h_loc_24386 : (0 : ℝ) ≤ ((N * n * M * (commute_or_bounded_common_multiple n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_le_1295 : ((N * n * M * (commute_or_bounded_common_multiple n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 26 ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left hgg h_loc_24386) hX
  have h_loc_9068 : ((N * n * M * (commute_or_bounded_common_multiple n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) ≤ S :=
    le_trans (le_mul_of_one_le_right h_loc_24386 (by norm_num)) h_le_1295
  have h_loc_662 : ((N * n * M : ℕ) : ℝ) ≤ ((N * n * M * (commute_or_bounded_common_multiple n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ (by positivity) |>.trans' (Nat.le_mul_of_pos_right _ (by omega))
  have h_loc_86 : ((Fintype.card w.D * (commute_or_bounded_common_multiple n * (commute_or_bounded_common_multiple n + 1) / 2 + (commute_or_bounded_common_multiple n + 1) * n) : ℕ) : ℝ) =
      (extension_degree_bound_in_two_parameters (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) := by rw [h_le_2598]; rfl
  have h_ne_zero_402 : (0 : ℝ) ≤ extension_degree_bound_in_two_parameters (Fintype.card (L ≃ₐ[ℚ] L)) n := Nat.cast_nonneg _
  have h_loc_15199 : (0 : ℝ) < (eventual_branched_fiber_bound N n M : ℝ) := h_le_2190
  have h2g : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
  have h_loc_14978 : (0 : ℝ) ≤ 3 * g / S := by positivity
  have h_loc_8214 := mul_nonneg h_ne_zero_402 (add_nonneg projection_factor_idempotent h_loc_20897)
  have h_le_261 : 0 ≤ degree_scale_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_loc_17020 S := by unfold degree_scale_bound; linarith
  have h_le_4183 : degree_scale_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_loc_17020 S ≤ 1 := by
    linarith [mul_nonneg (sub_nonneg.2 h2g) (add_nonneg h_le_261 h_loc_14978)]
  have h_le_4945 : 0 ≤ Real.log (2 * h * S ^ 5 / (eventual_branched_fiber_bound N n M : ℝ)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_loc_15199]
    have polynomial_field_data : (1 : ℝ) ≤ S ^ 5 := one_le_pow₀ (by linarith)
    have := mul_le_mul h_le_3732 polynomial_field_data zero_le_one (by linarith)
    have h_loc_1227 : (eventual_branched_fiber_bound N n M : ℝ) ≤ 1 := by exact_mod_cast h_le_3147
    linarith
  have hsq : (ν + 3 * ((extension_degree_bound_in_two_parameters (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) * (h_loc_17020 + 1 / S) + 1 / S + 1 / S) + 2) ^ 2 ≤
      (ν + 3 * degree_scale_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_loc_17020 S + 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by unfold degree_scale_bound; linarith) 2
  have h_loc_13939 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsq
    (div_nonneg log_height_linear_family.le h_loc_15199.le)) (le_refl (S ^ 5 * Real.log (2 * h * S ^ 5 / (eventual_branched_fiber_bound N n M : ℝ))))) h_le_7157
  have h_loc_20235 : 0 ≤ ultrafilter_element_weight w₀ ϖ * (h / (eventual_branched_fiber_bound N n M : ℝ) * (ν + 3 * degree_scale_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_loc_17020 S + 2) ^ 2 +
      S ^ 5 * Real.log (2 * h * S ^ 5 / (eventual_branched_fiber_bound N n M : ℝ))) :=
    mul_nonneg h_le_7157 (add_nonneg (mul_nonneg (div_nonneg log_height_linear_family.le h_loc_15199.le) (sq_nonneg _))
      (mul_nonneg (by positivity) h_le_4945))
  have h_le_3931 : 0 ≤ S ^ 31 := by positivity
  have h_le_2247 : 0 ≤ S ^ 40 := by positivity
  have h_le_1010 : 0 ≤ (g : ℝ) * S ^ 46 := by positivity
  have h_loc_13892 := h_lt_646
  unfold auxiliary_error_bound at h_loc_13892
  have hfe : (extension_degree_bound_in_two_parameters (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) * (h_loc_17020 + 1 / S) + 1 / S + 3 / S ≤ 1 := by
    have := h_le_4183; unfold degree_scale_bound at this
    have h3 : (3 : ℝ) / S = 1 / S + 1 / S + 1 / S := by ring
    linarith
  haveI : Nonempty w.D := Fintype.card_pos_iff.1 (by rw [h_le_2598]; exact exists_normalized_moment_derivative)
  have hQ := DiscreteScaleMeasures.moment_bound_at_large_rank (w := w.exists_derivation_over_algebraic_extension) (k := n) (r := commute_or_bounded_common_multiple n) (D := w.D) (q := auxiliary_dimension_bound_1 q g S m)
    hr.reg.1 hr.ST hr.polynomial_filtration_condition_holds hr.bound_proof_eq hN hM hn rfl f hr.exists_group_factorization (by rw [h_le_2598]; exact h_le_1295) h_le_733 h_lt_137 h_loc_11061
    sc' h_loc_10146 hn' hT' lie_bracket_eq_zero_of_ne hτ' matrix_submodule_condition_23 projection_factor_idempotent h_arg_10214 h_loc_16574 h_arg_10558 (by rw [h_loc_86]; linarith)
    (by rw [h_loc_86]; unfold degree_scale_bound at h_le_4183; linarith) h_loc_21504 eva_108
  have hF := DiscreteScaleMeasures.valuation_comparison_of_linear_forms w₀ hr.gen hr.conj hr.node w hr.host hr.reg (k := n) (r := commute_or_bounded_common_multiple n) f h η h_le_2190 h_le_3147
    (fun P hP => by rw [← h_loc_19548, ← extension_size_le]; exact hr.polynomial_compatibility_8 P hP)
    (by have := h_loc_9068; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast at this ⊢; linarith)
    hr.exists_group_factorization hr.hS hr.hG (q₁ := field_degree_cutoff q g S) (m := ⌈m⌉₊)
    (by rw [← extension_size_le]; exact hr.paired_bounds_eq.1.trans (Nat.le_ceil m)) (hr.paired_bounds_eq.2.trans (Nat.le_ceil m)) h_loc_23314
    (by have := h_loc_21331; rw [h_loc_14240] at this; exact_mod_cast this)
    (by rw [h_loc_86]; linarith [mul_nonneg h_ne_zero_402 (mul_nonneg h_loc_15199.le h_loc_16574), pow_nonneg hS0.le 30]) (by rw [h_loc_86]; linarith) hν
    (by rw [h_loc_86]; exact hfe) (by rw [h_loc_86, ← h_loc_19548]; exact le_trans (add_le_add (add_le_add le_rfl h_loc_13939) le_rfl) (le_trans (le_add_of_nonneg_right h_le_1010) h_loc_13892)) h_loc_16993 hQ τ
  rw [h_loc_86, ← h_loc_19548, show (extension_degree_bound_in_two_parameters (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) * (h_loc_17020 + 1 / S) + 1 / S + 3 / S =
      degree_scale_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_loc_17020 S by unfold degree_scale_bound; ring] at hF
  have hcard0 : (0 : ℝ) < (field_extension_bound_1 N n M g : ℝ) + extension_degree_bound_in_four_parameters N n M g := by
    have h0 : 0 < field_extension_bound_1 N n M g + extension_degree_bound_in_four_parameters N n M g := by
      have := Fintype.card_pos_iff.2 ⟨(extension_index_equiv N n M g) ((⟨⟨0, hN⟩, ⟨0, hn⟩, ⟨0, hM⟩⟩, 0), ⟨0, by positivity⟩)⟩
      simpa [Fintype.card_sum] using this
    exact_mod_cast h0
  unfold scaled_measure_bound
  intro X hX
  have hfin : ((Fintype.card (Fin (field_extension_bound_1 N n M g) ⊕ Fin (extension_degree_bound_in_four_parameters N n M g)) : ℕ) : ℝ) =
      field_extension_bound_1 N n M g + extension_degree_bound_in_four_parameters N n M g := by simp [Fintype.card_sum]
  rw [hfin, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.2 hcard0)]
  refine com_125.Field.Quantitative_1.FlatUltrafilterModel.WeightedFiberEstimate.mono (h := DiscreteScaleMeasures.differential_elimination_bound (k := n) (r := commute_or_bounded_common_multiple n) hr.reg hr.strict_bound hr.ST hr.polynomial_filtration_condition_holds hr.bound_proof_eq hN hM hn rfl hr.image_mem_span hr.card f hr.exists_group_factorization
    h_le_2190 h_le_3147 (h_loc_24189.trans (h_loc_662.trans h_loc_9068)) hr.exi_138
    (by have := h_loc_21928; rw [h_loc_4927] at this; exact_mod_cast this) h_le_261 he (by linarith)
    (le_trans (mul_le_mul_of_nonneg_left (by unfold auxiliary_error_bound; linarith) (by positivity)) h_le_1164) τ hF (extension_index_equiv N n M g) J
    (Real.sqrt_nonneg _) (fun P hP => ?_) X hX) (hR := le_rfl) (hB := ?_) (he := le_rfl)
  · rw [Real.sq_sqrt (by positivity), ← Equiv.sum_comp ((extension_index_equiv N n M g).prodCongr (Equiv.refl (L ≃ₐ[ℚ] L)))]
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, Equiv.symm_apply_apply]
    exact DiscreteScaleMeasures.prime_mesh_estimate (k := n) (r := commute_or_bounded_common_multiple n) f h_arg_2159 hβ₀ log_height_linear_family hlt_103 rfl hn (by positivity)
      (by exact_mod_cast hr.extension_eq) (P : ℕ) sc.n h_arg_4610 τ
      (fun y τ' => RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (ExtendedRiemannHypothesis_1.extend_galois_weights L (extension_degree_profile f g) (extended_index_family f g η x) τ ((extension_index_equiv N n M g) y) τ')) h η)
      (fun y hy => by simp only [finite_index_eq_inl y hy, ExtendedRiemannHypothesis_1.extend_galois_weights, ↓reduceIte]; unfold extension_degree_profile coordinate_weight_family; simp)
      (fun y τ' hy eva_108 => by simp [finite_index_eq_inl y hy, ExtendedRiemannHypothesis_1.extend_galois_weights, eva_108])
      (fun y τ' hy => by rw [discretized_slice_eq (η := η) f log_height_linear_family, hnx]; simp [finite_encoding_eq_inr y hy, ExtendedRiemannHypothesis_1.extend_galois_weights, extended_index_family])
  · unfold height_bound
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by unfold auxiliary_error_bound; linarith) (by positivity))
      h_loc_15199.le

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
