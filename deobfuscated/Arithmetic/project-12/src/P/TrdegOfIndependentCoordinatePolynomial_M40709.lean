import P.GradedOperatorExpansion_M88889
import P.SymmetricShearConjugation_M57971

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

namespace ValuedPolynomial
variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

theorem gauss_sup_eq_sup_of_cover (w : Valuation F Γ) (P : Polynomial K) (S : Finset ℕ) (hS : ∀ n ∉ S, P.coeff n = 0) :
    P.support.sup (fun n => w (ι (P.coeff n))) = S.sup (fun n => w (ι (P.coeff n))) := by
  apply le_antisymm
  · refine Finset.sup_le fun n hn => Finset.le_sup (f := fun n => w (ι (P.coeff n))) ?_
    by_contra h
    exact (Polynomial.mem_support_iff.1 hn) (hS n h)
  · refine Finset.sup_le fun n _ => ?_
    by_cases h : P.coeff n = 0
    · simp [h]
    · exact Finset.le_sup (f := fun n => w (ι (P.coeff n))) (Polynomial.mem_support_iff.2 h)

theorem parameter_value_eq_one {t : F} {w : Valuation F Γ} (hw : w ∈ ValuationIntegralityCriterion K t) : w t = 1 := by
  have := hw.2 Polynomial.X
  simpa using this

theorem integrality_criterion_subset_inv (t : F) : ValuationIntegralityCriterion K t ⊆ ValuationIntegralityCriterion K t⁻¹ := by
  intro w hw
  refine ⟨hw.1, fun P => ?_⟩
  have ht := parameter_value_eq_one hw
  have t0 : t ≠ 0 := by rintro rfl; simp at ht
  letI := invertibleOfNonzero (inv_ne_zero t0)
  have e := Polynomial.eval₂_reverse_mul_pow (algebraMap K F) t⁻¹ P
  rw [invOf_eq_inv, inv_inv] at e
  rw [Polynomial.aeval_def, ← e, map_mul, map_pow, map_inv₀, ht, inv_one, one_pow, mul_one,
    ← Polynomial.aeval_def, hw.2 P.reverse]
  have hd : ∀ n ∉ Finset.range (P.natDegree + 1), P.coeff n = 0 := fun n hn =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hn; omega)
  have hr : ∀ n ∉ Finset.range (P.natDegree + 1), P.reverse.coeff n = 0 := fun n hn => by
    simp at hn
    rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [gauss_sup_eq_sup_of_cover w _ _ hr, gauss_sup_eq_sup_of_cover w _ _ hd]
  apply le_antisymm
  · refine Finset.sup_le fun n hn => ?_
    have hn' : n ≤ P.natDegree := by simp at hn; omega
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le hn']
    exact Finset.le_sup (f := fun n => w (ι (P.coeff n))) (Finset.mem_range.2 (by omega))
  · refine Finset.sup_le fun n hn => ?_
    have hn' : n ≤ P.natDegree := by simp at hn; omega
    have : P.coeff n = P.reverse.coeff (P.natDegree - n) := by
      rw [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hn']
    rw [this]
    exact Finset.le_sup (f := fun n => w (ι (P.reverse.coeff n))) (Finset.mem_range.2 (by omega))

theorem analytic_span_criterion (t : F) : ValuationIntegralityCriterion K t⁻¹ = ValuationIntegralityCriterion K t :=
  Set.Subset.antisymm (by simpa using integrality_criterion_subset_inv (K := K) t⁻¹) (integrality_criterion_subset_inv t)

theorem polynomial_division_evaluation {t : F} {w : Valuation F Γ} (hw : w ∈ ValuationIntegralityCriterion K t) (g : F) (n : ℕ) : w (g / t ^ n) = w g := by
  rw [map_div₀, map_pow, parameter_value_eq_one hw, one_pow, div_one]

theorem trdeg_of_independent_coordinate_polynomials {t g' g : F} (n : ℕ) (e : g' = g / t ^ n) (r : ℝ) : Le K t⁻¹ g' r ↔ Le K t g r := by
  unfold Le
  rw [analytic_span_criterion]
  constructor <;> intro H w hw c hc
  · have := H w hw c hc
    rwa [e, polynomial_division_evaluation hw] at this
  · rw [e, polynomial_division_evaluation hw]
    exact H w hw c hc

theorem integral_presentation_inv_iff {t g' g : F} (n : ℕ) (e : g' = g / t ^ n) (r : ℝ) : IntegralLieBracketBasis K t⁻¹ g' r ↔ IntegralLieBracketBasis K t g r :=
  exists_congr fun r' => and_congr_right fun _ => trdeg_of_independent_coordinate_polynomials n e r'

theorem le_neg_iff {t g : F} {r : ℝ} : Le K t (-g) r ↔ Le K t g r := by
  unfold Le
  simp only [Valuation.map_neg]

def exists_combined_theta_data : Fin 4 → Fin 4 := ![2, 3, 0, 1]
theorem constant_coeff_invariant : exists_combined_theta_data 0 = 2 := rfl
theorem rat_cast_single_one : exists_combined_theta_data 1 = 3 := rfl
theorem theta_data_two : exists_combined_theta_data 2 = 0 := rfl
theorem theta_data_at_three : exists_combined_theta_data 3 = 1 := rfl
theorem theta_data_injective : ∀ i j : Fin 4, i ≠ j → exists_combined_theta_data i ≠ exists_combined_theta_data j := by decide

def constraint_submodule_1 (a : Fin 4 → F) : Fin 4 → F := fun k => a (exists_combined_theta_data k) / a 1

theorem minor_div_scalar (D : Derivation K F F) (b : Fin 4 → F) {s : F} (hs : s ≠ 0) (i j : Fin 4) :
    exi_101 D (fun k => b k / s) i j = exi_101 D b i j / s ^ 2 := by
  have hd : ∀ x, D (x / s) = (D x - x / s * D s) / s := fun x => by
    have e : D x = D (x / s * s) := by rw [div_mul_cancel₀ x hs]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e
    rw [eq_div_iff hs]
    linear_combination -e
  simp only [exi_101, hd]
  field_simp
  ring

section
variable [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem constraint_one_eq_inv (hs : ResidueDerivationData D a la) : constraint_submodule_1 a 1 = (a 1)⁻¹ := by
  simp only [constraint_submodule_1, rat_cast_single_one, hs.one, one_div]

theorem normalized_coordinate_apply_1 (i : Fin 4) : constraint_submodule_1 a i = a (exists_combined_theta_data i) / a 1 ^ 1 := by rw [pow_one]; rfl

theorem normalized_minor_eq_div (hs : ResidueDerivationData D a la) (i j : Fin 4) :
    exists_coordinate_slice_degree_lt_three D (constraint_submodule_1 a) (-la) i j = -exists_coordinate_slice_degree_lt_three D a la (exists_combined_theta_data i) (exists_combined_theta_data j) / a 1 ^ 2 := by
  simp only [exists_coordinate_slice_degree_lt_three]
  rw [show constraint_submodule_1 a = (fun k => a (exists_combined_theta_data k) / a 1) from rfl, minor_div_scalar D _ (hs.exists_local_modular_solution.ne 1)]
  show exi_101 D a (exists_combined_theta_data j) (exists_combined_theta_data i) / a 1 ^ 2 / ι (-la) = -(exi_101 D a (exists_combined_theta_data j) (exists_combined_theta_data i) / ι la) / a 1 ^ 2
  rw [map_neg, div_neg]
  ring

theorem residue_data_normalize (hs : ResidueDerivationData D a la) : ResidueDerivationData D (constraint_submodule_1 a) (-la) := by
  have a1 := hs.exists_local_modular_solution.ne 1
  have differential_control_of_integrality : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by simpa [hs.one] using hs.exists_local_modular_solution.eq
  have h_loc_9582 : ∀ x : F, (x / a 1) ^ 8 = x ^ 8 * (a 1 ^ 8)⁻¹ := fun x => by rw [div_pow, div_eq_mul_inv]
  refine ⟨hs.flow, hs.has_100, ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, neg_ne_zero.2 hs.ne, ?_, ?_⟩
  · simp only [constraint_submodule_1, constant_coeff_invariant, rat_cast_single_one, theta_data_two, theta_data_at_three, hs.one, h_loc_9582]
    linear_combination (-(a 1 ^ 8)⁻¹) * differential_control_of_integrality
  · intro i
    exact div_ne_zero (hs.exists_local_modular_solution.ne _) a1
  · intro h
    simp only [constraint_submodule_1, constant_coeff_invariant, rat_cast_single_one, hs.one, h_loc_9582] at h
    have h' := mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 8 a1)) h
    exact hs.exists_local_modular_solution.off.1 (by linear_combination differential_control_of_integrality + h')
  · intro h
    simp only [constraint_submodule_1, constant_coeff_invariant, theta_data_two, h_loc_9582] at h
    exact hs.exists_local_modular_solution.off.2.1 (mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 8 a1)) h).symm
  · intro h
    simp only [constraint_submodule_1, constant_coeff_invariant, theta_data_at_three, h_loc_9582, ← add_mul] at h
    have h' := (mul_eq_zero.1 h).resolve_right (inv_ne_zero (pow_ne_zero 8 a1))
    apply hs.exists_local_modular_solution.off.2.2
    rw [hs.one]
    linear_combination differential_control_of_integrality + h'
  · intro i j hij
    rw [show constraint_submodule_1 a = (fun k => a (exists_combined_theta_data k) / a 1) from rfl, minor_div_scalar D _ a1]
    exact div_ne_zero (hs.exists_local_modular_solution.mat_109 _ _ (theta_data_injective i j hij)) (pow_ne_zero 2 a1)
  · intro u hu i j hij
    have hm : ∀ k, u (constraint_submodule_1 a k) = u (a (exists_combined_theta_data k)) * (u (a 1))⁻¹ := fun k => by
      rw [show constraint_submodule_1 a k = a (exists_combined_theta_data k) / a 1 from rfl, map_div₀, div_eq_mul_inv]
    have H := hs.exists_residue_vector_of_nonzero u hu (exists_combined_theta_data i) (exists_combined_theta_data j) (theta_data_injective i j hij)
    unfold PolyValuations.n746359 at H ⊢
    simp only [hm]
    refine le_antisymm (max_le (Finset.le_sup (f := fun k => u (a (exists_combined_theta_data k)) * (u (a 1))⁻¹) (Finset.mem_univ i))
      (Finset.le_sup (f := fun k => u (a (exists_combined_theta_data k)) * (u (a 1))⁻¹) (Finset.mem_univ j))) (Finset.sup_le fun k _ => ?_)
    have hk : u (a (exists_combined_theta_data k)) ≤ max (u (a (exists_combined_theta_data i))) (u (a (exists_combined_theta_data j))) :=
      (Finset.le_sup (f := fun k => u (a k)) (Finset.mem_univ (exists_combined_theta_data k))).trans_eq H.symm
    rcases le_max_iff.1 hk with h | h
    · exact le_max_of_le_left (mul_le_mul_left h _)
    · exact le_max_of_le_right (mul_le_mul_left h _)
  · simp only [constraint_submodule_1, theta_data_at_three]
    exact div_self a1
  · intro i j
    rw [constraint_one_eq_inv hs]
    refine ⟨(trdeg_of_independent_coordinate_polynomials 1 (normalized_coordinate_apply_1 i) 1).2 (hs.le (exists_combined_theta_data i) (exists_combined_theta_data j)).1, ?_⟩
    rw [trdeg_of_independent_coordinate_polynomials 2 (normalized_minor_eq_div hs i j) 1, le_neg_iff]
    exact (hs.le _ _).2
  · rw [constraint_one_eq_inv hs, integral_presentation_inv_iff 2 (g := exists_coordinate_slice_degree_lt_three D a la 0 2 - a 0 * a 2) ?_ 1]
    · exact hs.speed
    · rw [normalized_minor_eq_div hs]
      simp only [constraint_submodule_1, constant_coeff_invariant, theta_data_two, exists_coordinate_slice_degree_lt_three, exi_101]
      ring

theorem transcendental_coordinate_one (hs : ResidueDerivationData D a la) : Transcendental K (a 1) := by
  intro h
  obtain ⟨c, hc⟩ := hs.has_100.2 _ h
  apply hs.exists_local_modular_solution.mat_109 1 3 (by decide)
  simp [exi_101, hs.one, ← hc]

theorem arithmetic_scale_of_residue_derivation (hSp : transcendental_curve_parameter_spec) (h_integrable_60 : interval_quotient_of_residue_derivation_data) (h2 : ‖(2 : K)‖ = 1 / 2) (hwi : AdmissibleScale D) (hs : ResidueDerivationData D a la) :
    ArithmeticScaleConditions D a la :=
  ⟨hs, hSp K F D a la h2 hs.has_100 (transcendental_coordinate_one hs), h_integrable_60 K F D a la h2 hwi hs⟩

theorem term_sum_normalized (hs : ResidueDerivationData D a la) : is_term_sum (constraint_submodule_1 a) = valuation_parameter_2 a / a 1 ^ 1 := by
  have a1 := hs.exists_local_modular_solution.ne 1
  simp only [is_term_sum, valuation_parameter_2, constraint_submodule_1, theta_data_two]
  field_simp <;> ring

theorem valuation_parameter_normalized (hs : ResidueDerivationData D a la) : valuation_parameter_2 (constraint_submodule_1 a) = is_term_sum a / a 1 ^ 1 := by
  simp only [is_term_sum, valuation_parameter_2, constraint_submodule_1, constant_coeff_invariant, rat_cast_single_one, hs.one]
  ring

theorem wronskian_bounds_normalize_iff (hs : ResidueDerivationData D a la) : Wro_100 K (constraint_submodule_1 a) ↔ Wro_100 K a := by
  unfold Wro_100
  rw [constraint_one_eq_inv hs, trdeg_of_independent_coordinate_polynomials 1 (term_sum_normalized hs), trdeg_of_independent_coordinate_polynomials 1 (valuation_parameter_normalized hs)]
  exact and_comm

theorem elimination_data_normalize_iff (hs : ResidueDerivationData D a la) : PolynomialEliminationData K (constraint_submodule_1 a) ↔ PolynomialEliminationData K a := by
  unfold PolynomialEliminationData
  rw [constraint_one_eq_inv hs, integral_presentation_inv_iff 1 (term_sum_normalized hs), integral_presentation_inv_iff 1 (valuation_parameter_normalized hs)]
  exact and_comm

theorem theta_embedding_normalize_iff (hs : ResidueDerivationData D a la) (v : K) : ThetaRelationEmbedding K (constraint_submodule_1 a) v ↔ ThetaRelationEmbedding K a v := by
  have a1 := hs.exists_local_modular_solution.ne 1
  have e1 : is_term_sum (constraint_submodule_1 a) - ι v * (1 + (a 1)⁻¹) = (valuation_parameter_2 a - ι v * (1 + a 1)) / a 1 ^ 1 := by
    simp only [is_term_sum, valuation_parameter_2, constraint_submodule_1, theta_data_two]
    field_simp <;> ring
  have e2 : valuation_parameter_2 (constraint_submodule_1 a) - ι v * (1 + (a 1)⁻¹) = (is_term_sum a - ι v * (1 + a 1)) / a 1 ^ 1 := by
    simp only [is_term_sum, valuation_parameter_2, constraint_submodule_1, constant_coeff_invariant, rat_cast_single_one, hs.one]
    field_simp <;> ring
  unfold ThetaRelationEmbedding
  rw [constraint_one_eq_inv hs, integral_presentation_inv_iff 1 e1, integral_presentation_inv_iff 1 e2]
  exact and_comm

theorem coordinate_system_normalize_iff (hs : ResidueDerivationData D a la) : DifferentialCoordinateSystem K (constraint_submodule_1 a) ↔ DifferentialCoordinateSystem K a := by
  unfold DifferentialCoordinateSystem
  simp only [theta_embedding_normalize_iff hs]

theorem admissible_support_of_normalize (hs : ResidueDerivationData D a la) {r : ℝ} (h : admissible_support_index K (constraint_submodule_1 a 1) (constraint_submodule_1 a 0) (constraint_submodule_1 a 1) (constraint_submodule_1 a 2) r) :
    admissible_support_index K (a 1) (a 2) 1 (a 0 * a 1) r := by
  have a1 := hs.exists_local_modular_solution.ne 1
  obtain ⟨k, c, hk, hc, h⟩ := h
  refine ⟨k, c, hk, hc, ?_⟩
  rw [constraint_one_eq_inv hs] at h
  refine (trdeg_of_independent_coordinate_polynomials 2 ?_ r).1 h
  simp only [constraint_submodule_1, constant_coeff_invariant, theta_data_two]
  field_simp <;> ring

theorem not_wronskian_bounds_of_coordinates (h2 : ‖(2 : K)‖ = 1 / 2) (hR : ArithmeticScaleConditions D a la) : DifferentialCoordinateSystem K a → ¬ Wro_100 K a := by
  rintro ⟨v, wed_100, -, ⟨r', hr', hle⟩, -⟩ ⟨hd, -⟩
  haveI := hR.etale_solution_iff
  obtain ⟨Φ, -⟩ := hR.valuation_comparison_of_linear_forms ∅ Set.finite_empty
  have hw := Φ.pow_dvd_of_mem_sup_span Φ.root
  have hl : arithmetic_function_family_of_intertwining (1 / 4) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  obtain ⟨c, hc1, nor_101⟩ := cubic_ne_zero_on_polydisc h2 (max_lt (hr'.trans_eq wed_100) hl)
  have e1 := hle _ hw c ((le_max_left _ _).trans hc1)
  have e2 := hd _ hw c ((le_max_right _ _).trans hc1)
  have h1 : (Φ.S Φ.root).wei_121 (ι (1 : K)) = 1 := by simp
  have exists_bounded_analytic_order : (Φ.S Φ.root).wei_121 (ι c) < 1 := by
    refine lt_of_not_ge fun h => ?_
    have := (hw.1 1 c).1 (by rw [h1]; exact h)
    rw [norm_one] at this
    linarith
  have stable_under_fiber_extension : (Φ.S Φ.root).wei_121 (ι v) = 1 := by
    rw [← h1]
    exact le_antisymm ((hw.1 v 1).2 (by rw [wed_100, norm_one])) ((hw.1 1 v).2 (by rw [wed_100, norm_one]))
  have wl : 1 ≤ (Φ.S Φ.root).wei_121 (1 + a 1) := by
    have := Φ.nonproportional_of_distinct_unit_residues Φ.root (-1)
    rwa [map_neg, map_one, sub_neg_eq_add, add_comm] at this
  have := Valuation.map_sub_le _ e2 e1
  rw [sub_sub_cancel, map_mul, stable_under_fiber_extension, one_mul] at this
  exact absurd (wl.trans this) (not_le.2 exists_bounded_analytic_order)
end

theorem prime_specialization_of_uniformizer [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] {D : Derivation K F F} {a : Fin 4 → F} {la : K}
    (hSp : transcendental_curve_parameter_spec) (h_integrable_60 : interval_quotient_of_residue_derivation_data) (h_ne_79 : One) (polynomial_degree_bound_of_dimension_and_order : LieFactorIsomorphism) (h_loc_10113 : triple_place_condition)
    (h_loc_4524 : GradedOperatorExpansion) (h_loc_3778 : polynomial_jet_compatibility) (h_loc_8631 : ArithmeticLevelConditions) (h2 : ‖(2 : K)‖ = 1 / 2) (hwi : AdmissibleScale D)
    (hs : ResidueDerivationData D a la) (hg : DifferentialCoordinateSystem K a ∨ PolynomialEliminationData K a ∧ uniform_number_field_property_2 K a) : field_tower_principle_1 (valuation_monomial_lt_comparison a) := by
  have hR := arithmetic_scale_of_residue_derivation hSp h_integrable_60 h2 hwi hs
  have h_le_8075 := arithmetic_scale_of_residue_derivation hSp h_integrable_60 h2 hwi (residue_data_normalize hs)
  have hnd : ¬ Wro_100 K a := by
    rcases hg with g | ⟨-, f⟩
    · exact not_wronskian_bounds_of_coordinates h2 hR g
    · exact h_loc_10113 K F D a la h2 hR f
  have hgd : DifferentialCoordinateSystem K a ∨ PolynomialEliminationData K a := hg.imp id And.left
  have hF := h_ne_79 K F D a la h2 hR hgd hnd
  obtain ⟨hC, hQ⟩ := polynomial_degree_bound_of_dimension_and_order K F D a la h2 hR hF
  have h_monic_9 := h_ne_79 K F D (constraint_submodule_1 a) (-la) h2 h_le_8075 (by rwa [coordinate_system_normalize_iff hs, elimination_data_normalize_iff hs]) (by rwa [wronskian_bounds_normalize_iff hs])
  obtain ⟨-, h_monic_31⟩ := polynomial_degree_bound_of_dimension_and_order K F D (constraint_submodule_1 a) (-la) h2 h_le_8075 h_monic_9
  have hN : SquareCornerBounds K a (arithmetic_function_family_of_intertwining (1 / 2)) := ⟨hQ, admissible_support_of_normalize hs h_monic_31⟩
  obtain ⟨r, hr, log_size_le⟩ := h_loc_4524 K F D a la h2 hR hC hN
  exact h_loc_8631 K F D a la h2 hR hC (h_loc_3778 K F D a la h2 hR hC r hr log_size_le)

theorem field_tower_principle_transport {R : Type} [Field R] {u v : Fin 4 → R} (τ : Equiv.Perm (Fin 4)) (μ : R) (hμ : μ ≠ 0)
    (h : ∀ k, u k = μ ^ 8 * v (τ k)) : field_tower_principle_1 u → field_tower_principle_1 v := by
  rintro ⟨σ, α, A, B, C, E, hα, h0, h1, h2, h3, e1, e2⟩
  have number_field_eq : μ ^ 8 ≠ 0 := pow_ne_zero 8 hμ
  refine ⟨σ.trans τ, α, A / μ, B / μ, C / μ, E / μ, hα, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, h0, h, Equiv.trans_apply, mul_div_cancel_left₀ _ number_field_eq]
  · rw [div_pow, h1, h, Equiv.trans_apply, mul_div_cancel_left₀ _ number_field_eq]
  · rw [div_pow, h2, h, Equiv.trans_apply, neg_div, mul_div_cancel_left₀ _ number_field_eq]
  · rw [div_pow, h3, h, Equiv.trans_apply, neg_div, mul_div_cancel_left₀ _ number_field_eq]
  · calc (A / μ) ^ 2 + (B / μ) ^ 2 = (A ^ 2 + B ^ 2) / μ ^ 2 := by ring
      _ = α * (C / μ) * (E / μ) := by rw [e1]; ring
  · calc (C / μ) ^ 2 + (E / μ) ^ 2 = (C ^ 2 + E ^ 2) / μ ^ 2 := by ring
      _ = α * (A / μ) * (B / μ) := by rw [e2]; ring

theorem adjoin_generator_comparison {D : Derivation K F F} {ζ : K} (hζ : ζ ^ 8 = -1) {a : Fin 4 → F} (hs : ExtValProp.Com_101 D a) (i : Fin 3) :
    field_tower_principle_1 (valuation_monomial_lt_comparison fun j => ExtValProp.pro_100 (ι ζ) i a j / ExtValProp.pro_100 (ι ζ) i a 3) → field_tower_principle_1 (valuation_monomial_lt_comparison a) := by
  have h_loc_17138 : (ι ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have z0 : ι ζ ≠ 0 := by
    intro h
    rw [h] at h_loc_17138
    norm_num at h_loc_17138
  have a0 := hs.ne
  have a1 := hs.ne 1
  have a3 := hs.ne 3
  fin_cases i
  · refine field_tower_principle_transport 1 (a 3)⁻¹ (inv_ne_zero a3) fun k => ?_
    fin_cases k <;> simp [valuation_monomial_lt_comparison, ExtValProp.pro_100, a3] <;> field_simp
  · refine field_tower_principle_transport (Equiv.swap 1 2) (a 3)⁻¹ (inv_ne_zero a3) fun k => ?_
    fin_cases k <;> simp [valuation_monomial_lt_comparison, ExtValProp.pro_100, a3, Equiv.swap_apply_of_ne_of_ne] <;> field_simp
  · refine field_tower_principle_transport (Equiv.swap 1 3) (ι ζ / a 1) (div_ne_zero z0 a1) fun k => ?_
    fin_cases k <;> simp [valuation_monomial_lt_comparison, ExtValProp.pro_100, a1, z0, div_pow, mul_pow, h_loc_17138, Equiv.swap_apply_of_ne_of_ne] <;>
      field_simp <;> ring
end ValuedPolynomial

theorem finite_norm_inequality : level_seven_condition := by
  intro hSp h_integrable_60 hSt h_ne_79 polynomial_degree_bound_of_dimension_and_order h_loc_10113 h_loc_4524 h_loc_3778 h_loc_8631 K F _ _ _ _ _ _ D a _ h2 hfl hcu hwi hme_100
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by norm_num : 0 < 8)
  obtain ⟨i, la, h⟩ := hSt K F D a ζ h2 hζ hfl hcu hwi hme_100
  dsimp only at h
  exact ValuedPolynomial.adjoin_generator_comparison hζ hme_100 i (ValuedPolynomial.prime_specialization_of_uniformizer hSp h_integrable_60 h_ne_79 polynomial_degree_bound_of_dimension_and_order h_loc_10113 h_loc_4524 h_loc_3778 h_loc_8631 h2 hwi h.1 h.2)

end w_arith.ValueGroupArithmetic
