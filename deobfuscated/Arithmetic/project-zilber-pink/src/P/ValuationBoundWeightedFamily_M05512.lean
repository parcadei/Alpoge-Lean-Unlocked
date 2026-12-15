import P.ComplexMatrixReductionConsequences_M04322
import P.PolynomialExpressionBoundMapOfMonomial_M36237
import P.EventuallyConstantAdjoinOfUltralimit_M59104
import P.WeightedIrreducibilityBounds_M28334
import P.StableUnderFiberExtension_M64580

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.K
open Matrix Complex SiegelGeometry
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le exists_combined_theta_data weighted_product_bound not_mem_of_residue_relations finite_witness_condition)
open is_admissible_matrix.complex_span_of_rational_vectors (eigenvalue_valuation_eq_of_integral_left_mul sum_sq_norm_inner_matrix_mul_vec_eq Pad_200)
open SiegelGeometry.scalar_extension_condition_1 (Int_100)
variable {g r M : ℕ}

theorem pointed_differential_measure_property : PointedDifferentialAlgebra.polynomial_measure_condition_25 := by
  rintro ⟨-, -, -, -, -, ⟨-, -, -, good, combine_algebra_blocks, gc⟩, -, lift_compatibility_of_intertwining, -⟩ g
  obtain ⟨M₀, p, h⟩ := good g
  refine ⟨M₀, p, fun M hM matrix_directional_derivative r T k σ ⟨hT, _, hz, hk⟩ hσ => ?_⟩
  obtain ⟨c, 𝒯, G⟩ := h M hM matrix_directional_derivative
  have B := combine_algebra_blocks g r M c 𝒯 G
  obtain ⟨T₁, u, m, -, -, s, s0, hs⟩ := gc g r M hM G.exists_independent_descent σ (by
    rw [SiegelGeometry.CompatibleRealComplexCoordinates.double_pair_locus_eq_fourth_power, map_pow]; exact congrArg (· ^ 4) (hσ _ hz)) T hT
  obtain ⟨c₀, n0⟩ := (B.off T hT).2 none
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, e⟩ := B.sep T₁ m.tgt T hT ⟨_, div_ne_zero n0 (mul_ne_zero s0 n1), funext fun c => by
    have := hσ _ (hk c (none, c₀))
    rw [map_div₀, div_eq_div_iff n1 n0] at this
    rw [hs, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : GermExpressionBound (g + r), laurent_series_compatible ε ∧ congruent_at_prime (2 * M) (algebraic_descent_of_valuation_tests ε.1) 1 ∧ arithmeticAction_1 γ.1 T₁ = arithmeticAction_1 ε.1 T₁ := by
    obtain a | ⟨rfl, a⟩ := (B.symplectic_phase_eq γ hγ).1
    · exact ⟨γ, ((B.mem γ).1 hγ).1, a, rfl⟩
    · exact ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, fun j => j.elim0, CompatibleRealComplexCoordinates.neg_congruent_one_of_congruent_neg_one a, (CompatibleRealComplexCoordinates.arithmetic_action_neg_1 _ _).symm⟩
  have dot_product_singleton_words : ConjugateLiftConditions σ T (arithmeticAction_1 ε.1 T₁) fun N => ε.1 * u N := ((lift_compatibility_of_intertwining g r).1 _ _ _ _ m).2.1 _ _ _
    ((lift_compatibility_of_intertwining g r).2 ε e0 (scaled_corrections_mem_valuation_subring.congruent_of_dvd (G.field_tower_polynomial_criterion.2.1.mul_left 2) e1) T₁ m.tgt)
  exact ⟨_, (e.trans e2).symm ▸ dot_product_singleton_words⟩

theorem translated_idempotent_bound (evr_100 : vector_submodule_of_matrix) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) {N : ℕ} (hN : 0 < N) (x : power_series_order_ideal g → ℤ) (m : Fin r → ℤ) :
    eigenvalue_valuation_eq_of_integral_left_mul T (MatrixSubmoduleGeometry.exists_fraction_of_adjoin_eq N x) m = exists_bounded_rational_witness T fun i => ((det_rename_update_eq_update_row x + up (-(N : ℤ) • m) : IntegralLieBracketBasis (g + r)) i : ℚ) / N := by
  have is_compatible_lie_extension : (N : ℚ) ≠ 0 := by positivity
  have := ((evr_100 g r).1 T hT).1 (fun i => x i / N) 0 fun l => m l
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Pi.zero_apply, Rat.cast_zero] at this
  rw [show (fun _ : Fin r => (0 : ℂ)) = 0 from rfl, add_zero] at this
  refine this.symm.trans (congrArg (exists_bounded_rational_witness T) (ext_of_block_eq (fun i => by simp [spe_100, up]) (fun i => by simp [spe_100, up])
    (fun i => by simp [spe_100, up]) fun i => ?_))
  simp [spe_100, up]; field_simp

theorem rational_coordinates_scale_cancel {q : ℕ} (hq : 0 < q) (N : ℕ) (T : WittCoordinateLift (g + r)) (a : IntegralLieBracketBasis (g + r)) :
    (exists_bounded_rational_witness T fun i => (a i : ℚ) / N) = exists_bounded_rational_witness T fun i => (((q : ℤ) • a : IntegralLieBracketBasis (g + r)) i : ℚ) / (q * N : ℕ) := by
  have : (q : ℚ) ≠ 0 := by positivity
  congr 1; funext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [mul_div_mul_left _ _ this]

theorem exists_admissible_polynomial_bounds (h4 : 4 ∣ M) (hM : 0 < M) (c₀ : FiniteRelationWitnesses g M) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r)
    (n0 : is_admissible_matrix.co M T (none, c₀) ≠ 0) (o : analytic_index_space r) (m : IntegralLieBracketBasis g) : ∃ c : FiniteRelationWitnesses g M, SiegelGeometry.weighted_degree_sequence_condition.PolynomialListBounds m c ∧ is_admissible_matrix.co M T (o, c) ≠ 0 := by
  obtain ⟨q, hq⟩ := h4
  have S := even_theta_relations_double CompatibleRealComplexCoordinates.ultralimit_number_field_valuation_condition (Nat.mul_pos hM one_pos) c₀ hT n0
  obtain ⟨e, he⟩ := S.nz ((-(4 * (M * (1 : ℕ))) : ℤ) • up (stable_under_fiber_extension o) + (M : ℤ) • det_rename_update_eq_update_row m)
  have : ∀ i, ∃ (c : Fin 4) (k : ℤ), m i + 2 * e i = (c : ℕ) + 4 * k := fun i =>
    ⟨⟨((m i + 2 * e i) % 4).toNat, by omega⟩, (m i + 2 * e i) / 4, by simp only; omega⟩
  choose c k h using this
  have hq' : (M : ℤ) = 4 * q := by exact_mod_cast hq
  let c' : FiniteRelationWitnesses g M := fun i => ⟨q * c i, (Nat.mul_lt_mul_of_pos_left (Fin.is_lt _) (by omega)).trans_eq (by omega)⟩
  have hc : ∀ i, ((c' i : ℕ) : ℤ) = q * (c i : ℕ) := fun i => Nat.cast_mul _ _
  refine ⟨c', fun i => ⟨e i - 2 * k i, by rw [hc, hq']; linear_combination (-4 * q : ℤ) * h i⟩, fun z => he ?_⟩
  have := S.eve_101 ((-(4 * (M * (1 : ℕ))) : ℤ) • up (stable_under_fiber_extension o) + (4 * (1 : ℕ) : ℤ) • det_rename_update_eq_update_row fun i => ((c' i : ℕ) : ℤ)) k
  rw [weighted_presentation_cancel hM one_pos, F.exists_intermediate_field_with_indep_generators, z, zero_div, mul_zero] at this
  refine Eq.trans (congrArg _ ?_) this
  simp only [add_assoc, ← extend_zsmul, ← update_add_span_eq_add_multiple]
  congr 2; funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc]; push_cast
  rw [hq']; linear_combination (4 * q : ℤ) * h i

theorem exists_polynomial_inverse_family (h4 : 4 ∣ M) (hM : 0 < M) (c₀ : FiniteRelationWitnesses g M) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r)
    (n0 : is_admissible_matrix.co M T (none, c₀) ≠ 0) : ∃ U, admissible_matrix_set_condition U ∧ ∀ c ∈ U, is_admissible_matrix.co M T c ≠ 0 := by
  classical
  choose f f1 f2 using fun e => exists_admissible_polynomial_bounds h4 hM c₀ hT n0 none (weighted_product_bound e)
  refine ⟨Finset.univ.filter fun c => is_admissible_matrix.co M T c ≠ 0, ⟨⟨Finset.univ.image f, ⟨?_, fun a => ?_⟩, fun c hc => ?_⟩,
    fun o => (exists_admissible_polynomial_bounds h4 hM c₀ hT n0 o 0).imp fun c h => by simpa using h.2⟩, fun c hc => (Finset.mem_filter.1 hc).2⟩
  · rw [Finset.card_image_of_injective _ fun e e' h => funext fun i => Fin.ext ?_]
    · simp [pow_add, ← mul_pow]
    · obtain ⟨k, hk⟩ := f1 e i
      obtain ⟨k', hk'⟩ := f1 e' i
      rw [h] at hk
      have : weighted_product_bound e i - weighted_product_bound e' i = 2 * (k' - k) := mul_left_cancel₀ (Nat.cast_ne_zero.2 hM.ne' : (M : ℤ) ≠ 0)
        (by linear_combination hk' - hk)
      have a := (e i).2
      have b := (e' i).2
      simp only [weighted_product_bound] at this
      omega
  · refine ⟨_, Finset.mem_image_of_mem f (Finset.mem_univ fun i => ⟨(a i % 2).toNat, by omega⟩), fun i => ?_⟩
    obtain ⟨k, hk⟩ := f1 (fun i => ⟨(a i % 2).toNat, by omega⟩) i
    have : weighted_product_bound (fun i => (⟨(a i % 2).toNat, by omega⟩ : Fin 2)) i = a i - 2 * (a i / 2) := by simp only [weighted_product_bound]; omega
    exact ⟨k - a i / 2, by rw [this] at hk; linear_combination hk⟩
  · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hc
    simpa using f2 e

theorem double_sum_le_of_fibre_bound {Γ ι : Type} [LinearOrderedCommGroupWithZero Γ] {ν : ℂ →*₀ Γ} {t γ : Γ} (h : Pad_200 ν t) (s : Finset ι)
    {f : ι → ℂ} (hf : ∀ i, ν (f i) ≤ γ) : ν (∑ i ∈ s, f i) ≤ t ^ s.card * γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact (h.2 _ _).trans (mul_le_mul' le_rfl (max_le ((hf i).trans (le_mul_of_one_le_left' (one_le_pow₀ h.1))) ih))

theorem rational_span_analytic_continuation : complex_span_of_rational_vectors.analytic_continuity_of_extension_comparison := by
  rintro ⟨-, -, -, -, -, ⟨-, evr_100, -⟩, -⟩ tr - g
  obtain ⟨e, gb⟩ := exists_uniform_coefficient_exponent CompatibleRealComplexCoordinates.ultralimit_number_field_valuation_condition tr
  refine ⟨(Fintype.card (power_series_order_ideal g → Fin 2) + (g + 1)) * e, fun r M h4 hM T hT c₀ n0 N n x m hN hm Γ _ ν t hp => ?_⟩
  rw [← (((evr_100 g r).1 T hT).2.2.2 M (none, c₀)).2] at n0 ⊢
  obtain ⟨p, hR⟩ := @Finite.exists_max _ _ _ ⟨(0, (none, c₀), (none, c₀))⟩ _
    fun p : Fin 2 × is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M => ν (![1, 1 / 2] p.1 * definable_coordinate_bounds (is_admissible_matrix.co M T) p.2)
  obtain ⟨R, projection_relations_vanish⟩ : ∃ R, R = ν (![1, 1 / 2] p.1 * definable_coordinate_bounds (is_admissible_matrix.co M T) p.2) := ⟨_, rfl⟩
  rw [← projection_relations_vanish] at hR
  have tendsto_inv_pow_at_top_zero : ∀ a b, ν (is_admissible_matrix.co M T a / is_admissible_matrix.co M T b) ≤ R := fun a b => (congrArg ν (one_mul _).symm).trans_le (hR (0, a, b))
  have r1 : 1 ≤ R := by have := tendsto_inv_pow_at_top_zero (none, c₀) (none, c₀); rwa [div_self n0, map_one] at this
  have r2 : ν (1 / 2) ≤ R := (congrArg ν (by simp [definable_coordinate_bounds, n0])).trans_le (hR (1, (none, c₀), (none, c₀)))
  have analytic_at_of_local_condition : 0 < M * N := Nat.mul_pos hM hN
  have := (gb g r M c₀ h4 hM T hT n0 N hN Γ ν ⊤ (R ^ g * t ^ Fintype.card (power_series_order_ideal g → Fin 2)) R
    (one_le_mul (one_le_pow₀ r1) (one_le_pow₀ hp.1)) r1 (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * N) ^ 2) (by positivity)).1 (by
      rw [← map_pow, matrix_mul_cancel_of_mul_eq_one analytic_at_of_local_condition, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ν (f i)
      refine ⟨i, ?_⟩
      rw [show x = (1 / 2) ^ g * ∑ i, f i by rw [← e, ← mul_assoc, ← mul_pow]; simp, map_mul, map_pow, mul_assoc]
      exact mul_le_mul' (pow_le_pow_left' r2 g) (double_sum_le_of_fibre_bound hp _ hi)) (fun a => by
      obtain ⟨m, hm⟩ := (even_theta_relations_double CompatibleRealComplexCoordinates.ultralimit_number_field_valuation_condition analytic_at_of_local_condition c₀ hT n0).nz a
      exact ⟨(2 : ℤ) • m, (map_ne_zero ν).2 (by rwa [extend_zsmul, ← mul_smul, mul_comm _ (2 : ℤ)])⟩) (fun c => tendsto_inv_pow_at_top_zero _ _)
    ((exists_polynomial_inverse_family h4 hM c₀ hT n0).imp fun U h => ⟨h.1, fun c hc => le_of_eq_of_le (by
      rw [← map_mul, F.exists_intermediate_field_with_indep_generators, div_mul_div_cancel₀ (h.2 c hc), div_self n0, map_one]) (mul_le_mul' (tendsto_inv_pow_at_top_zero (none, c₀) c) le_rfl)⟩)
    ((M : ℤ) • ((4 : ℕ) : ℤ) • (det_rename_update_eq_update_row x + up (-(N : ℤ) • m))) n (sum_abs_zsmul_le M (by
      simp only [Pi.smul_apply, Pi.add_apply, updated_row_right_entry_eq_zero, up, Sum.elim_inr, Fin.addCases_right, zero_add, smul_eq_mul, abs_mul,
        abs_neg, Nat.abs_cast, ← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)) (by norm_num)))).1
  rw [lattice_span_scale_cancel hM, CompatibleRealComplexCoordinates.normalized_witness_coordinate_formula, ← rational_coordinates_scale_cancel four_pos, ← translated_idempotent_bound evr_100 hT hN, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul,
    ← pow_mul, mul_comm] at this
  refine Finset.sup_le fun i _ => ?_
  rw [Subsingleton.elim i 0, mul_assoc]
  refine this.trans (mul_le_mul' (pow_le_pow_right₀ hp.1 (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    ((pow_le_pow_right₀ r1 (Nat.mul_le_mul_right _ (Nat.le_add_left _ (Fintype.card (power_series_order_ideal g → Fin 2))))).trans ?_))
  rw [projection_relations_vanish, ← map_pow]
  exact Finset.le_sup (f := fun p : Fin 2 × is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M => ν ((![1, 1 / 2] p.1 * definable_coordinate_bounds (is_admissible_matrix.co M T) p.2) ^ _))
    (Finset.mem_univ p)

open Classical in
def valuation_bound_weighted_family {K : ℕ} (d : power_series_order_ideal (g + r) × power_series_order_ideal (g + r) → Fin K) (a : IntegralLieBracketBasis (g + r)) : IntegralLieBracketBasis (g + r) := fun i =>
  if ∃ j, i = .inr (Fin.natAdd g j) then a i else ((Matrix.of fun i j => ((d (i, j)).1 : ℤ)) *ᵥ a) i

theorem exists_residue_encoding {K : ℕ} (K0 : 0 < K) {A : upper_half_plane_relation (g + r) ℤ}
    (row : ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) :
    ∃ d : power_series_order_ideal (g + r) × power_series_order_ideal (g + r) → Fin K, ∀ a, (∀ i, (K : ℤ) ∣ (A *ᵥ a) i - valuation_bound_weighted_family d a i) ∧ CompatibleRealComplexCoordinates.exists_bounded_conjugate_cocharacter (A *ᵥ a) = CompatibleRealComplexCoordinates.exists_bounded_conjugate_cocharacter (valuation_bound_weighted_family d a) := by
  have exi_122 : ∀ x : ℤ, 0 ≤ x % K := fun x => Int.emod_nonneg _ (by positivity)
  refine ⟨fun p => ⟨(A p.1 p.2 % K).toNat, (Int.toNat_lt (exi_122 _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩,
    fun a => ⟨fun i => ?_, (CompatibleRealComplexCoordinates.cocharacter_invariant_mul_vec row a).trans (funext fun j => (if_pos ⟨j, rfl⟩).symm)⟩⟩
  rw [valuation_bound_weighted_family]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    exact ⟨0, by rw [mul_zero, sub_eq_zero]; exact congrFun (CompatibleRealComplexCoordinates.cocharacter_invariant_mul_vec row a) j⟩
  · refine MatrixSpecialization.dvd_mul_vec_sub (fun i j => ?_) a i
    rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (exi_122 _)]
    exact Int.dvd_self_sub_emod

theorem rational_span_number_field_matrix_property : complex_span_of_rational_vectors.number_field_matrix_bound_6 := by
  rintro ⟨-, -, -, -, -, ⟨-, evr_100, -⟩, -⟩ g r M hM
  classical
  obtain ⟨c, hc⟩ := ((Int_100.const 2).mul (Int_100.analytic_at_matrix_of.pow 2)).mul (((Int_100.const 2).mul (((Int_100.const M).mul Int_100.analytic_at_matrix_of).pow 2)).pow
    (Fintype.card (power_series_order_ideal (g + r) × power_series_order_ideal (g + r))))
  refine ⟨c, fun T k _ N 𝓜 hN mk => ?_⟩
  have hT := (mk (RingEquiv.refl ℂ) fun _ _ => rfl).choose_spec.src
  have analytic_at_of_local_condition : 0 < M * N := Nat.mul_pos hM hN
  have p2 : 0 < 2 * N ^ 2 := by positivity
  have : NeZero (2 * N ^ 2) := ⟨p2.ne'⟩
  have pr := MatrixSpecialization.ex_one_div_is_primitive_root p2
  let s : IntegralLieBracketBasis (g + r) → ℂ := fun a => exists_bounded_rational_witness T fun i => (a i : ℚ) / (M * N : ℕ)
  let κ := FiniteRelationWitnesses g M × (power_series_order_ideal g → Fin (2 * N ^ 2)) × 𝓜
  let a₁ : κ → IntegralLieBracketBasis (g + r) := fun p => (M : ℤ) • (det_rename_update_eq_update_row (fun i => ((p.2.1 i : ℕ) : ℤ)) + up (-(N : ℤ) • p.2.2.1))
  let a₀ : κ → IntegralLieBracketBasis (g + r) := fun p => (N : ℤ) • CompatibleRealComplexCoordinates.matrix_exponent_weight (none, p.1)
  obtain ⟨k', fd, le, rk, mem⟩ := MatrixSubmoduleGeometry.coordinate_reduction_hom MatrixSubmoduleGeometry.exists_box_divisor_of_rational_span k (Option κ)
    (fun o => o.elim (ex (1 / (2 * N ^ 2 : ℕ))) fun p => s (a₁ p) / s (a₀ p))
    (Finset.univ.image fun (d : Fin (2 * N ^ 2) × (power_series_order_ideal (g + r) × power_series_order_ideal (g + r) → Fin (2 * (M * N) ^ 2))) o =>
      o.elim (ex (1 / (2 * N ^ 2 : ℕ)) ^ d.1.1) fun p => s (valuation_bound_weighted_family d.2 (a₁ p)) / s (valuation_bound_weighted_family d.2 (a₀ p))) fun σ hσ => by
    obtain ⟨u, m⟩ := mk σ hσ
    obtain ⟨z, z0, hz⟩ := m.val
    obtain ⟨d, hd⟩ := exists_residue_encoding (K := 2 * (M * N) ^ 2) (by positivity) (m.row (2 * (M * N) ^ 2))
    have e : ∀ a, σ (s a) = z * s (valuation_bound_weighted_family d a) := fun a =>
      (hz _ _ (by positivity) dvd_rfl a).trans (congrArg _ (CompatibleRealComplexCoordinates.sta_101 hT.1 analytic_at_of_local_condition (hd a).1 (hd a).2))
    obtain ⟨i, hi, embed_doubled_index⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (ex (1 / (2 * N ^ 2 : ℕ)))) (by
      rw [← map_pow, pr.pow_eq_one, map_one])
    refine Finset.mem_image.2 ⟨(⟨i, hi⟩, d), Finset.mem_univ _, funext fun o => ?_⟩
    cases o with
    | none => exact embed_doubled_index
    | some p => simp only [Option.elim_some]; rw [map_div₀, e, e, mul_div_mul_left _ _ z0]
  refine ⟨k', fd, le, rk.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans (le_trans ?_ (hc (N + 2) (by omega))))),
    mem none, fun c₀ x m hm => ?_⟩
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    beta_reduce
    gcongr <;> omega
  · have exi_122 : ∀ x : ℤ, 0 ≤ x % (2 * N ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
    let x' : power_series_order_ideal g → Fin (2 * N ^ 2) := fun i => ⟨(x i % (2 * N ^ 2 : ℕ)).toNat,
      (Int.toNat_lt (exi_122 _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
    have d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ x i - (x' i : ℕ) := fun i => by
      rw [Int.toNat_of_nonneg (exi_122 _)]; exact Int.dvd_self_sub_emod
    clear_value x'
    choose y hy using d
    rw [← (((evr_100 g r).1 T hT).2.2.2 M (none, c₀)).2, translated_idempotent_bound evr_100 hT hN, CompatibleRealComplexCoordinates.coefficient_eq_mul_exp hM, rational_coordinates_scale_cancel hN M, mul_comm N,
      CompatibleRealComplexCoordinates.sta_101 hT.1 hN (b := det_rename_update_eq_update_row (fun i => ((x' i : ℕ) : ℤ)) + up (-(N : ℤ) • m)) (fun i => ⟨det_rename_update_eq_update_row y i, by
        rw [show x = (fun i => ((x' i : ℕ) : ℤ)) + ((2 * N ^ 2 : ℕ) : ℤ) • y from funext fun i => eq_add_of_sub_eq' (hy i),
          update_add_span_eq_add_multiple, extend_zsmul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩) (funext fun j => by simp), rational_coordinates_scale_cancel hM N]
    exact mem (some (c₀, x', ⟨m, hm⟩))

end is_admissible_matrix.galois_equivariant_correspondence_growth.K
