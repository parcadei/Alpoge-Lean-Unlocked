import P.Bounded_M84505

namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V IsLocalRing WithZero
open scoped Classical LaurentSeries
namespace ValuationBounds
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem valuation_eq_exp_neg_one_of_order_one {P : PadicComplexValuation K L} {u : L} (h : P.valuation_pow_degree_le_of_total_degree_le u = 1) : P.1 u = exp (-1) := by
  have u0 : u ≠ 0 := fun e => by simp [e, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at h
  rw [P.valuation_eq_exp_neg_valuation_exponent u0, h]

theorem finite_place_le_one_of_mem {P x : PadicComplexValuation K L} {k : ℕ} {z : L} (hz : z ∈ galois_double_theta_translate (k • field_range_le_of_ratios_generate x)) (h : P ≠ x) : P.1 z ≤ 1 := by
  simpa [Finsupp.single_eq_of_ne h] using mem_divisor_space_iff.1 hz P

theorem valuation_le_of_comap_le_pow {x : PadicComplexValuation K L} {k : ℕ} {z : L} (hz : z ∈ galois_double_theta_translate (k • field_range_le_of_ratios_generate x)) : x.1 z ≤ exp (k : ℤ) := by
  simpa using mem_divisor_space_iff.1 hz x

theorem coeff_map_smul (J : L →ₐ[K] K⸨X⸩) (a : K) (z : L) (l : ℤ) : (J (a • z)).coeff l = a * (J z).coeff l := by
  rw [Algebra.smul_def, map_mul, AlgHom.commutes]
  simp [HahnSeries.algebraMap_apply', HahnSeries.C_apply]

variable [IsAlgClosed K] [Mie_100 K L]

theorem integral_frame_root_estimate {y : L} (h : ∀ P : PadicComplexValuation K L, P.1 y ≤ 1) {P : PadicComplexValuation K L} (hP : P.1 y < 1) : y = 0 := by
  have : y ∈ galois_double_theta_translate (-field_range_le_of_ratios_generate P) := mem_divisor_space_iff.2 fun R => by
    rcases eq_or_ne R P with rfl | c
    · simpa using ValuationExtension_1.valuation_comparison_of_uniformizer.1 hP
    · simpa [Finsupp.single_eq_of_ne c] using h R
  rwa [space_eq_bot_of_negative_degree (by simp), Submodule.mem_bot] at this

variable [CharZero K] {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → PadicComplexValuation K L} {ν : TranscendentalPlaceData W f Q} {i : Fin m}
  {k : ℕ} {z : L} (h : SpanPlaceHypotheses) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem mul_pow_mem_absolute_subring (ht : ν.IsMeromorphicUnitAtCusp) (hz : z ∈ galois_double_theta_translate (k • field_range_le_of_ratios_generate (Q i))) (hV : z ∈ (ν.sum_abs_log_finite_places_le i).1.V) :
    z * integral_mul_sum_sub_pow_eq_zero (Q i) f ^ k ∈ absolute_value_subring_1 ν i := by
  obtain ⟨⟨o, u, -⟩, -, p, -⟩ := h.finite_span_bound K L W hW f m Q ν ht i
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := (p _).1 u
  refine (p _).2 ⟨mul_mem hV (pow_mem u1 k), fun P hP => ?_⟩
  rw [map_mul, map_pow]
  rcases eq_or_ne P (Q i) with rfl | c
  · rw [valuation_eq_exp_neg_one_of_order_one o]
    refine (mul_le_mul_left (valuation_le_of_comap_le_pow hz) _).trans_eq ?_
    rw [← exp_nsmul, ← exp_add]; simp
  · exact mul_le_one' (finite_place_le_one_of_mem hz c) (pow_le_one' (mem_subfield_of_algebraic_sequence P hP) k)

theorem mem_of_uniform_section_bounds (hz : z ∈ galois_double_theta_translate (k • field_range_le_of_ratios_generate (Q i))) (hV : ∀ V ∈ exists_bounded_irreducible_cover W f, z ∈ V.V) {U : ValuationSubring L}
    (hU : UniformSectionFrameBounds W U) (hf : ¬ TranslatedFrame K U f) (c : exists_column_choice_for_det_product W f U ≠ absolute_value_subring_1 ν i) : z ∈ exists_column_choice_for_det_product W f U :=
  h.locality K L W hW f ν.tr U hU hf z (fun b hb _ => hV _ hb) fun P hP => finite_place_le_one_of_mem hz fun e =>
    c (by rw [← hP, e]; exact (ν.centre i).symm)

theorem valuation_bound_of_cusp_coeffs (ht : ν.IsMeromorphicUnitAtCusp) {J : L →ₐ[K] K⸨X⸩} (blo_104 : weighted_moment_condition (Q i) (integral_mul_sum_sub_pow_eq_zero (Q i) f) J)
    (hz : z ∈ galois_double_theta_translate (k • field_range_le_of_ratios_generate (Q i))) (hV : ∀ V ∈ exists_bounded_irreducible_cover W f, z ∈ V.V) (hc : ∀ l ≤ 0, W.valuation ((J z).coeff l) < 1) :
    ∀ V ∈ exists_bounded_irreducible_cover W f, V.dist_le_of_rare_residue_error z = 0 := by
  obtain ⟨⟨-, u, o⟩, one, p, -⟩ := h.finite_span_bound K L W hW f m Q ν ht i
  obtain ⟨_, _, bV, map_polynomial_family_comp, -⟩ := h.basic K L W hW
  have z0 := hV _ (ν.coordinate_mem i)
  have a0 : (ν.sum_abs_log_finite_places_le i).2.1 ((ν.sum_abs_log_finite_places_le i).1.dist_le_of_rare_residue_error z) < 1 := by
    have := ((h.finite_span_absolute_bound K L W hW f m Q ν ht i J blo_104 _ (mul_pow_mem_absolute_subring h hW ht hz z0)).2 (k + 1)).1 fun l hl => by
      have := ((h.finite_span_bound_2 K L _ _).2 J blo_104 z).2.2 k (l - k)
      rw [zpow_natCast, sub_add_cancel] at this
      rw [this]
      exact hc _ (by omega)
    have u1 := ((p _).1 u).1
    rw [ValuationExtensionWithFrame.reduce_prime_pow_mul _ z0 (pow_mem u1 k), ValuationExtensionWithFrame.reduction_pow _ u1, map_mul, map_pow, valuation_eq_exp_neg_one_of_order_one o, ← exp_nsmul,
      ← le_div_iff₀ exp_pos, ← exp_sub] at this
    refine ValuationExtension_1.valuation_comparison_of_uniformizer.2 (this.trans_eq ?_)
    congr 1; simp
  have projective_image_valuation : ∀ b : PolynomialIdentityWitness L W, b.exists_column_choice_for_det_product f ≠ absolute_value_subring_1 ν i → z ∈ b.exists_column_choice_for_det_product f := fun b c =>
    mem_of_uniform_section_bounds h hW hz hV (map_polynomial_family_comp b).1 ((map_polynomial_family_comp b).2 f).1 c
  have reg : ∀ b : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f → b.2.1 (b.1.dist_le_of_rare_residue_error z) ≤ 1 := fun b hb => by
    by_cases c : b.exists_column_choice_for_det_product f = absolute_value_subring_1 ν i
    · rw [one b hb c]; exact a0.le
    · exact (((map_polynomial_family_comp b).2 z).2.1.1 ((h.integral_valuation_test K L W hW f ν.tr _ (map_polynomial_family_comp b).1).2.2.1 (projective_image_valuation b c))).2
  have zero : ∀ b : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f → b.2.1 (b.1.dist_le_of_rare_residue_error z) < 1 → b.1.dist_le_of_rare_residue_error z = 0 := fun b hb hl => by
    have := (bV b.1).1
    exact integral_frame_root_estimate (fun P => reg ⟨b.1, P⟩ hb) hl
  have := h.connected K L W hW f ν.tr {V ∈ exists_bounded_irreducible_cover W f | V.dist_le_of_rare_residue_error z = 0} (fun _ a => a.1)
    ⟨_, ν.coordinate_mem i, zero _ (ν.coordinate_mem i) a0⟩ fun b b' hb hb' e => by
      by_cases c : b.exists_column_choice_for_det_product f = absolute_value_subring_1 ν i
      · rw [one b' hb' (e ▸ c), ← one b hb.1 c]; exact hb
      · have := ((h.integral_valuation_test K L W hW f ν.tr _ (map_polynomial_family_comp b).1).2.2.2.2.2.2.2.1 _ (map_polynomial_family_comp b').1).1 e z (projective_image_valuation b c)
        exact ⟨hb', zero b' hb' (((map_polynomial_family_comp b').2 z).2.2.1 (this.2 (((map_polynomial_family_comp b).2 z).2.2.2 ⟨hV _ hb.1, by
          rw [hb.2]; simp⟩))).2⟩
  exact fun V a => (this.ge a).2

theorem mem_cover_of_coeff_mem (ht : ν.IsMeromorphicUnitAtCusp) {J : L →ₐ[K] K⸨X⸩} (blo_104 : weighted_moment_condition (Q i) (integral_mul_sum_sub_pow_eq_zero (Q i) f) J)
    (hz : z ∈ galois_double_theta_translate (k • field_range_le_of_ratios_generate (Q i))) (hc : ∀ l ≤ 0, (J z).coeff l ∈ W) : ∀ V ∈ exists_bounded_irreducible_cover W f, z ∈ V.V := by
  obtain ⟨-, -, bV, -⟩ := h.basic K L W hW
  obtain ⟨fin, ne, -⟩ := h.closure K L W hW f ν.tr
  choose a ha using fun V => (bV V).2.1 z
  obtain ⟨V₀, h₀, homogeneous_relation_matrix⟩ := Set.exists_max_image _ (fun V => W.valuation (a V)) fin ne
  have key : ∀ (c : K) V, c * a V ∈ W → c • z ∈ V.V := fun c V e => by
    rw [← V.V.valuation_le_one_iff, Algebra.smul_def, map_mul, ha, ← map_mul, ← map_mul, V.V.valuation_le_one_iff]
    exact (V.above _).2 e
  rcases le_or_gt (W.valuation (a V₀)) 1 with c | c
  · intro V hV
    simpa using key 1 V (by rw [one_mul, ← W.valuation_le_one_iff]; exact (homogeneous_relation_matrix V hV).trans c)
  have p := zero_lt_one.trans c
  have a0 : a V₀ ≠ 0 := fun e => by simp [e] at p
  refine absurd (valuation_bound_of_cusp_coeffs h hW ht blo_104 (Submodule.smul_mem _ (a V₀)⁻¹ hz) (fun V hV => key _ V ?_)
    (fun l hl => ?_) V₀ h₀) (V₀.residue_ne_zero_iff_valuation_eq_one.2 ?_)
  · rw [← W.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_one₀ p]; exact homogeneous_relation_matrix V hV
  · rw [coeff_map_smul, map_mul, map_inv₀, inv_mul_lt_one₀ p]
    exact ((W.valuation_le_one_iff _).2 (hc l hl)).trans_lt c
  · rw [Algebra.smul_def, map_mul, ha, ← map_mul, ← map_mul, inv_mul_cancel₀ a0, map_one, map_one]

end ValuationBounds
open ValuationBounds

theorem ideal_condition_of_span_places (h : SpanPlaceHypotheses) : FiniteSpanBounds.dedekind_ideal_inequality_condition := by
  intro K L _ _ _ _ _ _ W hW f m Q ν ht i J blo_104 k z hz hc
  have hV := mem_cover_of_coeff_mem h hW ht blo_104 hz hc
  refine ⟨mul_pow_mem_absolute_subring h hW ht hz (hV _ (ν.coordinate_mem i)), fun j => ?_⟩
  rcases eq_or_ne j i with rfl | c
  · rcases le_or_gt ((Q j).1 z) 1 with e | e
    · have := ((h.finite_span_bound_2 K L _ _).2 J blo_104 z).2.1 0 e
      rw [zpow_zero, mul_one] at this
      exact this ▸ hc _ (by simp)
    · rw [PadicComplexValuation.eval_eq_zero_of_one_lt _ e]; exact zero_mem _
  · obtain ⟨a, b⟩ := (h.basic K L W hW).2.2.2.2 (Q j)
    refine ((b z).2.1.1 ((h.integral_valuation_test K L W hW f ν.tr _ a).2.2.1 (mem_of_uniform_section_bounds (ν := ν) h hW hz hV a (b f).1 fun e =>
      c (ν.inj ?_)))).2
    exact (h.finite_span_bound K L W hW f m Q ν ht i).2.1 _ (ν.coordinate_mem j) ((ν.centre j).trans e)

end w_arith.UniformTestBounds.FiniteSpanBounds
