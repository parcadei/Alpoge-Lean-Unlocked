import P.CoeffSubConstMemSubring_M34940
import P.ExistsCommonNumberField_M13228
import P.BinaryMapHeightBound_M69192

noncomputable section
namespace w_arith.UniformTestBounds
open has_bounded_polynomial_representation.V Polynomial Module IntermediateField IsLocalRing
open scoped Polynomial.Bivariate

namespace IntegralFieldExtensions_5
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L]

theorem exists_monic_lift_minpoly (h : AffineRatioCoverBounds) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {z : L} (hz : z ∈ preserves_product_and_polynomial_of_approx W.toSubring f) :
    ∃ G : W[X][Y], G.Monic ∧ G.map (witt_polynomial_eval W f) = (minpoly K⟮f⟯ z).map (algebraMap K⟮f⟯ L) := by
  obtain ⟨G, hm, h_loc_8218, is_unit_of_matrix_base_change⟩ := exists_monic_lift_of_integral h W hW hf hz
  obtain ⟨G₀, h1, h2⟩ := exists_common_number_field W f hm h_loc_8218
  exact ⟨G₀, h1, h2.trans is_unit_of_matrix_base_change⟩

theorem integral_polynomial_extension_lemma (h : AffineRatioCoverBounds) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {g : L} {m : ℕ}
    {Q : Fin m → PadicComplexValuation K L} (ν : TranscendentalPlaceData W g Q) (hν : ν.IsMeromorphicUnitAtCusp) (F : IntermediateField K L) (hF : K⟮g⟯ = F) :
    ∃ (B : PowerBasis F L) (D : K[X]), B.gen ∈ preserves_product_and_polynomial_of_approx W.toSubring g ∧ W.valuation (D.coeff 0) = 1 ∧
      aeval g D = ((Algebra.discr F B.basis : F) : L) := by
  subst hF
  have := finite_dimensional_adjoin_transcendental ν.tr
  obtain ⟨z, hz, S, hS, hSU⟩ := exists_residue_field_basis h W hW ν hν
  obtain ⟨G, hm, is_unit_of_matrix_base_change⟩ := exists_monic_lift_minpoly h W hW ν.tr hz
  have hd : G.natDegree = (minpoly K⟮g⟯ z).natDegree := by
    rw [← hm.natDegree_map (witt_polynomial_eval W g), is_unit_of_matrix_base_change, natDegree_map]
  have scaled_root_bound : (G.map (witt_polynomial_eval W g)).eval z = 0 := by rw [is_unit_of_matrix_base_change, eval_map_algebraMap, minpoly.aeval]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : W[X] →+* ResidueField W, ρ = (residue W).comp (evalRingHom 0) := ⟨_, rfl⟩
  obtain ⟨h1, h2⟩ := degree_and_resultant_of_distinct_roots (hm.map ρ) S (fun s hs => by
    obtain ⟨U, a, hU, hg, hza, rfl⟩ := hSU s hs
    exact hρ ▸ witt_root_specialization W hU a hg hza scaled_root_bound) (by rw [hm.natDegree_map, hd, hS]; exact minpoly.natDegree_le z)
  rw [hm.natDegree_map] at h1 h2
  rw [Polynomial.derivative_map, resultant_map_map] at h2
  have htop : K⟮g⟯⟮z⟯ = ⊤ := (Field.primitive_element_iff_minpoly_natDegree_eq _ z).2 (by rw [← hd, h1, hS])
  obtain ⟨B, hB⟩ : ∃ B : PowerBasis K⟮g⟯ L, B.gen = z :=
    ⟨(adjoin.powerBasis (IsIntegral.of_finite K⟮g⟯ z)).map ((equivOfEq htop).trans topEquiv), rfl⟩
  subst hB
  obtain ⟨e, he⟩ := discr_basis_eq W g B hm is_unit_of_matrix_base_change
  refine ⟨B, _, hz, ?_, (witt_polynomial_eval_eq_aeval W g _).symm.trans he⟩
  generalize resultant G (derivative G) G.natDegree G.natDegree = r at h2
  have h3 : ρ ((-1) ^ e * r) ≠ 0 := by
    rw [map_mul, map_pow, map_neg, map_one]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h2
  generalize (-1) ^ e * r = s at h3
  rw [hρ, RingHom.comp_apply, coe_evalRingHom, ← coeff_zero_eq_eval_zero, Ne, residue_eq_zero_iff,
    W.valuation_lt_one_iff, not_lt] at h3
  rw [coeff_map]
  exact le_antisymm (W.valuation_le_one _) h3

theorem exists_power_basis_of_cusp_unit (h : AffineRatioCoverBounds) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {m : ℕ} {Q : Fin m → PadicComplexValuation K L} (ν : TranscendentalPlaceData W f⁻¹ Q) (hν : ν.IsMeromorphicUnitAtCusp) :
    ∃ (B : PowerBasis K⟮f⟯ L) (D : K[X]), B.gen ∈ preserves_product_and_polynomial_of_approx W.toSubring f ∧ (∀ n, D.coeff n ∈ W) ∧
      W.valuation D.leadingCoeff = 1 ∧ aeval f D = ((Algebra.discr K⟮f⟯ B.basis : K⟮f⟯) : L) := by
  have := finite_dimensional_adjoin_transcendental hf
  have pair_eq_code_of_equality : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  have hF : K⟮f⁻¹⟯ = K⟮f⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K f)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K f⁻¹)))
  obtain ⟨B', D', hz', hD', lie_bracket_eq_zero_of_ne⟩ := integral_polynomial_extension_lemma h W hW ν hν _ hF
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_subring h W hW hf ν.tr hz'
  obtain ⟨c, hc⟩ : ∃ c : K⟮f⟯, algebraMap K⟮f⟯ L c = f ^ n := ⟨⟨_, pow_mem (mem_adjoin_simple_self K f) n⟩, rfl⟩
  have c0 : c ≠ 0 := fun e => pow_ne_zero n pair_eq_code_of_equality (by rw [← hc, e, map_zero])
  obtain ⟨B, M, hB, hM⟩ := exists_period_endomorphism B' c0
  have hz : B.gen ∈ preserves_product_and_polynomial_of_approx W.toSubring f := by rwa [hB, hc]
  obtain ⟨G, hm, is_unit_of_matrix_base_change⟩ := exists_monic_lift_minpoly h W hW hf hz
  obtain ⟨e, he⟩ := discr_basis_eq W f B hm is_unit_of_matrix_base_change
  rw [witt_polynomial_eval_eq_aeval] at he
  refine ⟨B, _, hz, fun i => by rw [coeff_map]; exact Subtype.prop _, ?_, he⟩
  rw [lead_mul_upper_triangular hf (D' := D') (M := n * M) (fun e => by simp [e] at hD') ?_, hD']
  rw [he, lie_bracket_eq_zero_of_ne, hM, ← IntermediateField.algebraMap_apply, map_mul, map_pow, hc, pow_mul,
    IntermediateField.algebraMap_apply]

end IntegralFieldExtensions_5

theorem uniform_field_property_of_ratio_cover (h : AffineRatioCoverBounds) : uniform_number_field_property_2 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν hν d C hd hC k η hη
  obtain ⟨ν', -, -, hν'⟩ := (h.exists_curve_derivation_bound K L W hW f m Q ν hν d C hd hC).1
  obtain ⟨B, D, hz, h_loc_2549, h_loc_14607, hD⟩ := IntegralFieldExtensions_5.exists_power_basis_of_cusp_unit h W hW ν.tr ν' hν'
  exact IntegralFieldExtensions_5.relative_derivation_frame_estimate h W hW ν hν d C hd hC k η hη B D hz h_loc_2549 h_loc_14607 hD

end w_arith.UniformTestBounds
