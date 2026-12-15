import P.ModelLiftingPrinciples_M83199
import P.CardBoundedMultiindicesEqChooseTwo_M51030
import P.DegreeEqSum_M58986
import P.FgAdjoinAndIsTranscendenceBasis_M10314
import P.RingSizeFunction_M16995

noncomputable section

open MvPolynomial Matrix

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1

open DifferentialIntegration.number_ring_ideal_factorization_condition.PolynomialDegree_7 DifferentialIntegration.number_ring_ideal_factorization_condition.PolynomialLift
  DifferentialIntegration.number_ring_ideal_factorization_condition.MvPolynomialVariables DifferentialIntegration.number_ring_ideal_factorization_condition.MvPolynomialEmbedding


variable {R : Type*} [CommRing R]

private theorem mem_bounded_multiindices_of_degree_eq {n : ℕ} {μ : Fin 3 →₀ ℕ} :
    μ ∈ bounded_finsupp_multiindices_1 n ↔ μ.degree = n := by
  simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

private theorem sum_multiindex_add_one {δ : ℕ} (hδ : 2 ≤ δ) (α : bounded_finsupp_multiindices_1 (δ - 2)) :
    ∑ i, α.1 i + 1 = δ - 1 := by
  have : ∑ i, α.1 i = δ - 2 := (Finset.mem_finsuppAntidiag.1 α.2).1
  omega

private theorem homogeneous_eq_sum_bounded_monomials {n : ℕ} {p : MvPolynomial (Fin 3) R}
    (hp : p.IsHomogeneous n) : p = ∑ γ ∈ bounded_finsupp_multiindices_1 n, monomial γ (p.coeff γ) := by
  ext ν
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact hp.coeff_eq_zero fun h' => h (mem_bounded_multiindices_of_degree_eq.2 h')

private theorem map_ternary_component {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (α : Fin 3 →₀ ℕ)
    (F : MvPolynomial (Fin 3) R) (j : Fin 3) :
    map φ (coordinate_polynomial_transform_1 n α F j) = coordinate_polynomial_transform_1 n α (map φ F) j := by
  simp only [coordinate_polynomial_transform_1, map_sum, apply_ite, map_monomial, map_zero, coeff_map]

private theorem ternary_row_map {S : Type*} [CommRing S] (φ : R →+* S) (δ : ℕ)
    (G : MvPolynomial (Fin 3) R) (r : degree_index_type δ) :
    jacobian_minor_family δ (map φ G) r = map φ (jacobian_minor_family δ G r) := by
  rcases r with ⟨i, β⟩ | α
  · simp [jacobian_minor_family, pderiv_map]
  · simp only [jacobian_minor_family]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [ternary_polynomial_matrix, map_ternary_component, pderiv_map]

private theorem aeval_universal_coefficients {L : Type} [CommRing L] {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart L}
    (hG : G.IsHomogeneous δ) :
    map (aeval fun m => G.coeff m : MvPolynomial (Fin 3 →₀ ℕ) ℤ →ₐ[ℤ] L).toRingHom
      (universal_ternary_form δ) = G := by
  conv_rhs => rw [homogeneous_eq_sum_bounded_monomials hG]
  simp [universal_ternary_form, map_sum, map_monomial]

private theorem eval_discriminant_eq_det {L : Type} [CommRing L] {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart L}
    (hG : G.IsHomogeneous δ) : value_1 (ternary_coefficient_polynomial δ) G = (ternary_polynomial_matrix_1 δ G).det := by
  set ψ := (aeval fun m => G.coeff m : MvPolynomial (Fin 3 →₀ ℕ) ℤ →ₐ[ℤ] L).toRingHom
  have : value_1 (ternary_coefficient_polynomial δ) G = ψ (ternary_coefficient_polynomial δ) := rfl
  rw [this, ternary_coefficient_polynomial, RingHom.map_det]
  congr 1
  ext c γ
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ternary_polynomial_matrix_1, ternary_coefficient_matrix_1,
    Matrix.submatrix_apply, Matrix.of_apply, id]
  conv_rhs => rw [← aeval_universal_coefficients hG]
  rw [ternary_row_map, coeff_map]

private theorem sum_coeff_eval_monomial {L : Type} [CommRing L] {n : ℕ} {p : MvPolynomial (Fin 3) L}
    (hp : p.IsHomogeneous n) (x : Fin 3 → L) :
    ∑ γ : bounded_finsupp_multiindices_1 n, p.coeff γ.1 * eval x (monomial γ.1 1) = eval x p := by
  conv_rhs => rw [homogeneous_eq_sum_bounded_monomials hp]
  rw [map_sum]
  simp only [Finset.sum_coe_sort (bounded_finsupp_multiindices_1 n) (fun γ => p.coeff γ * eval x (monomial γ 1))]
  exact Finset.sum_congr rfl fun γ _ => by simp [eval_monomial]

private theorem eval_row_eq_zero {L : Type} [Field L] {δ : ℕ} (hδ : 2 ≤ δ) {G : CommonFormallyEtaleHypersurfaceChart L}
    (hG : G.IsHomogeneous δ) {x : Fin 3 → L} (hx : x ≠ 0) (h_loc_14348 : prime_factors_at_chart G x = 0)
    (r : degree_index_type δ) : eval x (jacobian_minor_family δ G r) = 0 := by
  have house_zero_2 : ∀ i, eval x (pderiv i G) = 0 := fun i => by
    simpa [prime_factors_at_chart, coe_aeval_eq_eval] using congrFun h_loc_14348 i
  rcases r with ⟨i, β⟩ | α
  · simp [jacobian_minor_family, house_zero_2]
  · exact eval_det_of_common_zero (fun i => hG.pderiv) (sum_multiindex_add_one hδ α) hx house_zero_2

private theorem degree_of_mem_shifted_indices {δ : ℕ} {β : Fin 3 →₀ ℕ} (h : β ∈ bounded_multiindices_2 δ) :
    β.degree = δ - 3 := by
  unfold bounded_multiindices_2 at h
  split_ifs at h
  · exact mem_bounded_multiindices_of_degree_eq.1 h
  · simp at h

private theorem row_relation_of_no_common_zero {L : Type} [Field L] [IsAlgClosed L] (h_loc_1176 : number_field_absolute_value_condition_33)
    (hSo : determinant_mod_image_ideal_condition) {δ : ℕ} (hδ : 2 ≤ δ) {G : CommonFormallyEtaleHypersurfaceChart L} (hG : G.IsHomogeneous δ)
    (house_zero_2 : ∀ x : Fin 3 → L, prime_factors_at_chart G x = 0 → x = 0) (c : degree_index_type δ → L)
    (hc : ∑ r, c r • jacobian_minor_family δ G r = 0) : c = 0 := by
  set F : Fin 3 → CommonFormallyEtaleHypersurfaceChart L := fun i => pderiv i G with h_loc_13165
  have hF : ∀ i, (F i).IsHomogeneous (δ - 1) := fun i => hG.pderiv
  have hzero' : ∀ x : Fin 3 → L, (∀ i, eval x (F i) = 0) → x = 0 := fun x hx =>
    house_zero_2 x (funext fun i => by simpa [prime_factors_at_chart, coe_aeval_eq_eval] using hx i)
  have h_loc_13279 : ∀ α : bounded_finsupp_multiindices_1 (δ - 2), c (.inr α) = 0 := by
    intro α
    by_contra eva_108
    set I := Ideal.span (Set.range F)
    have hmem : ∀ r ≠ (.inr α : degree_index_type δ),
        c r • (monomial α.1 1 * jacobian_minor_family δ G r) ∈ I := by
      intro r hr
      rw [smul_eq_C_mul]
      apply Ideal.mul_mem_left
      rcases r with ⟨i, β⟩ | α'
      · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
      · apply monomial_mul_det_mem_span hF (sum_multiindex_add_one hδ α')
        · have := sum_multiindex_add_one hδ α; have := sum_multiindex_add_one hδ α'; omega
        · intro h
          exact hr (by rw [Subtype.ext h])
    have hsum : ∑ r, c r • (monomial α.1 1 * jacobian_minor_family δ G r) = 0 := by
      simp only [← mul_smul_comm, ← Finset.mul_sum, hc, mul_zero]
    have hα_mem : c (.inr α) • (monomial α.1 1 * jacobian_minor_family δ G (.inr α)) ∈ I := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (.inr α))] at hsum
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact I.neg_mem (I.sum_mem fun r hr => hmem r (Finset.ne_of_mem_erase hr))
    apply homogeneous_system_of_only_zero hSo hF (sum_multiindex_add_one hδ α) hzero'
    have := I.mul_mem_left (C (c (.inr α))⁻¹) hα_mem
    rw [smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ eva_108, C_1, one_mul] at this
    exact this
  have h_loc_15793 : ∀ i (β : bounded_multiindices_2 δ), c (.inl (i, β)) = 0 := by
    set q : Fin 3 → CommonFormallyEtaleHypersurfaceChart L := fun i => ∑ β : bounded_multiindices_2 δ, monomial β.1 (c (.inl (i, β)))
    have hq : q = 0 := by
      apply (h_loc_1176 L).2 (δ - 1) F q hF hzero'
      · intro i
        have hhom : (q i).IsHomogeneous (δ - 3) :=
          IsHomogeneous.sum _ _ _ fun β _ => isHomogeneous_monomial _
            (degree_of_mem_shifted_indices β.2)
        exact lt_of_le_of_lt hhom.totalDegree_le (by omega)
      · rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hc
        simp only [h_loc_13279, zero_smul, Finset.sum_const_zero, add_zero] at hc
        rw [← hc]
        simp only [q, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun β _ => ?_
        simp only [jacobian_minor_family]
        rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
    intro i β
    have := congrArg (fun p => (p i).coeff β.1) hq
    simpa [q, coeff_sum, coeff_monomial] using this
  funext r
  rcases r with ⟨i, β⟩ | α
  · exact h_loc_15793 i β
  · exact h_loc_13279 α

private theorem det_eq_zero_iff_exists_chart_zero {L : Type} [Field L] [IsAlgClosed L] (h_loc_1176 : number_field_absolute_value_condition_33)
    (hSo : determinant_mod_image_ideal_condition) {δ : ℕ} (hδ : 2 ≤ δ) {G : CommonFormallyEtaleHypersurfaceChart L} (hG : G.IsHomogeneous δ) :
    (ternary_polynomial_matrix_1 δ G).det = 0 ↔ ∃ x ≠ (0 : Fin 3 → L), prime_factors_at_chart G x = 0 := by
  have height_bihomogeneous_le := homogeneous_determinant_summand hδ hG
  constructor
  · intro dif_105
    by_contra hno
    push Not at hno
    have house_zero_2 : ∀ x, prime_factors_at_chart G x = 0 → x = 0 := fun x hx => by_contra fun h => hno x h hx
    obtain ⟨v, wed_100, h_loc_5876⟩ := Matrix.exists_vecMul_eq_zero_iff.2 dif_105
    apply wed_100
    have hc := row_relation_of_no_common_zero h_loc_1176 hSo hδ hG house_zero_2 (fun r => v ((polynomial_index_equiv δ).symm r)) ?_
    · funext γ
      simpa using congrFun hc (polynomial_index_equiv δ γ)
    · ext ν
      rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      simp only [coeff_smul, smul_eq_mul]
      by_cases hν : ν ∈ bounded_finsupp_multiindices_1 (2 * δ - 4)
      · have := congrFun h_loc_5876 ⟨ν, hν⟩
        simp only [vecMul, dotProduct, ternary_polynomial_matrix_1, ternary_coefficient_matrix_1, submatrix_apply, of_apply, id,
          Pi.zero_apply] at this
        rw [← Equiv.sum_comp (polynomial_index_equiv δ)]
        simpa using this
      · exact Finset.sum_eq_zero fun r _ => by
          rw [(height_bihomogeneous_le r).coeff_eq_zero fun h => hν (mem_bounded_multiindices_of_degree_eq.2 h), mul_zero]
  · rintro ⟨x, hx, h_loc_14348⟩
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun γ => eval x (monomial γ.1 1), ?_, ?_⟩
    · obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      intro h0
      have hmem : Finsupp.single k (2 * δ - 4) ∈ bounded_finsupp_multiindices_1 (2 * δ - 4) := by
        generalize 2 * δ - 4 = n
        rw [mem_bounded_multiindices_of_degree_eq, Finsupp.degree_eq_sum]
        simp [Finsupp.single_apply]
      have := congrFun h0 ⟨_, hmem⟩
      simp only [eval_monomial, Finsupp.prod_single_index, pow_zero, one_mul, Pi.zero_apply] at this
      exact pow_ne_zero _ hk this
    · funext γ
      simp only [mulVec, dotProduct, ternary_polynomial_matrix_1, ternary_coefficient_matrix_1, submatrix_apply, of_apply, id,
        Pi.zero_apply]
      rw [sum_coeff_eval_monomial (height_bihomogeneous_le _) x]
      exact eval_row_eq_zero hδ hG hx h_loc_14348 _

theorem determinant_congruence_holds : determinant_congruence := by
  intro h_loc_1176 hSo δ hδ
  refine ⟨ternary_coefficient_polynomial δ, universal_determinant_homogeneous hδ,
    coeff_nat_abs_le hδ, fun L _ _ G hG => ?_⟩
  rw [eval_discriminant_eq_det hG]
  exact det_eq_zero_iff_exists_chart_zero h_loc_1176 hSo hδ hG

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
