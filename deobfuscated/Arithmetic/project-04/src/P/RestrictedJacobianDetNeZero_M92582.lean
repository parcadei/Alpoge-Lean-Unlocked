module
public import P.Sized_M66245
public import P.DerivationMvPolynomialAeval_M20996
public import P.DerivationMvPolynomialAeval_M95559

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open MvPolynomial Matrix w_arith.V.ValuationIntegralityCriterion.polynomial_size_arithmetic_bound_1.Derivation

variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)

private def rational_coordinate_polynomial_3 (i : ι) : MvPolynomial ι ℚ := map (algebraMap ℤ ℚ) (ρ i)

private def rational_relation_ideal : Ideal (MvPolynomial ι ℚ) :=
  Ideal.span (Set.range fun i : {i // i ∉ T} => rational_coordinate_polynomial_3 ρ i.1)

private def jacobian_matrix : Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι ℚ) :=
  Matrix.of fun i j => pderiv j.1 (rational_coordinate_polynomial_3 ρ i)

private def complement_variable_family (t : ι) : {i // i ∉ T} → MvPolynomial ι ℚ :=
  -((jacobian_matrix T ρ).adjugate *ᵥ fun i => pderiv t (rational_coordinate_polynomial_3 ρ i.1))

private def jacobian_corrected_partial_derivation (t : ι) : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) :=
  (jacobian_matrix T ρ).det • pderiv t + ∑ j, complement_variable_family T ρ t j • pderiv j.1

private theorem jacobian_derivative_expansion (t : ι) (r : MvPolynomial ι ℚ) :
    jacobian_corrected_partial_derivation T ρ t r = (jacobian_matrix T ρ).det * pderiv t r +
      ∑ j, complement_variable_family T ρ t j * pderiv j.1 r := by
  rw [jacobian_corrected_partial_derivation, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
  congr 1
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply]

private theorem coordinate_derivation_relation_1 (t : ι) (i : {i // i ∉ T}) :
    jacobian_corrected_partial_derivation T ρ t (rational_coordinate_polynomial_3 ρ i.1) = 0 := by
  set J := jacobian_matrix T ρ
  set a : {i // i ∉ T} → MvPolynomial ι ℚ := fun i => pderiv t (rational_coordinate_polynomial_3 ρ i.1)
  have blo_104 : (J *ᵥ (J.adjugate *ᵥ a)) i = J.det * a i := by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ j, complement_variable_family T ρ t j * pderiv j.1 (rational_coordinate_polynomial_3 ρ i.1) =
      -(J *ᵥ (J.adjugate *ᵥ a)) i := by
    simp only [complement_variable_family, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_inj, mulVec,
      dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [jacobian_derivative_expansion, hsum, blo_104]
  ring

private theorem coordinate_derivation_variable_1 (t : ι) {s : ι} (hs : s ∈ T) :
    jacobian_corrected_partial_derivation T ρ t (X s) = if s = t then (jacobian_matrix T ρ).det else 0 := by
  rw [jacobian_derivative_expansion]
  have : ∀ j : {i // i ∉ T}, pderiv j.1 (X s : MvPolynomial ι ℚ) = 0 := fun j => by
    rw [pderiv_X, Pi.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd (h ▸ hs) j.2
  simp only [this, mul_zero, Finset.sum_const_zero, add_zero, pderiv_X, Pi.single_apply]
  split_ifs <;> simp_all

private theorem coordinate_derivation_preserves_ideal (t : ι) :
    ∀ a ∈ rational_relation_ideal T ρ, jacobian_corrected_partial_derivation T ρ t a ∈ rational_relation_ideal T ρ := by
  intro a ha
  rw [rational_relation_ideal] at ha ⊢
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [coordinate_derivation_relation_1]
    exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx')

private theorem restricted_jacobian_det_ne_zero {F : Type} [Field F] [CharZero F] {x : ι → F}
    (hx : polynomial_coordinate_family_condition T ρ x) :
    aeval x (jacobian_matrix T ρ).det ≠ 0 := by
  rw [AlgHom.map_det]
  intro h0
  obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  let v' : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hv' : v' = 0 := by
    refine hx.2 v' (fun l hl => by simp [v', hl]) fun i hi => ?_
    have h := congrFun wed_100 ⟨i, hi⟩
    simp only [mulVec, dotProduct, AlgHom.mapMatrix_apply, map_apply, jacobian_matrix, of_apply,
      rational_coordinate_polynomial_3, pderiv_map, aeval_map_algebraMap, Pi.zero_apply] at h
    have h1 : ∀ l : {l // l ∈ T}, v' l = 0 := fun l => by simp [v', l.2]
    have h2 : ∀ l : {l // l ∉ T}, v' l = v l := fun l => by simp [v', l.2]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T)
      fun l => v' l * aeval x (pderiv l (ρ i)), ← h]
    simp only [h1, h2, zero_mul, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact height_cons_one_le_sum (funext fun j => by simpa [v', j.2] using congrFun hv' j.1)

omit [DecidableEq ι] in
private theorem coordinate_minimal_prime_condition {F K : Type} [Field F] [CharZero F] [Field K]
    [CharZero K] {x : ι → F} (hx : polynomial_coordinate_family_condition T ρ x) {q : Ideal (MvPolynomial ι ℚ)}
    (hq : q ∈ (rational_relation_ideal T ρ).minimalPrimes)
    (h_loc_17231 : q ≤ RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F)) (f : MvPolynomial ι ℚ →+* K)
    (eq_zero_of_rat_mul_integral : ∀ r, f r = 0 ↔ r ∈ q) (h_loc_19293 : ring_hom_condition_2 f) :
    gen (fun l => f (X l)) = ⊤ ∧ Specialises_1 (fun l => f (X l)) x ∧
      (∀ i ∉ T, aeval (fun l => f (X l)) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ fun t : T => f (X t.1) := by
  classical
  set w : ι → K := fun l => f (X l)
  have hw : ∀ r, aeval w r = f r := fun r => (rat_polynomial_map_eq_aeval f r).symm
  have h_loc_10036 : ∀ g : MvPolynomial ι ℤ, aeval w g = f (map (algebraMap ℤ ℚ) g) := fun g => by
    rw [← hw, aeval_map_algebraMap]
  have dif_105 : f (jacobian_matrix T ρ).det ≠ 0 := fun h =>
    restricted_jacobian_det_ne_zero T ρ hx (RingHom.mem_ker.1 (h_loc_17231 ((eq_zero_of_rat_mul_integral _).1 h)))
  have exists_det_difference_representation : ∀ t r, f r = 0 → f (jacobian_corrected_partial_derivation T ρ t r) = 0 := fun t r hr =>
    (eq_zero_of_rat_mul_integral _).2 (derivation_mem_minimal_prime_1 _ (coordinate_derivation_preserves_ideal T ρ t) hq
      ((eq_zero_of_rat_mul_integral r).1 hr))
  let E : T → Derivation ℚ K K := fun t =>
    (f (jacobian_matrix T ρ).det)⁻¹ • descended_derivation (jacobian_corrected_partial_derivation T ρ t) h_loc_19293 (exists_det_difference_representation t)
  have hE : ∀ s t : T, E t (w s) = if s = t then 1 else 0 := fun s t => by
    simp only [E, w, Derivation.smul_apply, descended_derivation_apply_2, coordinate_derivation_variable_1 T ρ t s.2,
      smul_eq_mul, Subtype.ext_iff]
    split_ifs
    · exact inv_mul_cancel₀ dif_105
    · simp
  refine ⟨eq_top_iff.2 fun y _ => ?_, fun g hg => ?_, fun i hi => ?_, ?_⟩
  · have hmem : ∀ r, f r ∈ gen w := fun r => by
      refine IntermediateField.algebra_adjoin_le_adjoin ℚ _ ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨r, hw r⟩
    obtain ⟨a, b, -, rfl⟩ := h_loc_19293 y
    exact div_mem (hmem a) (hmem b)
  · rw [h_loc_10036, eq_zero_of_rat_mul_integral] at hg
    have := RingHom.mem_ker.1 (h_loc_17231 hg)
    rwa [aeval_map_algebraMap] at this
  · rw [h_loc_10036]
    exact (eq_zero_of_rat_mul_integral _).2 (hq.1.2 (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩))
  · have h := w_arith.V.AffineRatioCover.algebraic_independent_of_dual_derivations (fun j => w (T.equivFin.symm j))
      (fun j => E (T.equivFin.symm j)) fun i j => by
        simp [hE]
    convert h.comp _ T.equivFin.injective using 1
    ext t
    simp [w]

theorem independent_specialization_holds : independent_specialization := by
  intro ι F _ _ _ T ρ x hx
  classical
  have : (RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F)).IsPrime := RingHom.ker_isPrime _
  have hIP : rational_relation_ideal T ρ ≤ RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F) :=
    Ideal.span_le.2 fun _ ⟨i, hi⟩ => by
    rw [← hi]
    change aeval x (rational_coordinate_polynomial_3 ρ i.1) = 0
    rw [rational_coordinate_polynomial_3, aeval_map_algebraMap]
    exact hx.1 i.1 i.2
  obtain ⟨q, hq, h_loc_17231⟩ := Ideal.exists_minimalPrimes_le hIP
  have : q.IsPrime := hq.1.1
  let K := FractionRing (MvPolynomial ι ℚ ⧸ q)
  let f : MvPolynomial ι ℚ →+* K := (algebraMap _ K).comp (Ideal.Quotient.mk q)
  have : CharZero K := charZero_of_injective_ringHom (f.comp (algebraMap ℚ _)).injective
  have eq_zero_of_rat_mul_integral : ∀ r, f r = 0 ↔ r ∈ q := fun r => by
    rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have h_loc_19293 : ring_hom_condition_2 f := fun y => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι ℚ ⧸ q) y
    have hb' := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a, b, hb', rfl⟩
  exact ⟨K, inferInstance, inferInstance, _, coordinate_minimal_prime_condition T ρ hx hq h_loc_17231 f eq_zero_of_rat_mul_integral h_loc_19293⟩

end w_arith.V.EffectiveForm_1.Field
