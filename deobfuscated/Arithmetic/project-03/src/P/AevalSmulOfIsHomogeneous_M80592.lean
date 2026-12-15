module

public import P.MonicThetaRelationForDivergence_M19684

@[expose] public section

namespace w_arith.AbelianHeights_1.dedekind_fiber

open MvPolynomial w_arith.AbelianHeights_1

private theorem aeval_smul_of_is_homogeneous {σ : Type*} {p : MvPolynomial σ ℚ} {m : ℕ}
    (hp : p.IsHomogeneous m) (κ : ℂ) (v : σ → ℂ) :
    aeval (κ • v) p = κ ^ m * aeval v p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum, MvPolynomial.aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : (d.sum fun _ e => e) = m := by
    simpa [Finsupp.weight_apply] using hp (mem_support_iff.mp hd)
  rw [Finsupp.sum] at exists_weighted_homogeneous_monic_relation
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod_mul]
  have ten_101 : (d.prod fun _ e => κ ^ e) = κ ^ m := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  rw [ten_101]
  ring

private theorem eval_weighted_homogeneous_coeffs {σ : Type*} {q : Polynomial (MvPolynomial σ ℚ)} {k : ℕ}
    (hq : ∀ i, (q.coeff i).IsHomogeneous (k * (q.natDegree - i))) (κ : ℂ) (v : σ → ℂ) (W : ℂ) :
    (q.map (aeval (R := ℚ) (κ • v)).toRingHom).eval W =
      ∑ i ∈ Finset.range (q.natDegree + 1),
        κ ^ (k * (q.natDegree - i)) * aeval v (q.coeff i) * W ^ i := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_smul_of_is_homogeneous (hq i)]

private theorem homogeneous_root_bound {σ : Type*} {q : Polynomial (MvPolynomial σ ℚ)}
    {k : ℕ} (hk : 0 < k) (h_monic_17 : q.Monic)
    (hq : ∀ i, (q.coeff i).IsHomogeneous (k * (q.natDegree - i))) (v : σ → ℂ) {W : ℂ}
    (h : (q.map (aeval (R := ℚ) ((0 : ℂ) • v)).toRingHom).eval W = 0) : W = 0 := by
  rw [eval_weighted_homogeneous_coeffs hq, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add] at h
  · simp only [Nat.sub_self, mul_zero, pow_zero, h_monic_17.coeff_natDegree, map_one, one_mul] at h
    exact eq_zero_of_pow_eq_zero h
  · intro i hi
    have : k * (q.natDegree - i) ≠ 0 :=
      (Nat.mul_pos hk (Nat.sub_pos_of_lt (Finset.mem_range.mp hi))).ne'
    rw [zero_pow this, zero_mul, zero_mul]

private theorem homogeneous_root_rescale {σ : Type*} {q : Polynomial (MvPolynomial σ ℚ)} {k : ℕ}
    (hq : ∀ i, (q.coeff i).IsHomogeneous (k * (q.natDegree - i))) {κ : ℂ} (hκ : κ ≠ 0)
    (v : σ → ℂ) {W : ℂ} (h : (q.map (aeval (R := ℚ) (κ • v)).toRingHom).eval W = 0) :
    (q.map (aeval (R := ℚ) v).toRingHom).eval (W / κ ^ k) = 0 := by
  rw [eval_weighted_homogeneous_coeffs hq] at h
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  have hmul : κ ^ (k * q.natDegree) *
      ∑ i ∈ Finset.range (q.natDegree + 1), aeval v (q.coeff i) * (W / κ ^ k) ^ i = 0 := by
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hsplit : k * q.natDegree = k * (q.natDegree - i) + k * i := by
      rw [← mul_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    rw [hsplit, pow_add, div_pow, ← pow_mul]
    field_simp
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hκ)

theorem exists_homogeneous_annihilator {g M : ℕ}
    (h : ∀ f : Frame g M, ∃ q : Polynomial (MvPolynomial (Der_100 g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (matrix_size_bound_3 g * (q.natDegree - i))) ∧
      ∀ τ, Siegel_1 τ →
        (q.map (aeval (R := ℚ) (theta_value_at_level M τ)).toRingHom).eval (derivation_divergence M τ f) = 0) :
    matrix_dimension_condition g M := by
  intro τ hτ L _ _ i y ⟨κ, hκ⟩
  choose q h_monic_17 hhom scaled_root_bound using h
  have hk : 0 < matrix_size_bound_3 g := by unfold matrix_size_bound_3; omega
  have h_loc_21052 (f : Frame g M) :
      ((q f).map (aeval (R := ℚ) (κ • (i ∘ y))).toRingHom).eval (derivation_divergence M τ f) = 0 := by
    rw [← hκ]
    exact scaled_root_bound f τ hτ
  let := i.toAlgebra
  let α : Frame g M → ℂ := fun f => derivation_divergence M τ f / κ ^ matrix_size_bound_3 g
  have hint (f : Frame g M) : IsIntegral L (α f) := by
    by_cases h_loc_8506 : κ = 0
    · simp [α, h_loc_8506, zero_pow hk.ne', isIntegral_zero]
    refine ⟨(q f).map (aeval (R := ℚ) y).toRingHom, (h_monic_17 f).map _, ?_⟩
    have key := homogeneous_root_rescale (hhom f) h_loc_8506 (i ∘ y) (h_loc_21052 f)
    rw [Polynomial.eval_map] at key
    rw [Polynomial.eval₂_map]
    convert key using 2
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun c => ?_) <;>
      simp [RingHom.algebraMap_toAlgebra]
  let L' := IntermediateField.adjoin L (Set.range α)
  have : FiniteDimensional L L' :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨f, rfl⟩; exact hint f)
  have : NumberField L' := NumberField.of_module_finite L L'
  refine ⟨L', inferInstance, inferInstance, inferInstance, L'.val.toRingHom,
    fun f => ⟨α f, IntermediateField.subset_adjoin L _ ⟨f, rfl⟩⟩, RingHom.ext fun _ => rfl,
    κ ^ matrix_size_bound_3 g, funext fun f => ?_⟩
  change derivation_divergence M τ f = κ ^ matrix_size_bound_3 g * (derivation_divergence M τ f / κ ^ matrix_size_bound_3 g)
  by_cases h_loc_8506 : κ = 0
  · have hW := homogeneous_root_bound hk (h_monic_17 f) (hhom f) (i ∘ y) (h_loc_8506 ▸ h_loc_21052 f)
    simp [hW]
  · rw [mul_div_cancel₀ _ (pow_ne_zero _ h_loc_8506)]

theorem polynomial_lifting_condition_holds : polynomial_lifting_condition_10 := by
  intro H g hg
  obtain ⟨M₀, h_loc_3537, hH⟩ := H g hg
  exact ⟨M₀, h_loc_3537, fun M hM hdvd => exists_homogeneous_annihilator (hH M hM hdvd)⟩

end w_arith.AbelianHeights_1.dedekind_fiber
