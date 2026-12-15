import P.ExistsBoundedCounterexampleCondition_M67839

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.cross_ratios_in_subfield
open Matrix finite_scale_index.RationalBoxApproximation finite_scale_index.fib_100

theorem bounded_embedding_mul (lv : F.CanonicalHeights_1) (fn : galois_level_hom_compatibility) (tendsto_padic_of_pow_dvd_sub : polynomial_approximation_condition) : prime_polynomial_condition_7 := fun D D₁ C C₁ f ι Ω σ y u v b m m' N q => by
  refine ⟨?_, tendsto_padic_of_pow_dvd_sub _ _ _ _ _ _ m' Ω b.exists_common_valuation_denominator N q⟩
  obtain ⟨β, evr_100, blm_100, def_100⟩ := fn _ _ C C₁ σ _ _ _ _ _ _ b.hom m m'
  obtain ⟨w, -, triple_sub_one_mul_eq_zero, c, -⟩ := C.wf _ _ _ _ m
  obtain ⟨w', -, v3, c', -⟩ := C₁.wf _ _ _ _ m'
  obtain ⟨u', i, j⟩ := C.inv _ _ _ _ m
  rw [scaled_compatibility_iff_intertwines c c'] at blm_100
  obtain ⟨B, rfl⟩ := exists_integral_matrix_lift ((representation_sequence_condition.mul c' (.const ι)).mul (C.wf _ _ _ _ i).2.2.2.1) (β := β) (by
    rw [surjective_intertwiner_comp_automorphism, surjective_intertwiner_comp_automorphism, parabolic_lie_automorphism_transform, blm_100, Matrix.mul_assoc, ← surjective_intertwiner_comp_automorphism, map_ad_mul_transform fun N p => reverse_mul_congruent_one (j N p), assemble_one_eq_one, Matrix.mul_one])
  rw [← parabolic_lie_automorphism_transform, ← parabolic_lie_automorphism_transform, ← surjective_intertwiner_comp_automorphism, ← surjective_intertwiner_comp_automorphism, ← conjugate_period_lattice_iff_local (representation_sequence_condition.mul c' (.const ι)) ((representation_sequence_condition.const B).mul c)] at blm_100
  suffices B = ι from this ▸ blm_100 N q
  let Ψ := fun X : InvolutionPreservingRepresentation D₁.n D.n ℤ => ∑ k : Fin f.natDegree, (Ω ^ (k : ℕ) * X).mulVecLin ∘ₗ
    LinearMap.proj (R := ℤ) (φ := fun _ : Fin f.natDegree => complex_coordinate_condition D.n ℤ) k
  have ψ : ∀ X a, Ψ X a = ∑ k : Fin f.natDegree, Ω ^ (k : ℕ) *ᵥ X *ᵥ a k := fun X a => by simp [Ψ]
  let E := LinearEquiv.ofBijective (Ψ ι) ((funext (ψ ι) : ⇑(Ψ ι) = _) ▸ b.bas)
  obtain ⟨g, hg⟩ : ∃ g : transform_compatible D₁.n ℤ, ∀ a, g *ᵥ Ψ ι a = Ψ B a :=
    ⟨LinearMap.toMatrix' (Ψ B ∘ₗ E.symm), fun a => (LinearMap.toMatrix'_mulVec _ _).trans (congrArg (Ψ B) (E.symm_apply_apply a))⟩
  have g1 : ∀ (r : ℕ) a, g *ᵥ Ω ^ r *ᵥ ι *ᵥ a = Ω ^ r *ᵥ B *ᵥ a := fun r a => by
    have e := (Polynomial.aeval_modByMonic_eq_self_of_root (p := .X ^ r) b.rel.2).symm
    rw [← Polynomial.sum_modByMonic_coeff b.rel.1 Polynomial.degree_le_natDegree, map_pow, Polynomial.aeval_X, map_sum] at e
    simp only [Polynomial.aeval_monomial, ← Algebra.smul_def] at e
    simpa only [ψ, e, sum_mulVec, smul_mulVec, mulVec_smul] using hg fun k => (Polynomial.X ^ r %ₘ f).coeff k • a
  have o : ∀ (r : ℕ) x z, ad D₁.L ℤ x *ᵥ Ω ^ r *ᵥ z = Ω ^ r *ᵥ ad D₁.L ℤ x *ᵥ z := fun r x z => by
    rw [mulVec_mulVec, mulVec_mulVec, (Commute.pow_left (b.exists_common_valuation_denominator x) r).eq]
  have h0 : ∀ {X : InvolutionPreservingRepresentation D₁.n D.n ℤ}, D.Hom D₁ (pairing_condition_of_abs_det_le X) → ∀ (r t : ℕ) a c, ad D₁.L ℤ (Ω ^ r *ᵥ X *ᵥ a) *ᵥ Ω ^ t *ᵥ X *ᵥ c =
      Ω ^ (t + r) *ᵥ X *ᵥ ad D.L ℤ a *ᵥ c := fun {X} h r t a c => by
    have : X * ad D.L ℤ a = ad D₁.L ℤ (X *ᵥ a) * X := Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (by
      simp only [Matrix.map_mul, map_matrix_ad, map_matrix_mul_vec_1]; exact h.1 (Int.castRingHom ℚ ∘ a))
    rw [o, L.ad_mul_vec_eq_neg_swap, o, L.ad_mul_vec_eq_neg_swap (X *ᵥ c), mulVec_neg, mulVec_neg, mulVec_neg, neg_neg, mulVec_mulVec c,
      ← this, ← mulVec_mulVec, pow_add, ← mulVec_mulVec]
  have g2 : L.SurjectiveParabolicLieEndomorphism D₁.L g := fun x => ext_iff_mulVec.2 fun z => by
    obtain ⟨a, rfl⟩ := b.bas.2 x
    obtain ⟨c, rfl⟩ := b.bas.2 z
    simp only [← mulVec_mulVec, L.ad_eq_structure_matrix, map_sum, mulVec_sum, sum_mulVec, g1]
    simp only [← L.ad_eq_structure_matrix, h0 b.hom, h0 evr_100, g1]
  have lift_compatibility_of_intertwining : ConjugatePeriodLattice 3 g 1 := fun i j => by
    obtain ⟨a, e⟩ := b.bas.2 (Pi.single j 1)
    have t : ConjugatePeriodLattice 3 B ι := by
      have := conjugate_period_lattice_trans (is_symm_congr (conjugate_period_lattice_mul conjugate_period_lattice_refl triple_sub_one_mul_eq_zero)) (conjugate_period_lattice_trans (is_symm_congr (blm_100 3 three_pos)) (conjugate_period_lattice_mul v3 conjugate_period_lattice_refl))
      rwa [Matrix.mul_one, Matrix.one_mul] at this
    rw [show (g - 1) i j = ((g - 1) *ᵥ Pi.single j 1) i by simp, ← e, mulVec_sum, Finset.sum_apply]
    refine Finset.dvd_sum fun k _ => ?_
    rw [sub_mulVec, one_mulVec, g1, mulVec_mulVec, mulVec_mulVec]
    exact dvd_mul_vec_sub_1 (conjugate_period_lattice_mul conjugate_period_lattice_refl t) _ i
  have level_subgroup_of_matrix_and_polynomial : g * ι = B := ext_iff_mulVec.2 fun a => by simpa using g1 0 a
  have polynomial_bound_of_joint_filtration : exists_positive_trace_ratio (pairing_condition_of_abs_det_le g) *ᵥ exists_positive_trace_ratio (pairing_condition_of_abs_det_le ι) *ᵥ y = exists_positive_trace_ratio (pairing_condition_of_abs_det_le ι) *ᵥ y := by
    rw [mulVec_mulVec, ← matrix_transform_mul_1, ← coordinate_map_mul_vec, level_subgroup_of_matrix_and_polynomial]
    exact def_100.symm
  obtain ⟨γ, t, rfl⟩ := (integer_bound_of_canonical_heights lv D₁).1 g ⟨(isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => by
    have := congrArg det (local_conjugacy_of_period_lattice.1 lift_compatibility_of_intertwining)
    rw [← Int.cast_det, Int.cast_eq_zero] at z
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero, map_one, det_one] at this
    exact absurd this (by decide)), map_ad_intertwining (Int.castRingHom ℚ) g2⟩ _ w' (polynomial_bound_of_joint_filtration.symm ▸ w')
  rw [← level_subgroup_of_matrix_and_polynomial, (integer_bound_of_canonical_heights lv D₁).2 γ (((lv D₁ 3).1 γ).2 ⟨algebraic_adjoin_of_dimension_gap lv t, lift_compatibility_of_intertwining⟩) _ w' (local_approximation_bound.action_matrix_mul_vec γ ▸ polynomial_bound_of_joint_filtration), Units.val_one, Matrix.one_mul]

end finite_scale_index.cross_ratios_in_subfield
