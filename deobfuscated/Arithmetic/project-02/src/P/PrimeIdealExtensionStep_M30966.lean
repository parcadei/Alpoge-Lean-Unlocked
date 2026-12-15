import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace polynomial_conversion_property
open MvPolynomial

section
variable {A : Type} [CommRing A]

def mem_valuation_subring_of_monic (f : MvPolynomial (Fin 2) A) : Algebra.Presentation A (plane_curve_algebra f) (Fin 2) (Fin 1) where
  __ := Algebra.Generators.naive (I := Ideal.span {f})
  relation := ![f]
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_naive]
    simp

theorem aeval_eq_quotient_mk (f p : MvPolynomial (Fin 2) A) :
    aeval (mem_valuation_subring_of_monic f).val p = Ideal.Quotient.mk (Ideal.span {f}) p := by
  rw [← Ideal.Quotient.mkₐ_eq_mk A, aeval_unique (Ideal.Quotient.mkₐ A (Ideal.span {f}))]
  rfl

theorem relation_eq_jacobian_det (f p : MvPolynomial (Fin 2) A) :
    auxiliary_polynomial_transform (mem_valuation_subring_of_monic f).relation p = pderiv 0 p * pderiv 1 f - pderiv 1 p * pderiv 0 f := by
  simp [auxiliary_polynomial_transform, Matrix.det_fin_two, mem_valuation_subring_of_monic]

end

section
variable {A : Type} [CommRing A]

abbrev binary_constant (a : A) : MvPolynomial (Fin 2) A :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C a

def edge_change_aut (a : A) : plane_curve_algebra (binary_constant a) →ₐ[A] A ⧸ Ideal.span {a} :=
  Ideal.Quotient.liftₐ _ (aeval fun _ => 0) fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    simp

theorem edge_change_quotient_eq_eval_zero (a : A) (p : MvPolynomial (Fin 2) A) :
    edge_change_aut a (Ideal.Quotient.mk _ p) = aeval (fun _ => 0) p := rfl

theorem prime_ideal_extension_step (blo_104 : exists_derivation_intertwining_aeval) (a : A) :
    ∃ δ : Derivation A (plane_curve_algebra (binary_constant a)) (plane_curve_algebra (binary_constant a)), relative_derivation_condition_1 δ ∧ mordell_derivation_hypothesis δ ∧
      (Ideal.span (Set.range δ) = ⊤ ↔ IsUnit a) := by
  obtain ⟨δ, hδ⟩ := blo_104 A (plane_curve_algebra (binary_constant a)) 1 (mem_valuation_subring_of_monic (binary_constant a))
  have key : ∀ p, δ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _
      (pderiv 0 p * MvPolynomial.X 0 - pderiv 1 p * MvPolynomial.X 1) := by
    intro p
    have := hδ p
    rw [aeval_eq_quotient_mk, aeval_eq_quotient_mk, relation_eq_jacobian_det] at this
    rw [this]
    simp
  have hx : ∀ i, Ideal.Quotient.mk _ (MvPolynomial.X i) ∈ Ideal.span (Set.range δ) := by
    have h0 := Ideal.subset_span (s := Set.range δ) ⟨Ideal.Quotient.mk _ (MvPolynomial.X 0), rfl⟩
    have h1 := Ideal.subset_span (s := Set.range δ) ⟨Ideal.Quotient.mk _ (MvPolynomial.X 1), rfl⟩
    rw [key] at h0 h1
    have h_loc_21736 := (Ideal.span (Set.range δ)).neg_mem h1
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h_loc_21736
  refine ⟨δ, ⟨1, mem_valuation_subring_of_monic (binary_constant a), hδ⟩, ?_, ?_⟩
  · have hcomp : (Ideal.Quotient.mkₐ A (Ideal.span (Set.range δ))).comp
        (Ideal.Quotient.mkₐ A (Ideal.span {binary_constant a})) =
        (Algebra.ofId A _).comp (aeval fun _ => (0 : A)) := by
      ext i
      simpa [Ideal.Quotient.eq_zero_iff_mem] using hx i
    refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId A _) ?_
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨aeval (fun _ => (0 : A)) p, (AlgHom.congr_fun hcomp p).symm⟩
  · constructor
    · intro h
      have hle : Ideal.span (Set.range δ) ≤ RingHom.ker (edge_change_aut a).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨b, rfl⟩
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [SetLike.mem_coe, RingHom.mem_ker, key]
        change edge_change_aut a _ = 0
        rw [edge_change_quotient_eq_eval_zero]
        simp
      have h1 := hle (h ▸ Submodule.mem_top : (1 : plane_curve_algebra (binary_constant a)) ∈ Ideal.span (Set.range δ))
      rw [RingHom.mem_ker, map_one] at h1
      rw [← Ideal.span_singleton_eq_top, ← Ideal.Quotient.zero_eq_one_iff, h1]
    · intro hu
      apply Ideal.eq_top_of_isUnit_mem _ (hx 0)
      have hm : Ideal.Quotient.mk (Ideal.span {binary_constant a}) (MvPolynomial.X 0) *
          Ideal.Quotient.mk _ (MvPolynomial.X 1) = Ideal.Quotient.mk _ (MvPolynomial.C a) := by
        rw [← map_mul, Ideal.Quotient.eq]
        exact Ideal.subset_span rfl
      have hu' := hu.map ((Ideal.Quotient.mk (Ideal.span {binary_constant a})).comp MvPolynomial.C)
      rw [RingHom.comp_apply, ← hm] at hu'
      exact isUnit_of_mul_isUnit_left hu'
end

section

abbrev rational_bivariate_polynomial_2 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3

def exists_dual_coordinate_expansion (c : ℚ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] DualNumber ℚ := aeval ![0, c • DualNumber.eps]

theorem scaled_epsilon_sq_eq_zero (c : ℚ) : (c • DualNumber.eps : DualNumber ℚ) ^ 2 = 0 := by
  rw [sq, smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero]

theorem eval_second_variable_eq_smul_eps (c : ℚ) : exists_dual_coordinate_expansion c (MvPolynomial.X 1) = c • DualNumber.eps := by
  simp [exists_dual_coordinate_expansion]

theorem basis_fraction_presentation (c : ℚ) : exists_dual_coordinate_expansion c rational_bivariate_polynomial_2 = 0 := by
  simp [exists_dual_coordinate_expansion, rational_bivariate_polynomial_2, pow_succ]

theorem dual_eval_first_partial_eq_zero (c : ℚ) : exists_dual_coordinate_expansion c (pderiv 0 rational_bivariate_polynomial_2) = 0 := by
  simp [exists_dual_coordinate_expansion, rational_bivariate_polynomial_2]

theorem dual_eval_second_partial_eq_zero (c : ℚ) : exists_dual_coordinate_expansion c (pderiv 1 rational_bivariate_polynomial_2) = 0 := by
  simp [exists_dual_coordinate_expansion, rational_bivariate_polynomial_2, scaled_epsilon_sq_eq_zero]

def galois_basis_transform (c : ℚ) : plane_curve_algebra rational_bivariate_polynomial_2 →ₐ[ℚ] DualNumber ℚ :=
  Ideal.Quotient.liftₐ _ (exists_dual_coordinate_expansion c) fun x hx => by
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul, basis_fraction_presentation, mul_zero]

theorem basis_transform_quotient_eq_dual_eval (c : ℚ) (p : MvPolynomial (Fin 2) ℚ) :
    galois_basis_transform c (Ideal.Quotient.mk _ p) = exists_dual_coordinate_expansion c p := rfl

theorem filtered_independent_frame (blo_104 : exists_derivation_intertwining_aeval) :
    ∃ δ : Derivation ℚ (plane_curve_algebra rational_bivariate_polynomial_2) (plane_curve_algebra rational_bivariate_polynomial_2), relative_derivation_condition_1 δ ∧ ¬ mordell_derivation_hypothesis δ := by
  obtain ⟨δ, hδ⟩ := blo_104 ℚ (plane_curve_algebra rational_bivariate_polynomial_2) 1 (mem_valuation_subring_of_monic rational_bivariate_polynomial_2)
  have key : ∀ p, δ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _
      (pderiv 0 p * pderiv 1 rational_bivariate_polynomial_2 - pderiv 1 p * pderiv 0 rational_bivariate_polynomial_2) := by
    intro p
    have := hδ p
    rw [aeval_eq_quotient_mk, aeval_eq_quotient_mk, relation_eq_jacobian_det] at this
    exact this
  refine ⟨δ, ⟨1, mem_valuation_subring_of_monic rational_bivariate_polynomial_2, hδ⟩, fun hN => ?_⟩
  have hle : ∀ c, Ideal.span (Set.range δ) ≤ RingHom.ker (galois_basis_transform c).toRingHom := by
    intro c
    rw [Ideal.span_le]
    rintro _ ⟨b, rfl⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [SetLike.mem_coe, RingHom.mem_ker, key]
    change galois_basis_transform c _ = 0
    rw [basis_transform_quotient_eq_dual_eval, map_sub, map_mul, map_mul, dual_eval_first_partial_eq_zero, dual_eval_second_partial_eq_zero, mul_zero, mul_zero, sub_zero]
  let g : ℚ → (plane_curve_algebra rational_bivariate_polynomial_2 ⧸ Ideal.span (Set.range δ)) →ₐ[ℚ] DualNumber ℚ := fun c =>
    Ideal.Quotient.liftₐ _ (galois_basis_transform c) fun x hx => hle c hx
  let I : Ideal (DualNumber ℚ) := Ideal.span {DualNumber.eps}
  have hI : IsNilpotent I := ⟨2, by
    rw [Ideal.span_singleton_pow, sq, DualNumber.eps_mul_eps, Ideal.zero_eq_bot,
      Ideal.span_singleton_eq_bot]⟩
  have hmem : ∀ c : ℚ, c • DualNumber.eps ∈ I := fun c => by
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hcomp : (Ideal.Quotient.mkₐ ℚ I).comp (exists_dual_coordinate_expansion 1) = (Ideal.Quotient.mkₐ ℚ I).comp (exists_dual_coordinate_expansion 2) := by
    ext i
    fin_cases i
    · simp [exists_dual_coordinate_expansion]
    · change Ideal.Quotient.mk I (exists_dual_coordinate_expansion 1 (MvPolynomial.X 1)) =
        Ideal.Quotient.mk I (exists_dual_coordinate_expansion 2 (MvPolynomial.X 1))
      rw [eval_second_variable_eq_smul_eps, eval_second_variable_eq_smul_eps, Ideal.Quotient.eq_zero_iff_mem.mpr (hmem 1),
        Ideal.Quotient.eq_zero_iff_mem.mpr (hmem 2)]
  have : Algebra.FormallyUnramified ℚ (plane_curve_algebra rational_bivariate_polynomial_2 ⧸ Ideal.span (Set.range δ)) := hN
  have heq : g 1 = g 2 := by
    refine Algebra.FormallyUnramified.ext (I := I) hI fun z => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact AlgHom.congr_fun hcomp p
  have h12 := congrArg TrivSqZeroExt.snd
    (AlgHom.congr_fun heq (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MvPolynomial.X 1))))
  change TrivSqZeroExt.snd (exists_dual_coordinate_expansion 1 (MvPolynomial.X 1)) =
    TrivSqZeroExt.snd (exists_dual_coordinate_expansion 2 (MvPolynomial.X 1))
    at h12
  rw [eval_second_variable_eq_smul_eps, eval_second_variable_eq_smul_eps] at h12
  norm_num at h12

end
end polynomial_conversion_property

theorem polynomial_conversion_property : core_condition_25 := by
  intro _ blo_104
  refine ⟨fun A _ a f hf => ?_, fun f hf => ?_⟩
  · subst hf
    exact polynomial_conversion_property.prime_ideal_extension_step blo_104 a
  · subst hf
    exact polynomial_conversion_property.filtered_independent_frame blo_104

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
