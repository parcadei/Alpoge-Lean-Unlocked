import P.FinitePadicDifferentialData_M98757

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.EquivariantVectorCovectorFamily

open SmoothCurve_1 AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

theorem linear_forms_proportional_cross_mul {R M k : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.Projective R M] [CommRing k] [Algebra R k] (x y z : M) (a b c : R) (hc : c ≠ 0)
    (hx : c • x = a • z) (hy : c • y = b • z) (φ ψ : M →ₗ[R] k) :
    φ x * ψ y = φ y * ψ x := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R M›
  have h1 : c • s x = a • s z := by rw [← map_smul, hx, map_smul]
  have h2 : c • s y = b • s z := by rw [← map_smul, hy, map_smul]
  have key : ∀ i j, s x i * s y j = s x j * s y i := by
    intro i j
    have e1 := congrArg (· i) h1
    have e2 := congrArg (· j) h2
    have spe_100 := congrArg (· j) h1
    have finite_prime_condition_of_max_valuation_diff := congrArg (· i) h2
    simp only [Finsupp.smul_apply, smul_eq_mul] at e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff
    have h : (c * c) * (s x i * s y j - s x j * s y i) = 0 := by
      linear_combination (c * s y j) * e1 + (a * s z i) * e2 - (c * s y i) * spe_100 - (a * s z j) * finite_prime_condition_of_max_valuation_diff
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (mul_ne_zero hc hc)
    · exact sub_eq_zero.mp h
  set T := (s x).support ∪ (s y).support
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ v : M, (s v).support ⊆ T → ∀ χ : M →ₗ[R] k, χ v = ∑ i ∈ T, s v i • χ i := by
    intro v wed_100 χ
    have hv' : Finsupp.linearCombination R id (s v) = v := LinearMap.congr_fun hs v
    conv_lhs => rw [← hv']
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ wed_100 _ (by simp),
      map_sum]
    simp [map_smul]
  have h_loc_6446 : (s x).support ⊆ T := Finset.subset_union_left
  have hyT : (s y).support ⊆ T := Finset.subset_union_right
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad x h_loc_6446 φ, parabolic_lie_automorphism_exp_of_nilpotent_ad y hyT ψ, parabolic_lie_automorphism_exp_of_nilpotent_ad y hyT φ, parabolic_lie_automorphism_exp_of_nilpotent_ad x h_loc_6446 ψ, Finset.sum_mul_sum,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Algebra.smul_def]
  have h := congrArg (algebraMap R k) (key i j)
  simp only [map_mul] at h
  linear_combination (φ i * ψ j) * h

theorem formally_smooth_at_prime_of_away {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (p : Ideal B)
    [p.IsPrime] (r : B) (hr : r ∉ p)
    (h : Algebra.IsStandardSmoothOfRelativeDimension 1 A (Localization.Away r)) :
    Algebra.FormallySmooth A (Localization.AtPrime p) := by
  have hle : Submonoid.powers r ≤ p.primeCompl := by
    rw [Submonoid.powers_le]
    exact hr
  let : Algebra (Localization.Away r) (Localization.AtPrime p) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ (Submonoid.powers r) p.primeCompl hle
  have : IsScalarTower B (Localization.Away r) (Localization.AtPrime p) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _ hle
  have : IsLocalization ((p.primeCompl).map (algebraMap B (Localization.Away r)))
      (Localization.AtPrime p) :=
    IsLocalization.isLocalization_of_submonoid_le _ _ _ _ hle
  have : Algebra.FormallySmooth (Localization.Away r) (Localization.AtPrime p) :=
    Algebra.FormallySmooth.of_isLocalization
      ((p.primeCompl).map (algebraMap B (Localization.Away r)))
  have : IsScalarTower A (Localization.Away r) (Localization.AtPrime p) :=
    IsScalarTower.to₁₃₄ A B _ _
  have : Algebra.IsStandardSmooth A (Localization.Away r) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (H := h)
  have : Algebra.FormallySmooth A (Localization.Away r) := Algebra.Smooth.formallySmooth
  exact Algebra.FormallySmooth.comp A (Localization.Away r) _

theorem local_derivation_of_formally_smooth (h_arg_14714 : witt_homogeneous_certificate.polynomial_map_family_condition) (h_arg_11273 : witt_homogeneous_certificate.linear_system_solution_quot_size_bound) {A B : Type}
    [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] (δ : Derivation A B B)
    (hD : relative_derivation_condition_1 δ) (hδ : δ ≠ 0) (p : Ideal B) [p.IsPrime]
    [Algebra.FormallySmooth A (Localization.AtPrime p)] (hp : ∀ b, δ b ∈ p) : False := by
  let R := Localization.AtPrime p
  let k := IsLocalRing.ResidueField R
  obtain ⟨d, d', u, f, eva_108⟩ := h_arg_14714 A B δ hD k (fun b => by
    rw [IsScalarTower.algebraMap_apply B R k, IsLocalRing.ResidueField.algebraMap_eq,
      IsLocalRing.residue_eq_zero_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R p _).mpr (hp b))
  obtain ⟨g, hg⟩ : ∃ g, δ g ≠ 0 := by
    by_contra h
    push Not at h
    exact hδ (Derivation.ext h)
  have : Algebra.FormallyEtale B R := Algebra.FormallyEtale.of_isLocalization p.primeCompl
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A B R
  let ext : Derivation A B k → (Ω[R⁄A] →ₗ[R] k) := fun d =>
    (d.liftKaehlerDifferential.liftBaseChange R) ∘ₗ e.symm.toLinearMap
  have ring_hom_ext_of_surjective_mod : ∀ (d : Derivation A B k) b,
      ext d (KaehlerDifferential.D A R (algebraMap B R b)) = d b := by
    intro d b
    simp [ext, e, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  let transform_bivariate := (KaehlerDifferential.D A R).compAlgebraMap B
  have h_loc_16502 : ∀ v w, algebraMap B R (δ v) • KaehlerDifferential.D A R (algebraMap B R w) =
      algebraMap B R (δ w) • KaehlerDifferential.D A R (algebraMap B R v) := by
    intro v w
    have := h_arg_11273 A B δ hD Ω[R⁄A] transform_bivariate v w
    simpa [transform_bivariate, algebraMap_smul] using this
  have inj : Function.Injective (algebraMap B R) :=
    IsLocalization.injective R (Ideal.primeCompl_le_nonZeroDivisors p)
  have hc : algebraMap B R (δ g) ≠ 0 := (map_ne_zero_iff _ inj).mpr hg
  have := linear_forms_proportional_cross_mul _ _ _ _ _ _ hc (h_loc_16502 g u) (h_loc_16502 g f) (ext d) (ext d')
  rw [ring_hom_ext_of_surjective_mod, ring_hom_ext_of_surjective_mod, ring_hom_ext_of_surjective_mod, ring_hom_ext_of_surjective_mod] at this
  exact eva_108 this

theorem geometric_valuation_extension : valuation_reduction_condition_3 := by
  intro h_arg_14714 h_arg_11273 hSub A B _ _ _ _ δ hD hδ p _
  constructor
  · intro eval2_smul_of_is_homogeneous
    by_contra hno
    push Not at hno
    exact local_derivation_of_formally_smooth h_arg_14714 h_arg_11273 δ hD hδ p (fun b => by simpa using hno b)
  · rintro ⟨b, hb⟩
    obtain ⟨r, hr, hst⟩ := hSub A B δ hD p inferInstance ⟨b, hb⟩
    exact formally_smooth_at_prime_of_away p r hr hst

end w_arith.ValuedFieldExtensions_5.EquivariantVectorCovectorFamily
