import P.Tower_M76374
import P.DistLeOfRareResidueError_M26720

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1.PolynomialAdjunction
open SmoothCurve_1 hiding X
open Polynomial IntermediateField EquivariantVectorCovectorFamily
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable (F : Type) {K : Type} [Field F] [Field K] [Algebra F K] (O : Type) [CommRing O] [IsDomain O]
  [UniqueFactorizationMonoid O] [Algebra O F] [IsFractionRing O F] [Algebra O K] [IsScalarTower O F K] (x : K)

@[instance_reducible]
def subring_algebra : Algebra O[X] F⟮x⟯ := (aeval (AdjoinSimple.gen F x)).toAlgebra
@[instance_reducible]
def is_algebraic_of_integral_generators : Algebra O[X] K :=
  ((algebraMap F⟮x⟯ K).comp (aeval (AdjoinSimple.gen F x)).toRingHom).toAlgebra
attribute [local instance] subring_algebra
theorem tower_1 : letI := is_algebraic_of_integral_generators F O x; IsScalarTower O[X] F⟮x⟯ K :=
  letI := is_algebraic_of_integral_generators F O x; IsScalarTower.of_algebraMap_eq (fun _ => rfl)
theorem adjoin_polynomial_property (p : O[X]) : letI := is_algebraic_of_integral_generators F O x; algebraMap O[X] K p = aeval x p := by
  show algebraMap F⟮x⟯ K (aeval (AdjoinSimple.gen F x) p) = aeval x p
  have : IsScalarTower O F⟮x⟯ K := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply O F F⟮x⟯, ← IsScalarTower.algebraMap_apply F, ← IsScalarTower.algebraMap_apply]
  have h := aeval_algHom_apply (IsScalarTower.toAlgHom O F⟮x⟯ K) (AdjoinSimple.gen F x) p
  simpa using h.symm
theorem coe_algebra_map_eq_aeval_1 (p : O[X]) : ((algebraMap O[X] F⟮x⟯ p : F⟮x⟯) : K) = aeval x p :=
  adjoin_polynomial_property F O x p
theorem fin_cast_injective (hx : Transcendental F x) : Function.Injective (algebraMap O[X] F⟮x⟯) := by
  intro p q h
  have h' := congrArg (fun w : F⟮x⟯ => (w : K)) h
  have e : ∀ r : O[X], aeval x r = aeval x (r.map (algebraMap O F)) :=
    fun r => (aeval_map_algebraMap F x r).symm
  simp only [coe_algebra_map_eq_aeval_1] at h'
  rw [e p, e q] at h'
  exact Polynomial.map_injective _ (IsFractionRing.injective O F)
    ((transcendental_iff_injective.mp hx) h')
theorem exists_affine_germ_fraction (hx : Transcendental F x) : IsFractionRing O[X] F⟮x⟯ := by
  have : FaithfulSMul O[X] F⟮x⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (fin_cast_injective F O x hx)
  refine IsFractionRing.of_field _ _ fun w => ?_
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := F) (α := x) (w : K)).mp w.2
  obtain ⟨evr_100, hb1, h1⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors O) r
  obtain ⟨blm_100, hb2, h2⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors O) s
  refine ⟨C blm_100 * IsLocalization.integerNormalization (nonZeroDivisors O) r,
    C evr_100 * IsLocalization.integerNormalization (nonZeroDivisors O) s, ?_⟩
  apply Subtype.val_injective
  have e : ∀ t : O[X], aeval x t = aeval x (t.map (algebraMap O F)) :=
    fun t => (aeval_map_algebraMap F x t).symm
  have eva_108 : ∀ b ∈ nonZeroDivisors O, algebraMap F K (algebraMap O F b) ≠ 0 := by
    intro b hb
    rw [map_ne_zero_iff _ (algebraMap F K).injective,
      map_ne_zero_iff _ (IsFractionRing.injective O F)]
    exact nonZeroDivisors.ne_zero hb
  rw [IntermediateField.coe_div, coe_algebra_map_eq_aeval_1, coe_algebra_map_eq_aeval_1]
  simp only [map_mul, aeval_C]
  rw [e (IsLocalization.integerNormalization _ r), e (IsLocalization.integerNormalization _ s),
    h1, h2, hrs]
  rw [← algebraMap_smul F evr_100 r, ← algebraMap_smul F blm_100 s, map_smul, map_smul,
    Algebra.smul_def, Algebra.smul_def]
  simp only [IsScalarTower.algebraMap_apply O F K]
  rw [show ∀ u v A B : K, u * (v * A) / (v * (u * B)) = (u * v) * A / ((u * v) * B) by
    intros; ring_nf]
  rw [mul_div_mul_left _ _ (mul_ne_zero (eva_108 blm_100 hb2) (eva_108 evr_100 hb1))]
theorem finite_monomial_family_bound {z : K} (hz : z ∈ exists_seq_lift_with_algebraic_extension O x) : letI := is_algebraic_of_integral_generators F O x; IsIntegral O[X] z := by
  letI := is_algebraic_of_integral_generators F O x
  have hz' : IsIntegral (Algebra.adjoin O {x}) z := hz
  obtain ⟨f, hf, hfz⟩ := hz'
  have hmem : ∀ p : O[X], aeval x p ∈ Algebra.adjoin O {x} := fun p => by
    rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩
  let φ : O[X] →+* Algebra.adjoin O {x} := (aeval x).toRingHom.codRestrict _ hmem
  have hφ : Function.Surjective φ := by
    rintro ⟨w, hw⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hw
    obtain ⟨p, rfl⟩ := hw
    exact ⟨p, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic
    ((Polynomial.mem_lifts f).mpr (map_surjective φ hφ f)) hf
  refine ⟨q, hqm, ?_⟩
  have hcomp : algebraMap O[X] K = (algebraMap (Algebra.adjoin O {x}) K).comp φ := by
    exact RingHom.ext fun p => adjoin_polynomial_property F O x p
  rw [hcomp, ← eval₂_map, hq]
  exact hfz
theorem conj (hx : Transcendental F x) {y z : K} (hyL : y ∉ F⟮x⟯)
    (c p q : F⟮x⟯) (hc : y ^ 2 = c) (hz : letI := is_algebraic_of_integral_generators F O x; IsIntegral O[X] z)
    (h_loc_22856 : z = p + q * y) :
    (∃ P, algebraMap O[X] F⟮x⟯ P = 2 * p) ∧ ∃ N, algebraMap O[X] F⟮x⟯ N = p ^ 2 - q ^ 2 * c := by
  letI := is_algebraic_of_integral_generators F O x
  haveI := tower_1 F O x
  haveI := exists_affine_germ_fraction F O x hx
  by_cases hq : q = 0
  · subst hq
    have hp : IsIntegral O[X] p := by
      refine IsIntegral.tower_bot (algebraMap F⟮x⟯ K).injective ?_
      simpa [h_loc_22856] using hz
    obtain ⟨P, hP⟩ := IsIntegrallyClosed.isIntegral_iff.mp hp
    exact ⟨⟨2 * P, by rw [map_mul, map_ofNat, hP]⟩, P ^ 2, by rw [map_pow, hP]; ring⟩
  · set g : F⟮x⟯[X] := Polynomial.X ^ 2 - C (2 * p) * Polynomial.X + C (p ^ 2 - q ^ 2 * c)
      with h_arg_11927
    have hgm : g.Monic := by rw [h_arg_11927]; monicity!
    have hgd : g.natDegree = 2 := by rw [h_arg_11927]; compute_degree!
    have h_ne_zero_105 : aeval z g = 0 := by
      rw [h_arg_11927]
      have two : ((2 : F⟮x⟯) : K) = 2 := map_ofNat (algebraMap F⟮x⟯ K) 2
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
        IntermediateField.algebraMap_apply, two]
      rw [h_loc_22856]
      linear_combination (q : K) ^ 2 * hc
    have hzi : IsIntegral F⟮x⟯ z := ⟨g, hgm, by simpa [aeval_def] using h_ne_zero_105⟩
    have hnot : z ∉ (algebraMap F⟮x⟯ K).range := by
      rintro ⟨w, hw⟩
      apply hyL
      have hq' : (q : K) ≠ 0 := by exact_mod_cast hq
      have hy : y = (((w - p) / q : F⟮x⟯) : K) := by
        push_cast
        rw [eq_div_iff hq']
        have hw' : (w : K) = z := hw
        rw [hw', h_loc_22856]
        ring
      rw [hy]
      exact SetLike.coe_mem _
    have exists_weighted_homogeneous_monic_relation : 2 ≤ (minpoly F⟮x⟯ z).natDegree := by
      have h1 := minpoly.natDegree_pos hzi
      have h_loc_21736 : (minpoly F⟮x⟯ z).natDegree ≠ 1 :=
        fun h => hnot (minpoly.natDegree_eq_one_iff.mp h)
      omega
    have stable_subspace_of_commuting_span : g = minpoly F⟮x⟯ z :=
      eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hzi) hgm (minpoly.dvd _ _ h_ne_zero_105)
        (by rw [hgd]; exact exists_weighted_homogeneous_monic_relation)
    have is_unit_of_matrix_base_change := minpoly.isIntegrallyClosed_eq_field_fractions' F⟮x⟯ hz
    rw [← stable_subspace_of_commuting_span] at is_unit_of_matrix_base_change
    have c1 := congrArg (fun f => f.coeff 1) is_unit_of_matrix_base_change
    have c0 := congrArg (fun f => f.coeff 0) is_unit_of_matrix_base_change
    simp only [h_arg_11927, coeff_map, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X,
      coeff_C] at c1 c0
    norm_num at c1 c0
    refine ⟨⟨-(minpoly O[X] z).coeff 1, ?_⟩, ⟨(minpoly O[X] z).coeff 0, ?_⟩⟩
    · rw [map_neg]
      linear_combination c1
    · linear_combination -c0

variable {F O x} in
theorem exists_auxiliary_constant (blo_104 : witt_homogeneous_certificate.exists_derivation_intertwining_aeval) [CharZero K] {y : K} {h f : O[X]} (h2 : Prime (2 : O[X]))
    (hx : Transcendental F x) (hxy : adjoin F {x, y} = ⊤) (hy : y ^ 2 = aeval x (h ^ 2 + 4 * f)) (hyL : y ∉ F⟮x⟯)
    (hsq : Squarefree (h ^ 2 + 4 * f)) (hm : (h ^ 2 + 4 * f).Monic) (hH : polynomial_pair_condition_5 h f) :
    Module.Finite (Algebra.adjoin O {x}) (integralClosure (Algebra.adjoin O {x}) K) ∧
    (∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] exists_seq_lift_with_algebraic_extension O x)) ∧
    ∃ (δ : Derivation O (exists_seq_lift_with_algebraic_extension O x) (exists_seq_lift_with_algebraic_extension O x)) (m : x ∈ exists_seq_lift_with_algebraic_extension O x), (δ ⟨x, m⟩ : K) = -y ∧ relative_derivation_condition_1 δ ∧
      mordell_derivation_hypothesis δ := by
  classical
  letI := subring_algebra F O x
  haveI := exists_affine_germ_fraction F O x hx
  obtain ⟨v, wed_100⟩ : ∃ v, y = 2 * v + aeval x h := ⟨(y - aeval x h) / 2, by ring⟩
  have e : v ^ 2 + aeval x h * v = aeval x f := by
    rw [wed_100, map_add, map_mul, map_pow, map_ofNat] at hy
    linear_combination hy / 4
  have hc : y ^ 2 = ((algebraMap O[X] F⟮x⟯ (h ^ 2 + 4 * f) : F⟮x⟯) : K) := by rw [coe_algebra_map_eq_aeval_1, hy]
  have rep : ∀ z ∈ exists_seq_lift_with_algebraic_extension O x, ∃ p q : O[X], z = aeval x p + aeval x q * v := fun z hz => by
    obtain ⟨p, q, hpq⟩ := valued_subfield_property_2.exists_sum_variables_mul x hxy _ hc z
    obtain ⟨⟨P, hP⟩, N, hN⟩ := conj F O x hx hyL _ p q hc (finite_monomial_family_bound F O x hz) hpq
    have h_le_1978 : (2 * q) ^ 2 * algebraMap O[X] F⟮x⟯ (h ^ 2 + 4 * f) = algebraMap O[X] F⟮x⟯ (P ^ 2 - 4 * N) := by
      rw [map_sub, map_pow _ P, map_mul _ _ N, map_ofNat, hP, hN]; ring
    obtain ⟨Q, hQ⟩ := exists_integral_of_squarefree_mul_sq hsq h_le_1978
    rw [← hQ, ← map_pow, ← map_mul] at h_le_1978
    have h3 := fin_cast_injective F O x hx h_le_1978
    obtain ⟨S, hS⟩ := h2.dvd_of_dvd_pow (a := P + Q * h) (n := 2)
      ⟨P ^ 2 - 2 * N + P * Q * h - 2 * Q ^ 2 * f, by linear_combination h3⟩
    refine ⟨S, Q, ?_⟩
    have two : ((2 : F⟮x⟯) : K) = 2 := map_ofNat (algebraMap F⟮x⟯ K) 2
    have hP' : aeval x P = 2 * p := by rw [← coe_algebra_map_eq_aeval_1 F, hP, IntermediateField.coe_mul, two]
    have hQ' : aeval x Q = 2 * q := by rw [← coe_algebra_map_eq_aeval_1 F, hQ, IntermediateField.coe_mul, two]
    have hS' := congrArg (aeval x) hS
    rw [map_add, map_mul, map_mul, map_ofNat, hP', hQ'] at hS'
    rw [hpq, wed_100, hQ']
    linear_combination hS' / 2
  have combine_arithmetic_bounds : ∀ r : O[X], aeval x r ∈ Algebra.adjoin O {x} := fun r => aeval_mem_adjoin_singleton O x
  have homogeneous_relation_matrix : x ∈ exists_seq_lift_with_algebraic_extension O x :=
    isIntegral_algebraMap (x := (⟨x, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin O {x}))
  have mv : v ∈ exists_seq_lift_with_algebraic_extension O x := by
    show IsIntegral (Algebra.adjoin O {x}) v
    refine ⟨X ^ 2 + C ⟨_, combine_arithmetic_bounds h⟩ * X - C ⟨_, combine_arithmetic_bounds f⟩, by monicity!, ?_⟩
    simp [e]
  have co : ∀ p : O[X], ((aeval (⟨x, homogeneous_relation_matrix⟩ : exists_seq_lift_with_algebraic_extension O x) p : exists_seq_lift_with_algebraic_extension O x) : K) = aeval x p := fun p =>
    aeval_subalgebra_coe p _ _
  have H : QuadraticAlgebraPresentation h f (⟨x, homogeneous_relation_matrix⟩ : exists_seq_lift_with_algebraic_extension O x) ⟨v, mv⟩ := by
    refine ⟨fun b => ?_, fun {p q} h0 => ?_, Subtype.ext (by simpa [co] using e)⟩
    · obtain ⟨p, q, h⟩ := rep b b.2
      exact ⟨p, q, Subtype.ext (by simpa [co] using h)⟩
    · replace h0 : aeval x p + aeval x q * v = 0 := by simpa [co] using congrArg Subtype.val h0
      have inj : ∀ r : O[X], aeval x r = 0 → r = 0 := fun r hr =>
        fin_cast_injective F O x hx (Subtype.ext (by rw [coe_algebra_map_eq_aeval_1, coe_algebra_map_eq_aeval_1, hr, map_zero]))
      have mem : ∀ r : O[X], aeval x r ∈ F⟮x⟯ := fun r => coe_algebra_map_eq_aeval_1 F O x r ▸ SetLike.coe_mem _
      obtain rfl : q = 0 := by
        by_contra hq
        have hq' : aeval x q ≠ 0 := fun h0 => hq (inj q h0)
        have : v = -(aeval x p) / aeval x q := by
          field_simp
          linear_combination h0
        refine hyL ?_
        rw [wed_100, this, two_mul]
        have := div_mem (neg_mem (mem p)) (mem q)
        exact add_mem (add_mem this this) (mem h)
      exact ⟨inj p (by simpa using h0), rfl⟩
  obtain ⟨δ, d, hD, hN⟩ := H.aev_100 blo_104 hH
  refine ⟨⟨⟨{1, ⟨v, mv⟩}, Submodule.eq_top_iff'.2 fun z => ?_⟩⟩, fun k _ _ => H.dist_le_of_rare_residue_error hm k, δ, homogeneous_relation_matrix, ?_, hD, hN⟩
  · obtain ⟨p, q, hz⟩ := rep z z.2
    rw [Finset.coe_insert, Finset.coe_singleton, Submodule.mem_span_pair]
    exact ⟨⟨_, combine_arithmetic_bounds p⟩, ⟨_, combine_arithmetic_bounds q⟩, Subtype.ext (by simp [Algebra.smul_def, hz])⟩
  · rw [d, wed_100, ← co h, two_mul, two_mul]
    rfl

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1.PolynomialAdjunction
