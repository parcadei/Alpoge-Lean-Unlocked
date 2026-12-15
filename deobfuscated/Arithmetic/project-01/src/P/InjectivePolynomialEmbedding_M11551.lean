module
public import P.MemIdealIffAevalEqZero_M93806
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial
open scoped TensorProduct

variable {g M : ℕ}

abbrev WeightedGenerators.weighted_generator_algebra (P : WeightedGenerators g M) : Subalgebra ℤ P.exists_factor_cyclic_quotient :=
  Algebra.adjoin ℤ {Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inr P.root))}

private theorem algebraically_closed_extension_comparison {A L L' : Type} [CommRing A] [Countable A] [Field L] [Field L']
    [IsAlgClosed L] [IsAlgClosed L'] [iL : Algebra A L] [h_arg_2496 : Algebra A L'] [fL : FaithfulSMul A L]
    [fL' : FaithfulSMul A L'] (hL : Cardinal.aleph0 < Cardinal.mk L) (h_mem_1872 : Cardinal.mk L = Cardinal.mk L') :
    Nonempty (L ≃ₐ[A] L') := by
  have : IsDomain A := (FaithfulSMul.algebraMap_injective A L).isDomain _
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis A L'
  have h1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    (Cardinal.mk_le_aleph0 (α := A)) hL
  have h2 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    (Cardinal.mk_le_aleph0 (α := A)) (h_mem_1872 ▸ hL)
  obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.eq.1 (h1.symm.trans (h_mem_1872.trans h2))
  let E : Algebra.adjoin A (Set.range ((↑) : s → L)) ≃ₐ[A] Algebra.adjoin A (Set.range ((↑) : t → L')) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv A e).trans ht.1.aevalEquiv)
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  refine ⟨AlgEquiv.ofRingEquiv (f := IsAlgClosure.equivOfEquiv L L' E.toRingEquiv) fun a => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap L L' E.toRingEquiv (algebraMap A _ a)
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes] at h
  exact h

private theorem tensor_domain_of_algebra_equiv {R B C C' : Type*} [CommRing R] [CommRing B] [CommRing C]
    [CommRing C'] [Algebra R B] [iC : Algebra R C] [h_arg_10160 : Algebra R C'] (e : C ≃ₐ[R] C')
    [IsDomain (C' ⊗[R] B)] : IsDomain (C ⊗[R] B) :=
  (Algebra.TensorProduct.congr e AlgEquiv.refl).toMulEquiv.isDomain _

private theorem exists_common_denominator_of_log_height {ι : Type*} (s : Finset ι) (v : ι → relative_polynomial g)
    (wed_100 : ∀ i, v i ∈ level_function_field g M) :
    ∃ d ∈ relative_polynomial_subalgebra g M, d ≠ 0 ∧ ∀ i ∈ s, d * v i ∈ relative_polynomial_subalgebra g M := by
  classical
  have nonvanishing_on_closed_ball_of_frequently : ∀ y ∈ Subring.closure (relative_polynomial_subalgebra g M : Set (relative_polynomial g)), y ∈ relative_polynomial_subalgebra g M :=
    fun y hy => (Subring.closure_le (t := (relative_polynomial_subalgebra g M).toSubring)).2 (fun x hx => hx) hy
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | insert a s ha ih =>
    obtain ⟨d, hd, has_matrix_derivative_at_ratio, hds⟩ := ih
    obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 (wed_100 a)
    by_cases h_loc_8439 : z = 0
    · refine ⟨d, hd, has_matrix_derivative_at_ratio, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hyz, h_loc_8439, div_zero, mul_zero]; exact zero_mem _
      · exact hds i hi
    · refine ⟨d * z, mul_mem hd (nonvanishing_on_closed_ball_of_frequently z hz), mul_ne_zero has_matrix_derivative_at_ratio h_loc_8439, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hyz, mul_assoc, mul_div_cancel₀ _ h_loc_8439]; exact mul_mem hd (nonvanishing_on_closed_ball_of_frequently y hy)
      · rw [mul_comm d z, mul_assoc]; exact mul_mem (nonvanishing_on_closed_ball_of_frequently z hz) (hds i hi)

private theorem linear_independent_over_complex (log_height_rat_cast_le_1 : field_polynomial_bound g M) {ι : Type} (v : ι → relative_polynomial g)
    (wed_100 : ∀ i, v i ∈ level_function_field g M)
    (hli : LinearIndependent (IntermediateField.adjoin ℚ {residue_character_component M}) v) : LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  obtain ⟨d, -, has_matrix_derivative_at_ratio, hds⟩ := exists_common_denominator_of_log_height s v wed_100
  have hF : ∀ i : s, ∃ F ∈ rational_polynomial_subalgebra g M, algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F = d * v i :=
    fun i => Subalgebra.mem_map.1 (hds i i.2)
  choose F h_monic_9 h_lt_1145 using hF
  have hsum : ∀ (t : Finset s) (c : s → ℂ),
      algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (∑ i ∈ t, c i • F i) = d * ∑ i ∈ t, c i • v i := by
    intro t c
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℂ (polynomial_index_space_1 g) (relative_polynomial g), h_lt_1145,
      Algebra.smul_def]
    ring
  have hK : LinearIndependent (IntermediateField.adjoin ℚ {residue_character_component M}) F := by
    rw [linearIndependent_iff']
    intro t c hc i hi
    have h1 := hsum t (fun j => (c j : ℂ))
    rw [show ∑ j ∈ t, (c j : ℂ) • F j = ∑ j ∈ t, c j • F j from rfl, hc, map_zero] at h1
    have h2 : ∑ j ∈ t, c j • (v ∘ Subtype.val) j = 0 :=
      (mul_eq_zero.1 h1.symm).resolve_left has_matrix_derivative_at_ratio
    exact linearIndependent_iff'.1 (hli.comp Subtype.val Subtype.val_injective) t c h2 i hi
  have hC := log_height_rat_cast_le_1 s F h_monic_9 hK
  rw [linearIndependent_iff'] at hC ⊢
  intro t c hc i hi
  refine hC t c ?_ i hi
  apply IsFractionRing.injective (polynomial_index_space_1 g) (relative_polynomial g)
  rw [hsum, map_zero]
  simp only [Function.comp_apply] at hc
  rw [hc, mul_zero]


private theorem evaluation_embedding_compatibility {A S H : Type} [CommRing A] [IsDomain A] [CommRing S]
    [Algebra A S] [Field H] [Algebra ℂ H] (ψ : A →+* ℂ) (h_inj_64 : Function.Injective ψ) (ev : S →+* H)
    (exi_115 : Function.Injective ev) (hψ : ∀ a, algebraMap ℂ H (ψ a) = ev (algebraMap A S a))
    (F : Subfield H) (hF : ∀ x, ev x ∈ F) (K' : IntermediateField ℚ ℂ)
    (hK' : ∀ c ∈ K', ∃ k : FractionRing A, IsFractionRing.lift h_inj_64 k = c)
    (hlo_102 : ∀ {ι : Type} (v : ι → H), (∀ i, v i ∈ F) → LinearIndependent K' v → LinearIndependent ℂ v) :
    letI := ψ.toAlgebra; IsDomain (ℂ ⊗[A] S) := by
  let := ψ.toAlgebra
  let j := algebraMap ℂ H
  let : Algebra (FractionRing A) ℂ := (IsFractionRing.lift h_inj_64).toAlgebra
  have : IsScalarTower A (FractionRing A) ℂ :=
    IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap h_inj_64 a).symm
  let : Algebra (FractionRing A) H := (j.comp (algebraMap (FractionRing A) ℂ)).toAlgebra
  have : IsScalarTower (FractionRing A) ℂ H := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra A H := (j.comp ψ).toAlgebra
  have : IsScalarTower A (FractionRing A) H := IsScalarTower.of_algebraMap_eq fun a => by
    change j (ψ a) = j (IsFractionRing.lift h_inj_64 (algebraMap A (FractionRing A) a))
    rw [IsFractionRing.lift_algebraMap]
  let eval_mv_power_series : S →ₐ[A] H := { ev with commutes' := fun a => (hψ a).symm }
  let β : FractionRing A ⊗[A] S →ₐ[FractionRing A] H :=
    Algebra.TensorProduct.lift (Algebra.ofId (FractionRing A) H) eval_mv_power_series fun _ _ => Commute.all _ _
  have hβ : ∀ k x, β (k ⊗ₜ x) = j (IsFractionRing.lift h_inj_64 k) * ev x := fun k x =>
    Algebra.TensorProduct.lift_tmul _ _ _ k x
  have homogeneous_component_mem_move : ∀ (c : A) (x : S),
      algebraMap A (FractionRing A) c • ((1 : FractionRing A) ⊗ₜ[A] x) = 1 ⊗ₜ (c • x) := by
    intro c x
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  have hden : ∀ z : FractionRing A ⊗[A] S, ∃ b : A, b ≠ 0 ∧
      ∃ x : S, algebraMap A (FractionRing A) b • z = 1 ⊗ₜ x := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul k x =>
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) k
      refine ⟨b, nonZeroDivisors.coe_ne_zero b, a • x, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, hab, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    | add z w hz hw =>
      obtain ⟨b, hb, x, hx⟩ := hz
      obtain ⟨b', hb', x', hx'⟩ := hw
      refine ⟨b * b', mul_ne_zero hb hb', b' • x + b • x', ?_⟩
      have e1 : (algebraMap A (FractionRing A) b * algebraMap A (FractionRing A) b') • z =
          1 ⊗ₜ (b' • x) := by rw [mul_comm, mul_smul, hx, homogeneous_component_mem_move]
      have e2 : (algebraMap A (FractionRing A) b * algebraMap A (FractionRing A) b') • w =
          1 ⊗ₜ (b • x') := by rw [mul_smul, hx', homogeneous_component_mem_move]
      rw [map_mul, smul_add, e1, e2, TensorProduct.tmul_add]
  have h_loc_5392 : Function.Injective β := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨b, hb, x, hx⟩ := hden z
    have h1 : β (1 ⊗ₜ x) = 0 := by rw [← hx, map_smul, hz, smul_zero]
    rw [hβ, map_one, map_one, one_mul, ← map_zero ev] at h1
    rw [exi_115 h1, TensorProduct.tmul_zero] at hx
    have hb' : algebraMap A (FractionRing A) b ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hb
    exact (smul_eq_zero.1 hx).resolve_left hb'
  have h_mem_1065 : ∀ z, β z ∈ F := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul k x =>
      rw [hβ]
      refine mul_mem ?_ (hF x)
      obtain ⟨a, b, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) k
      rw [IsFractionRing.lift_mk', map_div₀, hψ, hψ]
      exact div_mem (hF _) (hF _)
    | add z w hz hw => rw [map_add]; exact add_mem hz hw
  let b := Module.Basis.ofVectorSpace (FractionRing A) (FractionRing A ⊗[A] S)
  have h_linIndep_1 : LinearIndependent (FractionRing A) fun i => β (b i) :=
    b.linearIndependent.map' β.toLinearMap (LinearMap.ker_eq_bot.2 h_loc_5392)
  have h_linIndep_29 : LinearIndependent K' fun i => β (b i) := by
    rw [linearIndependent_iff'] at h_linIndep_1 ⊢
    intro t c hc i hi
    choose k hk using fun i => hK' (c i) (c i).2
    have h := h_linIndep_1 t k (by
      rw [← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
      change j (IsFractionRing.lift h_inj_64 (k i)) * _ = (c i : ℂ) • β (b i)
      rw [Algebra.smul_def, hk])
    have := hk i
    rw [h i hi, map_zero] at this
    exact Subtype.ext this.symm
  have hli := hlo_102 _ (fun i => h_mem_1065 (b i)) h_linIndep_29
  let L := AlgHom.liftEquiv (FractionRing A) ℂ (FractionRing A ⊗[A] S) H β
  have hL : Function.Injective L := by
    classical
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨c, rfl⟩ := (TensorProduct.equivFinsuppOfBasisRight b).symm.surjective z
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply] at hz ⊢
    have hc : c = 0 := by
      apply linearIndependent_iff.1 hli
      rw [Finsupp.linearCombination_apply, ← hz, map_finsuppSum]
      refine Finsupp.sum_congr fun i _ => ?_
      rw [AlgHom.liftEquiv_tmul]
    simp [hc]
  have : IsDomain (ℂ ⊗[FractionRing A] (FractionRing A ⊗[A] S)) := Function.Injective.isDomain L hL
  exact (Algebra.TensorProduct.cancelBaseChange A (FractionRing A) (FractionRing A) ℂ S).symm.toMulEquiv.isDomain _

namespace WeightedGenerators

variable (P : WeightedGenerators g M)

private abbrev relative_polynomial_hom : P.exists_factor_cyclic_quotient →ₐ[ℤ] relative_polynomial g :=
  Ideal.kerLiftAlg (aeval P.standard_monomial : MvPolynomial P.sta_100 ℤ →ₐ[ℤ] relative_polynomial g)

private theorem injective_polynomial_embedding : Function.Injective P.relative_polynomial_hom :=
  Ideal.kerLiftAlg_injective _

private theorem quotient_mk_eq_standard_eval (G : MvPolynomial P.sta_100 ℤ) :
    P.relative_polynomial_hom (Ideal.Quotient.mk P.valuation_approximation_of_dedekind G) = aeval P.standard_monomial G :=
  Ideal.kerLiftAlg_mk _ _

private theorem cyclic_quotient_image_mem (x : P.exists_factor_cyclic_quotient) : P.relative_polynomial_hom x ∈ level_function_field g M := by
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotient_mk_eq_standard_eval]
  induction G using MvPolynomial.induction_on with
  | C n => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul, aeval_X]
    refine mul_mem hp ?_
    rcases v with a | y
    · exact relative_subalgebra_subset g M
        (Subalgebra.mem_map.2 ⟨_, derivation_matrix_mem M a, rfl⟩)
    · exact P.generator_mem_2 y

instance : P.valuation_approximation_of_dedekind.IsPrime := RingHom.ker_isPrime (aeval P.standard_monomial : MvPolynomial P.sta_100 ℤ →ₐ[ℤ] relative_polynomial g)

private def weighted_generator : P.weighted_generator_algebra := ⟨Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inr P.root)), Algebra.subset_adjoin rfl⟩

private theorem map_residue_character_component : P.relative_polynomial_hom (P.weighted_generator : P.exists_factor_cyclic_quotient) = algebraMap ℂ (relative_polynomial g) (residue_character_component M) := by
  rw [weighted_generator, quotient_mk_eq_standard_eval, aeval_X]
  exact P.general_position_singleton_of_pow_eq_one

private theorem residue_character_is_root_of_unity : ∃ N : ℕ, 0 < N ∧ residue_character_component M ^ N = 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨1, one_pos, by simp [residue_character_component]⟩
  · refine ⟨8 * M ^ 2, by positivity, ?_⟩
    have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)).pow_eq_one
    rw [residue_character_component]
    push_cast at h
    exact h

private theorem cyclic_generator_integral : IsIntegral ℤ (P.weighted_generator : P.exists_factor_cyclic_quotient) := by
  obtain ⟨N, hN, hζ⟩ := residue_character_is_root_of_unity (M := M)
  have h : (P.weighted_generator : P.exists_factor_cyclic_quotient) ^ N = 1 :=
    P.injective_polynomial_embedding (by rw [map_pow, map_residue_character_component, ← map_pow, hζ, map_one, map_one])
  refine ⟨Polynomial.X ^ N - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hN.ne', ?_⟩
  simp [h]

private theorem weighted_generator_algebra_integral : Algebra.IsIntegral ℤ P.weighted_generator_algebra :=
  Algebra.IsIntegral.adjoin fun x hx => by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact P.cyclic_generator_integral

private theorem weighted_algebra_hom_injective (φ : P.weighted_generator_algebra →+* ℂ) : Function.Injective φ := by
  have := P.weighted_generator_algebra_integral
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  obtain ⟨r, hr, c, hc⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) a).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero ha0)
  apply hr
  have h := congrArg φ hc
  rw [map_mul, ha, zero_mul, eq_intCast, map_intCast] at h
  exact_mod_cast h

private theorem generator_evaluation_eq_quotient_image : ∃ ψ : P.weighted_generator_algebra →+* ℂ,
    ∀ a, algebraMap ℂ (relative_polynomial g) (ψ a) = P.relative_polynomial_hom (a : P.exists_factor_cyclic_quotient) := by
  let j := algebraMap ℂ (relative_polynomial g)
  have hj : Function.Injective j := j.injective
  have hmem : ∀ a : P.weighted_generator_algebra, P.relative_polynomial_hom (a : P.exists_factor_cyclic_quotient) ∈ j.range := by
    rintro ⟨a, ha⟩
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨residue_character_component M, (P.map_residue_character_component).symm⟩
    | algebraMap n => exact ⟨n, by simp⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hj)
  refine ⟨e.symm.toRingHom.comp
    (((P.relative_polynomial_hom : P.exists_factor_cyclic_quotient →+* relative_polynomial g).comp P.weighted_generator_algebra.val.toRingHom).codRestrict j.range hmem),
    fun a => ?_⟩
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [RingEquiv.ofLeftInverse_symm_apply]
  exact Function.invFun_eq (hmem a)


private theorem evaluation_factorization_of_generators (log_height_rat_cast_le_1 : field_polynomial_bound g M) (ψ : P.weighted_generator_algebra →+* ℂ)
    (hψ : ∀ a, algebraMap ℂ (relative_polynomial g) (ψ a) = P.relative_polynomial_hom (a : P.exists_factor_cyclic_quotient)) :
    letI := ψ.toAlgebra; IsDomain (ℂ ⊗[P.weighted_generator_algebra] P.exists_factor_cyclic_quotient) := by
  have h_inj_64 : Function.Injective ψ := fun a b h =>
    Subtype.ext (P.injective_polynomial_embedding (by rw [← hψ, ← hψ, h]))
  refine evaluation_embedding_compatibility ψ h_inj_64 (P.relative_polynomial_hom : P.exists_factor_cyclic_quotient →+* relative_polynomial g) P.injective_polynomial_embedding
    hψ (level_function_field g M) P.cyclic_quotient_image_mem (IntermediateField.adjoin ℚ {residue_character_component M}) ?_
    (fun v wed_100 hli => linear_independent_over_complex log_height_rat_cast_le_1 v wed_100 hli)
  let E : IntermediateField ℚ ℂ :=
    Subfield.toIntermediateField (IsFractionRing.lift (K := FractionRing P.weighted_generator_algebra) h_inj_64).fieldRange
      fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
  have hζ : residue_character_component M ∈ E := by
    refine ⟨algebraMap P.weighted_generator_algebra (FractionRing P.weighted_generator_algebra) P.weighted_generator, ?_⟩
    rw [IsFractionRing.lift_algebraMap]
    apply (algebraMap ℂ (relative_polynomial g)).injective
    rw [hψ, map_residue_character_component]
  intro c hc
  exact IntermediateField.adjoin_simple_le_iff.2 hζ hc

end WeightedGenerators

theorem WeightedGenerators.weighted_algebra_embedding (log_height_rat_cast_le_1 : field_polynomial_bound g M) (P : WeightedGenerators g M)
    (φ : P.weighted_generator_algebra →+* ℂ) : letI := φ.toAlgebra; IsDomain (ℂ ⊗[P.weighted_generator_algebra] P.exists_factor_cyclic_quotient) := by
  obtain ⟨ψ, hψ⟩ := P.generator_evaluation_eq_quotient_image
  have h_loc_15005 := P.evaluation_factorization_of_generators log_height_rat_cast_le_1 ψ hψ
  have : Countable P.exists_factor_cyclic_quotient := Ideal.Quotient.mk_surjective.countable
  have hc : Cardinal.aleph0 < Cardinal.mk ℂ := by
    rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := algebraically_closed_extension_comparison (A := P.weighted_generator_algebra) (L := ℂ) (L' := ℂ)
    (iL := φ.toAlgebra) (h_arg_2496 := ψ.toAlgebra)
    (fL := by let := φ.toAlgebra; exact (faithfulSMul_iff_algebraMap_injective _ _).2 (P.weighted_algebra_hom_injective φ))
    (fL' := by let := ψ.toAlgebra; exact (faithfulSMul_iff_algebraMap_injective _ _).2 (P.weighted_algebra_hom_injective ψ))
    hc rfl
  exact tensor_domain_of_algebra_equiv (iC := φ.toAlgebra) (h_arg_10160 := ψ.toAlgebra) e

end w_arith.AbelianHeights_1
