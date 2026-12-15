module
public import P.PlaneInterpolationBound_M82382
public import P.ExistsPolynomialOfIndependentRatios_M28183
public import P.LinearIndependentPowersOfTranscendenta_M49385
public import P.ValuationLeOneOfIsIntegral_M71587

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open scoped IntermediateField.algebraAdjoinAdjoin

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

variable {F K k L : Type} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k] [Algebra K L]
  [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsAlgClosed k] [Mie_100 k L] [CharZero F]

variable (k L) in
theorem exists_plane_presentation {x : K} (hx : Transcendental F x) :
    ∃ (y : K) (G : k[X][Y]), PlaneFunctionFieldPresentation (algebraMap K L x) (algebraMap K L y) G := by
  have hsep := algebra_map_condition_of_transcendental k L hx
  have : FiniteDimensional k⟮algebraMap K L x⟯ L := finite_dimensional_adjoin_transcendental hsep.1
  have : FiniteDimensional F⟮x⟯ K :=
    Module.finite_of_finrank_pos (by rw [finrank_simple_extension_base_change k L hx]; exact Module.finrank_pos)
  have : CharZero F⟮x⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮x⟯).injective
  obtain ⟨y₀, hy₀⟩ := Field.exists_primitive_element F⟮x⟯ K
  have halg : IsAlgebraic (Algebra.adjoin F {x}) y₀ :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin F {x}) F⟮x⟯ K).2
      (Algebra.IsAlgebraic.isAlgebraic y₀)
  obtain ⟨c, hc, hint⟩ := halg.exists_integral_multiple
  have h_le_8713 : (c : K) ≠ 0 := fun h => hc (Subtype.ext h)
  have hcx : (c : K) ∈ F⟮x⟯ := algebra_adjoin_le_adjoin F {x} c.2
  have hyc : c • y₀ = (c : K) * y₀ := rfl
  have hlo_123 : F⟮x⟯⟮c • y₀⟯ = ⊤ := by
    rw [eq_top_iff, ← hy₀, adjoin_simple_le_iff]
    have h2 : (c : K)⁻¹ * (c • y₀) ∈ F⟮x⟯⟮c • y₀⟯ :=
      mul_mem (inv_mem (IntermediateField.algebraMap_mem F⟮x⟯⟮c • y₀⟯ ⟨(c : K), hcx⟩))
        (mem_adjoin_simple_self _ _)
    convert h2 using 1
    rw [hyc, inv_mul_cancel_left₀ h_le_8713]
  have h_loc_2910 : adjoin F {x, c • y₀} = ⊤ := by
    rw [← adjoin_simple_adjoin_simple, hlo_123, restrictScalars_top]
  have htop : adjoin k {algebraMap K L x, algebraMap K L (c • y₀)} = ⊤ := by
    simpa [Set.image_pair] using adjoin_image_eq_top k L h_loc_2910
  have hmem : ∀ r : Algebra.adjoin F {x},
      algebraMap K L r ∈ Algebra.adjoin k {algebraMap K L x} := by
    rintro ⟨r, hr⟩
    induction hr using Algebra.adjoin_induction with
    | mem a ha =>
      show algebraMap K L a ∈ _
      rw [Set.mem_singleton_iff.1 ha]
      exact Algebra.subset_adjoin (Set.mem_singleton _)
    | algebraMap a =>
      show algebraMap K L (algebraMap F K a) ∈ _
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F k L]
      exact Subalgebra.algebraMap_mem _ _
    | add a b _ _ ha hb => simpa using add_mem ha hb
    | mul a b _ _ ha hb => simpa using mul_mem ha hb
  have h_mem_1636 : IsIntegral (Algebra.adjoin k {algebraMap K L x}) (algebraMap K L (c • y₀)) :=
    IsIntegral.map_of_comp_eq
      (((algebraMap K L).comp (Algebra.adjoin F {x}).val.toRingHom).codRestrict
        (Algebra.adjoin k {algebraMap K L x}) hmem) (algebraMap K L) (by ext; rfl) hint
  have hreg := (is_integral_iff_mem_add_closure hsep _).1 h_mem_1636
  have hm : (minpoly k⟮algebraMap K L x⟯ (algebraMap K L (c • y₀))).Monic :=
    minpoly.monic (Algebra.IsIntegral.isIntegral _)
  choose q hq using fun i : ℕ => henselian_comap_finite_extension hsep _ hreg i
  set m := minpoly k⟮algebraMap K L x⟯ (algebraMap K L (c • y₀)) with h_loc_5267
  set φ := (aeval (AdjoinSimple.gen k (algebraMap K L x)) :
    k[X] →ₐ[k] k⟮algebraMap K L x⟯).toRingHom with hφ
  set G : k[X][Y] := X ^ m.natDegree + ∑ i : Fin m.natDegree, C (q i) * X ^ (i : ℕ) with h_arg_8043
  have hG : G.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have h_measurable_43 : G.map φ = m := by
    conv_rhs => rw [hm.as_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun i => C (m.coeff i) * X ^ i)]
    simp [G, Polynomial.map_sum, hq, φ]
  have h_mem_1482 : k⟮algebraMap K L x⟯⟮algebraMap K L (c • y₀)⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := k), adjoin_simple_adjoin_simple, htop]
  refine ⟨c • y₀, G, hsep.1, hG, ?_, htop, ?_⟩
  · rw [← aeval_adjoin_generator, h_measurable_43, minpoly.aeval]
  · rw [← hG.natDegree_map φ, h_measurable_43, ← adjoin.finrank (Algebra.IsIntegral.isIntegral _), h_mem_1482,
      finrank_top']

end w_arith.scalar_extension_condition_1
