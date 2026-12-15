import P.IntegralSubsetMonomials_M04125
import P.MapNormAdjoinRoot_M33800
import P.NestedCoeffEq_M83573
import P.HouseLeExpHeight_M84576
import P.HouseZero_M69078

noncomputable section
namespace w_arith.IntegralPoints_1
open NumberField Polynomial IntermediateField Module
open PlaneModel_1 (Alg_100 FixedPairDecomposition)
open D (OrthogonalTripotentDecomposition CommonFormallyEtaleHypersurfaceChart dehomogenize_ne_zero_of_is_homogeneous tripotent_polynomial_2 det_eq_vandermonde_sum)

namespace power_monomial_condition
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra Alg_100 Ω]

theorem fixed_pair_eval (C : FixedPairDecomposition Ω) (i : K →+* Alg_100) (s : Ω) (P : K[X][X]) :
    C.d (P.eval₂ (eval₂RingHom ((algebraMap Alg_100 Ω).comp i) C.t) s) =
      (det_eq_vandermonde_sum P).eval₂ (eval₂RingHom ((algebraMap Alg_100 Ω).comp i) C.t) s +
        (derivative P).eval₂ (eval₂RingHom ((algebraMap Alg_100 Ω).comp i) C.t) s * C.d s := by
  set ψ := eval₂RingHom ((algebraMap Alg_100 Ω).comp i) C.t with hψ
  have hρ : ∀ f : K[X], ψ f = aeval C.t (f.map i) := fun f => by rw [aeval_def, eval₂_map]; rfl
  have e1 : P.eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * s ^ j := eval₂_eq_sum
  have e2 : (det_eq_vandermonde_sum P).eval₂ ψ s = ∑ j ∈ P.support, ψ (derivative (P.coeff j)) * s ^ j := by
    simp only [det_eq_vandermonde_sum, Polynomial.sum_def, eval₂_finsetSum, eval₂_monomial]
  have spe_100 : (derivative P).eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * j * s ^ (j - 1) := by
    rw [derivative_apply, Polynomial.sum_def, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_natCast, eval₂_natCast]
  rw [e1, e2, spe_100, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, hρ (P.coeff j), Derivation.map_aeval, C.degree_eq_one, derivative_map, ← hρ,
    ← hρ]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem height_le_of_homogeneous [NumberField K] {F : OrthogonalTripotentDecomposition K} {n : ℕ} (hF : F.IsHomogeneous n) : D.hU_1 (tripotent_polynomial_2 F) ≤ D.hP_1 F := by
  classical
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 1) F.support := fun m hm m' hm' h => by
    have h1 := D.ArithmeticCoordinateBounds.support_exponents_add_eq_degree hF hm
    have h2 := D.ArithmeticCoordinateBounds.support_exponents_add_eq_degree hF hm'
    have h3 : m 1 = m' 1 := h
    ext j
    fin_cases j
    · show m 0 = m' 0
      omega
    · exact h3
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ j, (tripotent_polynomial_2 F).coeff j = ∑ m ∈ F.support, if j = m 1 then F.coeff m else 0 := fun j => by
    rw [D.univariate_projection_eq_sum_support, finset_sum_coeff]
    simp only [coeff_C_mul_X_pow]
  have hsub : (tripotent_polynomial_2 F).support ⊆ F.support.image fun m => m 1 := fun j hj => by
    rw [Polynomial.mem_support_iff, co_mul_vec_eq_map_of_real_mul_vec] at hj
    obtain ⟨m, hm, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    exact Finset.mem_image.2 ⟨m, hm, (ite_ne_right_iff.1 h).1.symm⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => D.CommonModulusApproximation_1.abc_height_nonnegative _).trans ?_
  rw [Finset.sum_image hinj]
  refine le_of_eq (Finset.sum_congr rfl fun m hm => ?_)
  rw [co_mul_vec_eq_map_of_real_mul_vec, Finset.sum_eq_single_of_mem m hm fun m' hm' eva_108 => if_neg fun h => eva_108 (hinj hm' hm h.symm), if_pos rfl]

theorem hypersurface_of_finite_trdeg (i : K →+* Alg_100) [Algebra.IsAlgebraic K (AlgebraicClosure K)] (C : FixedPairDecomposition Ω) (s : Ω) (l : ℕ) {G : K[X][X]}
    (hm : G.Monic) (exists_weighted_homogeneous_monic_relation : G.natDegree = C.residue_degree_eq_finrank_of_surjective) (h2 : 2 ≤ C.residue_degree_eq_finrank_of_surjective) (polynomial_criterion_of_level_bounds : Alg_100⟮C.t, s⟯ = ⊤)
    (hs : G.eval₂ (eval₂RingHom ((algebraMap Alg_100 Ω).comp i) C.t) s = 0)
    (hR : ∀ A B : Alg_100[X], B ≠ 0 → (Algebra.norm Alg_100⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
      C.residue_degree_eq_finrank_of_surjective < B.natDegree) :
    isi_100 G (derivative G) ≠ 0 ∧ (∀ h : K[X], h ∣ isi_100 G (derivative G) →
      h ∣ isi_100 G ((l : K[X][X]) * derivative G - det_eq_vandermonde_sum G) → h.natDegree + C.residue_degree_eq_finrank_of_surjective < (isi_100 G (derivative G)).natDegree) ∧
      Irreducible (G.map (mapRingHom (algebraMap K (AlgebraicClosure K)))) := by
  have : FiniteDimensional Alg_100⟮C.t⟯ Ω := C.finite
  let h_loc_9112 : K[X] →+* Alg_100⟮C.t⟯ := eval₂RingHom ((algebraMap Alg_100 Alg_100⟮C.t⟯).comp i) (AdjoinSimple.gen Alg_100 C.t)
  set ψ : K[X] →+* Ω := eval₂RingHom ((algebraMap Alg_100 Ω).comp i) C.t with h_loc_18013
  have hψ : (algebraMap Alg_100⟮C.t⟯ Ω).comp h_loc_9112 = ψ := Polynomial.ringHom_ext (fun r => by simp [h_loc_9112, ψ]) (by simp [h_loc_9112, ψ])
  have exi_115 : ∀ P : K[X][X], aeval s (P.map h_loc_9112) = P.eval₂ ψ s := fun P => by rw [aeval_def, eval₂_map, hψ]
  have htop : Alg_100⟮C.t⟯⟮s⟯ = ⊤ :=
    restrictScalars_eq_top_iff.1 (by rw [adjoin_adjoin_left, Set.singleton_union]; exact polynomial_criterion_of_level_bounds)
  have hsi : IsIntegral Alg_100⟮C.t⟯ s := .of_finite _ s
  have stable_subspace_of_commuting_span : G.map h_loc_9112 = minpoly Alg_100⟮C.t⟯ s := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hsi) (hm.map h_loc_9112)
      (minpoly.dvd _ s (by rw [exi_115]; exact hs)) ?_
    have := IntermediateField.adjoin.finrank hsi
    rw [htop, IntermediateField.finrank_top'] at this
    rw [hm.natDegree_map, exists_weighted_homogeneous_monic_relation, ← this]
    rfl
  have hnorm : ∀ p : Alg_100⟮C.t⟯[X], Algebra.norm Alg_100⟮C.t⟯ (AdjoinRoot.mk (minpoly Alg_100⟮C.t⟯ s) p) =
      Algebra.norm Alg_100⟮C.t⟯ (aeval s p) := by
    intro p
    let e : AdjoinRoot (minpoly Alg_100⟮C.t⟯ s) ≃ₐ[Alg_100⟮C.t⟯] Ω :=
      (adjoinRootEquivAdjoin _ hsi).trans ((equivOfEq htop).trans topEquiv)
    have he : e (AdjoinRoot.mk _ p) = aeval s p := by
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
      congr 1
      simp [e, adjoinRootEquivAdjoin_apply_root]
    rw [← he, Algebra.norm_eq_of_algEquiv]
  have hres : ∀ H : K[X][X], h_loc_9112 (isi_100 G H) = Algebra.norm Alg_100⟮C.t⟯ (H.eval₂ ψ s) := fun H => by
    rw [isi_100, D.map_norm_adjoin_root_1 h_loc_9112 hm, stable_subspace_of_commuting_span, hnorm, exi_115]
  have hd := fixed_pair_eval C i s G
  rw [← h_loc_18013, hs, map_zero] at hd
  have hf : ((l : K[X][X]) * derivative G - det_eq_vandermonde_sum G).eval₂ ψ s = (derivative G).eval₂ ψ s * ((l : Ω) + C.d s) := by
    rw [eval₂_sub, eval₂_mul, eval₂_natCast]
    linear_combination hd
  have hG' : (derivative G).eval₂ ψ s ≠ 0 := by
    rw [← exi_115, ← derivative_map, stable_subspace_of_commuting_span]
    exact (Algebra.IsSeparable.isSeparable _ s).aeval_derivative_ne_zero (minpoly.aeval _ s)
  have hΔ : h_loc_9112 (isi_100 G (derivative G)) ≠ 0 := by
    rw [hres]
    exact Algebra.norm_ne_zero_iff.2 hG'
  have hρ : ∀ P, ((h_loc_9112 P : Alg_100⟮C.t⟯) : Ω) = aeval C.t (P.map i) := fun P => by
    rw [aeval_def, eval₂_map]
    exact congrArg (fun f => f P) hψ
  refine ⟨fun h => hΔ (by rw [h, map_zero]), ?_, ?_⟩
  · rintro h ⟨k, hk⟩ ⟨m, hm'⟩
    have hΦ := hres ((l : K[X][X]) * derivative G - det_eq_vandermonde_sum G)
    rw [hf, map_mul, ← hres, hk, hm', map_mul, map_mul, mul_assoc] at hΦ
    rw [hk, map_mul] at hΔ
    have uniform_intermediate_valuation_condition_1 := mul_left_cancel₀ (left_ne_zero_of_mul hΔ) hΦ
    have log_height_linear_family : h ≠ 0 := fun h0 => left_ne_zero_of_mul hΔ (by rw [h0, map_zero])
    have matrix_comparison_of_local_data : k ≠ 0 := fun h0 => right_ne_zero_of_mul hΔ (by rw [h0, map_zero])
    have hN := hR (m.map i) (k.map i) (Polynomial.map_ne_zero matrix_comparison_of_local_data) (by rw [← hρ, ← hρ, uniform_intermediate_valuation_condition_1]; push_cast; ring)
    rw [natDegree_map] at hN
    rw [hk, natDegree_mul log_height_linear_family matrix_comparison_of_local_data]
    omega
  · let _ : Algebra K Alg_100 := i.toAlgebra
    let j : AlgebraicClosure K →ₐ[K] Alg_100 := IsAlgClosed.lift
    let h_loc_24724 : (AlgebraicClosure K)[X] →+* Alg_100⟮C.t⟯ :=
      eval₂RingHom ((algebraMap Alg_100 Alg_100⟮C.t⟯).comp j.toRingHom) (AdjoinSimple.gen Alg_100 C.t)
    have hcomp : h_loc_24724.comp (mapRingHom (algebraMap K (AlgebraicClosure K))) = h_loc_9112 := by
      refine Polynomial.ringHom_ext (fun r => ?_) (by simp [h_loc_24724, h_loc_9112])
      simp only [h_loc_24724, h_loc_9112, RingHom.comp_apply, coe_mapRingHom, map_C, coe_eval₂RingHom, eval₂_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
      rfl
    refine Monic.irreducible_of_irreducible_map h_loc_24724 _ (hm.map _) ?_
    rw [Polynomial.map_map, hcomp, stable_subspace_of_commuting_span]
    exact minpoly.irreducible hsi

end power_monomial_condition

theorem power_monomial_condition_holds : power_monomial_condition := by
  intro K _ _ i Ω _ _ C s a l G ha h2 hF polynomial_criterion_of_level_bounds hs hR
  have hs' : (dehomogenize_ne_zero_of_is_homogeneous G).eval₂ (eval₂RingHom ((algebraMap Alg_100 Ω).comp i) C.t) s = 0 := by
    rw [dehomogenize_ne_zero_of_is_homogeneous, eval₂_map, ← hs]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun n => ?_
    fin_cases n <;> simp
  obtain ⟨h0, h1, hirr⟩ := power_monomial_condition.hypersurface_of_finite_trdeg i C s l (D.dehomogenize_monic hF) (D.degree_dehomogenize hF) h2 polynomial_criterion_of_level_bounds hs' hR
  have hhom : ∀ j, (G.coeff j).IsHomogeneous (a * (C.residue_degree_eq_finrank_of_surjective - j)) := fun j => by
    rcases le_or_gt j C.residue_degree_eq_finrank_of_surjective with h | h
    · exact hF.hom j h
    · rw [coeff_eq_zero_of_natDegree_lt (hF.deg ▸ h)]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  refine ⟨⟨ha, h2, ⟨D.dehomogenize_monic hF, D.degree_dehomogenize hF, fun j => ?_⟩, h0, h1⟩, hirr, ?_, fun t₀ s₀ => ?_⟩
  · rw [D.nested_coeff_eq]
    exact D.nat_degree_tripotent_polynomial_le (hhom j)
  · refine (Finset.sum_le_sum fun j _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (support_map_subset _ _)
      fun j _ _ => Finset.sum_nonneg fun _ _ => D.CommonModulusApproximation_1.abc_height_nonnegative _)
    rw [D.nested_coeff_eq]
    exact power_monomial_condition.height_le_of_homogeneous (hhom j)
  · rw [D.aeval_section_eq_inv_smul, dehomogenize_ne_zero_of_is_homogeneous, eval_map, ← coe_evalRingHom, hom_eval₂, coe_evalRingHom, eval_C]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun n => ?_
    fin_cases n <;> simp

end w_arith.IntegralPoints_1
