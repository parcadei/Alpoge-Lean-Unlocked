module
public import P.OneMatrixAction_M60378
public import P.HomogeneousEvalOfCompatiblePoints_M16429
public import P.HomogeneousEvalOfCompatiblePoints_M21337
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.theta_embedding_of_point_specialization
open MvPolynomial TensorProduct HomogeneousCoefficientSystem

private def map_coefficients_linear {σ F A : Type} [Field F] [Field A] [Algebra F A] (f : A →ₗ[F] F) (G : MvPolynomial σ A) :
    MvPolynomial σ F :=
  ∑ α ∈ G.support, monomial α (f (G.coeff α))

private theorem aeval_map_coefficients_1 {σ F A T : Type} [Field F] [Field A] [Algebra F A] [CommRing T] [Algebra F T]
    (f : A →ₗ[F] F) (G : MvPolynomial σ A) (y : σ → T) :
    aeval y (map_coefficients_linear f G) = ∑ α ∈ G.support, algebraMap F T (f (G.coeff α)) * α.prod fun l k => y l ^ k := by
  simp [map_coefficients_linear, map_sum, aeval_monomial]

private theorem eval_mapped_coefficients {σ F A : Type} [Field F] [Field A] [Algebra F A] (f : A →ₗ[F] F)
    (G : MvPolynomial σ A) (c : σ → F) :
    aeval c (map_coefficients_linear f G) = f (aeval (fun l => algebraMap F A (c l)) G) := by
  rw [aeval_map_coefficients_1]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  have height_bound_prod : (α.prod fun l k => algebraMap F A (c l) ^ k) = algebraMap F A (α.prod fun l k => c l ^ k) := by
    simp [Finsupp.prod, map_prod, map_pow]
  rw [height_bound_prod, mul_comm (G.coeff α), ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm]

private theorem polynomial_system_coefficient_bound {σ F A B C : Type} [Field F] [Field A] [Field B] [Field C] [Algebra F A]
    [Algebra F B] [Algebra F C] (i : A →ₐ[F] C) (j : B →ₐ[F] C) (G : MvPolynomial σ A) (y : σ → B)
    (h : ∀ β, aeval y (map_coefficients_linear ((Module.Basis.ofVectorSpace F A).coord β) G) = 0) :
    aeval (fun l => j (y l)) (map (i : A →+* C) G) = 0 := by
  classical
  set b := Module.Basis.ofVectorSpace F A
  set T : A ⊗[F] B := ∑ α ∈ G.support, G.coeff α ⊗ₜ (α.prod fun l k => y l ^ k) with hT
  have h0 : TensorProduct.equivFinsuppOfBasisLeft b T = 0 := by
    ext β
    have := h β
    rw [aeval_map_coefficients_1] at this
    simpa [hT, map_sum, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Algebra.smul_def] using this
  have adj_101 : T = 0 := (TensorProduct.equivFinsuppOfBasisLeft b).injective (by rw [h0, map_zero])
  have height_bound_prod := congrArg (Algebra.TensorProduct.productMap i j) adj_101
  rw [map_zero] at height_bound_prod
  rw [← height_bound_prod]
  conv_lhs => rw [G.as_sum]
  simp [hT, map_sum, aeval_monomial, Algebra.TensorProduct.productMap_apply_tmul, Finsupp.prod, map_prod, map_pow]
  exact eval₂_eq _ _ _

variable (S : SmoothHomogeneousPresentation) {K L M : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]

private def pull (q : MvPolynomial (Fin (S.r + 1)) S.E) (ξ : Fin (S.r + 1) → K) (j₀ : Fin S.G.n) :
    MvPolynomial (Fin (S.r + 1)) K :=
  aeval (fun l => aeval (Sum.elim (fun m => C (ξ m)) X) (S.G.law j₀ l)) q

private theorem map_pull_polynomial {A : Type} [CommRing A] [Algebra S.k A] [Algebra S.E A] [IsScalarTower S.k S.E A]
    (Ψ : MvPolynomial (Fin (S.r + 1)) K →ₐ[S.E] A) (q : MvPolynomial (Fin (S.r + 1)) S.E)
    (ξ : Fin (S.r + 1) → K) (j₀ : Fin S.G.n) :
    Ψ (pull S q ξ j₀) =
      aeval (fun l => aeval (Sum.elim (fun m => Ψ (C (ξ m))) fun m => Ψ (X m)) (S.G.law j₀ l)) q := by
  rw [pull, ← intermediate_field_condition_108.aeval_alg_hom_apply]
  refine congrArg (fun w => aeval w q) (funext fun l => ?_)
  have := intermediate_field_condition_108.aeval_alg_hom_apply (Ψ.restrictScalars S.k) (Sum.elim (fun m => C (ξ m)) X) (S.G.law j₀ l)
  rw [AlgHom.restrictScalars_apply] at this
  rw [← this]
  refine congrArg (fun w => aeval w (S.G.law j₀ l)) (funext fun s => ?_)
  cases s <;> rfl

private theorem specialises_to_constant_translate {P : S.G.FieldValuedPoint K} {b : S.G.FieldValuedPoint S.E} (hb : b ∈ S.point_subgroup P) :
    P.Specialises_1 S.E (P + S.const K b) := by
  have h0 : S.point_specialization_condition (S.binary_witt_polynomials P) P := (S.point_condition_iff_specialises P P).2 fun q e hq h => h
  have h1 := local_valuation_bound_3.point_specialization_translate S h0 b
  refine (S.point_condition_iff_specialises P _).1 fun q e hq h_mem_816 => h1 q e hq ?_
  rintro _ ⟨p, hp, rfl⟩
  exact h_mem_816 _ ((S.mem_point_subgroup_iff P b).1 hb p hp)

theorem realises_sum_of_mapped_points (P : S.G.FieldValuedPoint K) (δ : S.G.FieldValuedPoint L)
    (hδ : S.point_specialization_condition (S.point_subgroup P) δ) (i : K →ₐ[S.E] M) (j : L →ₐ[S.E] M) :
    P.Specialises_1 S.E (S.G.map S.homogeneous (i.restrictScalars S.k) P +
      S.G.map S.homogeneous (j.restrictScalars S.k) δ) := by
  classical
  have prime_measure_eq_3 : S.point_specialization_condition (S.point_subgroup P) (-δ) := by
    intro q e hq h_mem_816
    have h := nonzero_scale_reduction.specialization_zsmul S hδ (-1) q e hq (by
      rintro _ ⟨p, hp, rfl⟩
      exact h_mem_816 _ (zsmul_mem hp _))
    simpa using h
  set ξ := P.1.rep
  set y := (-δ).1.rep
  have h_mem_676 : (S.G.map S.homogeneous (i.restrictScalars S.k) P).BaseChangeCompatibility fun l => i (ξ l) :=
    S.G.base_change_compatibility_map S.homogeneous _ (FieldValuedPoint.base_change_compatible_rep P)
  have h_lt_1156 : (S.G.map S.homogeneous (j.restrictScalars S.k) (-δ)).BaseChangeCompatibility fun l => j (y l) :=
    S.G.base_change_compatibility_map S.homogeneous _ (FieldValuedPoint.base_change_compatible_rep (-δ))
  obtain ⟨j₀, l₀, hjl⟩ := S.G.complete M _ _ _ _ h_mem_676 h_lt_1156
  have h_loc_18213 : (S.G.map S.homogeneous (i.restrictScalars S.k) P -
      S.G.map S.homogeneous (j.restrictScalars S.k) (-δ)).BaseChangeCompatibility fun l =>
        aeval (Sum.elim (fun l => i (ξ l)) fun l => j (y l)) (S.G.law j₀ l) :=
    S.G.sound M _ _ _ _ h_mem_676 h_lt_1156 j₀ l₀ hjl
  rw [map_neg, sub_neg_eq_add] at h_loc_18213
  intro q e hq h_loc_17231
  refine (local_valuation_bound_3.homogeneous_eval_of_compatible_points S (FieldValuedPoint.base_change_compatible_rep _) h_loc_18213 hq).2 ?_
  set G := pull S q ξ j₀
  have h_mem_1001 : ∀ p ∈ S.point_subgroup P, ∀ t : S.E, t ≠ 0 →
      aeval (fun l => algebraMap S.E K ((t • p.1.rep) l)) G = 0 := by
    intro p hp t ht
    have hw : (S.const K p).BaseChangeCompatibility fun l => algebraMap S.E K ((t • p.1.rep) l) := by
      have := S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) ((FieldValuedPoint.base_change_compatible_rep p).smul ht)
      simp only [IsScalarTower.toAlgHom_apply] at this
      exact this
    have com_102 := map_pull_polynomial S ((aeval fun l => algebraMap S.E K ((t • p.1.rep) l) :
      MvPolynomial (Fin (S.r + 1)) K →ₐ[K] K).restrictScalars S.E) q ξ j₀
    simp only [AlgHom.restrictScalars_apply, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply] at com_102
    rw [com_102]
    by_cases hz : ∃ l, aeval (Sum.elim ξ fun l => algebraMap S.E K ((t • p.1.rep) l)) (S.G.law j₀ l) ≠ 0
    · obtain ⟨l, hl⟩ := hz
      have hs := S.G.sound K P (S.const K p) _ _ (FieldValuedPoint.base_change_compatible_rep P) hw j₀ l hl
      have commuting_matrix_polynomial_relation : P.Specialises_1 S.E (P - S.const K p) := by
        have := specialises_to_constant_translate S (neg_mem hp)
        rwa [map_neg, ← sub_eq_add_neg] at this
      exact (local_valuation_bound_3.homogeneous_eval_of_compatible_points S (FieldValuedPoint.base_change_compatible_rep _) hs hq).1 (commuting_matrix_polynomial_relation q e hq h_loc_17231)
    · push_neg at hz
      rw [show (fun l => aeval (Sum.elim ξ fun l => algebraMap S.E K ((t • p.1.rep) l)) (S.G.law j₀ l)) = 0 from
        funext hz]
      have h0 := intermediate_field_condition_108.aeval_smul_of_is_homogeneous hq (0 : K) ξ
      rwa [zero_smul, h_loc_17231, mul_zero] at h0
  have hcomp : ∀ β, aeval y (map_coefficients_linear ((Module.Basis.ofVectorSpace S.E K).coord β) G) = 0 := by
    intro β
    rw [← sum_homogeneousComponent (map_coefficients_linear _ G), map_sum]
    refine Finset.sum_eq_zero fun d _ => prime_measure_eq_3 _ d (homogeneousComponent_isHomogeneous d _) fun p hp => ?_
    refine local_valuation_bound_3.aeval_homogeneous_component_eq_zero_1 _ _ (fun t ht => ?_) d
    rw [eval_mapped_coefficients, h_mem_1001 p hp t ht, map_zero]
  have hfin := polynomial_system_coefficient_bound i j G y hcomp
  have com_102 := map_pull_polynomial S (((aeval fun l => j (y l)) : MvPolynomial (Fin (S.r + 1)) M →ₐ[M] M).restrictScalars S.E
    |>.comp (mapAlgHom i)) q ξ j₀
  simp only [AlgHom.comp_apply, mapAlgHom_apply, AlgHom.restrictScalars_apply, map_C, map_X, aeval_C, aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.coe_coe] at com_102
  rw [← com_102]
  exact hfin

end Corollaries_1.LogCotangent_1.theta_embedding_of_point_specialization
