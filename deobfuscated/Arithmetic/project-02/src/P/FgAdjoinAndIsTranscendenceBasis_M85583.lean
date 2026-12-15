module
public import P.OneMatrixAction_M60378
public import P.AevalAlgHomApply_M81526

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.core_hypothesis_2
open MvPolynomial

variable (S : SmoothHomogeneousPresentation) {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

def satisfies_differential_equation (Y : S.G.FieldValuedPoint K) (D : Derivation S.E K₀ K₀) (δ : S.G.FieldValuedPoint K₀) : Prop :=
  ∀ lam : Fin S.ω.g → S.E,
    (∀ v : Fin S.ω.g → S.E, (∃ D', S.point_derivation_coordinate D' Y = fun a => algebraMap S.E K (v a)) → ∑ a, lam a * v a = 0) →
    ∑ a, lam a • S.point_derivation_coordinate D δ a = 0


theorem theta_relation_iff_differential_equations {Y : S.G.FieldValuedPoint K} {δ : S.G.FieldValuedPoint K₀} : S.ThetaRelationEmbedding Y δ ↔ ∀ D, satisfies_differential_equation S Y D δ :=
  ⟨fun h D lam homogeneous_pred => h lam homogeneous_pred D, fun h lam homogeneous_pred D => h D lam homogeneous_pred⟩

theorem point_derivation_coordinate_add (D : Derivation S.E K₀ K₀) (A B : S.G.FieldValuedPoint K₀) :
    S.point_derivation_coordinate D (A + B) = S.point_derivation_coordinate D A + S.point_derivation_coordinate D B := by
  funext a
  simp only [SmoothHomogeneousPresentation.point_derivation_coordinate, map_add, Pi.add_apply]

theorem point_derivation_coordinate_neg (D : Derivation S.E K₀ K₀) (A : S.G.FieldValuedPoint K₀) : S.point_derivation_coordinate D (-A) = -S.point_derivation_coordinate D A := by
  funext a
  simp only [SmoothHomogeneousPresentation.point_derivation_coordinate, map_neg, Pi.neg_apply]

namespace satisfies_differential_equation
variable {S} {Y : S.G.FieldValuedPoint K} {D : Derivation S.E K₀ K₀}

theorem add {A B : S.G.FieldValuedPoint K₀} (hA : satisfies_differential_equation S Y D A) (hB : satisfies_differential_equation S Y D B) : satisfies_differential_equation S Y D (A + B) := by
  intro lam homogeneous_pred
  rw [point_derivation_coordinate_add]
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hA lam homogeneous_pred, hB lam homogeneous_pred, add_zero]

theorem exi_106 {A : S.G.FieldValuedPoint K₀} (hA : satisfies_differential_equation S Y D A) : satisfies_differential_equation S Y D (-A) := by
  intro lam homogeneous_pred
  rw [point_derivation_coordinate_neg]
  simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, hA lam homogeneous_pred, neg_zero]

theorem fg_adjoin_and_is_transcendence_basis {A B : S.G.FieldValuedPoint K₀} (hA : satisfies_differential_equation S Y D A) (hB : satisfies_differential_equation S Y D B) : satisfies_differential_equation S Y D (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.exi_106

theorem const (c : S.G.FieldValuedPoint S.E) : satisfies_differential_equation S Y D (S.const K₀ c) := by
  intro lam _
  simp [S.point_derivation_coordinate_const]

end satisfies_differential_equation

theorem map_eval_substitution {Y : S.G.FieldValuedPoint K} {δ : S.G.FieldValuedPoint K₀} (h : S.ThetaRelationEmbedding Y δ) (f : K₀ ≃ₐ[S.E] K₀) :
    S.ThetaRelationEmbedding Y (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) δ) := by
  rw [theta_relation_iff_differential_equations] at h ⊢
  intro D lam homogeneous_pred
  have wed_100 : ∀ a, S.point_derivation_coordinate D (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) δ) a =
      f (S.point_derivation_coordinate (lie_subalgebra_valuation_condition.conjugate_derivation_3 f D) δ a) := fun a => by
    simp only [SmoothHomogeneousPresentation.point_derivation_coordinate]
    refine S.G.base_change_of_compatible_maps S.homogeneous _ a _ _ (fun t => ?_) δ
    simp [lie_subalgebra_valuation_condition.conjugate_derivation_apply_1]
  have h0 := h (lie_subalgebra_valuation_condition.conjugate_derivation_3 f D) lam homogeneous_pred
  calc ∑ a, lam a • S.point_derivation_coordinate D (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) δ) a
      = f (∑ a, lam a • S.point_derivation_coordinate (lie_subalgebra_valuation_condition.conjugate_derivation_3 f D) δ a) := by
        simp only [wed_100, map_sum, map_smul]
    _ = 0 := by rw [h0, map_zero]

theorem witt_hom_map_const (f : K₀ ≃ₐ[S.E] K₀) (c : S.G.FieldValuedPoint S.E) :
    S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (S.const K₀ c) = S.const K₀ c := by
  simp only [SmoothHomogeneousPresentation.const]
  rw [HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws.ring_map_comp_compatible]
  have h : ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K₀) =
      IsScalarTower.toAlgHom S.k S.E K₀ := AlgHom.ext fun t => f.commutes t
  rw [h]

theorem field_point_map_trans (f g : K₀ ≃ₐ[S.E] K₀) (P : S.G.FieldValuedPoint K₀) :
    S.G.map S.homogeneous (((f.trans g : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P =
      S.G.map S.homogeneous ((g : K₀ →ₐ[S.E] K₀).restrictScalars S.k)
        (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P) := by
  rw [HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws.ring_map_comp_compatible]
  rfl

theorem map_symm_map_point (f : K₀ ≃ₐ[S.E] K₀) (P : S.G.FieldValuedPoint K₀) :
    S.G.map S.homogeneous ((f.symm : K₀ →ₐ[S.E] K₀).restrictScalars S.k)
      (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P) = P := by
  rw [HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws.ring_map_comp_compatible]
  exact HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext (S.G.base_change_compatibility_map S.homogeneous _ (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep P)) (by simpa using HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep P)

theorem homogeneous_map_symm_cancel (f : K₀ ≃ₐ[S.E] K₀) (P : S.G.FieldValuedPoint K₀) :
    S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k)
      (S.G.map S.homogeneous ((f.symm : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P) = P := by
  simpa using map_symm_map_point S f.symm P

end Corollaries_1.LogCotangent_1.core_hypothesis_2
