module
public import P.InvariantSiegelFamily_M48645
import P.ExistsCommonCoordinateIndexing_M59150
import P.ExistsMarkedCurveFamily_M13905

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem Inv_100.divisor_degree_bound.transformed_family_saturated {a : Inv_100 M} (h : a.divisor_degree_bound) : a.transform_siegel_family.IsSaturated_1 := MatrixPolynomials.transformed_family_saturated h
theorem Inv_100.IsSaturated_1.mul {a : Inv_100 M} (h : a.IsSaturated_1) : a.divisor_degree_bound := fun α β e => by
  by_cases eva_108 : (α, β) = 0
  · simp [(Prod.mk_eq_zero.1 eva_108).1, (Prod.mk_eq_zero.1 eva_108).2,
      show linear_form_mul_matrix (0 : K) 0 e = 0 by ext; simp [linear_form_mul_matrix]]
  · exact int_102.Sub.map_le_iff_le_comap_2.2 (h α β e eva_108).ge
theorem Inv_100.divisor_degree_bound.ana_100 {a a' : Inv_100 M} (h : a.divisor_degree_bound) (h' : a'.divisor_degree_bound) : Inv_100.divisor_degree_bound fun e => a e ⊔ a' e :=
  fun α β e => (int_102.Sub.subspace_correspondence_map_sup _ _ _).trans_le (sup_le_sup (h α β e) (h' α β e))
theorem Inv_100.IsSaturated_1.log_quadratic_bound {a a' : Inv_100 M} (h : a.IsSaturated_1) (h' : a'.IsSaturated_1) : Inv_100.IsSaturated_1 fun e => a e ⊓ a' e :=
  fun α β e eva_108 => by
    rw [int_102.Sub.comap_inf_1, h α β e eva_108, h' α β e eva_108]
theorem Inv_100.saturated_constant_sum (S : M.Sub Unit) : Inv_100.IsSaturated_1 fun e => deriv_eq_sum_of_weighted_sum fun _ : Fin e => S :=
  MatrixPolynomials.saturated_constant_sum S
theorem Inv_100.divisor_degree_bound.siegel_value_le_of_polynomial_map {N : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M N) {a : Inv_100 M} (h : a.divisor_degree_bound) :
    Inv_100.divisor_degree_bound fun e => d.transfer_invariant_valuation_predicate (Fin e) (a e) :=
  fun α β e => (d.map_le _ _).trans ((d.transfer_invariant_valuation_predicate _).mono (h α β e))
theorem Inv_100.IsSaturated_1.hom {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102) {a : Inv_100 M} (h : a.IsSaturated_1) :
    Inv_100.IsSaturated_1 (M := N) fun e => φ.app (Fin e) (a e) := fun α β e eva_108 =>
  (φ.matrix_identity_2 _ _).symm.trans (congrArg _ (h α β e eva_108))
theorem Inv_100.IsSaturated_1.exists_polynomial_mobius_transform (γ : GL (Fin 2) K) {a : Inv_100 M} (h : a.IsSaturated_1) :
    Inv_100.IsSaturated_1 fun e => (a e).map (symmetric_power_matrix (γ : Matrix (Fin 2) (Fin 2) K) e) :=
  MatrixPolynomials.saturated_symmetric_power_map γ h
theorem Inv_100.IsSaturated_1.pull (Λ : ThresholdIndexedPath K) {a : Inv_100 M} (h : a.IsSaturated_1) : (a.pull Λ.q).IsSaturated_1 :=
  PolynomialMatrixAction.pull_is_saturated Λ h

@[ext] structure SaturatedSiegelFamilyData (M : Fin_101.{0} K) where
  b : Inv_100 M
  sat : b.IsSaturated_1

namespace SaturatedSiegelFamilyData
instance : PartialOrder (SaturatedSiegelFamilyData M) := PartialOrder.lift SaturatedSiegelFamilyData.b fun _ _ => SaturatedSiegelFamilyData.ext
theorem le_iff_pointwise {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} : 𝔟 ≤ h_loc_9128 ↔ ∀ e, 𝔟.b e ≤ h_loc_9128.b e := Iff.rfl
def const (S : M.Sub Unit) : SaturatedSiegelFamilyData M := ⟨_, Inv_100.saturated_constant_sum S⟩
def log_quadratic_bound (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M) : SaturatedSiegelFamilyData M := ⟨_, 𝔟.sat.log_quadratic_bound h_loc_9128.sat⟩
def gen (a : Inv_100 M) (h : a.divisor_degree_bound) : SaturatedSiegelFamilyData M := ⟨_, h.transformed_family_saturated⟩
def polynomial_matrix_induction_step (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M) : SaturatedSiegelFamilyData M := gen _ (𝔟.sat.mul.ana_100 h_loc_9128.sat.mul)
def pull (Λ : ThresholdIndexedPath K) (𝔟 : SaturatedSiegelFamilyData M) : SaturatedSiegelFamilyData M := ⟨_, 𝔟.sat.pull Λ⟩
def hom {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102) (𝔟 : SaturatedSiegelFamilyData M) : SaturatedSiegelFamilyData N := ⟨_, 𝔟.sat.hom φ⟩
def exists_polynomial_mobius_transform (γ : GL (Fin 2) K) (𝔟 : SaturatedSiegelFamilyData M) : SaturatedSiegelFamilyData M := ⟨_, 𝔟.sat.exists_polynomial_mobius_transform γ⟩
def siegel_value_le_of_polynomial_map {N : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M N) (𝔟 : SaturatedSiegelFamilyData M) : SaturatedSiegelFamilyData N := gen _ (𝔟.sat.mul.siegel_value_le_of_polynomial_map d)

variable (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M)
def exi_113 (p : K × K) : M.Sub Unit := ⨆ e, (𝔟.b e).map (binary_monomial_row p e)
def exi_111 : ℝ := ⨆ e, (Fin_101.eta_100 (𝔟.b (e + 1)) - Fin_101.eta_100 (𝔟.b e))
def polynomial_measure_principle : Prop := BddAbove (Set.range fun e : ℕ => e * 𝔟.exi_111 - Fin_101.eta_100 (𝔟.b e))
def coefficient_bound_of_algebraic_independence : ℝ := ⨆ e : ℕ, (e * 𝔟.exi_111 - Fin_101.eta_100 (𝔟.b e))
def exists_glued_residue_data (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : M.Sub (Fin q) :=
  ⨆ e, ((𝔟.b e).exi_108 (symmetric_power_matrix g e)).map (trunc K q e)

end SaturatedSiegelFamilyData
end weighted_atlas_transform
end Ari_102
