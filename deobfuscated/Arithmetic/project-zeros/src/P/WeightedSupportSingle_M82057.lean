module

public import P.TendstoOfFlatValuationTransfer_M24690
public import P.SubmoduleLeOfPrimeScale_M54925
import P.WeightedProductBound_M11445

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) {ι : Type}

namespace EquivariantPrimeFamily
def restrict_transformed_coordinates (i a b : ℕ) (s : ZMod (p ^ (m + 1))) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) : Ω.F :=
  unit_action_hom ((X.padic_value_prime_zpow a).tor p D t)⁻¹ • X.ζ (normalized_coordinate_ratio i a b s)
def restricted_coordinates_congruent_up_to_unit (i a b : ℕ) : Prop :=
  con_103 p (ι := {q : (padic_matrix_set_transform p)ˣ × (padic_matrix_set_transform p)ˣ // (q.1 : padic_matrix_set_transform p) + q.2 = 1})
    (fun D q => X.a (update_index_pair a (lie_preservation_equations b)) • X.restrict_transformed_coordinates i a b (-1) D q.1.1) fun D q => X.restrict_transformed_coordinates i a b 1 D q.1.2

theorem weighted_support_single {a b : ℕ} (h : a ≠ b) {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) :
    X.weighted_support_condition (Finsupp.single a 1) (normalized_coordinate_ratio 0 a b s) := by
  have one : X.weighted_support_condition (Finsupp.single a 1) (normalized_coordinate_ratio 0 a b 1) :=
    ⟨1, .of_forall fun D _ => PrimeResidueMatrices.local_approximation_projective_residue X h D⟩
  have exists_full_root_presentation := one.map (fiber_exponent_relation_refl hs.unit b _) (.inl (PrimeResidueMatrices.normalized_coordinate_ratio_fg 0 1))
  rwa [PrimeResidueMatrices.coordinate_ratio_congr h, one_mul, IsUnit.unit_spec] at exists_full_root_presentation
theorem distinct_initial_coordinates {a b : ℕ} (h : a ≠ b) : X.restricted_coordinates_congruent_up_to_unit 0 a b :=
  ⟨6, .of_forall fun D q => PrimeResidueMatrices.square_corner_bounds_of_complement X h D q.2⟩
end EquivariantPrimeFamily

end Ari_102.Pri_101
