module

public import P.FinsetSumCharacterCongr_M94857

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.MetricCone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {S : Set (X × X)} {n n' x x' y z : X}

theorem elimination_data_of_nonneg (h : n ⊞₂ n' = 0) (h₁ : 0 ≤ matrix_family_bilinear_form z n) (h₂ : 0 ≤ matrix_family_bilinear_form z n') : HomogeneousEliminationData n n' z :=
  le_antisymm (bilinear_add_nonpos_of_sum_zero h z) (add_nonneg h₁ h₂)
theorem bilinear_form_nonneg_add (h₁ : 0 ≤ matrix_family_bilinear_form z x) (h₂ : 0 ≤ matrix_family_bilinear_form z y) : 0 ≤ matrix_family_bilinear_form z (x ⊞₂ y) :=
  (add_nonneg h₁ h₂).trans (pairing_box_add_of_opposite z x y)

def equivariant_expansion_condition (S : Set (X × X)) (z : X) : Prop := ∀ q ∈ S, HomogeneousEliminationData q.1 q.2 z
def valuation_tuple_compatibility (S : Set (X × X)) : Set X :=
  {x | ∃ x', x ⊞₂ x' = 0 ∧ equivariant_expansion_condition S x ∧ equivariant_expansion_condition S x' ∧ ∀ z, equivariant_expansion_condition S z → HomogeneousEliminationData x x' z}
structure ConvexProjectionFamily (S : Set (X × X)) : Prop where
  adj_100 : ∀ q ∈ S, q.1 ⊞₂ q.2 = 0
  the_104 : ∀ q ∈ S, equivariant_expansion_condition S q.1 ∧ equivariant_expansion_condition S q.2

theorem valuation_tuple_compatibility.local_derivation_defect_le (hx : x ∈ valuation_tuple_compatibility S) : equivariant_expansion_condition S x := hx.choose_spec.2.1
theorem valuation_tuple_compatibility.pairing_box_add_of_opposite (hx : x ∈ valuation_tuple_compatibility S) (hy : equivariant_expansion_condition S y) (hz : equivariant_expansion_condition S z) : matrix_family_bilinear_form z (x ⊞₂ y) = matrix_family_bilinear_form z x + matrix_family_bilinear_form z y := by
  obtain ⟨x', o, -, -, k⟩ := hx
  rw [binary_sum_comm, HomogeneousEliminationData.pairing_box_add_of_opposite o (k y hy) (k z hz), add_comm]
theorem valuation_tuple_compatibility.indep_pair_reassoc (hx : x ∈ valuation_tuple_compatibility S) (hy : equivariant_expansion_condition S y) (hz : equivariant_expansion_condition S z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨x', o, -, -, k⟩ := hx
  rw [binary_sum_comm x (y ⊞₂ z), binary_sum_comm y z, HomogeneousEliminationData.indep_pair_reassoc o (k z hz) (k y hy), binary_sum_comm z, binary_sum_comm x y]

namespace ConvexProjectionFamily
variable (h : ConvexProjectionFamily S)
include h
theorem pow_mul_mem_of_span_mul_le (hn : (n, n') ∈ S) : n ∈ valuation_tuple_compatibility S :=
  ⟨n', h.adj_100 _ hn, (h.the_104 _ hn).1, (h.the_104 _ hn).2, fun _ hz => hz _ hn⟩
theorem equivariant_expansion_add (hx : equivariant_expansion_condition S x) (hy : equivariant_expansion_condition S y) : equivariant_expansion_condition S (x ⊞₂ y) :=
  fun q hq => HomogeneousEliminationData.box (h.adj_100 q hq) (hx q hq) (hy q hq)
theorem valuation_pairing_cone : AdditivePairingCone (valuation_tuple_compatibility S) where
  zero := ⟨0, box_zero_eq_top 0, fun q _ => vanishes_iff_of_homogeneous_elimination _ _, fun q _ => vanishes_iff_of_homogeneous_elimination _ _, fun z _ => by simp [HomogeneousEliminationData]⟩
  smul a _ := fun ⟨x', o, k, k', c⟩ => ⟨a • x', compatible_pair_smul_1 o a, fun q hq => (k q hq).smul a,
    fun q hq => (k' q hq).smul a, fun z hz => (c z hz).bilinear_rat_smul_left a⟩
  box x := fun ⟨x', o, k, k', c⟩ y ⟨y', h_mem_2506, eventually_residue_span_bound, ky', exists_residue_unit_generator⟩ =>
    have sum := orthogonal_sum_compatibility h_mem_2506 o (exists_residue_unit_generator x k) (exists_residue_unit_generator x' k')
    ⟨x' ⊞₂ y', sum.1, h.equivariant_expansion_add k eventually_residue_span_bound, h.equivariant_expansion_add k' ky', fun z hz => sum.2 z (exists_residue_unit_generator z hz) (c z hz)⟩
  add _ hx _ hy _ hz := valuation_tuple_compatibility.pairing_box_add_of_opposite hx (valuation_tuple_compatibility.local_derivation_defect_le hy) (valuation_tuple_compatibility.local_derivation_defect_le hz)
theorem orthogonal_valuation_subspace (hz : equivariant_expansion_condition S z) : PrimeLocalAnalysis.BoxCone {x | x ∈ valuation_tuple_compatibility S ∧ matrix_family_bilinear_form z x = 0} where
  zero := ⟨h.valuation_pairing_cone.zero, bilinear_form_zero_right z⟩
  smul a x hx := ⟨h.valuation_pairing_cone.smul a x hx.1, by rw [matrix_family_bilinear_form_smul_right, hx.2, mul_zero]⟩
  box x hx y hy := ⟨h.valuation_pairing_cone.box x hx.1 y hy.1, by
    rw [valuation_tuple_compatibility.pairing_box_add_of_opposite hx.1 (valuation_tuple_compatibility.local_derivation_defect_le hy.1) hz, hx.2, hy.2, add_zero]⟩
end ConvexProjectionFamily

end Ari_102.MetricCone
