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

theorem valuation_tuple_compatibility.local_derivation_defect_le (hx : x ∈ valuation_tuple_compatibility S) : equivariant_expansion_condition S x :=
  hx.choose_spec.2.1
theorem valuation_tuple_compatibility.pairing_box_add_of_opposite (hx : x ∈ valuation_tuple_compatibility S) (hy : equivariant_expansion_condition S y) (hz : equivariant_expansion_condition S z) :
    matrix_family_bilinear_form z (x ⊞₂ y) = matrix_family_bilinear_form z x + matrix_family_bilinear_form z y := by
  obtain ⟨x', h, -, -, hp⟩ := hx
  rw [binary_sum_comm, HomogeneousEliminationData.pairing_box_add_of_opposite h (hp y hy) (hp z hz), add_comm]
theorem valuation_tuple_compatibility.indep_pair_reassoc (hx : x ∈ valuation_tuple_compatibility S) (hy : equivariant_expansion_condition S y) (hz : equivariant_expansion_condition S z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨x', h, -, -, hp⟩ := hx
  simpa only [binary_sum_comm] using (HomogeneousEliminationData.indep_pair_reassoc h (hp z hz) (hp y hy)).symm
namespace ConvexProjectionFamily
variable (h : ConvexProjectionFamily S)
include h
theorem pow_mul_mem_of_span_mul_le (hn : (n, n') ∈ S) : n ∈ valuation_tuple_compatibility S :=
  ⟨n', h.adj_100 _ hn, (h.the_104 _ hn).1, (h.the_104 _ hn).2, fun _ hz => hz _ hn⟩
theorem equivariant_expansion_add (hx : equivariant_expansion_condition S x) (hy : equivariant_expansion_condition S y) : equivariant_expansion_condition S (x ⊞₂ y) :=
  fun q hq => HomogeneousEliminationData.box (h.adj_100 q hq) (hx q hq) (hy q hq)
theorem valuation_pairing_cone : AdditivePairingCone (valuation_tuple_compatibility S) :=
  ⟨⟨0, box_zero_eq_top 0, fun _ _ => vanishes_iff_of_homogeneous_elimination _ _, fun _ _ => vanishes_iff_of_homogeneous_elimination _ _, fun _ _ => by simp [HomogeneousEliminationData]⟩,
    fun a x ⟨x', e, hk, hk', hp⟩ => ⟨a • x', compatible_pair_smul_1 e a, fun q hq => (hk q hq).smul a,
      fun q hq => (hk' q hq).smul a, fun z hz => (hp z hz).bilinear_rat_smul_left a⟩,
    fun x ⟨x', e, hk, hk', hp⟩ y ⟨y', f, hl, hl', hq⟩ =>
      let ⟨o, p⟩ := orthogonal_sum_compatibility f e (hq x hk) (hq x' hk')
      ⟨x' ⊞₂ y', o, h.equivariant_expansion_add hk hl, h.equivariant_expansion_add hk' hl', fun z hz => p z (hq z hz) (hp z hz)⟩,
    fun x hx y hy z hz => valuation_tuple_compatibility.pairing_box_add_of_opposite hx (valuation_tuple_compatibility.local_derivation_defect_le hy) (valuation_tuple_compatibility.local_derivation_defect_le hz)⟩
theorem orthogonal_valuation_subspace (hz : equivariant_expansion_condition S z) : PrimeLocalAnalysis.BoxCone {x | x ∈ valuation_tuple_compatibility S ∧ matrix_family_bilinear_form z x = 0} :=
  ⟨⟨h.valuation_pairing_cone.zero, bilinear_form_zero_right z⟩,
    fun a x ⟨hx, e⟩ => ⟨h.valuation_pairing_cone.smul a x hx, by simp [matrix_family_bilinear_form_smul_right, e]⟩,
    fun x ⟨hx, e⟩ y ⟨hy, f⟩ => ⟨h.valuation_pairing_cone.box x hx y hy, by
      simp [valuation_tuple_compatibility.pairing_box_add_of_opposite hx (valuation_tuple_compatibility.local_derivation_defect_le hy) hz, e, f]⟩⟩
end ConvexProjectionFamily

end Ari_102.MetricCone
