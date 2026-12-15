module

public import P.AdjointSubEqSmulImaginaryUnit_M90368
public import P.InfStepLeSumStep_M77897
public import P.ExistsUniformWeightPowerBound_M00188

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.MeasureWeights
open MetricCone Had_100

section Lattice
variable {L : Type*} [CompleteValuedLattice L]

def filtration_relation (z b : Mri_100 L) : Prop := ∀ a, z.step a = ⊤ ∨ z.step a = ⊥ ∨ ∃ t, z.step a = b.step t

theorem prime_weight_bound_comparison (A : ℝ≥0) (x : Mri_100 L) : filtration_relation (x.prime_weight_bound_of_uniform_estimate A) x := by
  intro a; rw [Mri_100.truncated_filtration_step]; split_ifs
  exacts [.inl rfl, .inr (.inr ⟨a, rfl⟩), .inr (.inl rfl)]

theorem filtration_relation.the_104 {z b n n' : Mri_100 L} (h : filtration_relation z b) (hn : Mri_100.compatible_ring_filtrations n n')
    (hb : Mri_100.weighted_witt_matrix_condition n n' b) : Mri_100.weighted_witt_matrix_condition n n' z := by
  intro a; obtain ⟨k₀, k₁, -⟩ := hn.compatible_pair_lattice_closure
  rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [k₁, k₀, hb t]

theorem filtration_pair_compatible_of_step {z z' : Mri_100 L} (h : Mri_100.compatible_ring_filtrations z z') {A : L}
    (hA : ∀ a, A ≤ z.step a ∨ z.step a ≤ A) : Mri_100.filtration_pair_compatible_1 z z' A := by
  refine (h.com_101 A).2 fun a ha => ?_
  have c := h.is_compl_step_of_mass_zero ha
  rcases hA a with l | l
  · rw [inf_eq_left.2 l, sup_eq_left.2 inf_le_left]
  rw [inf_eq_right.2 l]
  refine (Con_101.eq_of_le_of_val_ge (sup_le l inf_le_left) ?_).symm
  have m₁ := Con_101.sym_101 (z.step a) (A ⊓ z'.step (-a))
  rw [← inf_assoc, inf_eq_left.2 l, c.inf_eq_bot, CompleteValuedLattice.val_bot] at m₁
  have m₂ := Con_101.sym_101 (z.step a) (z'.step (-a))
  rw [c.sup_eq_top, c.inf_eq_bot, CompleteValuedLattice.val_bot] at m₂
  linarith [Con_101.sym_101 A (z'.step (-a)), Con_101.val_mono (le_top : A ⊔ z'.step (-a) ≤ ⊤)]

theorem step_add_bounds {x : Mri_100 L} {B : ℝ} (hx : Mri_100.BoundedFiltration x B) (y : Mri_100 L) (s : ℝ) :
    y.step (s + B) ≤ (x ⊞₂ y).step s ∧ (x ⊞₂ y).step s ≤ y.step (s - B) := by
  refine ⟨?_, Mri_100.convolution_step_le (z := y.represents_ultralimit_scalar_action B) (fun a b => ?_) s⟩
  · have e := Mri_100.inf_step_le_sum_step_1 x y (-B) (s + B)
    rwa [hx.low _ le_rfl, top_inf_eq, show -B + (s + B) = s by ring] at e
  rw [Mri_100.shift_step]; rcases le_or_gt a B with l | l
  · exact inf_le_right.trans (y.anti (by linarith))
  · rw [hx.high a l, bot_inf_eq]; exact bot_le

theorem eq_of_compatible_weighted_pair_1 {z z' w : Mri_100 L} (h : Mri_100.compatible_ring_filtrations z z') (hw : Mri_100.compatible_ring_filtrations z w) (hk : Mri_100.weighted_witt_matrix_condition z z' w) :
    w = z' := h.presentation_support_restriction hk h.weighted_matrix_self (Eq.trans hw.symm (Eq.symm h.symm))

theorem dist_eq_of_weighted_compatibility {b b' z z' : Mri_100 L} (hb : Mri_100.compatible_ring_filtrations b b') (hz : Mri_100.compatible_ring_filtrations z z') (h : Mri_100.weighted_witt_matrix_condition b b' z')
    (h' : Mri_100.weighted_witt_matrix_condition z z' b) : dist z' b' = dist z b := by
  have e₁ := (hb.filtration_split_iff z').1 h; have e₂ := (hz.filtration_split_iff b).1 h'
  obtain ⟨n₁, -, -⟩ := norm_pairing_dist_of_sum_eq_zero hb; obtain ⟨n₂, -, -⟩ := norm_pairing_dist_of_sum_eq_zero hz
  simp only [matrix_family_bilinear_form, dist_comm b, n₁, n₂] at e₁ e₂
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by linarith)

theorem prime_weight_mul {k : ℝ≥0} (hk : k ≠ 0) (A : ℝ≥0) (x : Mri_100 L) :
    (k • x).prime_weight_bound_of_uniform_estimate (k * A) = k • x.prime_weight_bound_of_uniform_estimate A := by
  have hk' : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
  refine Mri_100.ext (funext fun a => ?_)
  simp only [Mri_100.truncated_filtration_step, Mri_100.smul_step_bounds hk, NNReal.coe_mul, div_le_iff₀ hk', neg_mul,
    mul_comm (A : ℝ)]
end Lattice

variable {K : Type} [Field K] {M N : Fin_101.{0} K}

theorem filtration_relation.bilinear_form_preserved (d : Fin_101.MeasurePreservingSubmoduleMap M N) {x b z : M.F} (h : filtration_relation z b)
    (hx : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit b) ≤ matrix_family_bilinear_form x b) : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit z) = matrix_family_bilinear_form x z := by
  have l := Mri_100.transfer_map_add _ _ _ hx
  rw [Mri_100.independent_sum_matrix_estimate, Mri_100.independent_sum_matrix_estimate, Mri_100.joint_measure_eq_of_upper_rectangles x z (μ := Mri_100.theta_add_two_smul (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit z)) fun s t => ?_]
  simp only [Mri_100.measure_upper_rectangle_eq_inf, Fin_101.MeasurePreservingSubmoduleMap.step_eq_1]; rcases h t with e | e | ⟨r, e⟩ <;> rw [e]
  · simp only [d.top_valuation_decomposition, inf_top_eq]; exact d.rank_transport_eq Unit _
  · simp only [d.valuation_transfer_bot, inf_bot_eq, CompleteValuedLattice.val_bot]
  have := congrArg (fun μ : Measure (ℝ × ℝ) => μ.real (Set.Ici s ×ˢ Set.Ici r)) l
  simp only [Mri_100.measure_upper_rectangle_eq_inf] at this; exact this

theorem filtration_relation.siegel_value_le_of_polynomial_map (d : Fin_101.MeasurePreservingSubmoduleMap M N) {b z : M.F} (h : filtration_relation z b) :
    filtration_relation (d.adjoint_sub_eq_smul_imaginary_unit z) (d.adjoint_sub_eq_smul_imaginary_unit b) := by
  intro a; simp only [Fin_101.MeasurePreservingSubmoduleMap.step_eq_1]; rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [.inl (d.top_valuation_decomposition Unit), .inr (.inl d.valuation_transfer_bot), .inr (.inr ⟨t, rfl⟩)]

theorem adjoint_pair_comparison (d : Fin_101.MeasurePreservingSubmoduleMap M N) {x x' : M.F} (h : Mri_100.compatible_ring_filtrations x x')
    (e : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit x') ≤ matrix_family_bilinear_form x x') : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit x') := by
  rw [Mri_100.compatible_ring_filtrations, ← map_sum_of_pairing_le d e, h, d.adjoint_difference_zero]

section ThetaRelationEmbedding
variable {c : Fin_101.MeasurePreservingSubmoduleMap M N} {V : M.F} {V' : N.F} (h : Fin_101.CompatibleMeasureSubspaces c V V')
include h

theorem weighted_matrix_of_compatible_pair {x x' : M.F} (ho : Mri_100.compatible_ring_filtrations x x') (hk : Mri_100.weighted_witt_matrix_condition x x' V) :
    Mri_100.compatible_ring_filtrations (c.adjoint_sub_eq_smul_imaginary_unit x) (c.adjoint_sub_eq_smul_imaginary_unit x') ∧ Mri_100.weighted_witt_matrix_condition (c.adjoint_sub_eq_smul_imaginary_unit x) (c.adjoint_sub_eq_smul_imaginary_unit x') (c.adjoint_sub_eq_smul_imaginary_unit V) ∧
      Mri_100.weighted_witt_matrix_condition (c.adjoint_sub_eq_smul_imaginary_unit x) (c.adjoint_sub_eq_smul_imaginary_unit x') V' := by
  have o : Mri_100.compatible_ring_filtrations (c.adjoint_sub_eq_smul_imaginary_unit x) (c.adjoint_sub_eq_smul_imaginary_unit x') := c.compatible_pair_of_sections ho (h.germ_rigidity_of_local_constancy (by
    rw [show x ⊞₂ x' = 0 from ho, bilinear_form_zero_right, (ho.filtration_split_iff V).1 hk]))
  have k := (transport_weighted_condition_and_pairings c o hk).1
  have e₁ := (h.adj_100.filtration_split_iff _).1 (h.the_104 x); have e₂ := (h.adj_100.filtration_split_iff _).1 (h.the_104 x')
  have e₃ := (o.filtration_split_iff _).1 k
  refine ⟨o, k, (o.filtration_split_iff _).2 ?_⟩
  rw [matrix_family_pairing_comm (c.adjoint_sub_eq_smul_imaginary_unit V), matrix_family_pairing_comm (c.adjoint_sub_eq_smul_imaginary_unit V)] at e₃; rw [matrix_family_pairing_comm V', matrix_family_pairing_comm V']; linarith

theorem compatible_pair_projection {W : M.F} (ho : Mri_100.compatible_ring_filtrations V W) : c.adjoint_sub_eq_smul_imaginary_unit W = V' :=
  eq_of_compatible_weighted_pair_1 h.adj_100 (weighted_matrix_of_compatible_pair h ho ho.weighted_matrix_condition_self).1 (h.the_104 W)
end ThetaRelationEmbedding

end Ari_102.PrimeLocalAnalysis.MeasureWeights
