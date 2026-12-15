module

public import P.GermRigidityOfLocalConstancy_M57263
public import P.ExistsNonzeroMinorAndLargerVanish_M09775
import P.ExistsCellMeasureOfSteps_M56375
import P.TransformSubmoduleBot_M50951
import P.SubspaceBoundOfTrivialKernel_M18360
import P.ExistsBoundedIntegralRealization_M33384

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.SubmoduleEstimates
open MetricCone Fin_101 int_102 int_102.Sub
variable {K : Type} [Field K] {M N : Fin_101.{0} K} {ι : Type} [Fintype ι] {a b : M.F}

def endomorphism_pair_relation (a b : M.F) (e : M.toint_102.admissible_endomorphisms) : Prop := e * e = e ∧ ∀ U, Mri_100.filtration_pair_compatible_1 a b U → U.transform_submodule e ≤ U

def ValuedChartConditions (a b : M.F) (S : M.Sub ι) : Prop := ∀ e, endomorphism_pair_relation a b e → S.transform_submodule e ≤ S

theorem valued_chart_bot : ValuedChartConditions a b (⊥ : M.Sub ι) := fun e _ => (transform_submodule_bot e).le

theorem ValuedChartConditions.ana_100 {S T : M.Sub ι} (hS : ValuedChartConditions a b S) (hT : ValuedChartConditions a b T) : ValuedChartConditions a b (S ⊔ T) := fun e he =>
  (transform_submodule_sup e S T).trans_le (sup_le_sup (hS e he) (hT e he))

theorem valued_chart_conditions_gradient (v : ι → K) {U : M.Sub Unit} (hU : Mri_100.filtration_pair_compatible_1 a b U) : ValuedChartConditions a b (U.homogeneous_gradient_estimate v) := fun e he =>
  (transform_submodule_map e _ U).trans_le (map_monomial_1 _ (he.2 U hU))

theorem exists_projection_onto_step (h : Mri_100.compatible_ring_filtrations a b) (t : ℝ) : ∃ e, endomorphism_pair_relation a b e ∧ transform_submodule e ⊤ = a.step t := by
  have comm : Mri_100.Pai_100 (fun _ : Unit => a) fun _ => b := ⟨fun _ => h, fun _ _ => ⟨h.weighted_matrix_condition_self, h.weighted_matrix_self⟩⟩
  obtain ⟨C, cell, the_104⟩ := comm.exists_cell_measure_of_steps
  obtain ⟨e, -, inter, -, image, der_100⟩ := exists_multiplicative_probability C
  have mea_102 : MeasurableSet {p : Unit → ℝ | t ≤ p ()} := measurableSet_le measurable_const (measurable_pi_apply ())
  refine ⟨e _, ⟨?_, fun U hU => (der_100 U).1 (the_104 U fun _ => hU) _ mea_102⟩, (image _ mea_102).trans (cell () t).1⟩
  rw [← inter _ _ mea_102 mea_102, Set.inter_self]

theorem interval_subspace_map_inf {c c' : M.Sub Unit} (h : c' ≤ c) {e : M.toint_102.admissible_endomorphisms} (he : e * e = e)
    (image : transform_submodule e ⊤ = c') {S T : M.Sub ι} (hS : S.transform_submodule e ≤ S) (hT : T.transform_submodule e ≤ T) :
    interval_subspace_map h ι S ⊓ interval_subspace_map h ι T = interval_subspace_map h ι (S ⊓ T) := by
  have mem : ∀ {x : ι → M.W}, x ∈ (c'.pow ι).1 ↔ ∀ i, e.1 (x i) = x i := by
    intro x
    simp only [aeval_mem_submodule_pow, ← image, mem_idempotent_image_iff_fixed he, forall_const]
  have idem : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val he) w
  have indexed_presentation_estimate : interval_subspace_map h ι T ≤ interval_subspace_map h ι (T ⊓ c.pow ι ⊔ c'.pow ι) :=
    (interval_subspace_map_le_iff_1 h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right))
  refine le_antisymm ((inf_le_inf_left _ indexed_presentation_estimate).trans ?_) ((interval_subspace_map h ι).mono.map_inf_le S T)
  rw [← interval_subspace_map_inf_1 h le_sup_right, interval_subspace_map_le_iff_1]
  rintro x ⟨⟨hxS, h_loc_6446⟩, hxc⟩
  obtain ⟨t, ⟨ht, -⟩, β, hβ, rfl⟩ := Submodule.mem_sup.1 h_loc_6446
  have low : (fun i => e.1 ((t + β) i)) ∈ (c'.pow ι).1 := mem.2 fun i => idem _
  have sta_101 : (t + β - fun i => e.1 ((t + β) i)) = t - fun i => e.1 (t i) := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, map_add, mem.1 hβ i, add_sub_add_right_eq_sub]
  refine Submodule.mem_sup.2 ⟨_, ⟨⟨sub_mem hxS (transform_submodule_le_iff.1 hS _ hxS), ?_⟩,
    sub_mem hxc (span_insert_one_pow_mono h low)⟩, _, low, sub_add_cancel _ _⟩
  rw [sta_101]
  exact sub_mem ht (transform_submodule_le_iff.1 hT _ ht)

theorem filtration_inf_compatibility (h : Mri_100.compatible_ring_filtrations a b) (C : M.DescendingFiltration) (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ t, C.c j = a.step t)
    {S T : M.Sub ι} (hS : ValuedChartConditions a b S) (hT : ValuedChartConditions a b T) : eta_100 (C.filtration_subspace_map ι S ⊓ C.filtration_subspace_map ι T) = eta_100 (S ⊓ T) := by
  have h_exists_34 : ∀ j, ∃ e, endomorphism_pair_relation a b e ∧ transform_submodule e ⊤ = C.c j := fun j => by
    rcases hC j with e | e | ⟨t, e⟩ <;> rw [e]
    · exact ⟨1, ⟨mul_one 1, fun U _ => (transform_submodule_one U).le⟩, transform_submodule_one ⊤⟩
    · exact ⟨0, ⟨mul_zero 0, fun U _ => (transform_zero U).trans_le bot_le⟩, transform_zero ⊤⟩
    · exact exists_projection_onto_step h t
  rw [← C.siegel_value_le_of_polynomial_map.rank_transport_eq ι (S ⊓ T), ← inf_idem (C.siegel_value_le_of_polynomial_map.transfer_invariant_valuation_predicate ι (S ⊓ T))]
  refine (C.filtration_inf_compatibility S T).trans (Eq.trans ?_ (C.filtration_inf_compatibility _ _).symm)
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨e, he, image⟩ := h_exists_34 j.succ
  rw [inf_idem, interval_subspace_map_inf _ he.1 image (hS e he) (hT e he)]

theorem transfer_sup (a : M.F) : ∃ (N : Fin_101.{0} K) (d : MeasurePreservingSubmoduleMap M N) (a' : N.F), CompatibleMeasureSubspaces d a a' ∧
    ∀ b, Mri_100.compatible_ring_filtrations a b → ∀ (ι : Type) [Fintype ι] (S T : M.Sub ι), ValuedChartConditions a b S → ValuedChartConditions a b T →
      d.transfer_invariant_valuation_predicate ι (S ⊔ T) = d.transfer_invariant_valuation_predicate ι S ⊔ d.transfer_invariant_valuation_predicate ι T := by
  obtain ⟨C, 𝒰, N, U, a', -, hC, -, transfer_invariant_valuation_predicate, -⟩ := ultraproduct_valuation_transfer M a (AdmissibleSubobjectAction.triv Unit M) fun _ => rfl
  refine ⟨N, _, a', transfer_invariant_valuation_predicate, fun b h ι _ S T hS hT => ?_⟩
  set d := U.siegel_value_le_of_polynomial_map fun i => (C i).siegel_value_le_of_polynomial_map
  have meet : eta_100 (d.transfer_invariant_valuation_predicate ι S ⊓ d.transfer_invariant_valuation_predicate ι T) = eta_100 (S ⊓ T) := by
    rw [U.transfer_product_apply, U.transfer_product_apply, ← U.class_inf, U.submodule_transfer_invariant_eq]
    exact (congrArg _ (funext fun i => filtration_inf_compatibility h (C i) (hC i) hS hT)).trans (ultrafilter_limit_const _)
  refine (Con_101.eq_of_le_of_val_ge ((d.transfer_invariant_valuation_predicate ι).mono.le_map_sup S T) ?_).symm
  have := weight_sup_add_weight_inf (d.transfer_invariant_valuation_predicate ι S) (d.transfer_invariant_valuation_predicate ι T)
  rw [val_eq_ratio_multiplier, val_eq_ratio_multiplier, d.rank_transport_eq]
  rw [meet, d.rank_transport_eq, d.rank_transport_eq] at this
  linarith [weight_sup_add_weight_inf S T]

theorem eventually_bounded_ratio_of_nonzero_vector {v : ι → K} (wed_100 : v ≠ 0) (U : M.Sub Unit) : eta_100 (M := M) (U.homogeneous_gradient_estimate v) = eta_100 U := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.1 wed_100
  refine subspace_bound_of_trivial_kernel (map_bot_of_left_inverse (s := Matrix.of fun _ k => if k = i then (v i)⁻¹ else 0) ?_) U
  ext
  simp [Matrix.mul_apply, inv_mul_cancel₀ hi]

theorem transfer_homogeneous_gradient (d : MeasurePreservingSubmoduleMap M N) (v : ι → K) (U : M.Sub Unit) : d.transfer_invariant_valuation_predicate ι (U.homogeneous_gradient_estimate v) = (d.transfer_invariant_valuation_predicate Unit U).homogeneous_gradient_estimate v := by
  refine (Con_101.eq_of_le_of_val_ge (L := N.Sub ι) (d.map_le _ U) ?_).symm
  rcases eq_or_ne v 0 with rfl | wed_100
  · rw [show (Matrix.of fun i (_ : Unit) => (0 : ι → K) i) = 0 from rfl, map_zero_matrix, map_zero_matrix, d.valuation_transfer_bot]
  · exact ((d.rank_transport_eq ι _).trans ((eventually_bounded_ratio_of_nonzero_vector wed_100 U).trans ((d.rank_transport_eq Unit U).symm.trans (eventually_bounded_ratio_of_nonzero_vector wed_100 _).symm))).le

section Sum
variable {d : MeasurePreservingSubmoduleMap M N} (sup : ∀ S T : M.Sub ι, ValuedChartConditions a b S → ValuedChartConditions a b T → d.transfer_invariant_valuation_predicate ι (S ⊔ T) = d.transfer_invariant_valuation_predicate ι S ⊔ d.transfer_invariant_valuation_predicate ι T)
include sup

theorem valuation_transfer_isup {κ : Type} [Fintype κ] (v : κ → ι → K) {U : κ → M.Sub Unit} (hU : ∀ i, Mri_100.filtration_pair_compatible_1 a b (U i)) :
    ValuedChartConditions a b (⨆ i, (U i).homogeneous_gradient_estimate (v i) : M.Sub ι) ∧
      d.transfer_invariant_valuation_predicate ι (⨆ i, (U i).homogeneous_gradient_estimate (v i)) = ⨆ i, ((d.transfer_invariant_valuation_predicate Unit (U i)).homogeneous_gradient_estimate (v i) : N.Sub ι) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact ⟨valued_chart_bot, d.valuation_transfer_bot⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact ⟨(valued_chart_conditions_gradient _ (hU i)).ana_100 ih.1, by rw [sup _ _ (valued_chart_conditions_gradient _ (hU i)) ih.1, ih.2, transfer_homogeneous_gradient]⟩
end Sum

section GradedFractionGenerators
variable {d : MeasurePreservingSubmoduleMap M N} {a' : N.F} (transfer_invariant_valuation_predicate : CompatibleMeasureSubspaces d a a') (h : Mri_100.compatible_ring_filtrations a b)
include transfer_invariant_valuation_predicate h

theorem adjoint_image_eq : d.adjoint_sub_eq_smul_imaginary_unit b = a' := by
  have adj_100 : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit a) (d.adjoint_sub_eq_smul_imaginary_unit b) :=
    d.compatible_pair_of_sections h (Mri_100.dist_ultraproduct_transfer_1 _ _ _ ((matrix_family_pairing_comm _ _).trans ((transfer_invariant_valuation_predicate.independent_sum_matrix_estimate b).trans (matrix_family_pairing_comm _ _))))
  exact transfer_invariant_valuation_predicate.adj_100.presentation_support_restriction (transfer_invariant_valuation_predicate.the_104 b) transfer_invariant_valuation_predicate.adj_100.weighted_matrix_self (Eq.trans adj_100.symm (Eq.symm transfer_invariant_valuation_predicate.adj_100.symm))

theorem transfer_translation {y : M.F} (hy : Mri_100.weighted_witt_matrix_condition a b y) : d.adjoint_sub_eq_smul_imaginary_unit (y ⊞₂ b) = d.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ a' := by
  rw [d.shadow_map_add_pair, adjoint_image_eq transfer_invariant_valuation_predicate h]
  rw [adjoint_image_eq transfer_invariant_valuation_predicate h, transfer_invariant_valuation_predicate.adj_100.bilinear_form_eq_neg (transfer_invariant_valuation_predicate.the_104 y), transfer_invariant_valuation_predicate.independent_sum_matrix_estimate, h.bilinear_form_eq_neg hy]
end GradedFractionGenerators

theorem compatible_pair_matrix_comparison {a b b' : M.F} (h : Mri_100.compatible_ring_filtrations a b) (h' : Mri_100.compatible_ring_filtrations a b') {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, Mri_100.weighted_witt_matrix_condition a b (x i) ∧ Mri_100.weighted_witt_matrix_condition a b' (x i))
    (hy : ∀ k, Mri_100.weighted_witt_matrix_condition a b (y k) ∧ Mri_100.weighted_witt_matrix_condition a b' (y k)) (v : κ → ρ → K) (v' : κ' → ρ → K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    eta_100 (M := M) ((⨆ i, homogeneous_gradient_estimate (v i) ((x i).step (α i))) ⊔ (⨆ k, homogeneous_gradient_estimate (v' k) ((y k ⊞₂ b).step (β k)))) =
    eta_100 (M := M) ((⨆ i, homogeneous_gradient_estimate (v i) ((x i).step (α i))) ⊔ (⨆ k, homogeneous_gradient_estimate (v' k) ((y k ⊞₂ b').step (β k)))) := by
  obtain ⟨N, d, a', transfer_invariant_valuation_predicate, sup⟩ := transfer_sup a
  have read : ∀ c, Mri_100.compatible_ring_filtrations a c → (∀ i, Mri_100.weighted_witt_matrix_condition a c (x i)) → (∀ k, Mri_100.weighted_witt_matrix_condition a c (y k)) →
      eta_100 (M := M) ((⨆ i, homogeneous_gradient_estimate (v i) ((x i).step (α i))) ⊔ (⨆ k, homogeneous_gradient_estimate (v' k) ((y k ⊞₂ c).step (β k)))) =
      eta_100 (M := N) ((⨆ i, homogeneous_gradient_estimate (v i) ((d.adjoint_sub_eq_smul_imaginary_unit (x i)).step (α i))) ⊔
        (⨆ k, homogeneous_gradient_estimate (v' k) ((d.adjoint_sub_eq_smul_imaginary_unit (y k) ⊞₂ a').step (β k)))) := fun c hc admissible_of_bounded_matrix_tests eventually_residue_span_bound => by
    obtain ⟨h_loc_17838, e₁⟩ := valuation_transfer_isup (sup c hc ρ) v fun i => admissible_of_bounded_matrix_tests i (α i)
    obtain ⟨h_arg_7751, e₂⟩ := valuation_transfer_isup (sup c hc ρ) v' fun k => hc.weighted_matrix_condition_add_2 (eventually_residue_span_bound k) hc.weighted_matrix_self (β k)
    rw [← d.rank_transport_eq, sup c hc ρ _ _ h_loc_17838 h_arg_7751, e₁, e₂]
    simp only [← d.step_eq_1, transfer_translation transfer_invariant_valuation_predicate hc (eventually_residue_span_bound _)]
  rw [read b h (fun i => (hx i).1) fun k => (hy k).1, read b' h' (fun i => (hx i).2) fun k => (hy k).2]

end Ari_102.PrimeLocalAnalysis.SubmoduleEstimates
