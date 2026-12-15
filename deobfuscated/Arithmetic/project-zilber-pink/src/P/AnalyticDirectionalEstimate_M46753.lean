module

public import P.GermRigidityOfLocalConstancy_M57263
public import P.ExistsNonzeroMinorAndLargerVanish_M09775
import P.ExistsCellMeasureOfSteps_M56375
import P.TransformSubmoduleBot_M50951
import P.SubspaceBoundOfTrivialKernel_M18360
import P.ExistsBoundedIntegralRealization_M33384
import P.ExistsFieldExtensionOfIntegral_M83562

@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis.SubmoduleEstimates

open MetricCone Fin_101 int_102 int_102.Sub

variable {K : Type} [Field K] {M N : Fin_101.{0} K} {ι : Type} [Fintype ι] {a b : M.F}

def endomorphism_pair_relation (a b : M.F) (e : M.toint_102.admissible_endomorphisms) : Prop :=
  e * e = e ∧ ∀ U, Mri_100.filtration_pair_compatible_1 a b U → U.transform_submodule e ≤ U

def ValuedChartConditions (a b : M.F) (S : M.Sub ι) : Prop := ∀ e, endomorphism_pair_relation a b e → S.transform_submodule e ≤ S

theorem valued_chart_bot : ValuedChartConditions a b (⊥ : M.Sub ι) := fun e _ => by rw [transform_submodule_bot]

theorem ValuedChartConditions.ana_100 {S T : M.Sub ι} (hS : ValuedChartConditions a b S) (hT : ValuedChartConditions a b T) : ValuedChartConditions a b (S ⊔ T) :=
  fun e he => by rw [transform_submodule_sup]; exact sup_le_sup (hS e he) (hT e he)

theorem valued_chart_conditions_gradient (v : ι → K) {U : M.Sub Unit} (hU : Mri_100.filtration_pair_compatible_1 a b U) : ValuedChartConditions a b (U.homogeneous_gradient_estimate v) :=
  fun e he => by rw [int_102.Sub.homogeneous_gradient_estimate, Sub.transform_submodule_map]; exact map_monomial_1 _ (he.2 U hU)

theorem exists_projection_onto_step (h : Mri_100.compatible_ring_filtrations a b) (t : ℝ) :
    ∃ e, endomorphism_pair_relation a b e ∧ transform_submodule e ⊤ = a.step t := by
  obtain ⟨e, he, hA, hB⟩ := exists_complementary_projection (h.is_compl_step_of_compatible t)
  refine ⟨e, ⟨he, fun U hU => ?_⟩, hA⟩
  set B' := ⨆ s ∈ Set.Ioi (-t), b.step s
  have h_loc_2618 : ∀ w : Unit → M.W, (fun i => e.1 (w i)) ∈ (a.step t).1 :=
    fun w => hA ▸ ⟨w, trivial, rfl⟩
  have h_loc_4122 : ∀ w : Unit → M.W, (fun i => (1 - e).1 (w i)) ∈ B'.1 := fun w => hB ▸ ⟨w, trivial, rfl⟩
  have kill : ∀ w : Unit → M.W, w ∈ B'.1 → (fun i => e.1 (w i)) = 0 := fun w hw =>
      funext fun i => by
    simpa [show (1 - e).1 = 1 - e.1 from rfl] using (mem_idempotent_image_iff_fixed
      (IsIdempotentElem.one_sub (show IsIdempotentElem e from he))).1 (hB ▸ hw) i
  have bound : ∀ r < t, a.exists_computable_theta_level {r} = 0 → eta_100 (U ⊔ U.transform_submodule e) ≤ eta_100 U +
      (eta_100 (a.step r) - eta_100 (a.step t)) := by
    intro r hr hr0
    have exists_log_height_bound_of_monic : a.step t ≤ a.step r := a.anti hr.le
    have h_le_1937 : b.step (-r) ≤ B' := le_iSup₂_of_le (-r) (neg_lt_neg hr) le_rfl
    have sub : U.transform_submodule e ≤ U ⊔ (a.step r ⊓ B') := by
      rintro _ ⟨u, hu, rfl⟩
      rw [(h.com_101 U).1 hU r hr0] at hu
      obtain ⟨u1, hu1, mem_subfield_of_algebraic_sequence, hu2, rfl⟩ := Submodule.mem_sup.1 hu
      have mul_106 := congrFun (kill mem_subfield_of_algebraic_sequence (h_le_1937 hu2.2))
      have e1 : (fun i => e.1 ((u1 + mem_subfield_of_algebraic_sequence) i)) = u1 - (u1 - fun i => e.1 (u1 i)) := funext fun i => by
        have := mul_106 i; simp only [Pi.add_apply, map_add, Pi.sub_apply, Pi.zero_apply] at this ⊢
        rw [this]; abel
      show (fun i => e.1 ((u1 + mem_subfield_of_algebraic_sequence) i)) ∈ (U ⊔ a.step r ⊓ B').1
      rw [e1]
      exact Submodule.sub_mem_sup hu1.1
        ⟨Submodule.sub_mem _ hu1.2 (exists_log_height_bound_of_monic (h_loc_2618 u1)), by convert h_loc_4122 u1 using 1⟩
    have hs : a.step t ⊔ a.step r ⊓ B' = a.step r := by
      rw [inf_comm, ← sup_inf_assoc_of_le _ exists_log_height_bound_of_monic, (h.is_compl_step_of_compatible t).sup_eq_top, top_inf_eq]
    have m := weight_sup_add_weight_inf (a.step t) (a.step r ⊓ B')
    rw [← inf_assoc, inf_eq_left.2 exists_log_height_bound_of_monic, (h.is_compl_step_of_compatible t).inf_eq_bot, bottom_weight_eq_zero, hs] at m
    linarith [sup_bound_le_add U (a.step r ⊓ B'), subspace_measure_strict_mono.monotone (sup_le le_sup_left sub)]
  have eventual_galois_of_transcendence_basis : ∃ᶠ r in 𝓝[<] t, a.exists_computable_theta_level {r} = 0 := Filter.frequently_iff.2 fun hV => by
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hV
    obtain ⟨r, hr, hlr, exists_log_height_bound_of_monic⟩ :=
      (MeasureTheory.Measure.dense_of_ae (Mri_100.IntegrableFunctions_2.ae_singleton_measure_zero a)).exists_between hl
    exact ⟨r, hsub ⟨hlr, exists_log_height_bound_of_monic⟩, hr⟩
  suffices hle : eta_100 (U ⊔ U.transform_submodule e) ≤ eta_100 U from
    le_sup_right.trans (eq_of_le_of_rank_ge le_sup_left hle).symm.le
  by_contra! hlt
  have ev := ((Mri_100.tendsto_step_val_left a t).sub_const (val (a.step t))).eventually
    (Iio_mem_nhds (show _ < eta_100 (U ⊔ U.transform_submodule e) - eta_100 U by rw [sub_self]; exact sub_pos.2 hlt))
  obtain ⟨r, hr0, h_loc_14562, hr⟩ := (eventual_galois_of_transcendence_basis.and_eventually (ev.and self_mem_nhdsWithin)).exists
  simp only [val_eq_ratio_multiplier] at h_loc_14562
  linarith [bound r hr hr0]

theorem interval_subspace_map_inf {c c' : M.Sub Unit} (h : c' ≤ c) {e : M.toint_102.admissible_endomorphisms} (he : e * e = e)
    (image : transform_submodule e ⊤ = c') {S T : M.Sub ι} (hS : S.transform_submodule e ≤ S) (hT : T.transform_submodule e ≤ T) :
    interval_subspace_map h ι S ⊓ interval_subspace_map h ι T = interval_subspace_map h ι (S ⊓ T) := by
  have hE : (⊤ : M.Sub ι).transform_submodule e = c'.pow ι := by rw [← mul_pow_factorization, Sub.transform_submodule_pow, image]
  have fix : ∀ x : ι → M.W, x ∈ (c'.pow ι).1 → (fun i => e.1 (x i)) = x := fun x hx =>
    funext ((mem_idempotent_image_iff_fixed he).1 (hE ▸ hx))
  have mem_adjoin_sum_of_generators : ∀ x : ι → M.W, (fun i => e.1 (x i)) ∈ (c'.pow ι).1 := fun x => hE ▸ ⟨x, trivial, rfl⟩
  have part : ∀ X : M.Sub ι, X.transform_submodule e ≤ X → ∀ z : ι → M.W, z ∈ (X ⊓ c.pow ι ⊔ c'.pow ι).1 →
      (z - fun i => e.1 (z i)) ∈ (X ⊓ c.pow ι).1 := by
    intro X hX z hz
    obtain ⟨s, hs, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
    have qua_113 : ((s + b) - fun i => e.1 ((s + b) i)) = s - fun i => e.1 (s i) := funext fun i => by
      have hi := congrFun (fix b hb) i
      simp only [Pi.add_apply, Pi.sub_apply, map_add] at hi ⊢; rw [hi]; abel
    rw [qua_113]
    exact Submodule.sub_mem _ hs ⟨hX ⟨s, hs.1, rfl⟩, span_insert_one_pow_mono h (mem_adjoin_sum_of_generators s)⟩
  have norm : ∀ X : M.Sub ι, interval_subspace_map h ι X = interval_subspace_map h ι (X ⊓ c.pow ι ⊔ c'.pow ι) := fun X =>
    le_antisymm ((interval_subspace_map_le_iff_1 h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))
      ((interval_subspace_map_le_iff_1 h).2 inf_le_left)
  refine le_antisymm ?_ (le_inf ((interval_subspace_map h ι).monotone inf_le_left)
      ((interval_subspace_map h ι).monotone inf_le_right))
  rw [norm S, norm T, ← interval_subspace_map_inf_1 h le_sup_right, interval_subspace_map_le_iff_1]
  intro z hz
  have h1 := part S hS z hz.1.1
  rw [← sub_add_cancel z fun i => e.1 (z i)]
  exact Submodule.add_mem_sup ⟨⟨h1.1, (part T hT z hz.1.2).1⟩, h1.2⟩ (mem_adjoin_sum_of_generators z)

theorem filtration_inf_compatibility (h : Mri_100.compatible_ring_filtrations a b) (C : M.DescendingFiltration)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ t, C.c j = a.step t)
    {S T : M.Sub ι} (hS : ValuedChartConditions a b S) (hT : ValuedChartConditions a b T) : eta_100 (C.filtration_subspace_map ι S ⊓ C.filtration_subspace_map ι T) =
        eta_100 (S ⊓ T) := by
  have local_sq_error_cutoff_estimate : ∀ j : Fin C.n, interval_subspace_map (C.witt_level_representation_bound j) ι S ⊓ interval_subspace_map (C.witt_level_representation_bound j) ι T =
      interval_subspace_map (C.witt_level_representation_bound j) ι (S ⊓ T) := fun j => by
    rcases hC j.succ with e | e | ⟨t, e⟩
    · exact interval_subspace_map_inf _ (mul_one 1) (by rw [Sub.transform_submodule_one, e]) (Sub.transform_submodule_one S).le
        (Sub.transform_submodule_one T).le
    · exact interval_subspace_map_inf _ (mul_zero 0) (by rw [Sub.transform_zero, e])
        ((Sub.transform_zero S).trans_le bot_le) ((Sub.transform_zero T).trans_le bot_le)
    · obtain ⟨f, hf, im⟩ := exists_projection_onto_step h t
      exact interval_subspace_map_inf _ hf.1 (im.trans e.symm) (hS f hf) (hT f hf)
  have := C.filtration_inf_compatibility (S ⊓ T) (S ⊓ T)
  simp only [inf_idem] at this
  rw [C.filtration_inf_compatibility, Finset.sum_congr rfl fun j _ => by rw [local_sq_error_cutoff_estimate j], ← this]
  exact C.siegel_value_le_of_polynomial_map.rank_transport_eq ι (S ⊓ T)

theorem transfer_sup (a : M.F) :
    ∃ (N : Fin_101.{0} K) (d : MeasurePreservingSubmoduleMap M N) (a' : N.F), CompatibleMeasureSubspaces d a a' ∧
    ∀ b, Mri_100.compatible_ring_filtrations a b → ∀ (ι : Type) [Fintype ι] (S T : M.Sub ι), ValuedChartConditions a b S → ValuedChartConditions a b T →
      d.transfer_invariant_valuation_predicate ι (S ⊔ T) = d.transfer_invariant_valuation_predicate ι S ⊔ d.transfer_invariant_valuation_predicate ι T := by
  obtain ⟨C, 𝒰, N, U, a', -, hC, -, transfer_invariant_valuation_predicate, -⟩ := ultraproduct_valuation_transfer M a
      (AdmissibleSubobjectAction.triv Unit M) fun _ => rfl
  refine ⟨N, _, a', transfer_invariant_valuation_predicate, fun b h ι _ S T hS hT => ?_⟩
  rw [U.transfer_product_apply, U.transfer_product_apply, U.transfer_product_apply, ← U.submodule_transfer_sup]
  congr 1; funext i
  show (C i).filtration_subspace_map ι (S ⊔ T) = (C i).filtration_subspace_map ι S ⊔ (C i).filtration_subspace_map ι T
  have l := fun X => (C i).siegel_value_le_of_polynomial_map.rank_transport_eq ι X
  refine (eq_of_le_of_rank_ge (sup_le ((C i).filtration_subspace_map ι |>.mono le_sup_left)
    ((C i).filtration_subspace_map ι |>.mono le_sup_right)) ?_).symm
  have := weight_sup_add_weight_inf ((C i).filtration_subspace_map ι S) ((C i).filtration_subspace_map ι T); have := weight_sup_add_weight_inf S T
  have := l (S ⊔ T); have := l S; have := l T; have := filtration_inf_compatibility h (C i) (hC i) hS hT
  change eta_100 ((C i).filtration_subspace_map ι (S ⊔ T)) ≤ _
  simp only [DescendingFiltration.siegel_value_le_of_polynomial_map] at *
  linarith

theorem eventually_bounded_ratio_of_nonzero_vector {v : ι → K} (wed_100 : v ≠ 0) (U : M.Sub Unit) : eta_100 (M := M) (U.homogeneous_gradient_estimate v) = eta_100 U := by
  refine subspace_bound_of_trivial_kernel (bot_unique fun x hx => ?_) U
  obtain ⟨i, hi⟩ := Function.ne_iff.1 wed_100
  have h := congrFun (show arithmeticAction_1 M.W _ x = 0 from hx) i
  simp [binary_map_apply_eq_sum] at h; show x = 0; funext u; exact h.resolve_left hi

theorem transfer_homogeneous_gradient (d : MeasurePreservingSubmoduleMap M N) (v : ι → K) (U : M.Sub Unit) : d.transfer_invariant_valuation_predicate ι (U.homogeneous_gradient_estimate v) =
    (d.transfer_invariant_valuation_predicate Unit U).homogeneous_gradient_estimate v := by
  by_cases wed_100 : v = 0
  · have h0 : ∀ {P : Fin_101.{0} K} (W : P.Sub Unit), W.homogeneous_gradient_estimate v = ⊥ := fun W => bot_unique fun x hx => by
      obtain ⟨w, -, rfl⟩ := mem_scalar_family_iff.1 hx; show _ = 0; funext i; simp [wed_100]
    rw [h0, h0, d.valuation_transfer_bot]
  exact (eq_of_le_of_rank_ge (d.map_le _ U)
      ((le_of_eq (by rw [← homogeneous_gradient_estimate, ← homogeneous_gradient_estimate, eventually_bounded_ratio_of_nonzero_vector wed_100, d.rank_transport_eq, d.rank_transport_eq, eventually_bounded_ratio_of_nonzero_vector wed_100])))).symm

section Sum

variable {d : MeasurePreservingSubmoduleMap M N}
  (sup : ∀ S T : M.Sub ι, ValuedChartConditions a b S → ValuedChartConditions a b T → d.transfer_invariant_valuation_predicate ι (S ⊔ T) = d.transfer_invariant_valuation_predicate ι S ⊔ d.transfer_invariant_valuation_predicate ι T)

include sup

theorem valuation_transfer_isup {κ : Type} [Fintype κ] (v : κ → ι → K) {U : κ → M.Sub Unit}
    (hU : ∀ i, Mri_100.filtration_pair_compatible_1 a b (U i)) :
    ValuedChartConditions a b (⨆ i, (U i).homogeneous_gradient_estimate (v i) : M.Sub ι) ∧
      d.transfer_invariant_valuation_predicate ι (⨆ i, (U i).homogeneous_gradient_estimate (v i)) = ⨆ i, ((d.transfer_invariant_valuation_predicate Unit (U i)).homogeneous_gradient_estimate (v i) : N.Sub ι) := by
  classical
  have key : ∀ s : Finset κ, ValuedChartConditions a b (s.sup fun i => (U i).homogeneous_gradient_estimate (v i)) ∧
      d.transfer_invariant_valuation_predicate ι (s.sup fun i => (U i).homogeneous_gradient_estimate (v i)) = s.sup fun i =>
          ((d.transfer_invariant_valuation_predicate Unit (U i)).homogeneous_gradient_estimate (v i) : N.Sub ι) := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨valued_chart_bot, d.valuation_transfer_bot⟩
    | insert j s hj ih =>
      rw [Finset.sup_insert, Finset.sup_insert]
      exact ⟨(valued_chart_conditions_gradient _ (hU j)).ana_100 ih.1, by rw [sup _ _ (valued_chart_conditions_gradient _ (hU j)) ih.1, ih.2, transfer_homogeneous_gradient]⟩
  simpa only [← Finset.sup_univ_eq_iSup] using key Finset.univ

end Sum

section GradedFractionGenerators

variable {d : MeasurePreservingSubmoduleMap M N} {a' : N.F} (transfer_invariant_valuation_predicate : CompatibleMeasureSubspaces d a a') (h : Mri_100.compatible_ring_filtrations a b)

include transfer_invariant_valuation_predicate h

theorem adjoint_image_eq : d.adjoint_sub_eq_smul_imaginary_unit b = a' := by
  have h' := d.compatible_pair_of_sections h (transfer_invariant_valuation_predicate.germ_rigidity_of_local_constancy (by
    rw [show a ⊞₂ b = 0 from h, bilinear_form_zero_right, h.bilinear_form_eq_neg (Mri_100.compatible_ring_filtrations.weighted_matrix_condition_self h)]; ring))
  exact transfer_invariant_valuation_predicate.adj_100.presentation_support_restriction (transfer_invariant_valuation_predicate.the_104 b) transfer_invariant_valuation_predicate.adj_100.weighted_matrix_self (Eq.trans h'.symm (Eq.symm transfer_invariant_valuation_predicate.adj_100.symm))

theorem transfer_translation {y : M.F} (hy : Mri_100.weighted_witt_matrix_condition a b y) : d.adjoint_sub_eq_smul_imaginary_unit (y ⊞₂ b) = d.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ a' := by
  rw [d.shadow_map_add_pair (by rw [adjoint_image_eq transfer_invariant_valuation_predicate h, transfer_invariant_valuation_predicate.adj_100.bilinear_form_eq_neg (transfer_invariant_valuation_predicate.the_104 y), transfer_invariant_valuation_predicate.independent_sum_matrix_estimate, h.bilinear_form_eq_neg hy]),
    adjoint_image_eq transfer_invariant_valuation_predicate h]

end GradedFractionGenerators

theorem compatible_pair_matrix_comparison {a b b' : M.F} (h : Mri_100.compatible_ring_filtrations a b) (h' : Mri_100.compatible_ring_filtrations a b')
    {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, Mri_100.weighted_witt_matrix_condition a b (x i) ∧ Mri_100.weighted_witt_matrix_condition a b' (x i))
    (hy : ∀ k, Mri_100.weighted_witt_matrix_condition a b (y k) ∧ Mri_100.weighted_witt_matrix_condition a b' (y k)) (v : κ → ρ → K) (v' : κ' → ρ → K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    eta_100 (M := M) ((⨆ i, homogeneous_gradient_estimate (v i) ((x i).step (α i))) ⊔ (⨆ k, homogeneous_gradient_estimate (v' k) ((y k ⊞₂ b).step (β k)))) =
    eta_100 (M := M) ((⨆ i, homogeneous_gradient_estimate (v i) ((x i).step (α i))) ⊔
             (⨆ k, homogeneous_gradient_estimate (v' k) ((y k ⊞₂ b').step (β k)))) := by
  obtain ⟨N, d, a', transfer_invariant_valuation_predicate, sup⟩ := transfer_sup a
  have side : ∀ c, Mri_100.compatible_ring_filtrations a c → (∀ i, Mri_100.weighted_witt_matrix_condition a c (x i)) → (∀ k, Mri_100.weighted_witt_matrix_condition a c (y k)) →
      eta_100 (M := M) ((⨆ i, homogeneous_gradient_estimate (v i) ((x i).step (α i))) ⊔
               (⨆ k, homogeneous_gradient_estimate (v' k) ((y k ⊞₂ c).step (β k)))) =
      eta_100 (M := N) ((⨆ i, homogeneous_gradient_estimate (v i) ((d.adjoint_sub_eq_smul_imaginary_unit (x i)).step (α i))) ⊔
        (⨆ k, homogeneous_gradient_estimate (v' k) ((d.adjoint_sub_eq_smul_imaginary_unit (y k) ⊞₂ a').step (β k)))) := by
    intro c hc hxc hyc
    have hX := valuation_transfer_isup (sup c hc ρ) v (U := fun i => (x i).step (α i)) fun i => hxc i _
    have hY := valuation_transfer_isup (sup c hc ρ) v' (U := fun k => (y k ⊞₂ c).step (β k))
      fun k => hc.weighted_matrix_condition_add_2 (hyc k) hc.weighted_matrix_self _
    rw [← d.rank_transport_eq, sup c hc ρ _ _ hX.1 hY.1, hX.2, hY.2]
    congr 2; exact iSup_congr fun k => by rw [← transfer_translation transfer_invariant_valuation_predicate hc (hyc k), MeasurePreservingSubmoduleMap.step_eq_1]
  rw [side b h (fun i => (hx i).1) (fun k => (hy k).1), side b' h' (fun i => (hx i).2)
      (fun k => (hy k).2)]

end Ari_102.PrimeLocalAnalysis.SubmoduleEstimates
