module

public import P.PairedIntegralsEqDiagonal_M44720
public import P.ExistsResidueSpecialization_M07125
public import P.MapPreservesBilinearForm_M69934
public import P.PowUnit_M60539
public import P.FormallyEtaleDerivationExtension_M15065

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

section Sums
variable {K : Type} [Field K] {M N P : Fin_101.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev paired_edge_weight (t : Matrix κ ι K) (A : ι → M.Sub Unit) : M.Sub κ := ⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) (A i)

omit [Fintype ι] in
theorem paired_edge_weight_bound (c : Fin_101.MeasurePreservingSubmoduleMap M N) (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    Fin_101.eta_100 (paired_edge_weight t fun i => c.transfer_invariant_valuation_predicate Unit (A i)) ≤ Fin_101.eta_100 (paired_edge_weight t A) := by
  rw [← c.rank_transport_eq κ]
  exact Fin_101.subspace_measure_strict_mono.monotone (iSup_le fun i => (c.map_le _ _).trans ((c.transfer_invariant_valuation_predicate κ).mono (le_iSup_of_le i le_rfl)))

omit [Fintype ι] in
theorem paired_edge_ratio_bound {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (r : κ' ≃ κ) (s : ι' ≃ ι) (t : Matrix κ ι K)
    (A : ι → M.Sub Unit) : Fin_101.eta_100 (paired_edge_weight (t.submatrix r s) (A ∘ s)) = Fin_101.eta_100 (paired_edge_weight t A) := by
  classical
  have ker : int_102.Sub.exi_108 (reindex_matrix K r) (⊥ : M.Sub κ') = ⊥ :=
    int_102.Sub.map_bot_of_left_inverse (s := reindex_matrix K r.symm) (by ext i j; simp [row_selection_mul, reindex_matrix, Matrix.one_apply, eq_comm])
  rw [Fin_101.weight_eq_map_add_inf_ker (reindex_matrix K r) (paired_edge_weight t A), ker, inf_bot_eq, Fin_101.bottom_weight_eq_zero, add_zero]
  congr 1
  rw [paired_edge_weight, paired_edge_weight, ← s.iSup_comp, ← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup,
    Finset.apply_sup_eq_sup_comp (int_102.Sub.map (reindex_matrix K r)) (int_102.Sub.subspace_correspondence_map_sup _) (int_102.Sub.map_bot_1 _)]
  refine congrArg _ (funext fun i => ?_)
  rw [Function.comp_apply, Function.comp_apply, int_102.Sub.gradient_map_eq_gradient_mul_vec]
  congr 1
  funext k
  simp [reindex_matrix, Matrix.mulVec, dotProduct]

theorem subobject_measure_comparison (c : Fin_101.MeasurePreservingSubmoduleMap M N) (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ ι [Fintype ι] (A : M.Sub ι), Fin_101.eta_100 (M := N) (φ.app ι A) = Fin_101.eta_100 A) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, φ.app Unit U = c.transfer_invariant_valuation_predicate Unit U) {A : M.Sub κ} (hA : int_102.GeneratedSublattice 𝒰 κ A) : φ.app κ A = c.transfer_invariant_valuation_predicate κ A := by
  have of_le : ∀ {ι} [Fintype ι] {A : M.Sub ι}, φ.app ι A ≤ c.transfer_invariant_valuation_predicate ι A → φ.app ι A = c.transfer_invariant_valuation_predicate ι A :=
    fun h => Con_101.eq_of_le_of_val_ge (L := N.Sub _) h ((c.rank_transport_eq _ _).trans (hφ _ _).symm).le
  have base_change_of_local_bound : ∀ {ι} [Fintype ι] {A : M.Sub ι}, c.transfer_invariant_valuation_predicate ι A ≤ φ.app ι A → φ.app ι A = c.transfer_invariant_valuation_predicate ι A :=
    fun h => (Con_101.eq_of_le_of_val_ge (L := N.Sub _) h ((hφ _ _).trans (c.rank_transport_eq _ _).symm).le).symm
  induction hA with
  | gen hU => exact h _ hU
  | bot => exact of_le (by rw [φ.app_bot]; exact bot_le)
  | inf _ _ x y => exact base_change_of_local_bound (by rw [φ.app_inf, x, y]; exact (c.transfer_invariant_valuation_predicate _).mono.map_inf_le _ _)
  | sup _ _ x y => exact of_le (by rw [φ.app_sup, x, y]; exact (c.transfer_invariant_valuation_predicate _).mono.le_map_sup _ _)
  | map t _ x => exact of_le (by rw [φ.map_polynomial_action, x]; exact c.map_le t _)
  | comap t _ x => exact base_change_of_local_bound (by rw [φ.matrix_identity_2, x]; exact c.le_comap t _)

theorem bounded_multiplier_of_filter_membership (c : Fin_101.MeasurePreservingSubmoduleMap M N) {𝒰 : Set (M.Sub Unit)} (top : ⊤ ∈ 𝒰)
    (hgen : ∀ κ [Fintype κ], M.SubspaceDivisorData 𝒰 κ = Set.univ)
    (h : ∀ (m n : ℕ) (t : Matrix (Fin m) (Fin n) K) (A : Fin n → M.Sub Unit), (∀ i, A i ∈ 𝒰) →
      Fin_101.eta_100 (paired_edge_weight t fun i => c.transfer_invariant_valuation_predicate Unit (A i)) = Fin_101.eta_100 (paired_edge_weight t A)) :
    ∃ φ : M.toint_102.Hom N.toint_102, ∀ κ [Fintype κ] (A : M.Sub κ), φ.app κ A = c.transfer_invariant_valuation_predicate κ A := by
  let U : Option 𝒰 → M.Sub Unit := fun x => x.elim ⊤ Subtype.val
  have hU : Set.range U = 𝒰 := Set.Subset.antisymm
    (Set.range_subset_iff.2 fun x => by cases x with | none => exact top | some x => exact x.2)
    fun A hA => ⟨some ⟨A, hA⟩, rfl⟩
  obtain ⟨φ, hφ, eta_100⟩ := Fin_101.exists_group_hom_of_mul_on_points M N U (fun x => c.transfer_invariant_valuation_predicate Unit (U x)) rfl (c.top_valuation_decomposition Unit)
    (by rw [hU]; exact hgen) fun {ι κ} _ _ x t => by
      rw [← paired_edge_ratio_bound (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t,
        ← paired_edge_ratio_bound (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t]
      exact (h _ _ _ _ fun i => hU ▸ Set.mem_range_self _).symm
  refine ⟨φ, fun κ _ => Con_101.lattice_lipschitz_estimate (L := M.Sub κ) (L' := N.Sub κ) (s := {A | int_102.GeneratedSublattice 𝒰 κ A})
    (fun A => (hgen κ).ge (Set.mem_univ A)) (fun A B => (Fin_101.eventually_bounded_ratio φ (eta_100 κ) A B).le)
    (Con_101.controlled_product_le_of_monotone_val_preserving (c.transfer_invariant_valuation_predicate κ).mono (c.rank_transport_eq κ)) fun A hA => subobject_measure_comparison c φ eta_100 (fun V hV => ?_) hA⟩
  exact hφ (some ⟨V, hV⟩)

abbrev finite_rank_measure_space (M : Fin_101.{0} K) : Type := Σ m n : ℕ, Matrix (Fin m) (Fin n) K × (Fin n → M.Sub Unit)
def submodule_map_matrix_weight (d : Fin_101.MeasurePreservingSubmoduleMap M N) (q : finite_rank_measure_space M) : ℝ := Fin_101.eta_100 (paired_edge_weight q.2.2.1 fun i => d.transfer_invariant_valuation_predicate Unit (q.2.2.2 i))

variable {I : Type} {𝒰 : Ultrafilter I} {N' : I → Fin_101.{0} K} {Ω : Fin_101.{0} K} (U : SubobjectUltraproduct 𝒰 N' Ω)
theorem SubobjectUltraproduct.class_paired_edge_weight (t : Matrix κ ι K) (A : ι → ∀ i, (N' i).Sub Unit) :
    U.cls κ (fun i => paired_edge_weight t fun k => A k i) = paired_edge_weight t fun k => U.cls Unit (A k) := by
  have bot : U.cls κ ⊥ = ⊥ := by
    have := U.submodule_family_map (0 : Matrix κ κ K) ⊥
    simp only [int_102.Sub.map_zero_matrix] at this
    exact this
  have := Finset.apply_sup_eq_sup_comp (s := Finset.univ) (f := fun k i => int_102.Sub.homogeneous_gradient_estimate (fun l => t l k) (A k i))
    (U.cls κ) (U.submodule_transfer_sup κ) bot
  rw [Finset.sup_univ_eq_iSup, Finset.sup_univ_eq_iSup] at this
  refine (congrArg _ (funext fun i => (iSup_apply ..).symm)).trans (this.trans ?_)
  exact iSup_congr fun k => U.submodule_family_map _ _
end Sums

variable {K : Type} [Field K] {G : Type} [Group G]

theorem equivariant_map_compatibility (O : ProbabilityAction K G) {I : Type} (𝒰 : Ultrafilter I) (O' : I → ProbabilityAction K G)
    (d : ∀ i, EquivariantSubobjectMap O.a (O' i).a) : ∃ (Ω : ProbabilityAction K G) (D : EquivariantSubobjectMap O.a Ω.a),
      (∀ x x', (∀ i, Mri_100.compatible_ring_filtrations ((d i).adjoint_sub_eq_smul_imaginary_unit x) ((d i).adjoint_sub_eq_smul_imaginary_unit x')) → Mri_100.compatible_ring_filtrations (D.adjoint_sub_eq_smul_imaginary_unit x) (D.adjoint_sub_eq_smul_imaginary_unit x')) ∧
      ∀ q, Tendsto (fun i => submodule_map_matrix_weight (d i).toMeasurePreservingSubmoduleMap q) 𝒰 (𝓝 (submodule_map_matrix_weight D.toMeasurePreservingSubmoduleMap q)) := by
  have one := fun i => (O' i).one
  obtain ⟨Ω, ⟨U⟩⟩ := exists_subobject_ultraproduct 𝒰 (fun i => (O' i).M) one
  obtain ⟨a, ha⟩ := U.base_preserving_action_on_lattice one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun i => (O' i).a.comp (Subgroup.subtype ⊤)
  obtain ⟨D, transfer_invariant_valuation_predicate, adjoint_sub_eq_smul_imaginary_unit⟩ := U.exists_ultraproduct_submodule_map one Set.univ univ_mem fun i _ => (d i).toMeasurePreservingSubmoduleMap
  have h_loc_20146 : ∀ κ [Fintype κ] S, D.transfer_invariant_valuation_predicate κ S = U.cls κ fun i => (d i).transfer_invariant_valuation_predicate κ S := fun κ _ S => transfer_invariant_valuation_predicate κ S _ fun _ _ => rfl
  refine ⟨⟨Ω, a, U.paired_integrals_eq_diagonal one⟩, ⟨D, fun g κ _ S => ?_⟩, fun x x' adj_100 => ?_, fun q => ?_⟩
  · rw [h_loc_20146, h_loc_20146]
    exact ha g κ _ _ (.of_forall fun i => ⟨trivial, (d i).modular_action_equivariance g κ S⟩)
  · obtain ⟨exists_nonarchimedean_product_approximation, ex⟩ := adjoint_sub_eq_smul_imaginary_unit x (fun i => (d i).adjoint_sub_eq_smul_imaginary_unit x) fun _ _ => rfl
    obtain ⟨h_arg_7482, ex'⟩ := adjoint_sub_eq_smul_imaginary_unit x' (fun i => (d i).adjoint_sub_eq_smul_imaginary_unit x') fun _ _ => rfl
    have zero := U.projective_generator_scaling one 0 exists_nonarchimedean_product_approximation
    simp only [MetricCone.nnreal_zero_smul] at zero
    change D.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ D.adjoint_sub_eq_smul_imaginary_unit x' = 0
    rw [ex, ex', ← U.ultralimit_pair_add one exists_nonarchimedean_product_approximation h_arg_7482, ← zero]
    exact congrArg _ (funext adj_100)
  · have e : submodule_map_matrix_weight D q = exists_pointwise_ultrafilter_limit 𝒰 fun i => submodule_map_matrix_weight (d i).toMeasurePreservingSubmoduleMap q := by
      simp only [submodule_map_matrix_weight, h_loc_20146]
      rw [← U.class_paired_edge_weight, U.submodule_transfer_invariant_eq]
    rw [e]
    refine tendsto_ultrafilter_of_bounded_1 𝒰 (C := Fin_101.eta_100 (paired_edge_weight q.2.2.1 q.2.2.2)) (.of_forall fun i => ?_)
    rw [abs_of_nonneg (show 0 ≤ submodule_map_matrix_weight (d i).toMeasurePreservingSubmoduleMap q from ENNReal.toReal_nonneg)]
    exact paired_edge_weight_bound _ _ _

theorem exists_equivariant_probability_action (O : ProbabilityAction K G) {I : Type} [Nonempty I] (O' : I → ProbabilityAction K G) (d : ∀ i, EquivariantSubobjectMap O.a (O' i).a)
    (dir : Directed (· ≥ ·) fun i => submodule_map_matrix_weight (d i).toMeasurePreservingSubmoduleMap) : ∃ (Ω : ProbabilityAction K G) (D : EquivariantSubobjectMap O.a Ω.a),
      (∀ x x', (∀ i, Mri_100.compatible_ring_filtrations ((d i).adjoint_sub_eq_smul_imaginary_unit x) ((d i).adjoint_sub_eq_smul_imaginary_unit x')) → Mri_100.compatible_ring_filtrations (D.adjoint_sub_eq_smul_imaginary_unit x) (D.adjoint_sub_eq_smul_imaginary_unit x')) ∧
      ∀ i, submodule_map_matrix_weight D.toMeasurePreservingSubmoduleMap ≤ submodule_map_matrix_weight (d i).toMeasurePreservingSubmoduleMap := by
  let _ : Preorder I := .lift fun i => submodule_map_matrix_weight (d i).toMeasurePreservingSubmoduleMap
  have : IsCodirectedOrder I := ⟨dir⟩
  obtain ⟨Ω, D, adj_100, lim⟩ := equivariant_map_compatibility O (Ultrafilter.of atBot) O' d
  refine ⟨Ω, D, adj_100, fun i q => le_of_tendsto (lim q) ?_⟩
  exact ((eventually_le_atBot i).filter_mono (Ultrafilter.of_le _)).mono fun k hk => hk q

private theorem exists_monic_polynomial_factor {α : Type*} [Preorder α] (s : Set α) (ne : s.Nonempty)
    (h : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z) : ∃ m ∈ s, ∀ y ∈ s, y ≤ m → m ≤ y :=
  let ⟨m, _, hm⟩ := zorn_le_nonempty₀ (α := αᵒᵈ) s h _ ne.some_mem
  ⟨m, hm.1, fun _ hy => hm.2 hy⟩

theorem exists_equivariant_action_extension (O : ProbabilityAction K G) {J : Type} (x x' : J → O.M.F) (h : ∀ j, Mri_100.compatible_ring_filtrations (x j) (x' j)) :
    ∃ (O₁ : ProbabilityAction K G) (d : EquivariantSubobjectMap O.a O₁.a), (∀ j, Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit (x j)) (d.adjoint_sub_eq_smul_imaginary_unit (x' j))) ∧
      ∀ (O₂ : ProbabilityAction K G) (c : EquivariantSubobjectMap O₁.a O₂.a), (∀ j, Mri_100.compatible_ring_filtrations (c.adjoint_sub_eq_smul_imaginary_unit (d.adjoint_sub_eq_smul_imaginary_unit (x j))) (c.adjoint_sub_eq_smul_imaginary_unit (d.adjoint_sub_eq_smul_imaginary_unit (x' j)))) →
        submodule_map_matrix_weight (d.trans c).toMeasurePreservingSubmoduleMap = submodule_map_matrix_weight d.toMeasurePreservingSubmoduleMap := by
  let s : Set (finite_rank_measure_space O.M → ℝ) := {r | ∃ (O₁ : ProbabilityAction K G) (d : EquivariantSubobjectMap O.a O₁.a),
    (∀ j, Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit (x j)) (d.adjoint_sub_eq_smul_imaginary_unit (x' j))) ∧ submodule_map_matrix_weight d.toMeasurePreservingSubmoduleMap = r}
  have chain : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z := fun c hs hc y hy => by
    choose O' d hd e using fun i : c => hs i.2
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    obtain ⟨Ω, D, adj_100, le⟩ := exists_equivariant_probability_action O O' d (by simpa only [e] using hc.directedOn.directed_val)
    exact ⟨_, ⟨Ω, D, fun j => adj_100 _ _ fun i => hd i j, rfl⟩, fun z hz => (le ⟨z, hz⟩).trans_eq (e _)⟩
  obtain ⟨_, ⟨O₁, d, hd, rfl⟩, min⟩ := exists_monic_polynomial_factor s ⟨_, O, (AdmissibleActionHom.exists_root_reflection_matrix O.a).siegel_value_le_of_polynomial_map, h, rfl⟩ chain
  refine ⟨O₁, d, hd, fun O₂ c hc => ?_⟩
  have le : submodule_map_matrix_weight (d.trans c).toMeasurePreservingSubmoduleMap ≤ submodule_map_matrix_weight d.toMeasurePreservingSubmoduleMap := fun q => paired_edge_weight_bound c.toMeasurePreservingSubmoduleMap _ _
  exact le_antisymm le (min _ ⟨O₂, d.trans c, hc, rfl⟩ le)

end Ari_102.PrimeLocalAnalysis
