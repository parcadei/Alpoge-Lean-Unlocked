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

abbrev paired_edge_weight (t : Matrix κ ι K) (A : ι → M.Sub Unit) : M.Sub κ :=
  ⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) (A i)

private theorem finite_rank_measure_ext_1 {μ : Type} [Fintype μ] {A B : M.Sub μ} (h : A ≤ B)
    (h' : Fin_101.eta_100 B = Fin_101.eta_100 A) : A = B :=
  h.eq_or_lt.resolve_right fun hlt => (Fin_101.subspace_measure_strict_mono hlt).ne' h'

omit [Fintype ι] in
theorem paired_edge_weight_bound (c : Fin_101.MeasurePreservingSubmoduleMap M N) (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    Fin_101.eta_100 (paired_edge_weight t fun i => c.transfer_invariant_valuation_predicate Unit (A i)) ≤ Fin_101.eta_100 (paired_edge_weight t A) := by
  rw [← c.rank_transport_eq κ (paired_edge_weight t A)]
  refine Fin_101.subspace_measure_strict_mono.monotone (iSup_le fun i => (c.map_le _ (A i)).trans ((c.transfer_invariant_valuation_predicate κ).mono ?_))
  exact le_iSup (fun j => int_102.Sub.homogeneous_gradient_estimate (fun k => t k j) (A j)) i

omit [Fintype ι] in
theorem paired_edge_ratio_bound {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (r : κ' ≃ κ) (s : ι' ≃ ι)
    (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    Fin_101.eta_100 (paired_edge_weight (t.submatrix r s) (A ∘ s)) = Fin_101.eta_100 (paired_edge_weight t A) := by
  classical
  have hsum : paired_edge_weight (t.submatrix r s) (A ∘ s) = (paired_edge_weight t A).map (complexity_select_option K r) := by
    rw [paired_edge_weight, paired_edge_weight, Fin_101.map_isup, ← s.surjective.iSup_comp]
    refine iSup_congr fun i => ?_
    rw [int_102.Sub.homogeneous_gradient_estimate, int_102.Sub.homogeneous_gradient_estimate, int_102.Sub.ring_map_comp_compatible]
    congr 1
    ext k' u
    simp [complexity_select_option, Matrix.mul_apply]
  have aeval_factorization : complexity_select_option K r.symm * complexity_select_option K r = 1 := by rw [selection_matrix_mul_1, r.self_comp_symm, selection_complexity_id]
  rw [hsum, Fin_101.weight_eq_map_add_inf_ker (complexity_select_option K r) (paired_edge_weight t A), int_102.Sub.map_bot_of_left_inverse aeval_factorization, inf_bot_eq, Fin_101.bottom_weight_eq_zero,
    add_zero]

theorem subobject_measure_comparison (c : Fin_101.MeasurePreservingSubmoduleMap M N) (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ ι [Fintype ι] (A : M.Sub ι), Fin_101.eta_100 (M := N) (φ.app ι A) = Fin_101.eta_100 A)
    {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = c.transfer_invariant_valuation_predicate Unit U) {A : M.Sub κ}
    (hA : int_102.GeneratedSublattice 𝒰 κ A) : φ.app κ A = c.transfer_invariant_valuation_predicate κ A := by
  induction hA with
  | gen hU => exact h _ hU
  | bot ι => rw [int_102.Hom.app_bot, Fin_101.MeasurePreservingSubmoduleMap.valuation_transfer_bot]
  | inf _ _ hA hB =>
    refine (finite_rank_measure_ext_1 ?_ (by rw [hφ, c.rank_transport_eq])).symm
    rw [φ.app_inf, hA, hB]
    exact le_inf ((c.transfer_invariant_valuation_predicate _).mono inf_le_left) ((c.transfer_invariant_valuation_predicate _).mono inf_le_right)
  | sup _ _ hA hB =>
    refine finite_rank_measure_ext_1 ?_ (by rw [hφ, c.rank_transport_eq])
    rw [φ.app_sup, hA, hB]
    exact sup_le ((c.transfer_invariant_valuation_predicate _).mono le_sup_left) ((c.transfer_invariant_valuation_predicate _).mono le_sup_right)
  | map t _ hA =>
    exact finite_rank_measure_ext_1 (by rw [φ.map_polynomial_action, hA]; exact c.map_le t _) (by rw [hφ, c.rank_transport_eq])
  | comap t _ hB =>
    exact (finite_rank_measure_ext_1 (by rw [φ.matrix_identity_2, hB]; exact c.le_comap t _) (by rw [hφ, c.rank_transport_eq])).symm

theorem bounded_multiplier_of_filter_membership (c : Fin_101.MeasurePreservingSubmoduleMap M N) {𝒰 : Set (M.Sub Unit)} (top : ⊤ ∈ 𝒰)
    (hgen : ∀ κ [Fintype κ], M.SubspaceDivisorData 𝒰 κ = Set.univ)
    (h : ∀ (m n : ℕ) (t : Matrix (Fin m) (Fin n) K) (A : Fin n → M.Sub Unit), (∀ i, A i ∈ 𝒰) →
      Fin_101.eta_100 (paired_edge_weight t fun i => c.transfer_invariant_valuation_predicate Unit (A i)) = Fin_101.eta_100 (paired_edge_weight t A)) :
    ∃ φ : M.toint_102.Hom N.toint_102, ∀ κ [Fintype κ] (A : M.Sub κ), φ.app κ A = c.transfer_invariant_valuation_predicate κ A := by
  classical
  let V : Option 𝒰 → M.Sub Unit := fun o => o.elim ⊤ Subtype.val
  obtain ⟨φ, h_loc_8752, hφ⟩ := Fin_101.exists_group_hom_of_mul_on_points M N V (fun o => c.transfer_invariant_valuation_predicate Unit (V o)) rfl (c.top_valuation_decomposition Unit)
    (fun ι _ => Set.eq_univ_of_univ_subset ((hgen ι).ge.trans (Fin_101.SubspaceDivisorData.mono fun u hu =>
      Fin_101.mem_divisor_data_of_generated (.gen ⟨some ⟨u, hu⟩, rfl⟩))))
    fun {ι κ} _ _ a t => by
      let e := (Fintype.equivFin ι).symm
      let f := (Fintype.equivFin κ).symm
      have hl := h _ _ (t.submatrix f e) (fun i => V (a (e i))) fun i => by
        rcases a (e i) with _ | ⟨u, hu⟩; exacts [top, hu]
      exact (paired_edge_ratio_bound f e t fun i => V (a i)).symm.trans
        (hl.symm.trans (paired_edge_ratio_bound f e t fun i => c.transfer_invariant_valuation_predicate Unit (V (a i))))
  refine ⟨φ, fun κ _ A => Con_101.lattice_lipschitz_estimate (s := {B | int_102.GeneratedSublattice 𝒰 κ B}) (f := φ.app κ)
    (g := c.transfer_invariant_valuation_predicate κ) (fun A => (hgen κ).ge (Set.mem_univ A)) (fun A B => (Fin_101.eventually_bounded_ratio φ (hφ κ) A B).le)
    (Con_101.controlled_product_with_indicator_map_le (c.transfer_invariant_valuation_predicate κ).monotone fun A B _ => by
      simp only [Fin_101.val_eq_ratio_multiplier, c.rank_transport_eq, le_refl])
    (fun B hB => subobject_measure_comparison c φ hφ (fun U hU => h_loc_8752 (some ⟨U, hU⟩)) hB) A⟩

abbrev finite_rank_measure_space (M : Fin_101.{0} K) : Type := Σ m n : ℕ, Matrix (Fin m) (Fin n) K × (Fin n → M.Sub Unit)
def submodule_map_matrix_weight (d : Fin_101.MeasurePreservingSubmoduleMap M N) (q : finite_rank_measure_space M) : ℝ :=
  Fin_101.eta_100 (paired_edge_weight q.2.2.1 fun i => d.transfer_invariant_valuation_predicate Unit (q.2.2.2 i))

variable {I : Type} {𝒰 : Ultrafilter I} {N' : I → Fin_101.{0} K} {Ω : Fin_101.{0} K} (U : SubobjectUltraproduct 𝒰 N' Ω)
theorem SubobjectUltraproduct.class_paired_edge_weight (t : Matrix κ ι K) (A : ι → ∀ i, (N' i).Sub Unit) :
    U.cls κ (fun i => paired_edge_weight t fun k => A k i) = paired_edge_weight t fun k => U.cls Unit (A k) := by
  classical
  have key : ∀ (B : ι → ∀ i, (N' i).Sub κ) (s : Finset ι),
      U.cls κ (fun i => s.sup fun k => B k i) = s.sup fun k => U.cls κ (B k) := by
    intro B s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using U.closure_bot κ
    | insert k s _ ih => simp only [Finset.sup_insert]; rw [U.submodule_transfer_sup, ih]
  simp only [paired_edge_weight, ← Finset.sup_univ_eq_iSup]
  rw [key]
  exact congrArg _ (funext fun k => U.submodule_family_map _ _)

end Sums

variable {K : Type} [Field K] {G : Type} [Group G]

theorem equivariant_map_compatibility (O : ProbabilityAction K G) {I : Type} (𝒰 : Ultrafilter I) (O' : I → ProbabilityAction K G)
    (d : ∀ i, EquivariantSubobjectMap O.a (O' i).a) : ∃ (Ω : ProbabilityAction K G) (D : EquivariantSubobjectMap O.a Ω.a),
      (∀ x x', (∀ i, Mri_100.compatible_ring_filtrations ((d i).adjoint_sub_eq_smul_imaginary_unit x) ((d i).adjoint_sub_eq_smul_imaginary_unit x')) → Mri_100.compatible_ring_filtrations (D.adjoint_sub_eq_smul_imaginary_unit x) (D.adjoint_sub_eq_smul_imaginary_unit x')) ∧
      ∀ q, Tendsto (fun i => submodule_map_matrix_weight (d i).toMeasurePreservingSubmoduleMap q) 𝒰 (𝓝 (submodule_map_matrix_weight D.toMeasurePreservingSubmoduleMap q)) := by
  have bounded_field_representation_one : ∀ i, (O' i).M.paired_integrals_eq_diagonal = 1 := fun i => (O' i).one
  obtain ⟨Ω, ⟨U⟩⟩ := exists_subobject_ultraproduct 𝒰 (fun i => (O' i).M) bounded_field_representation_one
  obtain ⟨a, ha⟩ := U.base_preserving_action_on_lattice bounded_field_representation_one (fun _ => ⊤) (fun _ => .of_forall fun _ => Subgroup.mem_top _)
    fun i => (O' i).a.comp (⊤ : Subgroup G).subtype
  obtain ⟨D, hgr, h_loc_2669⟩ := U.exists_ultraproduct_submodule_map bounded_field_representation_one Set.univ Filter.univ_mem fun i _ => (d i).toMeasurePreservingSubmoduleMap
  have hD : ∀ ι [Fintype ι] (S : O.M.Sub ι), D.transfer_invariant_valuation_predicate ι S = U.cls ι fun i => (d i).transfer_invariant_valuation_predicate ι S :=
    fun ι _ S => hgr ι S (fun i => (d i).transfer_invariant_valuation_predicate ι S) fun _ _ => rfl
  refine ⟨⟨Ω, a, U.paired_integrals_eq_diagonal bounded_field_representation_one⟩, ⟨D, fun g ι _ S => ?_⟩, fun y y' hy => ?_, fun q => ?_⟩
  · rw [hD, hD]
    exact ha g ι _ _ (.of_forall fun i => ⟨Subgroup.mem_top g, (d i).modular_action_equivariance g ι S⟩)
  · obtain ⟨ht, e⟩ := h_loc_2669 y _ fun _ _ => rfl
    obtain ⟨ht', e'⟩ := h_loc_2669 y' _ fun _ _ => rfl
    have hz := U.projective_generator_scaling bounded_field_representation_one 0 ht
    simp only [MetricCone.nnreal_zero_smul] at hz
    show D.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ D.adjoint_sub_eq_smul_imaginary_unit y' = 0
    rw [e, e', ← U.ultralimit_pair_add bounded_field_representation_one ht ht', ← hz]
    exact congrArg _ (funext hy)
  · obtain ⟨m, n, t, A⟩ := q
    simp only [submodule_map_matrix_weight, hD Unit]
    rw [← U.class_paired_edge_weight t fun k i => (d i).transfer_invariant_valuation_predicate Unit (A k), U.submodule_transfer_invariant_eq]
    refine tendsto_ultrafilter_of_bounded_1 𝒰 (C := m) (.of_forall fun i => abs_le.2 ⟨(neg_nonpos.2 m.cast_nonneg).trans
      ENNReal.toReal_nonneg, (Fin_101.subspace_measure_strict_mono.monotone le_top).trans_eq ?_⟩)
    rw [Fin_101.rank_top_eq_card, bounded_field_representation_one]
    simp

theorem exists_equivariant_probability_action (O : ProbabilityAction K G) {I : Type} [Nonempty I] (O' : I → ProbabilityAction K G)
    (d : ∀ i, EquivariantSubobjectMap O.a (O' i).a) (dir : Directed (· ≥ ·) fun i => submodule_map_matrix_weight (d i).toMeasurePreservingSubmoduleMap) :
    ∃ (Ω : ProbabilityAction K G) (D : EquivariantSubobjectMap O.a Ω.a),
      (∀ x x', (∀ i, Mri_100.compatible_ring_filtrations ((d i).adjoint_sub_eq_smul_imaginary_unit x) ((d i).adjoint_sub_eq_smul_imaginary_unit x')) → Mri_100.compatible_ring_filtrations (D.adjoint_sub_eq_smul_imaginary_unit x) (D.adjoint_sub_eq_smul_imaginary_unit x')) ∧
      ∀ i, submodule_map_matrix_weight D.toMeasurePreservingSubmoduleMap ≤ submodule_map_matrix_weight (d i).toMeasurePreservingSubmoduleMap := by
  let L := fun i => submodule_map_matrix_weight (d i).toMeasurePreservingSubmoduleMap
  let F : Filter I := ⨅ i, 𝓟 {j | L j ≤ L i}
  have : F.NeBot := by
    refine iInf_neBot_of_directed' (fun i i' => ?_)
      fun i => principal_neBot_iff.2 ⟨i, le_refl (L i)⟩
    obtain ⟨k, hk, hk'⟩ := dir i i'
    exact ⟨k, principal_mono.2 fun j hj => le_trans hj hk,
      principal_mono.2 fun j hj => le_trans hj hk'⟩
  obtain ⟨Ω, D, h_loc_8599, hlim⟩ := equivariant_map_compatibility O (Ultrafilter.of F) O' d
  refine ⟨Ω, D, h_loc_8599, fun i q => le_of_tendsto (hlim q) ?_⟩
  exact mem_of_superset (Ultrafilter.of_le F (mem_iInf_of_mem i (mem_principal_self _)))
    fun j (hj : L j ≤ L i) => hj q

private theorem exists_monic_polynomial_factor {α : Type*} [Preorder α] (s : Set α) (ne : s.Nonempty)
    (h : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z) :
    ∃ m ∈ s, ∀ y ∈ s, y ≤ m → m ≤ y := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ (α := αᵒᵈ) s (fun c hc hch y hy => h c hc hch y hy) x hx
  exact ⟨m, hm.1, fun y hy h_loc_22616 => hm.2 hy h_loc_22616⟩

theorem exists_equivariant_action_extension (O : ProbabilityAction K G) {J : Type} (x x' : J → O.M.F)
    (h : ∀ j, Mri_100.compatible_ring_filtrations (x j) (x' j)) :
    ∃ (O₁ : ProbabilityAction K G) (d : EquivariantSubobjectMap O.a O₁.a), (∀ j, Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit (x j)) (d.adjoint_sub_eq_smul_imaginary_unit (x' j))) ∧
      ∀ (O₂ : ProbabilityAction K G) (c : EquivariantSubobjectMap O₁.a O₂.a),
        (∀ j, Mri_100.compatible_ring_filtrations (c.adjoint_sub_eq_smul_imaginary_unit (d.adjoint_sub_eq_smul_imaginary_unit (x j))) (c.adjoint_sub_eq_smul_imaginary_unit (d.adjoint_sub_eq_smul_imaginary_unit (x' j)))) →
        submodule_map_matrix_weight (d.trans c).toMeasurePreservingSubmoduleMap = submodule_map_matrix_weight d.toMeasurePreservingSubmoduleMap := by
  let S : Set (finite_rank_measure_space O.M → ℝ) := {f | ∃ (O₁ : ProbabilityAction K G) (d : EquivariantSubobjectMap O.a O₁.a),
    (∀ j, Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit (x j)) (d.adjoint_sub_eq_smul_imaginary_unit (x' j))) ∧ submodule_map_matrix_weight d.toMeasurePreservingSubmoduleMap = f}
  obtain ⟨f, ⟨O₁, d, hd, rfl⟩, stable_subspace_of_commuting_span⟩ := exists_monic_polynomial_factor S ⟨_, O, (AdmissibleActionHom.exists_root_reflection_matrix O.a).siegel_value_le_of_polynomial_map, h, rfl⟩
    fun c hc hch y hy => by
    choose O' d hd e using fun z : c => hc z.2
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    have dir : Directed (· ≥ ·) fun z : c => submodule_map_matrix_weight (d z).toMeasurePreservingSubmoduleMap := by
      simp only [e]
      exact hch.directedOn.directed_val
    obtain ⟨Ω, D, h_loc_8599, hle⟩ := exists_equivariant_probability_action O O' d dir
    exact ⟨_, ⟨Ω, D, fun j => h_loc_8599 _ _ fun z => hd z j, rfl⟩,
      fun z hz => (hle ⟨z, hz⟩).trans_eq (e ⟨z, hz⟩)⟩
  refine ⟨O₁, d, hd, fun O₂ c hc => ?_⟩
  have hle : submodule_map_matrix_weight (d.trans c).toMeasurePreservingSubmoduleMap ≤ submodule_map_matrix_weight d.toMeasurePreservingSubmoduleMap := fun q =>
    paired_edge_weight_bound c.toMeasurePreservingSubmoduleMap q.2.2.1 fun i => d.transfer_invariant_valuation_predicate Unit (q.2.2.2 i)
  exact le_antisymm hle (stable_subspace_of_commuting_span _ ⟨O₂, d.trans c, hc, rfl⟩ hle)

end Ari_102.PrimeLocalAnalysis
