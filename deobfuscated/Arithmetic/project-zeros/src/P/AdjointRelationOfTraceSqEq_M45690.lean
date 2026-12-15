module

public import P.WindowPairingEqSumIntegrals_M64284

@[expose] public section

open Filter Topology Module Submodule
open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.Top
open MetricCone
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

theorem ultraproduct_subobject_action {I : Type} {𝒰 : Ultrafilter I} {P : I → Fin_101.{0} K} {N : Fin_101.{0} K}
    (U : Fin_101.UltraproductQuotient 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, AdmissibleSubobjectAction (H i) (P i)) : ∃ (B : Fin_101.AdmissibleSubobjectAction Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S,
        (B.hom g).app ι (U.exists_multiple_of_eigenvalue_mem S) = U.exists_multiple_of_eigenvalue_mem fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g =>
    (hH g).mono fun i hi => by simp [π, hi]
  obtain ⟨b', hb'⟩ := U.base_preserving_action_on_lattice fun i => (⟨(b i).toAdmissibleSubobjectAction, (b i).eta_100⟩ : Fin_101.AdmissibleSubobjectAction (H i) (P i))
  refine ⟨⟨⟨fun g => b'.hom (π g), fun ι _ A => ?_, fun g h ι _ A => ?_⟩, fun g => b'.eta_100 (π g)⟩,
    π, hπ, fun g ι _ S => hb' (π g) ι S⟩ <;> obtain ⟨S, rfl⟩ := U.surjective_quotient_comp_left A <;>
    simp only [hb']
  · exact U.cls_eq_of_eventually_eq ((hπ 1).mono fun i hi => by
      rw [show π 1 i = 1 from Subtype.ext hi]
      exact (b i).one ι (S i))
  · exact U.cls_eq_of_eventually_eq (((hπ (g * h)).and ((hπ g).and (hπ h))).mono fun i hi => by
      rw [show π (g * h) i = π g i * π h i from
        Subtype.ext (by rw [Subgroup.coe_mul, hi.1, hi.2.1, hi.2.2])]
      exact (b i).mul _ _ ι (S i))

structure Tow_100 (O : ProbabilityAction K (residue_linear_subgroup p)) (Q : GradedOperatorExpansion O.a) where
  N : ℕ → Fin_101.{0} K
  c : ∀ n, Fin_101.MeasurePreservingSubmoduleMap O.M (N n)
  V' : ∀ n, (N n).F
  map_of_equiv_add_smul : ∀ n, Fin_101.CompatibleMeasureSubspaces (c n) (norm_sum_le_homogeneous_card Q (A p n)) (V' n)
  Ω : ProbabilityAction K (residue_linear_subgroup p)
  U : Fin_101.UltraproductQuotient (hyperfilter ℕ) N Ω.M
  modular_action_equivariance : ∀ g ι [Fintype ι] (S : O.M.Sub ι),
    (U.siegel_value_le_of_polynomial_map c).transfer_invariant_valuation_predicate ι ((O.a.hom g).app ι S) = (Ω.a.hom g).app ι ((U.siegel_value_le_of_polynomial_map c).transfer_invariant_valuation_predicate ι S)
  hyperfilter_family_condition : ∀ g (x : ℕ → O.M.F), (Mri_100.ultrafilter_family_condition (hyperfilter ℕ) fun n => (c n).adjoint_sub_eq_smul_imaginary_unit (x n) ⊞₂ V' n) →
    Ω.a.adjoint_sub_eq_smul_imaginary_unit g (U.uniform_bound_of_projective_generators fun n => (c n).adjoint_sub_eq_smul_imaginary_unit (x n) ⊞₂ V' n) =
      U.uniform_bound_of_projective_generators fun n => (c n).adjoint_sub_eq_smul_imaginary_unit (O.a.adjoint_sub_eq_smul_imaginary_unit g (x n)) ⊞₂ V' n

variable {O : ProbabilityAction K (residue_linear_subgroup p)} {Q : GradedOperatorExpansion O.a}
private theorem nonproportional_of_distinct_unit_residues {s : ℕ → Prop} (h : ∀ᶠ n in atTop, s n) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), s n :=
  hyperfilter_le_cofinite (by rwa [Nat.cofinite_eq_atTop])

theorem exists_scaled_log_approximation (hQ : Q.uniform_number_field_property_2) : Nonempty (Tow_100 O Q) := by
  let a : ∀ n, AdmissibleSubobjectAction (trace_span_of_paired_scalars (A p n)) O.M := fun n => O.a.comp (trace_span_of_paired_scalars (A p n)).subtype
  have fix : ∀ n (g : trace_span_of_paired_scalars (A p n)), (a n).adjoint_sub_eq_smul_imaginary_unit g (norm_sum_le_homogeneous_card Q (A p n)) = norm_sum_le_homogeneous_card Q (A p n) := fun n g => by
    rw [AdmissibleSubobjectAction.filtration_map_comp, subspace_weight_map hQ]
    exact congrArg (norm_sum_le_homogeneous_card Q) (map_eq_self_of_stabilizer g.2)
  choose N c V' b hc using fun n =>
    Fin_101.exists_equivariant_subspace_map O.M (norm_sum_le_homogeneous_card Q (A p n)) ⟨(a n).toAdmissibleSubobjectAction, (a n).eta_100⟩ (fix n)
  have mass : ∀ n, (N n).paired_integrals_eq_diagonal = 1 := fun n => (total_mass_eq_of_measure_map (c n)).trans O.one
  obtain ⟨h_arg_6337, ⟨U⟩⟩ := Fin_101.exists_complete_valued_lattice_ultraproduct_1 (hyperfilter ℕ) N 1 fun n => (mass n).le
  obtain ⟨B, π, hπ, hB⟩ := ultraproduct_subobject_action U (fun n => trace_span_of_paired_scalars (A p n))
    (fun g => nonproportional_of_distinct_unit_residues (eventually_mem_trace_span g)) fun n => ⟨(b n).toAdmissibleSubobjectAction, (b n).eta_100⟩
  have one : h_arg_6337.paired_integrals_eq_diagonal = 1 :=
    tendsto_nhds_unique U.tendsto_scaled_residue_pairing (tendsto_const_nhds.congr fun n => (mass n).symm)
  let map_polynomial_family_comp : ∀ n, AdmissibleSubobjectAction (trace_span_of_paired_scalars (A p n)) (N n) := fun n => ⟨(b n).toAdmissibleSubobjectAction, (b n).eta_100⟩
  refine ⟨⟨N, c, V', fun n => (hc n).1, ⟨h_arg_6337, ⟨B.toAdmissibleSubobjectAction, B.eta_100⟩, one⟩, U, fun g ι _ S => ?_,
    fun g x hx => ?_⟩⟩
  · show U.exists_multiple_of_eigenvalue_mem (fun n => (c n).transfer_invariant_valuation_predicate ι ((O.a.hom g).app ι S)) =
      (B.hom g).app ι (U.exists_multiple_of_eigenvalue_mem fun n => (c n).transfer_invariant_valuation_predicate ι S)
    rw [hB]
    exact U.cls_eq_of_eventually_eq ((hπ g).mono fun n hn =>
      (congrArg (fun g' => (c n).transfer_invariant_valuation_predicate ι ((O.a.hom g').app ι S)) hn.symm).trans
        ((hc n).2.1 (π g n) ι S))
  · refine (U.ultraproduct_action_eq_componentwise_map (b := B) (φ := fun n => (b n).hom (π g n)) (fun n => (b n).action_measure_preserving _)
      (hB g Unit) hx).trans ((U.submodule_ultraproduct_quotient Unit).filter_value_congr ((hπ g).mono fun n hn => ?_))
    have e2 := (congrArg (fun g' => (c n).adjoint_sub_eq_smul_imaginary_unit (O.a.adjoint_sub_eq_smul_imaginary_unit g' (x n))) hn.symm).trans
      (EquivariantSubobjectMap.map_action_1 (a := a n) (b := map_polynomial_family_comp n) ⟨c n, (hc n).2.1⟩ (π g n) (x n))
    show (b n).adjoint_sub_eq_smul_imaginary_unit (π g n) ((c n).adjoint_sub_eq_smul_imaginary_unit (x n) ⊞₂ V' n) = _
    rw [Fin_101.AdmissibleSubobjectAction.shadow_map_add_pair, (hc n).2.2.1]
    exact congrArg (· ⊞₂ V' n) e2.symm

namespace Tow_100
variable (T : Tow_100 O Q)
def d : EquivariantSubobjectMap O.a T.Ω.a := ⟨T.U.siegel_value_le_of_polynomial_map T.c, T.modular_action_equivariance⟩
def low (φ : CommonFormallyEtaleHypersurfaceChart p) (n : ℕ) : (T.N n).F := (T.c n).adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (A p n ⊓ LinearMap.ker φ)) ⊞₂ T.V' n
def H (φ : CommonFormallyEtaleHypersurfaceChart p) : T.Ω.M.F := T.U.uniform_bound_of_projective_generators (T.low φ)
theorem adjoint_generator_bound (x : O.M.F) : T.d.adjoint_sub_eq_smul_imaginary_unit x = T.U.uniform_bound_of_projective_generators fun n => (T.c n).adjoint_sub_eq_smul_imaginary_unit x := T.U.induced_map_apply T.c x
private theorem ultrafilter_family_adjoint (x : O.M.F) : Mri_100.ultrafilter_family_condition (hyperfilter ℕ) fun n => (T.c n).adjoint_sub_eq_smul_imaginary_unit x :=
  Fin_101.UltraproductQuotient.ultrafilter_family_apply T.c x
private theorem projected_pairing_eq_zero {x y : ∀ n, (T.N n).F} (hx : Mri_100.ultrafilter_family_condition (hyperfilter ℕ) x)
    (hy : Mri_100.ultrafilter_family_condition (hyperfilter ℕ) y) (h : ∀ᶠ n in atTop, matrix_family_bilinear_form (x n) (y n) = 0) :
    matrix_family_bilinear_form (T.U.uniform_bound_of_projective_generators x) (T.U.uniform_bound_of_projective_generators y) = 0 :=
  tendsto_nhds_unique ((T.U.submodule_ultraproduct_quotient Unit).tendsto_bilinear_form_1 hx hy)
    (tendsto_const_nhds.congr' ((nonproportional_of_distinct_unit_residues h).mono fun _ e => e.symm))
variable (hQ : Q.uniform_number_field_property_2) {u v : finite_coordinate_space p} {φ ψ : CommonFormallyEtaleHypersurfaceChart p}
include hQ
theorem compatible_pair_of_kernel_split (h : φ u ≠ 0) : ∀ᶠ n in atTop, Mri_100.compatible_ring_filtrations ((T.c n).adjoint_sub_eq_smul_imaginary_unit (Q.F u)) (T.low φ n) :=
  (eventually_mem_coordinate_set u).mono fun n hn => Top.compatible_pair_of_kernel_split hQ (T.map_of_equiv_add_smul n) hn h
theorem low_ultrafilter_condition (h : φ ≠ 0) : Mri_100.ultrafilter_family_condition (hyperfilter ℕ) (T.low φ) := by
  obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by
    by_contra! e
    exact h (LinearMap.ext e)
  refine .ultrafilter_condition_of_eventually_eq (μ := (Q.F u).exists_computable_theta_level.map Neg.neg) (nonproportional_of_distinct_unit_residues ((T.compatible_pair_of_kernel_split hQ hu).mono fun n hn => ?_))
  rw [hn.exists_computable_theta_level, (T.c n).adjoint_preserves_theta_level]
theorem adj_100 (h : φ u ≠ 0) : Mri_100.compatible_ring_filtrations (T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F u)) (T.H φ) := by
  have hφ : φ ≠ 0 := by rintro rfl; exact h rfl
  rw [Mri_100.compatible_ring_filtrations, T.adjoint_generator_bound, H, ← ((T.U.submodule_ultraproduct_quotient Unit).ultralimit_pair_add (ultrafilter_family_adjoint T _) (T.low_ultrafilter_condition hQ hφ)).2,
    (T.U.submodule_ultraproduct_quotient Unit).filter_value_congr (y := fun _ => Mri_100.const 0) (nonproportional_of_distinct_unit_residues (T.compatible_pair_of_kernel_split hQ h)),
    ((T.U.submodule_ultraproduct_quotient Unit).filtration_map_preserves_constants 0).2, Mri_100.zero_eq_mk_zero]
theorem kernel_pairing_eq_zero (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    matrix_family_bilinear_form (T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F u)) (T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F v)) = 0 ∧ matrix_family_bilinear_form (T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F u)) (T.H ψ) = 0 := by
  have hψ : ψ ≠ 0 := by rintro rfl; exact h₁ rfl
  have ev := ((eventually_mem_coordinate_set u).and (eventually_mem_coordinate_set v)).mono fun n hn =>
    Top.kernel_pairing_eq_zero hQ (T.map_of_equiv_add_smul n) hn.1 hn.2 u0 h₀ h₁
  simp only [adjoint_generator_bound]
  exact ⟨projected_pairing_eq_zero T (ultrafilter_family_adjoint T _) (ultrafilter_family_adjoint T _) (ev.mono fun _ h => h.1),
    projected_pairing_eq_zero T (ultrafilter_family_adjoint T _) (T.low_ultrafilter_condition hQ hψ) (ev.mono fun _ h => h.2)⟩
theorem adjoint_vanishing_pair (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    matrix_family_bilinear_form (T.H φ) (T.H ψ) = 0 ∧ T.H φ ⊞₂ T.H ψ =
      T.U.uniform_bound_of_projective_generators fun n =>
        (T.c n).adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (A p n ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ T.V' n := by
  have h_ne_zero_757 : φ ≠ 0 := by rintro rfl; exact hφ rfl
  have h_ne_zero_1177 : ψ ≠ 0 := by rintro rfl; exact h₁ rfl
  have ev := ((eventually_mem_coordinate_set u).and (eventually_mem_coordinate_set v)).mono fun n hn =>
    Top.adjoint_vanishing_pair hQ (T.map_of_equiv_add_smul n) hn.1 hn.2 hφ h₀ h₁
  refine ⟨projected_pairing_eq_zero T (T.low_ultrafilter_condition hQ h_ne_zero_757) (T.low_ultrafilter_condition hQ h_ne_zero_1177) (ev.mono fun _ h => h.1), ?_⟩
  rw [H, H, ← ((T.U.submodule_ultraproduct_quotient Unit).ultralimit_pair_add (T.low_ultrafilter_condition hQ h_ne_zero_757) (T.low_ultrafilter_condition hQ h_ne_zero_1177)).2]
  exact (T.U.submodule_ultraproduct_quotient Unit).filter_value_congr (nonproportional_of_distinct_unit_residues (ev.mono fun _ h => h.2))
theorem chart_action_equivariant (g : residue_linear_subgroup p) (h : φ ≠ 0) : T.Ω.a.adjoint_sub_eq_smul_imaginary_unit g (T.H φ) = T.H (chart_action_reindex g φ) := by
  refine (T.hyperfilter_family_condition g (fun n => norm_sum_le_homogeneous_card Q (A p n ⊓ LinearMap.ker φ)) (T.low_ultrafilter_condition hQ h)).trans ?_
  refine (T.U.submodule_ultraproduct_quotient Unit).filter_value_congr (nonproportional_of_distinct_unit_residues ((eventually_mem_trace_span g).mono fun n hn => ?_))
  have := finiteDimensional_of_le (inf_le_left : A p n ⊓ LinearMap.ker φ ≤ A p n)
  simp only [low]
  rw [subspace_weight_map hQ, inf_matrix_kernel_composition hn]
theorem map_pair_add_of_kernel_separation (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F u ⊞₂ Q.F v) = T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F u) ⊞₂ T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F v) := by
  have v0 : v ≠ 0 := by rintro rfl; exact h₁ (map_zero ψ)
  have out : u ∉ exists_branched_fibers_and_pullback v := fun hu => by
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hu
    rw [map_smul, smul_eq_mul] at h₀
    rcases mul_eq_zero.1 h₀ with tendsto_inv_pow_at_top_zero | e
    exacts [u0 (by rw [tendsto_inv_pow_at_top_zero, zero_smul]), h₁ e]
  have step : ∀ n, u ∈ A p n ∧ v ∈ A p n →
      (T.c n).adjoint_sub_eq_smul_imaginary_unit (Q.F u ⊞₂ Q.F v) = (T.c n).adjoint_sub_eq_smul_imaginary_unit (Q.F u) ⊞₂ (T.c n).adjoint_sub_eq_smul_imaginary_unit (Q.F v) := fun n hn => by
    refine Mri_100.ultraproduct_transfer_add _ _ _ ((T.map_of_equiv_add_smul n).germ_rigidity_of_local_constancy ?_)
    have exists_injective_matrix_extension : exists_branched_fibers_and_pullback u ≤ A p n := (span_singleton_le_iff_mem _ _).2 hn.1
    have sum_mul_map_sub_sum : exists_branched_fibers_and_pullback v ≤ A p n := (span_singleton_le_iff_mem _ _).2 hn.2
    rw [← norm_sum_pullback_eq hQ v0, ← filtration_sup_decomposition hQ out, ← norm_sum_pullback_eq hQ u0, matrix_family_pairing_comm,
      homogeneous_card_eq_rank_mul hQ (sup_le exists_injective_matrix_extension sum_mul_map_sub_sum), matrix_family_pairing_comm, homogeneous_card_eq_rank_mul hQ exists_injective_matrix_extension, matrix_family_pairing_comm, homogeneous_card_eq_rank_mul hQ sum_mul_map_sub_sum,
      finrank_sup_span_singleton_2 out, finrank_span_singleton u0, finrank_span_singleton v0]
    push_cast
    ring
  simp only [adjoint_generator_bound]
  rw [← ((T.U.submodule_ultraproduct_quotient Unit).ultralimit_pair_add (ultrafilter_family_adjoint T _) (ultrafilter_family_adjoint T _)).2]
  exact (T.U.submodule_ultraproduct_quotient Unit).filter_value_congr
    (nonproportional_of_distinct_unit_residues (((eventually_mem_coordinate_set u).and (eventually_mem_coordinate_set v)).mono step))
theorem equivariant_composite_on_nonzero : ResidueActionEquivariance T.Ω.a (fun v => T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F v)) T.H where
  equivariant_on_nonzero g v wed_100 := by simp only [← T.d.map_action_1, Q.equivariant_on_nonzero g v wed_100]
  dual_equivariant g φ hφ := T.chart_action_equivariant hQ g hφ.1
  map_smul_of_ne_zero c d hc := by simp only [Q.map_smul_of_ne_zero c d hc]
  h_smul c φ hc := by
    simp only [H]
    congr 1
    funext n
    simp only [low, LinearMap.ker_smul φ c hc]
  mean := (unit_preserves_projection_action (d := T.d.toMeasurePreservingSubmoduleMap) (Q.F (e p 0))).trans Q.mean
  adj_100 := T.adj_100 hQ (by simp)
  residue_eq := (T.kernel_pairing_eq_zero hQ (ψ := indexed_coordinate_functional p 1) (exponent_ne_zero_1 0) (by simp) (by simp)).1
  prime_measure_compatibility := (T.kernel_pairing_eq_zero hQ (v := e p 1) (exponent_ne_zero_1 0) (by simp) (by simp)).2
  residue_identity := (T.adjoint_vanishing_pair hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).1
  add_independent_shear_invariant := by
    have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (indexed_coordinate_functional p 0) h
    beta_reduce
    rw [← T.map_pair_add_of_kernel_separation hQ (ψ := indexed_coordinate_functional p 1 - indexed_coordinate_functional p 0) ne (by simp) (by simp),
      ← T.map_pair_add_of_kernel_separation hQ (ψ := indexed_coordinate_functional p 1) (exponent_ne_zero_1 0) (by simp) (by simp), Q.add_independent_shear_invariant]
  index_injectivity := by
    have k : LinearMap.ker (indexed_coordinate_functional p 1) ⊓ LinearMap.ker (indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1) =
        LinearMap.ker (indexed_coordinate_functional p 1) ⊓ LinearMap.ker (indexed_coordinate_functional p 0) := by
      ext w
      simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply, coordinate_functional_apply]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by simpa [h1] using h2⟩
    rw [(T.adjoint_vanishing_pair hQ (u := e p 0) (v := e p 1) (φ := indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1) (by simp) (by simp)
      (by simp)).2, (T.adjoint_vanishing_pair hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2]
    simp only [inf_assoc, k]
theorem the_104 {n n' : O.M.F} (ho : Mri_100.compatible_ring_filtrations n n') (hk : ∀ i, Mri_100.weighted_witt_matrix_condition n n' (Q.F (e p i))) :
    Mri_100.compatible_ring_filtrations (T.d.adjoint_sub_eq_smul_imaginary_unit n) (T.d.adjoint_sub_eq_smul_imaginary_unit n') ∧
      ∀ i, Mri_100.weighted_witt_matrix_condition (T.d.adjoint_sub_eq_smul_imaginary_unit n) (T.d.adjoint_sub_eq_smul_imaginary_unit n') (T.H (indexed_coordinate_functional p i)) := by
  have h_loc_22609 : ∀ i m, Mri_100.compatible_ring_filtrations ((T.c m).adjoint_sub_eq_smul_imaginary_unit n) ((T.c m).adjoint_sub_eq_smul_imaginary_unit n') ∧
      Mri_100.weighted_witt_matrix_condition ((T.c m).adjoint_sub_eq_smul_imaginary_unit n) ((T.c m).adjoint_sub_eq_smul_imaginary_unit n') (T.low (indexed_coordinate_functional p i) m) := fun i m =>
    translated_action_identity (T.map_of_equiv_add_smul m) ho (generated_subspace_matrix_condition hQ ho hk _)
      (by rw [generator_span_inf_ker]; exact generated_subspace_matrix_condition hQ ho hk _)
  have o : Mri_100.compatible_ring_filtrations (T.d.adjoint_sub_eq_smul_imaginary_unit n) (T.d.adjoint_sub_eq_smul_imaginary_unit n') := T.U.adjoint_pair_comparison T.c (.of_forall fun m => (h_loc_22609 0 m).1)
  refine ⟨o, fun i => (Mri_100.compatible_ring_filtrations.filtration_split_iff o _).2 ?_⟩
  have hi : indexed_coordinate_functional p i ≠ 0 := fun z => by simpa using congrArg (· (e p i)) z
  have lim := ((T.U.submodule_ultraproduct_quotient Unit).tendsto_bilinear_form_1 (T.low_ultrafilter_condition hQ hi) (ultrafilter_family_adjoint T n)).add
    ((T.U.submodule_ultraproduct_quotient Unit).tendsto_bilinear_form_1 (T.low_ultrafilter_condition hQ hi) (ultrafilter_family_adjoint T n'))
  rw [adjoint_generator_bound, adjoint_generator_bound]
  exact tendsto_nhds_unique lim
    (tendsto_const_nhds.congr fun m => (((h_loc_22609 i m).1.filtration_split_iff _).1 (h_loc_22609 i m).2).symm)

end Tow_100

theorem exists_equivariant_expansion (O : ProbabilityAction K (residue_linear_subgroup p)) (Q : GradedOperatorExpansion O.a) (hQ : Q.uniform_number_field_property_2) :
    ∃ (O' : ProbabilityAction K (residue_linear_subgroup p)) (d : EquivariantSubobjectMap O.a O'.a) (P : EquivariantVectorCovectorFamily O'.a),
      (∀ v ≠ 0, P.F v = d.adjoint_sub_eq_smul_imaginary_unit (Q.F v)) ∧
      ∀ G : EquivariantVectorCovectorFamily O.a, Q.equivariant_expansion_condition G →
        ∃ G' : EquivariantVectorCovectorFamily O'.a, d.PrescribedLocalFactors G G' ∧ EquivariantVectorCovectorFamily.theta_transformation_law G' P := by
  obtain ⟨T⟩ := exists_scaled_log_approximation (O := O) hQ
  refine ⟨T.Ω, T.d, (T.equivariant_composite_on_nonzero hQ).exists_marked_curve_family, fun v _ => rfl, fun G hG => ?_⟩
  obtain ⟨o, hk⟩ := T.the_104 hQ G.adj_100 (local_height_of_equivariant_expansion hG)
  exact ⟨G.map T.d o, ⟨rfl, rfl⟩, EquivariantVectorCovectorFamily.theta_transformation_law.symm
    ⟨(transport_weighted_condition_and_pairings (d := T.d.toMeasurePreservingSubmoduleMap) o (local_height_of_equivariant_expansion hG 0)).1, hk 0,
      (transport_weighted_condition_and_pairings (d := T.d.toMeasurePreservingSubmoduleMap) o (local_height_of_equivariant_expansion hG 1)).1, hk 1⟩⟩
