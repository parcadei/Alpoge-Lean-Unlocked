module

public import P.WindowPairingEqSumIntegrals_M64284

@[expose] public section

open Filter Topology Module Submodule
open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.Top
open MetricCone
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

theorem ultraproduct_subobject_action {I : Type} {𝒰 : Ultrafilter I} {P : I → Fin_101.{0} K} {N : Fin_101.{0} K} (U : Fin_101.UltraproductQuotient 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, AdmissibleSubobjectAction (H i) (P i)) : ∃ (B : Fin_101.AdmissibleSubobjectAction Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.exists_multiple_of_eigenvalue_mem S) = U.exists_multiple_of_eigenvalue_mem fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨B, hB⟩ := U.base_preserving_action_on_lattice fun i => ⟨(b i).toAdmissibleSubobjectAction, (b i).eta_100⟩
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g => (hH g).mono fun i hi => by simp [π, hi]
  have germ : ∀ {σ τ : ∀ i, H i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := U.surjective_quotient_comp_left S
    rw [hB, hB]
    exact U.cls_eq_of_eventually_eq (e.mono fun i hi => by rw [hi])
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.eta_100 (π g)⟩, π, hπ,
    fun g => hB (π g)⟩
  · exact (germ ((hπ 1).mono fun i hi => Subtype.ext hi) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hπ g, hπ g', hπ (g * g')] with i h₁ h₂ h₃
    exact Subtype.ext (by rw [h₃, Pi.mul_apply, Subgroup.coe_mul, h₁, h₂])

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
    Ω.a.adjoint_sub_eq_smul_imaginary_unit g (U.uniform_bound_of_projective_generators fun n => (c n).adjoint_sub_eq_smul_imaginary_unit (x n) ⊞₂ V' n) = U.uniform_bound_of_projective_generators fun n => (c n).adjoint_sub_eq_smul_imaginary_unit (O.a.adjoint_sub_eq_smul_imaginary_unit g (x n)) ⊞₂ V' n

variable {O : ProbabilityAction K (residue_linear_subgroup p)} {Q : GradedOperatorExpansion O.a}
private theorem nonproportional_of_distinct_unit_residues {s : ℕ → Prop} (h : ∀ᶠ n in atTop, s n) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), s n :=
  Nat.hyperfilter_le_atTop h

theorem exists_scaled_log_approximation (hQ : Q.uniform_number_field_property_2) : Nonempty (Tow_100 O Q) := by
  choose O' c V' map_of_equiv_add_smul fix using fun n => exists_invariant_compatible_subspace (O.exists_residue_specialization (trace_span_of_paired_scalars (A p n)).subtype) (norm_sum_le_homogeneous_card Q (A p n))
    fun g => (subspace_weight_map hQ g.1 _).trans (congrArg _ (map_eq_self_of_stabilizer g.2))
  obtain ⟨Ω, ⟨U⟩⟩ := Fin_101.exists_complete_valued_lattice_ultraproduct_1 (hyperfilter ℕ) (fun n => (O' n).M) 1 fun n => (O' n).one.le
  obtain ⟨B, π, hπ, hB⟩ := ultraproduct_subobject_action U _ (fun g => nonproportional_of_distinct_unit_residues (eventually_mem_trace_span g)) fun n => (O' n).a
  have modular_action_equivariance : ∀ g, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι] (S : O.M.Sub ι),
      ((O' n).a.hom (π g n)).app ι ((c n).transfer_invariant_valuation_predicate ι S) = (c n).transfer_invariant_valuation_predicate ι ((O.a.hom g).app ι S) :=
    fun g => (hπ g).mono fun n hn ι _ S =>
      ((c n).modular_action_equivariance (π g n) ι S).symm.trans (congrArg (fun γ => (c n).transfer_invariant_valuation_predicate ι ((O.a.hom γ).app ι S)) hn)
  refine ⟨{
    N := fun n => (O' n).M
    c := fun n => (c n).toMeasurePreservingSubmoduleMap
    V' := V'
    map_of_equiv_add_smul := map_of_equiv_add_smul
    Ω := ⟨Ω, ⟨B.toAdmissibleSubobjectAction, B.eta_100⟩, (U.siegel_value_le_of_polynomial_map fun n => (c n).toMeasurePreservingSubmoduleMap).paired_integrals_eq_diagonal.trans O.one⟩
    U := U
    modular_action_equivariance := fun g ι _ S => ((hB g ι _).trans (U.cls_eq_of_eventually_eq ((modular_action_equivariance g).mono fun n hn => hn ι S))).symm
    hyperfilter_family_condition := fun g x hx => ?_ }⟩
  refine (U.ultraproduct_action_eq_componentwise_map (b := B) (fun n => (O' n).a.eta_100 (π g n)) (hB g Unit) hx).trans ?_
  refine (U.submodule_ultraproduct_quotient Unit).filter_value_congr ((modular_action_equivariance g).mono fun n hn => ?_)
  rw [Fin_101.map_binary_sum]
  exact congrArg₂ _ (Mri_100.ext (funext fun t => hn Unit _)) (fix n (π g n))

namespace Tow_100
variable (T : Tow_100 O Q)
def d : EquivariantSubobjectMap O.a T.Ω.a := ⟨T.U.siegel_value_le_of_polynomial_map T.c, T.modular_action_equivariance⟩
def low (φ : CommonFormallyEtaleHypersurfaceChart p) (n : ℕ) : (T.N n).F := (T.c n).adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (A p n ⊓ LinearMap.ker φ)) ⊞₂ T.V' n
def H (φ : CommonFormallyEtaleHypersurfaceChart p) : T.Ω.M.F := T.U.uniform_bound_of_projective_generators (T.low φ)

theorem adjoint_generator_bound (x : O.M.F) : T.d.adjoint_sub_eq_smul_imaginary_unit x = T.U.uniform_bound_of_projective_generators fun n => (T.c n).adjoint_sub_eq_smul_imaginary_unit x := T.U.induced_map_apply T.c x
private theorem projected_pairing_eq_zero {x y : ∀ n, (T.N n).F} (hx : Mri_100.ultrafilter_family_condition (hyperfilter ℕ) x) (hy : Mri_100.ultrafilter_family_condition (hyperfilter ℕ) y)
    (h : ∀ᶠ n in atTop, matrix_family_bilinear_form (x n) (y n) = 0) : matrix_family_bilinear_form (T.U.uniform_bound_of_projective_generators x) (T.U.uniform_bound_of_projective_generators y) = 0 :=
  tendsto_nhds_unique ((T.U.submodule_ultraproduct_quotient Unit).tendsto_bilinear_form_1 hx hy) (tendsto_const_nhds.congr' (nonproportional_of_distinct_unit_residues (h.mono fun _ => .symm)))

variable (hQ : Q.uniform_number_field_property_2) {u v : finite_coordinate_space p} {φ ψ : CommonFormallyEtaleHypersurfaceChart p}
include hQ
theorem compatible_pair_of_kernel_split (h : φ u ≠ 0) : ∀ᶠ n in atTop, Mri_100.compatible_ring_filtrations ((T.c n).adjoint_sub_eq_smul_imaginary_unit (Q.F u)) (T.low φ n) :=
  (eventually_mem_coordinate_set u).mono fun n hn => Top.compatible_pair_of_kernel_split hQ (T.map_of_equiv_add_smul n) hn h
theorem low_ultrafilter_condition (h : φ ≠ 0) : Mri_100.ultrafilter_family_condition (hyperfilter ℕ) (T.low φ) := by
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 h
  exact .ultrafilter_condition_of_eventually_eq (nonproportional_of_distinct_unit_residues ((T.compatible_pair_of_kernel_split hQ hu).mono fun n hn => by rw [hn.exists_computable_theta_level, theta_level_mul_imaginary_unit]))
theorem adj_100 (h : φ u ≠ 0) : Mri_100.compatible_ring_filtrations (T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F u)) (T.H φ) := by
  have small_range_measure_transfer := T.low_ultrafilter_condition hQ (φ := φ) fun e => h (by rw [e, LinearMap.zero_apply])
  rw [Mri_100.compatible_ring_filtrations, adjoint_generator_bound, H, ← ((T.U.submodule_ultraproduct_quotient Unit).ultralimit_pair_add (Fin_101.UltraproductQuotient.ultrafilter_family_apply T.c _) small_range_measure_transfer).2,
    (T.U.submodule_ultraproduct_quotient Unit).filter_value_congr (y := fun _ => Mri_100.const 0) (nonproportional_of_distinct_unit_residues (T.compatible_pair_of_kernel_split hQ h)),
    ((T.U.submodule_ultraproduct_quotient Unit).filtration_map_preserves_constants 0).2, Mri_100.zero_eq_mk_zero]
theorem kernel_pairing_eq_zero (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    matrix_family_bilinear_form (T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F u)) (T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F v)) = 0 ∧ matrix_family_bilinear_form (T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F u)) (T.H ψ) = 0 := by
  have level := ((eventually_mem_coordinate_set u).and (eventually_mem_coordinate_set v)).mono fun n hn =>
    Top.kernel_pairing_eq_zero hQ (T.map_of_equiv_add_smul n) hn.1 hn.2 u0 h₀ h₁
  rw [adjoint_generator_bound, adjoint_generator_bound]
  exact ⟨T.projected_pairing_eq_zero (Fin_101.UltraproductQuotient.ultrafilter_family_apply T.c _) (Fin_101.UltraproductQuotient.ultrafilter_family_apply T.c _) (level.mono fun _ => And.left),
    T.projected_pairing_eq_zero (Fin_101.UltraproductQuotient.ultrafilter_family_apply T.c _) (T.low_ultrafilter_condition hQ fun e => h₁ (by rw [e, LinearMap.zero_apply]))
      (level.mono fun _ => And.right)⟩
theorem adjoint_vanishing_pair (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) : matrix_family_bilinear_form (T.H φ) (T.H ψ) = 0 ∧ T.H φ ⊞₂ T.H ψ =
    T.U.uniform_bound_of_projective_generators fun n => (T.c n).adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (A p n ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ T.V' n := by
  have level := ((eventually_mem_coordinate_set u).and (eventually_mem_coordinate_set v)).mono fun n hn =>
    Top.adjoint_vanishing_pair hQ (T.map_of_equiv_add_smul n) hn.1 hn.2 hφ h₀ h₁
  have small_range_measure_transfer := T.low_ultrafilter_condition hQ (φ := φ) fun e => hφ (by rw [e, LinearMap.zero_apply])
  have h_loc_3851 := T.low_ultrafilter_condition hQ (φ := ψ) fun e => h₁ (by rw [e, LinearMap.zero_apply])
  exact ⟨T.projected_pairing_eq_zero small_range_measure_transfer h_loc_3851 (level.mono fun _ => And.left), ((T.U.submodule_ultraproduct_quotient Unit).ultralimit_pair_add small_range_measure_transfer h_loc_3851).2.symm.trans
    ((T.U.submodule_ultraproduct_quotient Unit).filter_value_congr (nonproportional_of_distinct_unit_residues (level.mono fun _ => And.right)))⟩
theorem chart_action_equivariant (g : residue_linear_subgroup p) (h : φ ≠ 0) : T.Ω.a.adjoint_sub_eq_smul_imaginary_unit g (T.H φ) = T.H (chart_action_reindex g φ) := by
  refine (T.hyperfilter_family_condition g _ (T.low_ultrafilter_condition hQ h)).trans ((T.U.submodule_ultraproduct_quotient Unit).filter_value_congr (nonproportional_of_distinct_unit_residues ?_))
  filter_upwards [eventually_mem_trace_span g] with n hn
  rw [subspace_weight_map hQ, inf_matrix_kernel_composition hn, low]
theorem map_pair_add_of_kernel_separation (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F u ⊞₂ Q.F v) = T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F u) ⊞₂ T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F v) :=
  map_sum_of_pairing_le _ ((T.kernel_pairing_eq_zero hQ u0 h₀ h₁).1.trans_le (bilinear_form_nonneg Q u0 fun e => h₁ (by rw [e, map_zero])))

theorem equivariant_composite_on_nonzero : ResidueActionEquivariance T.Ω.a (fun v => T.d.adjoint_sub_eq_smul_imaginary_unit (Q.F v)) T.H where
  equivariant_on_nonzero g v wed_100 := by rw [← T.d.map_action_1, Q.equivariant_on_nonzero g v wed_100]
  dual_equivariant g φ hφ := T.chart_action_equivariant hQ g hφ.1
  map_smul_of_ne_zero c v hc := by rw [Q.map_smul_of_ne_zero c v hc]
  h_smul c φ hc := congrArg T.U.uniform_bound_of_projective_generators (funext fun n => by rw [low, low, LinearMap.ker_smul φ c hc])
  mean := (unit_preserves_projection_action _ _).trans Q.mean
  adj_100 := T.adj_100 hQ (by simp)
  residue_eq := (T.kernel_pairing_eq_zero hQ (ψ := indexed_coordinate_functional p 1) (exponent_ne_zero_1 0) (by simp) (by simp)).1
  prime_measure_compatibility := (T.kernel_pairing_eq_zero hQ (v := e p 1) (exponent_ne_zero_1 0) (by simp) (by simp)).2
  residue_identity := (T.adjoint_vanishing_pair hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).1
  add_independent_shear_invariant := by
    have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (indexed_coordinate_functional p 0) h
    rw [← T.map_pair_add_of_kernel_separation hQ (ψ := indexed_coordinate_functional p 1 - indexed_coordinate_functional p 0) ne (by simp) (by simp),
      ← T.map_pair_add_of_kernel_separation hQ (ψ := indexed_coordinate_functional p 1) (exponent_ne_zero_1 0) (by simp) (by simp), Q.add_independent_shear_invariant]
  index_injectivity := by
    rw [(T.adjoint_vanishing_pair hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2,
      (T.adjoint_vanishing_pair hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2]
    refine congrArg T.U.uniform_bound_of_projective_generators (funext fun n => congrArg (fun B => (T.c n).adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q B) ⊞₂ T.V' n) ?_)
    ext v
    simp +contextual [mem_inf, and_assoc]

theorem the_104 {n n' : O.M.F} (ho : Mri_100.compatible_ring_filtrations n n') (hk : ∀ i, Mri_100.weighted_witt_matrix_condition n n' (Q.F (e p i))) :
    Mri_100.compatible_ring_filtrations (T.d.adjoint_sub_eq_smul_imaginary_unit n) (T.d.adjoint_sub_eq_smul_imaginary_unit n') ∧ ∀ i, Mri_100.weighted_witt_matrix_condition (T.d.adjoint_sub_eq_smul_imaginary_unit n) (T.d.adjoint_sub_eq_smul_imaginary_unit n') (T.H (indexed_coordinate_functional p i)) := by
  have level := fun i m => translated_action_identity (T.map_of_equiv_add_smul m) ho (generated_subspace_matrix_condition hQ ho hk _)
    (generator_span_inf_ker (p := p) (Finset.range m) i ▸ generated_subspace_matrix_condition hQ ho hk _)
  have adj_100 : Mri_100.compatible_ring_filtrations (T.d.adjoint_sub_eq_smul_imaginary_unit n) (T.d.adjoint_sub_eq_smul_imaginary_unit n') := T.U.adjoint_pair_comparison T.c (.of_forall fun m => (level 0 m).1)
  refine ⟨adj_100, fun i => (adj_100.filtration_split_iff _).2 ?_⟩
  have small_range_measure_transfer := T.low_ultrafilter_condition hQ (coordinate_functional_condition i).1
  have lim := ((T.U.submodule_ultraproduct_quotient Unit).tendsto_bilinear_form_1 small_range_measure_transfer (Fin_101.UltraproductQuotient.ultrafilter_family_apply T.c n)).add
    ((T.U.submodule_ultraproduct_quotient Unit).tendsto_bilinear_form_1 small_range_measure_transfer (Fin_101.UltraproductQuotient.ultrafilter_family_apply T.c n'))
  rw [adjoint_generator_bound, adjoint_generator_bound]
  exact tendsto_nhds_unique lim
    (tendsto_const_nhds.congr fun m => (((level i m).1.filtration_split_iff _).1 (level i m).2).symm)
end Tow_100

theorem exists_equivariant_expansion (O : ProbabilityAction K (residue_linear_subgroup p)) (Q : GradedOperatorExpansion O.a) (hQ : Q.uniform_number_field_property_2) :
    ∃ (O' : ProbabilityAction K (residue_linear_subgroup p)) (d : EquivariantSubobjectMap O.a O'.a) (P : EquivariantVectorCovectorFamily O'.a), (∀ v ≠ 0, P.F v = d.adjoint_sub_eq_smul_imaginary_unit (Q.F v)) ∧
      ∀ G : EquivariantVectorCovectorFamily O.a, Q.equivariant_expansion_condition G → ∃ G' : EquivariantVectorCovectorFamily O'.a, d.PrescribedLocalFactors G G' ∧ EquivariantVectorCovectorFamily.theta_transformation_law G' P := by
  obtain ⟨T⟩ := exists_scaled_log_approximation hQ
  refine ⟨T.Ω, T.d, (T.equivariant_composite_on_nonzero hQ).exists_marked_curve_family, fun _ _ => rfl, fun G hG => ?_⟩
  obtain ⟨adj_100, local_derivation_defect_le⟩ := T.the_104 hQ G.adj_100 (local_height_of_equivariant_expansion hG)
  have h_loc_4583 := fun i => (transport_weighted_condition_and_pairings T.d.toMeasurePreservingSubmoduleMap adj_100 (local_height_of_equivariant_expansion hG i)).1
  exact ⟨G.map T.d adj_100, EquivariantVectorCovectorFamily.map_prescribed_local_factors T.d adj_100, EquivariantVectorCovectorFamily.theta_transformation_law.symm ⟨h_loc_4583 0, local_derivation_defect_le 0, h_loc_4583 1, local_derivation_defect_le 1⟩⟩

end Ari_102.PrimeLocalAnalysis.Top
