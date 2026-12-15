import P.CompatibleSectionPow_M54416
noncomputable section
namespace w_arith.EffectiveForm_1
namespace PolynomialSubstitution_4
open MvPolynomial IntermediateFieldIndependence_2
open scoped Classical

def map_coordinate_family (Γ : AnalyticLocalSection) {W W' : Γ.P → Type} (f : ∀ π, W π → W' π) : Hom (Γ.exists_common_coordinate_indexing W) (Γ.exists_common_coordinate_indexing W') :=
  ⟨fun p => ⟨p.1, f p.1 p.2⟩, SublatticeShiftAndTailConditions.bounded_sum_of_size_le_1 SublatticeShiftAndTailConditions.id' fun _ => le_rfl, fun x => x, fun _ v => v, fun _ _ _ h => h⟩

theorem parameterized_family_precomp {Γ : AnalyticLocalSection} {W W' : Γ.P → Type} {a : ∀ π, Γ.X π → W' π → ℂ} (h : parameterized_family_condition Γ W' a)
    (f : ∀ π, W π → W' π) : parameterized_family_condition Γ W fun π x w => a π x (f π w) := scalar_family_condition.pull h (map_coordinate_family Γ f)

def frame_index_map (intermediate_field_matrix_2 : Bou_101) {K : Type} [Field K] [Algebra ℂ K] [IsCurveFunctionField ℂ K] (f : K)
    (h : ∀ c : ℂ, f ≠ algebraMap ℂ K c) : Frame ℂ K :=
  ⟨f, (intermediate_field_matrix_2.continuous_polynomial_eq ℂ K f h).choose, (intermediate_field_matrix_2.continuous_polynomial_eq ℂ K f h).choose_spec⟩

theorem frame_coord_ne_constant {K : Type} [Field K] [Algebra ℂ K] (X : Frame ℂ K) : ∀ c : ℂ, X.x ≠ algebraMap ℂ K c :=
  fun c h => by
    have := X.hD
    rw [h, Derivation.map_algebraMap] at this
    exact zero_ne_one this

section
variable (hD : PredicateClosureAxioms) (hT : AnalyticGraphCriterion) (hK : LocalSectionElimination) (h_loc_13041 : intermediate_field_polynomial_condition_8)
variable {Γ : AnalyticLocalSection} {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates}
include hD hT hK h_loc_13041

theorem compatible_section_sum (hC : TranscendentalParameter Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (blo_104 : subgroup_growth_condition J) {φ : ∀ π x, J π → (C π x).K}
    (hφ : coordinate_family_compatible Γ C J φ) {a : ∀ π, Γ.X π → J π → ℂ} (ha : parameterized_family_condition Γ J a) :
    compatible_field_section Γ C fun π x => ∑ j, a π x j • φ π x j :=
  compatible_field_section_sum hD hT hK h_loc_13041 hC blo_104 (φ := fun π x j => a π x j • φ π x j)
    (coordinate_family_compatible.intro fun _ ρ j => compatible_field_section_smul hT hK (hC.pull ρ) (parameterized_family_condition.pullback_of_parameter_condition ha ρ j) (coordinate_family_compatible.pullback_of_parameter_condition hφ ρ j))

theorem eventually_linear_independent (hC : TranscendentalParameter Γ C) {J : Γ.P → Type} (blo_104 : subgroup_growth_condition J) {φ : ∀ π x, J π → (C π x).K}
    (hφ : coordinate_family_compatible Γ C J φ) : matrix_abs_value Γ fun π x => LinearIndependent ℂ (φ π x) := by
  haveI : ∀ π, Fintype (J π) := fun π => have := blo_104.1 π; Fintype.ofFinite _
  refine matrix_abs_value.congr (hD.polynomial_bound_eq_1 (W := J) (R := fun π x c => ∑ j, c j • φ π x j = 0 → ∀ j, c j = 0)
    fun Γ' ρ a ha => hD.imp (hK.eq (hC.pull ρ) (compatible_section_sum hD hT hK h_loc_13041 (hC.pull ρ) (blo_104.comp ρ.inertia_action_of_finite_order) (coordinate_family_compatible.pull hφ ρ) ha)
      (compatible_field_section_zero hT hK (hC.pull ρ))) (hD.hom_bound (blo_104.comp ρ.inertia_action_of_finite_order) fun _ ρ' j =>
        matrix_abs_value.congr (hT.eq (parameterized_family_condition.pullback_of_parameter_condition ha ρ' j) hT.zero) fun _ _ => Iff.rfl)) fun π x => Fintype.linearIndependent_iff

theorem eventually_mem_span (hC : TranscendentalParameter Γ C) {J : Γ.P → Type} (blo_104 : subgroup_growth_condition J) {φ : ∀ π x, J π → (C π x).K} {ψ : ∀ π x, (C π x).K}
    (hφ : coordinate_family_compatible Γ C J φ) (hψ : compatible_field_section Γ C ψ) : matrix_abs_value Γ fun π x => ψ π x ∈ Submodule.span ℂ (Set.range (φ π x)) := by
  haveI : ∀ π, Fintype (J π) := fun π => have := blo_104.1 π; Fintype.ofFinite _
  refine matrix_abs_value.congr (hD.exists_hom_witness (W := J) (R := fun π x c => ∑ j, c j • φ π x j = ψ π x)
    fun Γ' ρ a ha => hK.eq (hC.pull ρ) (compatible_section_sum hD hT hK h_loc_13041 (hC.pull ρ) (blo_104.comp ρ.inertia_action_of_finite_order) (coordinate_family_compatible.pull hφ ρ) ha)
      (hψ.pull ρ)) fun π x => by rw [Submodule.mem_span_range_iff_exists_fun]

theorem truncated_family_condition (Γ : AnalyticLocalSection) {D : Γ.P → ℕ} (packing_degree_bound_1 : SublatticeShiftAndTailConditions D) {a : ∀ π, Γ.X π → ℕ × ℕ → ℂ}
    (ha : parameterized_family_condition Γ (fun _ => ℕ × ℕ) a) (i : Fin 2) : parameterized_family_condition Γ (fun _ => ℕ × ℕ) fun π x m =>
      if (if i = 0 then m.1 else m.2) < D π then ((if i = 0 then m.1 else m.2) + 1) *
        a π x (if i = 0 then (m.1 + 1, m.2) else (m.1, m.2 + 1)) else 0 := by
  have is_term_binary_nat : SublatticeShiftAndTailConditions fun p : (Σ _ : Γ.P, ℕ × ℕ) => if (if i = 0 then p.2.1 else p.2.2) < D p.1 then
      (if i = 0 then p.2.1 else p.2.2) + 1 else 0 :=
    (packing_degree_bound_1.comp (SublatticeShiftAndTailConditions.finsum_sigma_of_finite_support SublatticeShiftAndTailConditions.id')).hei_100 fun p => by split_ifs <;> omega
  refine scalar_family_condition.congr (hT.ite (hD.pure (Γ := Γ.exists_common_coordinate_indexing fun _ => ℕ × ℕ) fun p => (if i = 0 then p.2.1 else p.2.2) < D p.1)
    (hT.mul (hT.nat is_term_binary_nat) (parameterized_family_precomp ha fun _ m => if i = 0 then (m.1 + 1, m.2) else (m.1, m.2 + 1))) hT.zero)
    fun p x => ?_
  by_cases h : (if i = 0 then p.2.1 else p.2.2) < D p.1 <;> simp [h]

omit h_loc_13041 in
include h_loc_13041 in
theorem compatible_field_section_map (h_finite_24 : submodule_model_field_polynomial_condition) (h_loc_22298 : plane_relation_degree_and_genus_bounds) (lattice_period_condition_holds : polynomial_absolute_value_bound) (hC : TranscendentalParameter Γ C) {φ : ∀ π x, (C π x).K}
    {X : ∀ π x, Frame ℂ (C π x).K} (hX : compatible_field_section Γ C fun π x => (X π x).x) (hφ : compatible_field_section Γ C φ) :
    compatible_field_section Γ C fun π x => (X π x).D (φ π x) := by
  obtain ⟨g, tg, hg⟩ := exists_summable_field_degree_bound h_loc_22298 hC
  obtain ⟨map_partial_sum, h_arg_4995, h_mem_399⟩ := hX.1
  obtain ⟨ev, h_arg_10607, exi_115⟩ := hφ.1
  refine hK.graph hC (e := fun π => 2 * ev π + 2 * g π + 2 * map_partial_sum π)
    ((((SublatticeShiftAndTailConditions.const 2).mul h_arg_10607).add ((SublatticeShiftAndTailConditions.const 2).mul tg)).add ((SublatticeShiftAndTailConditions.const 2).mul h_arg_4995))
    (fun π x => ((h_finite_24 ℂ _).aev_100 _ _).trans (by
      have := hg π x; have : frobenius_filtration_independence_bound ℂ (X π x).x ≤ map_partial_sum π := h_mem_399 π x; have := exi_115 π x; omega))
    fun Γ' ρ ψ hψ => ?_
  have packing_degree_bound_1 : SublatticeShiftAndTailConditions fun π => map_partial_sum (ρ.par π) + ev (ρ.par π) + 1 := ((h_arg_4995.add h_arg_10607).add (SublatticeShiftAndTailConditions.const 1)).comp ρ.inertia_action_of_finite_order
  refine matrix_abs_value.congr (hD.polynomial_bound_eq_1 (W := fun _ => ℕ × ℕ) (R := fun π x y =>
    aeval ![(X (ρ.par π) (ρ.pt x)).x, φ (ρ.par π) (ρ.pt x)] (cont_diff_and_polynomial_of_linear_generators (map_partial_sum (ρ.par π) + ev (ρ.par π) + 1) y) = 0 →
      aeval ![(X (ρ.par π) (ρ.pt x)).x, φ (ρ.par π) (ρ.pt x)] (cont_diff_and_polynomial_of_linear_generators (map_partial_sum (ρ.par π) + ev (ρ.par π) + 1) fun m =>
        if m.1 < map_partial_sum (ρ.par π) + ev (ρ.par π) + 1 then (m.1 + 1) * y (m.1 + 1, m.2) else 0) +
      aeval ![(X (ρ.par π) (ρ.pt x)).x, φ (ρ.par π) (ρ.pt x)] (cont_diff_and_polynomial_of_linear_generators (map_partial_sum (ρ.par π) + ev (ρ.par π) + 1) fun m =>
        if m.2 < map_partial_sum (ρ.par π) + ev (ρ.par π) + 1 then (m.2 + 1) * y (m.1, m.2 + 1) else 0) * ψ π x = 0)
    fun Γ'' ρ' a ha => ?_) fun π x => (lattice_period_condition_holds _ _ _ _ (by have : frobenius_filtration_independence_bound ℂ (X (ρ.par π) (ρ.pt x)).x ≤ map_partial_sum (ρ.par π) := h_mem_399 _ _; omega)
      (by have := exi_115 (ρ.par π) (ρ.pt x); omega)).2 _ _ rfl
  have finite_group_eq := hC.pull (ρ'.trans ρ)
  have h_loc_12134 := packing_degree_bound_1.comp ρ'.inertia_action_of_finite_order
  have P0 := compatible_section_of_pair_family hD hT hK h_loc_13041 finite_group_eq h_loc_12134 (hX.pull (ρ'.trans ρ)) (hφ.pull (ρ'.trans ρ)) ha
  have scaled_corrections_mem_valuation_subring := compatible_section_of_pair_family hD hT hK h_loc_13041 finite_group_eq h_loc_12134 (hX.pull (ρ'.trans ρ)) (hφ.pull (ρ'.trans ρ)) (truncated_family_condition hD hT hK h_loc_13041 Γ'' h_loc_12134 ha 0)
  have BinaryPolynomial_1 := compatible_section_of_pair_family hD hT hK h_loc_13041 finite_group_eq h_loc_12134 (hX.pull (ρ'.trans ρ)) (hφ.pull (ρ'.trans ρ)) (truncated_family_condition hD hT hK h_loc_13041 Γ'' h_loc_12134 ha 1)
  exact matrix_abs_value.congr (hD.imp (hK.eq finite_group_eq P0 (compatible_field_section_zero hT hK finite_group_eq))
    (hK.eq finite_group_eq (hK.add finite_group_eq scaled_corrections_mem_valuation_subring (hK.mul finite_group_eq BinaryPolynomial_1 (hψ.pull ρ'))) (compatible_field_section_zero hT hK finite_group_eq))) fun _ _ => by simp <;> exact Iff.rfl

omit hT h_loc_13041 in
theorem exists_local_section_of_rank_bound (intermediate_field_matrix_2 : Bou_101) (h_finite_24 : submodule_model_field_polynomial_condition) {R : ∀ π x, Frame ℂ (C π x).K → Prop} (e : Γ.P → ℕ)
    (hC : TranscendentalParameter Γ C) (cartan_sum_bracket_generators : SublatticeShiftAndTailConditions e) (hb : ∀ π x X, R π x X → ∃ X', frobenius_filtration_independence_bound ℂ X'.x ≤ e π ∧ R π x X')
    (hR : ∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) (X : ∀ π x, Frame ℂ (ρ.transcendental_second_coordinate C π x).K), (compatible_field_section Γ' (ρ.transcendental_second_coordinate C) fun π x => (X π x).x) →
      matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (X π x)) : matrix_abs_value Γ fun π x => ∃ X, R π x X := by
  have ext : ∀ π x (X : Frame ℂ (C π x).K) h, frame_index_map intermediate_field_matrix_2 X.x h = X := fun π x X _ => (h_finite_24 ℂ _).ext _ _ rfl
  refine matrix_abs_value.congr (analytic_section_compatibility hK (R := fun π x f => ∃ h : ∀ c : ℂ, f ≠ algebraMap ℂ _ c, R π x (frame_index_map intermediate_field_matrix_2 f h)) e hC cartan_sum_bracket_generators
    (fun π x f ⟨h, hr⟩ => let ⟨X', h1, h2⟩ := hb π x _ hr; ⟨X'.x, h1, frame_coord_ne_constant X', by rw [ext]; exact h2⟩)
    fun Γ' ρ f hf => hD.given (R := fun π x => ∀ c : ℂ, f π x ≠ algebraMap ℂ _ c)
      (S := fun π x h => R (ρ.par π) (ρ.pt x) (frame_index_map intermediate_field_matrix_2 (f π x) h))
      (hD.polynomial_bound_eq_2 fun Γ'' ρ' a ha => hD.not (hK.eq (hC.pull (ρ'.trans ρ)) (hf.pull ρ') (hK.const (hC.pull (ρ'.trans ρ)) ha)))
      fun Γ'' ρ' h => hR Γ'' (ρ'.trans ρ) (fun π x => frame_index_map intermediate_field_matrix_2 (f (ρ'.par π) (ρ'.pt x)) (h π x)) (hf.pull ρ'))
    fun π x => ⟨fun ⟨X, hX⟩ => ⟨X.x, frame_coord_ne_constant X, by rw [ext]; exact hX⟩, fun ⟨_, _, hr⟩ => ⟨_, hr⟩⟩

end
end PolynomialSubstitution_4
end w_arith.EffectiveForm_1

