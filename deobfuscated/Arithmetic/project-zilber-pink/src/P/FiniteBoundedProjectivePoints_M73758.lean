import P.SymplecticSimilitudeProductTransport_M23189

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor
open Matrix Set finite_scale_index.RationalBoxApproximation
variable {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)}

theorem cast_mul_vec_mem_pullback {n : ℕ} (L : IntegralLieBracket n) (P) (α : transform_compatible n ℚ) (h : ∀ x, α * ad L ℚ x = ad L ℚ (α *ᵥ x) * α) :
    α.map (Rat.cast : ℚ → ℝ) *ᵥ P ∈ exists_pullback_evaluation L L P :=
  ⟨⊤, α, ⟨fun _ _ _ _ => trivial, finite_scale_index.L.mem_derivation_residue_set_top⟩, fun x _ y _ => by rw [mulVec_mulVec, h, mulVec_mulVec], rfl⟩
theorem finite_bounded_projective_points (n N : ℕ) : {U : RootCorootAxioms n | projective_point_field_condition U N}.Finite :=
  (((finite_Icc (fun _ => -(N : ℤ)) fun _ => (N : ℤ)).image (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (n := n))).finite_subsets.image (Submodule.span ℚ)).subset
    fun U u => ⟨{x ∈ U | ∃ a : Fin n → ℤ, (x = fun i => (a i : ℚ)) ∧ ∀ i, |a i| ≤ N}, fun _ ⟨_, a, e, b⟩ =>
      ⟨a, ⟨fun i => (abs_le.1 (b i)).1, fun i => (abs_le.1 (b i)).2⟩, e.symm⟩,
      (Submodule.span_le.2 fun _ => And.left).antisymm u⟩
theorem finite_least_derivation_sets (v : RationalMatrixAlgebraConditions) (ar : is_arithmetic_subgroup D.L D.y₀ Γ) (h : torsion_conjecture D.L D.y₀ Γ) (c : uniform_derivation_property D.L D.y₀ Γ) (s d) :
    {S | ∃ J, c.PolynomialGrowthFiltration s d J ∧ IsLeast {S | dyadic_derivation_condition D.L D.y₀ Γ S ∧ J ∈ S} S}.Finite :=
  (h c s).elim fun e h => ((finite_bounded_projective_points D.n ((d + 1) ^ e)).image fun U => mem_of_iterate_smul_relation Γ (exists_uniform_specialization_bounds D.L D.y₀ U)).subset fun _ ⟨J, a, b⟩ =>
    let ⟨_, g, U, i, j, k⟩ := h d J a
    ⟨U, j, (congrArg (mem_of_iterate_smul_relation Γ) (small_range_sequence_spec ⟨matrix_action_mem_of_maps_le v.lv ((field_tower_polynomial_criterion v ar).g1 g) a.1, i.1⟩).2).trans
      ((congrFun (congrFun conjugate_projector_eq _) _).symm.trans (k.unique b))⟩
theorem exists_polynomial_growth_filtration (v : RationalMatrixAlgebraConditions) (bounded_polynomial_projection : form_zero_locus_characterization) (g : Γ ≤ D.norm_kronecker_eq_mul 1) (c : uniform_derivation_property D.L D.y₀ Γ) {y} (m : y ∈ D.X) : ∃ s, c.PolynomialGrowthFiltration s 1 y := by
  classical
  obtain ⟨u, -, b⟩ := coordinate_extensionality v bounded_polynomial_projection g c
  exact ⟨Finset.univ.image fun p : _ × _ => u y p.1 / u y p.2, (b _ 1 y).2 ⟨m, ⊥, inferInstance, IntermediateField.finrank_bot.le,
    fun i j => IntermediateField.algebraMap_mem _ (⟨_, Subfield.subset_closure (Finset.mem_image_of_mem _ (Finset.mem_univ (j, i)))⟩ :
      Subfield.closure _)⟩⟩
theorem mem_submodule_of_period_condition {y} (h : D.complex_matrix_function_condition y) {m : ℕ} (L' : IntegralLieBracket m) (P) : y ∈ parameter_fiber D.L L' P := by
  refine ⟨(⊤ : RootCorootAxioms m).prod (D.subobject_of_weighted_submodule y), fun a u b w => ⟨trivial, (L.small_range_sequence_of_det h.1).2.1 _ u.2 _ w.2⟩, ?_, fun b u =>
    L.ad_mem_of_rational_generators (W := ⊥) (fun a i z j => eq_zero_of_mem_bot_residue.le (L.rational_cast_mem_real_span (h.2.le (Submodule.subset_span ⟨a, i, z, j, rfl⟩)))) y
      (L.small_range_sequence_of_det h.1).2.2 _ (L.rational_cast_mem_real_span u.2)⟩
  rw [show (P, y) = (P, 0) + (0, y) by simp]
  refine add_mem ((L.mul_vec_mem_of_generators (W := (Submodule.span ℝ _).comap (LinearMap.inl ℝ _ _))).2 (fun a _ => Submodule.subset_span ?_)
    L.mem_derivation_residue_set_top) ((L.mul_vec_mem_of_generators (W := (Submodule.span ℝ _).comap (LinearMap.inr ℝ _ _))).2 (fun a u => Submodule.subset_span ?_)
      (L.small_range_sequence_of_det h.1).2.2)
  · exact ⟨(a, 0), ⟨trivial, zero_mem _⟩, Prod.ext rfl (funext fun _ => Rat.cast_zero.symm)⟩
  · exact ⟨(0, a), ⟨trivial, u⟩, Prod.ext (funext fun _ => Rat.cast_zero.symm) rfl⟩
theorem exists_related_submodule (v : RationalMatrixAlgebraConditions) (ar : is_arithmetic_subgroup D.L D.y₀ Γ) {S} (s : dyadic_derivation_condition D.L D.y₀ Γ S) {m : ℕ} (L' : IntegralLieBracket m) (P) :
    (dim D.L D.y₀ Γ S = 0 → S ⊆ parameter_fiber D.L L' P) ∧ point_set_relation D.L D.y₀ Γ (parameter_fiber D.L L' P) S := by
  have h := field_tower_polynomial_criterion v ar
  unfold point_set_relation dim exists_convex_interpolation_data matrix_domain_condition
  rw [h.e]
  refine ⟨fun d y u => mem_submodule_of_period_condition (((v.polynomial_continuity_condition_holds_1 D).2.1 y (differential_continuity_condition.ControlledDifferentialFactorization.closed_subset_cone ((h.snd v).1 S s).1 u)).2
    (Nat.le_zero.1 ((h.linearized_chart_bound v s u).trans_eq d))) L' P, fun W w l y u => by_contra fun z => ?_⟩
  obtain ⟨U, a, rfl⟩ := h.local_fields_at_chart_center v s u
  obtain ⟨f, ⟨_, f1, -⟩, f2, map_ring_bifiltration_exp_mul_exp⟩ := (differential_continuity_condition.ControlledDifferentialFactorization.saturation_of_divisor_data.1 w).2 y a.1 z
  exact f2 (isClosed_singleton.closure_subset ((((v.ho D).2.1 f f1).1 y a.1).mono (fun _ t => t.1.1) |>.mem_closure
    ((v.polynomial_continuity_condition_holds_1 D).2.2 U y a) fun x t => map_ring_bifiltration_exp_mul_exp x (l ⟨mem_submodule_of_period_condition t.2 L' P, subset_group_saturation _ _ t.1⟩)))

end finite_scale_index.WeightedAutomorphyFactor
