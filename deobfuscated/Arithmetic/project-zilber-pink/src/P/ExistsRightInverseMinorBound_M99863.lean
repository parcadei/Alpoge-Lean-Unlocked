import P.FieldRangeLeOfRatiosGenerate_M82844
import P.ExistsRightInverseMinorBound_M48945
import P.PadicSubmodulePolynomialApproximation_M62228
import P.SymplecticSimilitudeProductTransport_M51153
import P.PadicComplexValuation_M83859
import P.NormalizedCoeffAutomorphism_M49642
import P.SiegelZilberPinkHeightBound_M91952
import P.HeightBoundReduction_M84747

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.joint_observable_filtration
open Matrix Polynomial finite_scale_index.L finite_scale_index.LT.A IntermediateField

theorem eventually_fixes_filtration (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] {c : ℂ} (h : ∀ σ : InvariantTensorStabilizer, (∀ y ∈ K, σ y = y) → σ c = c) : c ∈ K :=
  SiegelGeometry.CompatibleRealComplexCoordinates.nor_100 (SiegelGeometry.F.height_bound_reduction SiegelGeometry.F.siegel_zilber_pink_height_bound_1) (K := K.toSubfield) (Module.finBasis ℚ K).equivFun.injective.countable h
theorem stabilizer_maps_root_space {n : ℕ} {U : RootCorootAxioms n} {x} (σ : InvariantTensorStabilizer) (h : x ∈ exists_uniform_bound_of_small_sq_integral U) : S σ x ∈ exists_uniform_bound_of_small_sq_integral U :=
  mem_cell_iff_scaled_bounds.2 fun φ => mem_cell_iff_scaled_bounds.1 h (φ ∘ₗ σ.toRingHom.toRatAlgHom.toLinearMap)
theorem exists_commuting_adjoint_operator {D : IsHypersurfacePresentation} {E} (p : Top.FermionicVacuumRelations D E) (q : LieStructureConstants D.L.c) : ∃ θ : ℂ, IsIntegral ℚ θ ∧
    (∀ b ∈ E, star b = b → ∃ s : ℚ[X], aeval θ s = b) ∧ ∃ ω : transform_compatible D.n ℚ, (∀ x, ω * ad D.L ℚ x = ad D.L ℚ x * ω) ∧
      aeval ω (minpoly ℚ θ) = 0 ∧ ∀ (μ : ℂ) v, v ≠ 0 → ω.map (algebraMap ℚ ℂ) *ᵥ v = μ • v → ∃ σ : InvariantTensorStabilizer, σ θ = μ := by
  obtain ⟨θ, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, -⟩ := height_data_reindex p.cm
  have it : IsIntegral ℚ θ := t2.tower_top
  refine ⟨θ, it, fun b evr_100 blm_100 => ?_, ?_⟩
  · have := adjoin.finiteDimensional it
    exact (Algebra.adjoin_singleton_eq_range_aeval ℚ θ).le ((adjoin_simple_toSubalgebra_of_isAlgebraic it.isAlgebraic).le
      (eventually_fixes_filtration ℚ⟮θ⟯ fun σ a => integral_base_of_positive_level σ (.refl ℂ) (a θ (mem_adjoin_simple_self ℚ θ)) b evr_100 blm_100))
  let T : ℂ → Set (complex_coordinate_condition D.n ℂ) := fun μ => {v | ∃ j σ, ∃ x ∈ eventually_zero_of_wronskian_eq_zero D.L (p.P j).e (p.P j).f, σ θ = μ ∧ v = S σ x}
  have z : ∀ i j, i ≠ j → ∀ x ∈ exists_uniform_bound_of_small_sq_integral (p.U i), ∀ y ∈ exists_uniform_bound_of_small_sq_integral (p.U j), complex_structure_intertwine_1 D.L.c ℂ x *ᵥ y = 0 := fun i j n x a y b =>
    mul_vec_zero_on_extension (fun y r => q.ope_100 (mul_vec_zero_on_extension (fun x s => by rw [← map_matrix_ad, exi_145]; exact mem_matrix_centralizer_iff.1 (p.sum.2 i j n s) y r)
      (mem_extension_iff_linear_tests.2 (mem_cell_iff_scaled_bounds.1 a)))) (mem_extension_iff_linear_tests.2 (mem_cell_iff_scaled_bounds.1 b))
  have m : ∀ j σ, ∀ x ∈ eventually_zero_of_wronskian_eq_zero D.L (p.P j).e (p.P j).f, S σ x ∈ Submodule.span ℂ (⋃ μ, T μ) := fun j σ x a =>
    Submodule.subset_span (Set.mem_iUnion.2 ⟨_, j, σ, x, a, rfl, rfl⟩)
  have sub : Lie.Sub D.L (Submodule.span ℂ (⋃ μ, T μ)) := fun x a y b =>
    (Submodule.span_le (p := (Submodule.span ℂ (⋃ μ, T μ)).comap ((B D.L).flip y))).2 (fun x a' =>
      (Submodule.span_le (p := (Submodule.span ℂ (⋃ μ, T μ)).comap (B D.L x))).2 (fun y b' => by
        obtain ⟨_, i, σ, x, a, -, rfl⟩ := Set.mem_iUnion.1 a'
        obtain ⟨_, j, ρ, y, b, -, rfl⟩ := Set.mem_iUnion.1 b'
        change B D.L (S σ x) (S ρ y) ∈ Submodule.span ℂ (⋃ μ, T μ)
        rcases eq_or_ne i j with rfl | n
        · rw [← action_symm_cancel ρ (S σ x), ← action_map_binary_operation]
          exact m i ρ _ (eval_eq_zero_of_mapped_theta_vanishing _ (stabilizer_maps_root_space _ (stabilizer_maps_root_space _ (wronskian_index_le_integral_bound _ a))) b)
        · exact (congrArg (· ∈ _) (z i j n _ (stabilizer_maps_root_space _ (wronskian_index_le_integral_bound _ a)) _ (stabilizer_maps_root_space _ (wronskian_index_le_integral_bound _ b)))).mpr (zero_mem _)) b) a
  obtain ⟨ω, P, P', d, e, f, g, c⟩ := q.exists_common_valuation_denominator T (top_unique fun v _ => ex_le_exp_mul (K := ℚ) (U := ⊤) (W := .span ℂ (⋃ μ, T μ)) (fun x _ =>
    (iSup_le fun j x a => gen (p.P j) sub (fun σ i => m j σ _ (basis_vector_mem i)) (mem_cell_iff_scaled_bounds.2 (mem_extension_iff_linear_tests.1 (mem_ex_of_exp_bound a))) : ⨆ j, p.U j ≤
      ((Submodule.span ℂ (⋃ μ, T μ)).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _)) (p.sum.1.ge trivial))
      (mem_extension_iff_linear_tests.2 fun _ => trivial)) (by
    rintro _ _ n _ ⟨i, σ, x, a, rfl, rfl⟩ _ ⟨j, ρ, y, b, rfl, rfl⟩
    rcases eq_or_ne i j with rfl | n'
    · exact (exi_200 (p.P i)).adjoint_commutator_estimate (p.prime_power_move_estimate i).1 (fun r => n (r θ t1 matrix_submodule_bound_combined)) a b
    · exact z i j n' _ (stabilizer_maps_root_space _ (wronskian_index_le_integral_bound _ a)) _ (stabilizer_maps_root_space _ (wronskian_index_le_integral_bound _ b)))
  have r : ∀ τ : InvariantTensorStabilizer, ω.map τ = ω := fun τ => matrix_ext_of_unit_columns (P := P.map τ) (P' := P'.map τ) (by rw [← Matrix.map_mul, e]; simp) fun i => by
    obtain ⟨j, σ, x, a, b, s⟩ := f i
    exact (apply_mul_vec τ _ ω).symm.trans ((congrArg _ (g _ _ (f i))).trans ((map_smul_semilinear τ _ _).trans
      (g _ _ ⟨j, σ.trans τ, x, a, congrArg τ b, congrArg (S τ) s⟩).symm))
  choose w hw using fun i j => mem_bot.1 (eventually_fixes_filtration ⊥ fun τ _ => congrFun₂ (r τ) i j)
  obtain rfl : (of w).map (algebraMap ℚ ℂ) = ω := Matrix.ext hw
  have h := (mul_eq_mul_diagonal_iff _ _ _).2 fun i => g _ _ (f i)
  have u := @Matrix.map_injective (Fin D.n) (Fin D.n) _ _ _ (algebraMap ℚ ℂ).injective
  refine ⟨of w, fun x => u (Matrix.map_mul.trans (Eq.trans ?_ Matrix.map_mul.symm)), u ((aeval_matrix_map _ _ _).trans
    (((aeval_eq_zero_iff_eval_eigenvalues e h).2 fun i => ?_).trans (Matrix.map_zero _ (map_zero _)).symm)), fun μ v a b => ?_⟩
  · exact map_matrix_ad (c := D.L.c) (algebraMap ℚ ℂ) x ▸ c _
  · obtain ⟨j, σ, x, a, b, s⟩ := f i
    rw [eval_map_algebraMap, ← b]
    exact (aeval_algHom_apply σ.toRingHom.toRatAlgHom θ _).trans (by rw [minpoly.aeval, map_zero])
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (show P' *ᵥ v ≠ 0 from fun s => a (by rw [← one_mulVec v, ← e, ← mulVec_mulVec, s, mulVec_zero]))
    obtain ⟨j, σ, x, -, s, -⟩ := f i
    exact ⟨σ, s.trans (co e h b hi)⟩
theorem canonical_theta_relation (r : ℕ) [Fact r.Prime] : ∃ j : PadicAlgCl r →+* ℂ, ∀ σ : InvariantTensorStabilizer, ∃ ν : AbsoluteValue ℂ ℝ, IsNonarchimedean ν ∧ ν r < 1 ∧
    ∀ a, ν (σ.symm.toRingHom.comp j a) = ‖a‖ := by
  obtain ⟨j⟩ := IntegralValuations_3.IntegralBases.symplectic_similitude_product_transport r
  refine ⟨j.symm.toRingHom.comp (IntegralValuations_3.IntegralBases.co r), fun σ => ⟨(NormedField.toAbsoluteValue ℂ_[r]).comp (f := (σ.trans j).toRingHom)
    (σ.trans j).injective, fun a b => (congrArg norm (map_add (σ.trans j) a b)).trans_le (IsUltrametricDist.norm_add_le_max _ _),
    ((congrArg norm ((map_natCast (σ.trans j) r).trans (map_natCast (IntegralValuations_3.IntegralBases.co r) r).symm)).trans (IntegralValuations_3.IntegralBases.norm_completion_map r _)).trans_lt ?_,
    fun a => (congrArg norm ((σ.trans j).apply_symm_apply (IntegralValuations_3.IntegralBases.co r a))).trans (IntegralValuations_3.IntegralBases.norm_completion_map r a)⟩⟩
  rw [← map_natCast (algebraMap ℚ_[r] _), norm_algebraMap']
  exact Padic.norm_p_lt_one
theorem exi_138 {D : IsHypersurfacePresentation} {U E} (q : LieStructureConstants D.L.c) (f : Top.CommonFormallyEtaleHypersurfaceChart D U) (p : Top.FermionicVacuumRelations D E) (r : ℕ) [Fact r.Prime]
    (weighted_monomial_mem : Top.WeightFiltrationSplitting r (Module.finrank ℚ U) E) : MatrixReduction.ContainsSpecialLinear_1 D r U := by
  obtain ⟨θ, it, t1, ω, tez_100, twm_100, analytic_tensor_entry⟩ := exists_commuting_adjoint_operator p q
  obtain ⟨j, hj⟩ := canonical_theta_relation r
  refine q.exi_138 (k := PadicAlgCl r) f.2 f.1 tez_100 (minpoly.irreducible it).separable twm_100 fun μ v v0 e g g1 g2 α z => ?_
  obtain ⟨σ, hσ⟩ := analytic_tensor_entry (j μ) (j ∘ v) (fun t => v0 (funext fun i => (map_eq_zero j).1 (congrFun t i))) (by
    rw [show ω.map (algebraMap ℚ ℂ) = ((ω.map (algebraMap ℚ ℚ_[r])).map (algebraMap _ (PadicAlgCl r))).map j by ext; simp, ← map_mul_vec, e]
    exact funext fun _ => map_mul j _ _)
  obtain ⟨ν, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := hj σ
  refine rational_polynomial_approximation _ ν polynomial_bound_by_sixth_power μ (fun g g1 g2 x x0 ε ε0 => ?_) g1 g2 z
  obtain ⟨b, evr_100, blm_100, def_100⟩ := weighted_monomial_mem ν n1 power_growth_estimate_of_le_pow g g1 g2 x x0 ε ε0
  obtain ⟨s, rfl⟩ := t1 b evr_100 blm_100
  exact ⟨s, by rwa [show σ.symm.toRingHom.comp j μ = θ from (congrArg σ.symm hσ.symm).trans (σ.symm_apply_apply θ)]⟩
theorem prime_matrix_reduction_1 : MatrixReduction.arithmetic_valuation_hypothesis_1 := fun _ U ⟨f, _, p, _, r, hr, add_le_mul_add_div, weighted_monomial_mem⟩ =>
  have := Fact.mk hr
  ⟨r, this, by omega, fun _ hy m => ⟨U, ⟨hy, f.1, m⟩, exi_138 (lie_structure_constants_of_mem hy) f p r weighted_monomial_mem⟩⟩

end finite_scale_index.joint_observable_filtration
