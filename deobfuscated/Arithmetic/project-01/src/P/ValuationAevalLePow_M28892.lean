import P.WeightedIrreducibilityBounds_M55354
import P.ExistsMapOfAevalEqZeroIff_M70575
import P.ComapTrivialOrDiscrete_M71183
import P.DistLeOfRareResidueError_M95360

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.ValuationExtension_7
open MvPolynomial IntermediateField Set Module UniformBounds_1
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J (eval_complexity_bound)
open DynamicalSetting_1 (base_field)
section
variable {k F L K σ ι : Type} [Field k] [Field F] [Field L] [Field K] [Algebra F L] [Algebra k K]
omit [Field k] [Field F] [Algebra F L] [Algebra k K] in
theorem valuation_aeval_le_pow (φ : K →+* L) (O : ValuationSubring L) {a b : K} (h : (O.comap φ).valuation a ≤ (O.comap φ).valuation b) : O.valuation (φ a) ≤ O.valuation (φ b) := by
  obtain ⟨c, rfl⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 h
  rw [map_mul, map_mul]
  exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 c.2)
theorem map_tripotent_decomposition [Fintype σ] [DecidableEq σ] [Fintype ι] {z : σ → K} {D : σ → Derivation k K K} {D' : σ → Derivation F L L} (φ : K →+* L)
    (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c') (f : OrthogonalTripotentDecomposition z D) (cm : ∀ a x, D' a (φ x) = φ (D a x)) (x : ι → K) (c : ℤ) {m : ℕ} {g : K}
    (h : ∀ O, DualDerivationBasis k O → EtaleSolution D O m g (ht x O ^ c)) (O : ValuationSubring L) (bounded_complexity_of_uniform_implication : DualDerivationBasis F O) : EtaleSolution D' O m (φ g) (ht (φ ∘ x) O ^ c) := by
  have := bounded_complexity_of_uniform_implication.1
  rcases FieldReduction.com_108 φ O with t | t
  · refine ⟨φ ∘ z, fun _ => t _, ?_⟩
    rw [FieldReduction.wei_130 φ cm, show eval_complexity_bound D z = 1 from (congrArg Matrix.det (Matrix.ext f.dual)).trans Matrix.det_one, map_one, map_one, one_pow, mul_one,
      show ht (φ ∘ x) O = 1 from le_antisymm (pointed_extension_bound le_rfl fun i => (O.valuation_le_one_iff _).2 (t _)) (one_le_height _ _), one_zpow]
    exact (O.valuation_le_one_iff _).2 (t g)
  obtain ⟨u, p, q⟩ := h (O.comap φ) ⟨t, fun c => (hc c).elim fun c' e => show φ _ ∈ O from e ▸ bounded_complexity_of_uniform_implication.2 c'⟩
  obtain ⟨β, b, -, e⟩ := exists_valuation_eq_height x (O.comap φ)
  have e' : O.valuation (φ β) = ht (φ ∘ x) O := by
    refine le_antisymm ?_ (pointed_extension_bound ?_ fun i => valuation_aeval_le_pow φ O ((log_height_le_of_comparison x _ i).trans e.ge))
    · rcases b with rfl | ⟨i, rfl⟩
      · rw [map_one, map_one]; exact one_le_height _ _
      · exact log_height_le_of_comparison (φ ∘ x) O i
    · simpa only [map_one] using valuation_aeval_le_pow φ O (a := 1) (b := β) (by rw [map_one, e]; exact one_le_height _ _)
  rw [← e, ← map_zpow₀, ← map_pow, ← map_mul] at q
  refine ⟨φ ∘ u, p, ?_⟩
  rw [FieldReduction.wei_130 φ cm, ← e']
  simpa only [map_mul, map_zpow₀, map_pow] using valuation_aeval_le_pow φ O q
variable [Algebra k F] [Algebra k L] [IsScalarTower k F L] (j : K →ₐ[k] L)
theorem finrank_adjoin_le_of_correspondence (U : Submodule k K) (h : U.FG) : finrank F (Submodule.span F (j '' U)) ≤ finrank k U := by
  haveI : Module.Finite k U := Module.Finite.iff_fg.2 h
  obtain ⟨B⟩ : Nonempty (Basis (Fin (finrank k U)) k U) := ⟨finBasis k U⟩
  have le : Submodule.span F (j '' U) ≤ Submodule.span F (range fun i => j (B i)) := Submodule.span_le.2 (by
    rintro _ ⟨g, m, rfl⟩
    have := congrArg (fun a : U => j a) (B.sum_repr ⟨g, m⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at this
    rw [← this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  haveI := FiniteDimensional.span_of_finite F (finite_range fun i => j (B i))
  exact (Submodule.finrank_mono le).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
theorem adjoin_range_comp_eq_top (h : adjoin F (range j) = ⊤) {z : ι → K} (e : adjoin k (range z) = ⊤) : adjoin F (range (j ∘ z)) = ⊤ :=
  top_le_iff.1 (h.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun _ =>
    (e.ge.trans ((adjoin_le_iff (T := ((adjoin F (range (j ∘ z))).restrictScalars k).comap j)).2 (range_subset_iff.2 fun i => subset_adjoin F _ ⟨i, rfl⟩))) trivial)))
end
theorem valuation_bound_of_torsion_orbit (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) (uniform_bound_of_auxiliary_estimates : UniformBounds_1.intermediate_field_ideal_condition_3) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) : UniformPoints_1.local_valuation_bound_of_extension := by
  rintro algebraic_bound_of_dehomogenization ⟨c, cc, h⟩
  refine ⟨c, cc, fun s k _ _ projective_realization_bound K _ _ ge n hn z D l u n0 f top ⟨P, P0, BoundedMatrixComparison, compatible_residue_maps⟩ ⟨analytic_at_of_local_condition, u0, is_unit_det_of_mem_group, compact_chart_density_gluing⟩ _ => ?_⟩
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field k
  have : Countable base_field := FieldOfDefinition.countable_algebraic_extension ℚ base_field
  have : Countable k := by
    obtain ⟨T, hT⟩ := id projective_realization_bound
    have := FieldOfDefinition.implicit_function_of_invertible_derivative (F := base_field) T.countable_toSet
    rw [hT] at this
    exact (topEquiv (F := base_field) (E := k)).surjective.countable
  obtain ⟨e⟩ := FieldOfDefinition.exists_map_of_aeval_eq_zero_iff k
  let _ := e.toAlgebra
  obtain ⟨L, _, _, _, _, j, fr⟩ := exists_ring_model_of_product_independence.2 k K f.fg ℂ
  have top' := adjoin_range_comp_eq_top j fr.1 top
  obtain ⟨D', f', -⟩ := (exists_homogeneous_of_bounded_polynomial ℂ L ((congrArg IntermediateField.FG top').mp (fg_adjoin_of_finite (finite_range _))) (Fin n) _ (RestrictedValuations.transcendence_under_algebraic_extension fr.1 fr.2 f.tb)).1
  have up := fun (a : ℤ) m g => map_tripotent_decomposition (m := m) (g := g) (j : K →+* L) (fun c => ⟨_, (j.commutes c).trans (IsScalarTower.algebraMap_apply k ℂ L c)⟩) f (RestrictedValuations.power_series_map_of_derivations j f.tb f.dual f'.dual) z a
  refine h s L (exists_ring_model_of_product_independence.1 k ℂ L K j f.fg ge fr).1 n hn (j ∘ z) D' l (j u) n0 f' top' ⟨map (algebraMap k ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap k ℂ).injective)).2 P0,
    (Finset.sup_mono (support_map_subset _ _)).trans BoundedMatrixComparison, ?_⟩ ⟨analytic_at_of_local_condition, (map_ne_zero j).2 u0, fun O d => ?_, fun b exi_122 => ?_⟩ fun _ m m0 => ?_
  · rw [aeval_map_algebraMap]
    exact (comp_aeval_apply z j P).symm.trans (by rw [compatible_residue_maps, map_zero])
  · exact (up (-1) l u (fun O d => (is_unit_det_of_mem_group O d).mono (zpow_neg_one _).ge) O d).mono (zpow_neg_one _).le
  · rw [uniform_bound_of_auxiliary_estimates k ℂ L K j ge fr (Fin n) _ D D' _ f f']
    exact (finrank_adjoin_le_of_correspondence j _ (uniform_algebra_bounds_of_dehomogenization k K f.fg (Fin n) _ D f _).1).trans (compact_chart_density_gluing b exi_122)
  · obtain ⟨g, symmetric_shear_conjugation, hg⟩ := algebraic_bound_of_dehomogenization k K f.fg (Fin n) _ D f projective_realization_bound l analytic_at_of_local_condition ((Submodule.ne_bot_iff _).2 ⟨u, mem_valuation_submodule_iff.2 fun O d => (is_unit_det_of_mem_group O d).mono (inv_le_one_of_one_le₀ (one_le_height _ _)), u0⟩) m m0
    rw [Fintype.card_fin] at hg
    exact ⟨j g, (map_ne_zero j).2 symmetric_shear_conjugation, fun O d => (up (n + 1 : ℕ) m g (fun O d => (hg O d).mono
      ((pow_le_pow_left' (log_height_monomials_le_1 (range_comp_subset_range _ _)) _).trans (zpow_natCast _ _).ge)) O d).mono (zpow_natCast _ _).le⟩
end UniformPoints_1.ValuationExtension_7
