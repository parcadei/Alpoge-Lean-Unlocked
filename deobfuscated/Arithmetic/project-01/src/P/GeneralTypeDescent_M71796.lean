import P.NumberFieldCoordinateConditions_M69038
import P.DistLeOfRareResidueError_M95360
import P.ExistsResidueSpecialization_M50603
import P.ExistsIntermediateFieldWithIndepGenera_M27706

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.FilteredSubspaces
open IntermediateField Set Filter GT
open UniformBounds_1.RestrictedValuations (is_transcendence_basis_sum_elim transcendence_under_algebraic_extension)
variable {k F L K : Type} [Field k] [CharZero k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K]

theorem fin (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (exi_138 : eventual_linear_change_height_criterion) (van_200 : scalar_extension_hypothesis) [FiniteDimensional k F] [Algebra K L] [IsScalarTower k K L] (f : extension_valuation_condition k K) (h : adjoin F (range (algebraMap K L)) = ⊤)
    (e : Algebra.trdeg F L = Algebra.trdeg k K) (g : GeneralType_1 F L) : GeneralType_1 k K := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨t, b⟩ := is_transcendence_basis_sum_elim f
  obtain ⟨D, hD, -⟩ := (exists_homogeneous_of_bounded_polynomial F L g.1 t _ (transcendence_under_algebraic_extension (j := IsScalarTower.toAlgHom k K L) h e b)).1
  obtain ⟨m, m0, a, a0, G⟩ := (exi_138 F L g.1 t _ D hD t (algebraMap K L ∘ Subtype.val)).1 g
  obtain ⟨al, θ, χ, p, q⟩ := exists_primitive_residue_multiple k h
  refine van_200 k K L t Empty t (algebraMap K L ∘ Subtype.val) (fun i => (D i).restrictScalars k) Subtype.val m (fun _ => Empty.elim) a ⟨fg_top_of_tower g.1, b.algebraMap_comp, hD.dual⟩
    b.isAlgebraic_field al m0 a0 (fun _ => ⟨θ, χ, p, fun O o _ => q O o⟩) fun O o => ?_
  have u : ht (algebraMap K L ∘ Empty.elim) O = 1 := max_eq_left (Finset.sup_le fun i _ => i.elim)
  simp only [u, Finset.prod_const_one, mul_one]
  exact G O ⟨o.1, exists_level_compatible_map o.2⟩

theorem general_type_descent (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (exi_138 : eventual_linear_change_height_criterion) (van_200 : scalar_extension_hypothesis) (uniform_algebraic_bound_of_polynomial_bound : general_type_descent_of_valuation) (j : K →ₐ[k] L) (arithmetic_parameter_bound_3 : extension_valuation_condition k F) (f : extension_valuation_condition k K) (fr : IndependentTriple F j) (g : GeneralType_1 F L) : GeneralType_1 k K := by
  obtain ⟨t, b⟩ := is_transcendence_basis_sum_elim arithmetic_parameter_bound_3
  obtain ⟨F₁, n, s, s1, s2, _⟩ := exists_intermediate_field_with_indep_generators arithmetic_parameter_bound_3 b
  obtain ⟨u, c⟩ := is_transcendence_basis_sum_elim f
  obtain ⟨W, j₀, -, a1, a2, a3⟩ := fg_adjoin_and_is_transcendence_basis j c (transcendence_under_algebraic_extension fr.1 fr.2 c).1 F₁
  have := charZero_of_injective_algebraMap (algebraMap k F₁).injective
  have h : adjoin F (range (algebraMap W L)) = ⊤ := top_le_iff.1 (fr.1.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun a => ⟨j₀ a, a1 a⟩)))
  exact uniform_algebraic_bound_of_polynomial_bound k F₁ W K j₀ n s s1 s2 f ⟨a2, a3⟩ (fin (k := F₁) (F := F) (L := L) (K := W) exists_homogeneous_of_bounded_polynomial exi_138 van_200 (fg_top_of_adjoin_range a2 f) h (fr.2.trans a3.symm) g)

theorem uniform_polynomial_condition_6 : UniformBounds_1.multivariate_relation_condition_4 := by
  intro model cert exists_homogeneous_of_bounded_polynomial exi_138 van_200 uniform_algebraic_bound_of_polynomial_bound k F L _ _ _ _ _ _ _ _ K _ _ j f fr g
  classical
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨u, c⟩ := is_transcendence_basis_sum_elim f
  have y := transcendence_under_algebraic_extension fr.1 fr.2 c
  obtain ⟨D, hD, -⟩ := (exists_homogeneous_of_bounded_polynomial F L g.1 u _ y).1
  obtain ⟨M, x, θ, e, N, dyadic_quadratic_valuation_bound⟩ := model F L g.1 u _ D hD g
  obtain ⟨T, hT⟩ := id f
  obtain ⟨S, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := ((eventually_all.2 fun i => prime_power_condition_of_eigenvalue_bound k (a := x i) (fr.1.ge trivial)).and ((prime_power_condition_of_eigenvalue_bound k (a := θ) (fr.1.ge trivial)).and
    (((eventually_all_finset T).2 fun t _ => prime_power_condition_of_eigenvalue_bound k (a := j t) (dyadic_quadratic_valuation_bound.top.ge trivial)).and (eventually_span_le_adjoin k dyadic_quadratic_valuation_bound.cert)))).exists
  have complexity_functional_splitting := fg_top_adjoin_finset (F := k) S
  generalize adjoin k (S : Set F) = F₀ at s1 s2 mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos complexity_functional_splitting
  obtain ⟨W, j₀, a0, a1, a2, a3⟩ := fg_adjoin_and_is_transcendence_basis j c y.1 F₀
  obtain ⟨x, rfl⟩ : ∃ x₀ : Fin M → W, W.val ∘ x₀ = x := ⟨fun i => ⟨x i, a0.le (s1 i)⟩, rfl⟩
  obtain ⟨θ, rfl⟩ : ∃ measure_parameter : W, measure_parameter.1 = θ := ⟨⟨θ, a0.le s2⟩, rfl⟩
  have := charZero_of_injective_algebraMap (algebraMap k F₀).injective
  have y₀ := transcendence_under_algebraic_extension a2 a3 c
  have f₀ := fg_top_of_adjoin_range a2 f
  obtain ⟨D₀, h₀, -⟩ := (exists_homogeneous_of_bounded_polynomial F₀ W f₀ u _ y₀).1
  have r := ValuationFamily.exists_residue_specialization y₀ h₀.dual (D' := fun a => (D a).restrictScalars F₀) fun a b => (congrArg (D a) (a1 b)).trans (hD.dual a b)
  refine general_type_descent (F := F₀) exists_homogeneous_of_bounded_polynomial exi_138 van_200 uniform_algebraic_bound_of_polynomial_bound j₀ complexity_functional_splitting f ⟨a2, a3⟩ (cert F₀ W f₀ u _ D₀ h₀ M x θ e N ⟨fun a h => ?_,
    adjoin_range_eq_top_of_le W x (a0.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 (gen j hT _ mul_vec_eq_zero_of_det_ne_zero)))), fun z => dyadic_quadratic_valuation_bound.ne (congrArg Subtype.val z), dyadic_quadratic_valuation_bound.pos, pull W determinant_product_equations_of_pos fun J => ?_⟩).1
  · obtain ⟨i, hi⟩ := dyadic_quadratic_valuation_bound.mem (a := a.1) (h.imp (congrArg Subtype.val) fun ⟨i, hi⟩ => ⟨i, (a1 _).symm.trans (congrArg Subtype.val hi)⟩)
    exact ⟨i, Subtype.ext hi⟩
  · unfold exists_auxiliary_polynomial_degree_bound
    rw [AlgHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
    cases a with
    | none => rfl
    | some a => exact (r a (x (J b))).symm
end UniformBounds_1.FilteredSubspaces
