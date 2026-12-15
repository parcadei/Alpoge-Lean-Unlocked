import P.BlockMatrixCommutatorEq_M17472
import P.EventuallyFixesFiltration_M87432

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.IntegralPolynomialExtensions_1
open finite_scale_index Matrix PolynomialMethods.AckermannBounds_1 Submodule IntermediateField
open finite_scale_index.Top (BoundedLieFiltration FermionicVacuumRelations)
open finite_scale_index.integral_matrix_polynomial_bound.AbsoluteValueExtension (aeval_eq_zero_iff_of_prime_relation T mem_tangent_iff_orthogonal lie_subspace_eq_tangent_annihilator centralizer_eq_self basis_vector_is_eigenvector map_coordinate_eq_smul full_of_reciprocal_scaling analytic_condition_adjoin_imaginary_unit exi_138)
variable {F G : Sc} {R : ℕ} {D : IsHypersurfacePresentation} {E : BoundedLieFiltration} {p : FermionicVacuumRelations D E}

theorem invariant_lie_subalgebra_of_prime_relation (g : GradedFractionGenerators F) (al : p.box_parametrization_principle) (s : HeightGrowthBounds D R) : InvariantLieSubalgebra (F (F R)) (aeval_eq_zero_iff_of_prime_relation (T p)) := fun x m => by
  obtain ⟨sl, sum_mul_map_sub_sum⟩ := height_growth_bounds_iff.1 s
  have z := (K.box_parametrization_principle.number_field_valuation_property_holds (Fin D.n) (F R) (Set.range fun q : InvariantTensorStabilizer × Fin D.n => ad D.L ℂ (LT.A.S q.1 (block_mem_lie_algebra_iff D.y₀)) q.2) (definable_vector_combination g s.1)
    ((Fintype.card_fin _).trans_le (sl.2.1.trans (diagonal_exponent_le_add_one g R))) (by
      rintro _ ⟨q, rfl⟩ k
      exact weighted_irreducibility_of_even_height g sl (fun i => dependent_map q.1.toRingHom (dependent_map Complex.ofRealHom (sum_mul_map_sub_sum i))) q.2 k.1)).1
  have U : ∀ y : complex_coordinate_condition D.n ℚ, y ∈ aeval_eq_zero_iff_of_prime_relation (T p) ↔ ∀ l ∈ Set.range fun q : InvariantTensorStabilizer × Fin D.n => ad D.L ℂ (LT.A.S q.1 (block_mem_lie_algebra_iff D.y₀)) q.2,
      l ⬝ᵥ (fun i => (y i : ℂ)) = 0 := fun y => (mem_tangent_iff_orthogonal al).trans ⟨fun h => Set.forall_mem_range.2 fun q => congrFun (h q.1) q.2,
    fun h σ => funext fun k => h _ ⟨(σ, k), rfl⟩⟩
  have d0 : ((∏ i, (x i).den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (x i).den_nz)
  rw [← inv_smul_smul₀ d0 x]
  refine Submodule.smul_mem _ _ ((AddSubgroup.closure_le (span ℚ {x ∈ aeval_eq_zero_iff_of_prime_relation (T p) | valuation_tuple_equivalent (F (F R)) x}).toAddSubgroup).2
    (fun y a => subset_span (s := {x ∈ aeval_eq_zero_iff_of_prime_relation (T p) | valuation_tuple_equivalent (F (F R)) x}) ⟨(U y).2 a.1, fun i => ?_⟩)
    (z _ ((U _).1 (Submodule.smul_mem _ _ m)) fun i => ?_))
  · have := (a.2 i).2
    rw [← Rat.coe_int_num_of_den_eq_one (a.2 i).1] at this ⊢
    exact exists_int_eq_coordinate (le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (graded_fraction_bound_1 g (F R) (k := 1)))) (blm_100 (definable_vector_combination g (definable_vector_combination g s.1)))
  · obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    rw [Pi.smul_apply, smul_eq_mul, e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul]
    exact Rat.den_intCast _
theorem pre (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (g : GradedFractionGenerators F) (paired_splitting_comparison : intermediate_field_continuity_condition_3 F) (exists_finite_level_representatives : mv_polynomial_relation_condition F) (s : HeightGrowthBounds D R) (al : p.box_parametrization_principle) (n0 : 0 < D.n) :
    lie_filtration_relations_condition (F^[5] R) D E FermionicVacuumRelations.box_parametrization_principle := by
  obtain ⟨𝔱, b⟩ := exi_138 a2 D ⟨E, p, al⟩
  obtain rfl := lie_subspace_eq_tangent_annihilator a2 al b
  have sl := (height_growth_bounds_iff.1 s).1
  have t := invariant_lie_subalgebra_of_prime_relation g al s
  obtain ⟨j⟩ : Nonempty (Fin p.m) := by_contra fun z => by
    have := not_nonempty_iff.1 z
    have e := p.sum.1
    rw [iSup_of_empty] at e
    exact one_ne_zero (congrFun ((Submodule.mem_bot ℚ).1 (e.ge (Submodule.mem_top (x := 1)))) ⟨0, n0⟩)
  have sf : lowering_eq_inv_smul_raising (F^[4] R) E := map_coordinate_eq_smul a2 (adjoin_le_iff.2 fun _ a => a.1) j ⟨0, (p.P j).operator_relations_of_anticommutation.2⟩ t (fun a m => m.1) fun a m l lE e =>
    subset_adjoin _ _ ⟨lE, (paired_splitting_comparison _ _ (contains_special_linear_iterate g s.1 3) ((Fintype.card_fin _).trans_le (sl.2.1.trans (up g R 0 3)))).2 _ l _
      (weighted_irreducibility_of_even_height g (sl.mono (up g R 0 2)) fun i => dependent_map (Rat.castHom ℂ) (m.2 i)) ((p.P j).mem _).1 e⟩
  choose P' hP using fun j => exists_finite_level_representatives D _ D.y₀ E _ _ _ (p.P j) _ E (sl.mono (up g R 0 4)) b.1 (centralizer_eq_self b) (t.mono (up g R 2 4)) sf
    fun a m i => basis_vector_is_eigenvector a2 m j i
  refine ⟨height_growth_bounds_mono_2 (up g R 0 5) s, sf.mono (up g R 4 5), { p with
    P := P'
    prime_power_move_estimate := fun j => ⟨full_of_reciprocal_scaling (p.prime_power_move_estimate j).1 (hP j).2.2, (p.prime_power_move_estimate j).2.1, (p.prime_power_move_estimate j).2.2.1, (hP j).2.1 ▸ (p.prime_power_move_estimate j).2.2.2⟩ },
    fun j => ?_, fun j => (hP j).1⟩
  show ∀ σ μ, finite_scale_index.Lie.complex_parameter_condition_1 (p.A j) ((P' j).μ σ) μ → ∃ σ', (P' j).μ σ' = μ
  rw [(hP j).2.1]
  exact al j
theorem complexity_select_option (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (h : domain_vector_condition F G) (paired_splitting_comparison : intermediate_field_continuity_condition_3 F) (exists_finite_level_representatives : mv_polynomial_relation_condition F) : scale_valuation_restriction_condition G := fun D R s sl => by
  have g := h.1
  have mul_106 : ∀ 𝔱, integral_matrix_polynomial_bound.ContainsSpecialLinear_1 D D.y₀ 𝔱 → root_coordinate_condition_1 (G R) D D.y₀ 𝔱 := let ⟨_, _, al⟩ := sl; fun 𝔱 b =>
    ⟨height_growth_bounds_mono_2 (h.valuation_le_aeval_pow R 0) s, b, (lie_subspace_eq_tangent_annihilator a2 al b).symm ▸ (invariant_lie_subalgebra_of_prime_relation g al s).mono (h.valuation_le_aeval_pow R 2), (height_growth_bounds_iff.1 s).2.mono (h.valuation_le_aeval_pow R 0)⟩
  have scaled_product_le_scaled_sq := fun E (p : FermionicVacuumRelations D E) al n0 => (pre (p := p) a2 g paired_splitting_comparison exists_finite_level_representatives s al n0).mono (h.valuation_le_aeval_pow R 5)
  refine ⟨(exi_138 a2 D sl).imp mul_106, mul_106, D.n.eq_zero_or_pos.elim (fun n0 => ?_) fun n0 => sl.imp fun E ⟨p, al⟩ => scaled_product_le_scaled_sq E p al n0, scaled_product_le_scaled_sq⟩
  have i : is_dependent_over_set (G R) Complex.I := K.P.dependent_of_quartic_eq_one (s.1.trans (h.valuation_le_aeval_pow R 0)) 1 (by omega) (by simp)
  exact ⟨adjoin ℚ {Complex.I}, height_growth_bounds_mono_2 (h.valuation_le_aeval_pow R 0) s, adjoin.mono ℚ _ _ (Set.singleton_subset_iff.2 ⟨mem_adjoin_simple_self ℚ _, i⟩),
    ⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      analytic_condition_adjoin_imaginary_unit (IsIntegral.of_pow two_pos (Complex.I_sq ▸ isIntegral_one.neg)),
      ⟨top_le_iff.1 fun x _ => (show x = 0 from funext fun i => (i.cast n0).elim0) ▸ Submodule.zero_mem _, fun j => j.elim0⟩,
      fun j => j.elim0⟩, fun j => j.elim0, fun j => j.elim0⟩

end PolynomialMethods.prime_finset_condition_6.IntegralPolynomialExtensions_1
