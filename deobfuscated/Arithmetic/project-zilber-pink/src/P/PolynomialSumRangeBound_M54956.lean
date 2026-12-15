import P.AuxiliaryPolynomialBounds_M96979
import P.OneMatrixAction_M12715
import P.TrdegOfIndependentCoordinatePolynomial_M99357
import P.PadicComplexValuation_M58583

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.E
open Matrix Complex MvPolynomial finite_scale_index.IsHypersurfacePresentation Filter Topology
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial finite_place_sum ClosedProjectiveEmbedding ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1)
open SiegelGeometry.weighted_degree_sequence_condition (Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings bounded_weighted_family_estimate rename_option_variables complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition IsFractionFieldImage exists_residue_specialization exi_101 reindex_fin_succ_apply)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {m n m₀ l Y Y' : ℕ} {ζ : ℂ} {I : PairedCoordinateIndices C m} {x : complex_coordinate_condition D.n ℝ} {c₀ : Fin (C.r 3)} {g : TranslatedThresholdFamily}
  {Λ : iterated_ratio_closure C ζ m₀ l Y'} {R : IntegralFieldRealization D g}

theorem polynomial_sum_range_bound (C : D.LevelIndexedCoordinateFamily) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1
theorem arithmetic_action_mem_of_mem (γ : D.norm_kronecker_eq_mul 3) (h : x ∈ D.X) : arithmeticAction_1 γ.1 x ∈ D.X := local_approximation_bound.aeval_mem_valuation_subring_2 (((L.canonical_heights D 3).1 _).1 γ.2).1 h
theorem theta_ratio_invariant (γ : D.norm_kronecker_eq_mul 3) (h : x ∈ D.X) (h0 : C.θ 3 x c₀ ≠ 0) :
    C.θ 3 (arithmeticAction_1 γ.1 x) c₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators (C.θ 3) c₀ (arithmeticAction_1 γ.1 x) = exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x := by
  obtain ⟨s, s0, e⟩ := ((polynomial_sum_range_bound C).sep x h _ (arithmetic_action_mem_of_mem γ h)).2 ⟨γ, γ.2, rfl⟩
  exact ⟨e ▸ mul_ne_zero s0 h0, funext fun c => by rw [exists_intermediate_field_with_indep_generators, e]; exact mul_div_mul_left _ _ s0⟩
theorem div_eq_of_sub_lt_inv_sq {y : complex_coordinate_condition D.n ℝ} (h : x ∈ D.X) (h' : y ∈ D.X) (h0 : C.θ 3 x c₀ ≠ 0) (h1 : C.θ 3 y c₀ ≠ 0)
    (e : exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x = exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y) : ∃ γ : D.norm_kronecker_eq_mul 3, y = arithmeticAction_1 γ.1 x :=
  let ⟨γ, a, b⟩ := ((polynomial_sum_range_bound C).sep x h y h').1 ⟨_, div_ne_zero h1 h0, funext fun c =>
    ((div_eq_iff h1).1 (congrFun e c).symm).trans (by rw [exists_intermediate_field_with_indep_generators, Pi.smul_apply, smul_eq_mul]; ring)⟩
  ⟨⟨γ, a⟩, b⟩
theorem lattice_action_inverse_transform (γ : D.norm_kronecker_eq_mul 3) (h : x ∈ D.X) (h0 : C.θ 3 x c₀ ≠ 0) : Λ.U c₀ (arithmeticAction_1 γ.1 x) = Λ.exists_ring_maps_with_nilpotent_images (Λ.ι γ)⁻¹ (Λ.U c₀ x) :=
  funext fun a => (div_eq_div_iff (pow_ne_zero _ (theta_ratio_invariant γ h h0).1) (pow_ne_zero _ h0)).2 (by
    simpa using Λ.eventually_analytic_orbit_relation γ x h a.1 ((Λ.ι γ)⁻¹.1 a.2) c₀)

theorem height_data_reindex {E F : Type} [Field E] [Field F] (ι : E →+* F) (O : ValuationSubring F) :
    (∀ z, (O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1) ∧ ∀ U : Bool → Λ.A → E,
      (∀ g, Bou_100 Λ U (O.comap ι) g ↔ Bou_100 Λ (fun j => ι ∘ U j) O g) ∧
      ∀ v v' (ξ : Fin m → E) t, int_102 Λ v v' ξ U (O.comap ι) t ↔ int_102 Λ v v' (ι ∘ ξ) (fun j => ι ∘ U j) O t := by
  have shifted_commutator_sandwich_eq_zero : ∀ z, (O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1 := fun z => (Valuation.isEquiv_of_val_le_one
    (v' := O.valuation.comap ι) fun x => ((O.comap ι).valuation_le_one_iff x).trans
      (O.valuation_le_one_iff (ι x)).symm).lt_one_iff_lt_one
  have mul_106 : ∀ (U : Bool → Λ.A → E) g, Bou_100 Λ U (O.comap ι) g ↔ Bou_100 Λ (fun j => ι ∘ U j) O g := fun U g =>
    forall_congr' fun a => (shifted_commutator_sandwich_eq_zero _).trans (by rw [map_sub]; rfl)
  refine ⟨shifted_commutator_sandwich_eq_zero, fun U => ⟨mul_106 U, fun v v' ξ t => ?_⟩⟩
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ (W : Λ.A → E) (P : MvPolynomial _ ℤ), aeval (Sum.elim (ι ∘ ξ) (ι ∘ W)) P = ι (aeval (Sum.elim ξ W) P) :=
    fun W P => by rw [← Sum.comp_elim]; exact (comp_aeval_apply _ ι.toIntAlgHom P).symm
  cases t
  · refine forall_congr' fun g => imp_congr_left (forall₂_congr fun P Q => ?_)
    rw [show Λ.exists_ring_maps_with_nilpotent_images g (ι ∘ U false) = ι ∘ Λ.exists_ring_maps_with_nilpotent_images g (U false) from rfl]
    simp only [ad_mul_vec_eq_inclusion_mul_ad_mul_projection, shifted_commutator_sandwich_eq_zero, ← map_div₀, ← map_sub, map_eq_zero, ValuationSubring.mem_comap]
  exact exists_congr fun g => and_congr_left' (mul_106 U g)

variable {L : Type} [Field L] [CharZero L] {T : Fin (n + 1) → L} {ξ : Fin m → L} {J : MvPolynomial (Fin (n + 1)) ℤ}
  {S : Set (cross_ratios_in_subfield g n m)} {Γ : Subgroup (GermExpressionBound g)} (h : AuxiliaryPolynomialBounds I ζ T ξ Y J R S Γ) {p : cross_ratios_in_subfield g n m}
include h
theorem auxiliary_polynomial_bounds_mono {Z : ℕ} (l : Y ≤ Z) : AuxiliaryPolynomialBounds I ζ T ξ Z J R S Γ :=
  have e : (Y : ℝ) ≤ Z := Nat.cast_le.2 l
  { h with
    nd := ⟨h.nd.1, ⟨h.nd.2.1.1.trans e, h.nd.2.1.2.trans (Real.exp_le_exp.2 e)⟩, h.nd.2.2.trans l⟩
    local_orbit_comparison := ⟨h.local_orbit_comparison.1, h.local_orbit_comparison.2.1, fun w => (h.local_orbit_comparison.2.2.1 w).imp fun _ => And.imp_left (·.trans e), h.local_orbit_comparison.2.2.2⟩ }
theorem snd_fst_mem_domain (a : p ∈ S) : p.2.1 ∈ g.X := (h.local_orbit_comparison.1.mem p a).2 1 Γ.one_mem
theorem valuation_refinement_equivariant (a : p ∈ S) (γ : GermExpressionBound g) (j : Bool) :
    Λ.U I.c₀ (R.pt j (act_on_analytic_coordinates γ p.2.1)) = Λ.exists_ring_maps_with_nilpotent_images (Λ.ι (R.ρ j γ))⁻¹ (Λ.U I.c₀ (R.pt j p.2.1)) := by
  rw [(R.mem j _ (snd_fst_mem_domain h a)).2]
  exact lattice_action_inverse_transform _ ((h.homogeneous_system_of_integral_extension p a).1.2 j).1 ((h.homogeneous_system_of_integral_extension p a).1.2 j).2.1

end finite_scale_index.H.E
