import P.FgAdjoinAndIsTranscendenceBasis_M74477

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace differentiable_function_integral_estimate.rational_matrix_bound
open Matrix Complex SiegelGeometry is_admissible_matrix Filter Topology
open MvPolynomial (aeval)
open PolynomialMatrix_4 (ContainsSpecialLinear_1 exists_ring_maps_with_nilpotent_images)
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 InvolutionPreservingRepresentation tendsto_padic_of_pow_dvd_sub deriv_div_sub_of_eigenvectors valuation_bound_mapped_linear_sum)
open is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
open differentiable_function_integral_estimate.H (rational_coefficient_bound block_mem_lie_algebra_iff)

theorem has_bounded_polynomial_representation.add {ι : Type} {y : ℂ → ι → ℂ} {Y : ℕ} {h h' : ℂ → ℂ} (a : has_bounded_polynomial_representation y Y h) (b : has_bounded_polynomial_representation y Y h') :
    has_bounded_polynomial_representation y (Y + 1) fun s => h s + h' s :=
  let ⟨_, p, e⟩ := a; let ⟨_, q, e'⟩ := b
  ⟨_, ClosedProjectiveEmbedding.mono (ClosedProjectiveEmbedding.add p q) (Nat.le_succ _) (by rw [pow_succ, mul_two]), fun s => by rw [map_add, e, e']⟩

section
variable {g r M N : ℕ} {k : Equ_100} {X α : Type} [Fintype X] [Fintype α] {D : BoundedCoefficientFamily g r M k X α} {δ : D.field_absolute_value → k} {Δ : WittCoordinateLift (g + r)}

theorem BoundedCoefficientFamily.AffineRelationSystem.mapped_linear_sum_bound (ok : D.AffineRelationSystem N) (t : D.automorphy_factor_submodule δ Δ) (φ : D.Φ → k) (c : ConjugatePeriodLattice M D.T) (χ : X) : (D.gaussian_twist_jet δ φ c χ : ℂ) = φ (c, χ) -
    ∑ o, D.e χ o * (valuation_bound_mapped_linear_sum M (local_component_lifting D.T) (c.1 o) (nonpos_of_binary_coordinates D.T o) (nonpos_of_binary_coordinates Δ o) - valuation_bound_mapped_linear_sum M (local_component_lifting D.T) (D.c₀.1 none) 0 (nonpos_of_binary_coordinates Δ o)) := by
  refine congrArg ((φ (c, χ) : ℂ) - ·) ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun o _ => ?_))
  rw [map_mul, map_intCast, (ok.tendsto_diagonal_of_uniform _ _ (nonpos_of_binary_coordinates Δ o) (ok.affine_evaluation_ne_zero c o)).2, ← funext (ok.characteristic_locus_eq_local_eval t o), ← funext (ok.coordinate_inl_eq_ratio c o),
    ← ok.theta_cross_identity_of_coordinates, ← MvPolynomial.aeval_algebraMap_apply]
  rfl

theorem BoundedCoefficientFamily.AffineRelationSystem.automorphy_factor_mul_weight (ok : D.AffineRelationSystem N) (δ : D.field_absolute_value → k) (c : ConjugatePeriodLattice M D.T) (χ : X) :
    (D.x (c, .inr χ) : ℂ) * D.admissible_weight_valuation_bound_1 δ (c, χ) = δ (c, .inr χ) := mul_inv_cancel_left₀ (ok.conjugate_coordinate_ne_zero c χ) _

theorem BoundedCoefficientFamily.AffineRelationSystem.jacobian_power_relation_specialization (ok : D.AffineRelationSystem N) (t : D.automorphy_factor_submodule δ Δ) (h : ∀ j, (δ (D.c₀, j) : ℂ) = 0) : δ = 0 := by
  have z0 : ∀ o, nonpos_of_binary_coordinates D.T o + (0 : ℂ) • nonpos_of_binary_coordinates Δ o = nonpos_of_binary_coordinates D.T o := fun o => by rw [zero_smul, add_zero]
  have a : ∀ o b, deriv_div_sub_of_eigenvectors M (local_component_lifting D.T) (D.c₀.1 o) (nonpos_of_binary_coordinates D.T o) (nonpos_of_binary_coordinates Δ o) b = 0 := fun o b => ((t.2.2 D.c₀).1 (o, b)).symm.trans (h _)
  funext ⟨c, j⟩
  refine Subtype.ext (show (δ (c, j) : ℂ) = 0 from ?_)
  rcases j with ⟨o, b⟩ | χ
  · rw [(t.2.2 c).1, (ok.tendsto_diagonal_of_uniform _ _ (nonpos_of_binary_coordinates Δ o) (ok.affine_evaluation_ne_zero c o)).1]
    simp only [ok.A o, a, mul_zero, Finset.sum_const_zero]
  · have b := (mul_eq_zero.1 ((ok.automorphy_factor_mul_weight δ D.c₀ χ).trans (h _))).resolve_left (ok.conjugate_coordinate_ne_zero _ χ)
    rw [(t.2.2 _).2] at b
    rw [← ok.automorphy_factor_mul_weight, (t.2.2 c).2, Eq.trans (Finset.sum_congr rfl fun o _ => ?_) b, mul_zero]
    have := line_difference_eq_scaled_derivative (τ := local_component_lifting D.T) ok.mem.2 _ _ ((z0 o).symm ▸ ok.affine_evaluation_ne_zero D.c₀ o) ((z0 o).symm ▸ ok.affine_evaluation_ne_zero c o)
    rw [z0, a, mul_zero] at this
    rw [galois_double_theta_translate, galois_double_theta_translate, sub_eq_zero.1 this.symm]
end

theorem local_valuation_transfer_of_bounds (flow : absolute_value_extension_condition_21) : number_field_polynomial_height_condition_6 := by
  intro g r M k _ X α γ _ _ _ D N κ ok hκ Z Y δ Δ φ int_109 st t hκ' hφ
  have τ : local_component_lifting D.T ∈ exi_130 g := ok.mem.2
  have definable_vector_combination : 65536 ≤ N := ok.exi_138
  have h_mem_1919 := ok.frame_kernel_card_bound.2.2
  have hY : ∀ {a}, a ≤ 99 * N → a ≤ Y := fun l => (le_refinement_of_linear_bound ok.exi_138 l).trans (int_109.trans ((PolynomialMatrix_4.term_le_fibre_bound 4 Z).trans st.le))
  obtain ⟨S, s1, s2⟩ := real_parameter_condition_1 g r M k X α γ D N κ ok hκ δ Δ φ t (Set.subset_union_left.trans hκ')
    (mem_span_iff_zero_extension.2 (finite_submodule_antitone (int_109.trans (PolynomialMatrix_4.term_le_fibre_bound 4 Z)) (mem_span_iff_zero_extension.1 hφ)))
  have hΔ : Δ.IsSymm ∧ local_component_lifting Δ = 0 := ⟨t.1, t.2.1⟩
  have z0 : ∀ o, nonpos_of_binary_coordinates D.T o + (0 : ℂ) • nonpos_of_binary_coordinates Δ o = nonpos_of_binary_coordinates D.T o := fun o => by rw [zero_smul, add_zero]
  have n0 : ∀ o, tendsto_padic_of_pow_dvd_sub M (local_component_lifting D.T) (D.c₀.1 o) (nonpos_of_binary_coordinates D.T o + (0 : ℂ) • nonpos_of_binary_coordinates Δ o) ≠ 0 := fun o => (z0 o).symm ▸ ok.affine_evaluation_ne_zero D.c₀ o
  have ci := orbit_adjoin_eq_top D.c₀.1 D.e ok.mem hΔ s1
  let y : ℂ → α ⊕ differential_function_condition g r M X → ℂ := fun s => Sum.elim (block_mem_lie_algebra_iff D.a) (commuting_span_involution_bound D.c₀.1 D.e D.T Δ S s)
  have pair_eq_code_of_equality : ∀ χ, ∑ o, D.e χ o * galois_double_theta_translate M D.T Δ (D.c₀.1 o) o (eventually_bounded_family_relation_of_mem_adjoin S o) 0 = D.admissible_weight_valuation_bound_1 δ (D.c₀, χ) := fun χ => by
    simp only [(t.2.2 _).2, galois_double_theta_translate, mul_zero, zero_mul]
  have has_deriv_at_linear_exp_action : ∀ j, y 0 (.inr (exists_uniform_adjoint_residual_bound j)) = D.x (D.c₀, j) ∧ HasDerivAt (y · (.inr (exists_uniform_adjoint_residual_bound j))) (δ (D.c₀, j)) 0 := fun j => by
    have a : adjoin_image_eq_top_of_base_change D.c₀.1 D.e (analytic_at_orbit_coordinates D.T Δ S 0) j = D.x (D.c₀, j) := by rw [orbit_coordinates_zero, ok.x]
    refine ⟨(congrFun (ci 0) j).trans a, ?_⟩
    rcases j with ⟨o, b⟩ | χ
    · exact (has_deriv_at_theta_ratio τ _ _ (n0 o) b).congr_deriv (by rw [z0]; exact ((t.2.2 _).1 (o, b)).symm)
    · exact (galois_theta_translate_expansion _ _ ok.mem hΔ s1 n0 χ).congr_deriv (by rw [a, pair_eq_code_of_equality, ok.automorphy_factor_mul_weight])
  have polynomial_representation_bound_1 := congrFun (ok.theta_cross_identity_of_coordinates 0 0)
  have algebraic_relation_of_cofinite_specializations : ∀ {j} {a : k}, a ∈ Set.range κ → (∀ s, y s j = a) → ∃ i, y 0 j = Sum.elim κ (Sum.elim D.x (D.admissible_weight_valuation_bound_1 δ)) i ∧
      HasDerivAt (y · j) (Sum.elim (0 : γ → k) (Sum.elim δ φ) i : k) 0 := fun ⟨i, e⟩ h =>
    ⟨.inl i, (h 0).trans (congrArg Subtype.val e).symm, by rw [funext h]; exact hasDerivAt_const _ _⟩
  have E : ∀ j, ∃ i, y 0 j = Sum.elim κ (Sum.elim D.x (D.admissible_weight_valuation_bound_1 δ)) i ∧
      HasDerivAt (y · j) (Sum.elim (0 : γ → k) (Sum.elim δ φ) i : k) 0 := by
    rintro (a | ⟨o, b, _ | ⟨i, c⟩⟩ | χ | χ | χ)
    · exact algebraic_relation_of_cofinite_specializations (hκ ⟨.inl a, rfl⟩) fun _ => rfl
    · exact algebraic_relation_of_cofinite_specializations (hκ ⟨.inr none, rfl⟩) fun _ => (polynomial_representation_bound_1 none).symm
    · fin_cases i
      · exact algebraic_relation_of_cofinite_specializations (hκ ⟨.inr (some (0, c)), rfl⟩) fun _ => (polynomial_representation_bound_1 (some (0, c))).symm
      · exact algebraic_relation_of_cofinite_specializations (hκ ⟨.inr (some (1, c)), rfl⟩) fun _ => (polynomial_representation_bound_1 (some (1, c))).symm
      · cases b
        · exact algebraic_relation_of_cofinite_specializations (hκ ⟨.inr (some (2, c)), rfl⟩) fun _ => rfl
        · exact algebraic_relation_of_cofinite_specializations (hκ' (.inl ⟨(o, c), rfl⟩)) fun _ => (ok.characteristic_locus_eq_local_eval t o c).symm
      · exact ⟨.inr (.inl (D.c₀, .inl (o, c))), has_deriv_at_linear_exp_action (.inl (o, c))⟩
    · exact ⟨.inr (.inl (D.c₀, .inr χ)), has_deriv_at_linear_exp_action (.inr χ)⟩
    · refine ⟨.inr (.inr (D.c₀, χ)), pair_eq_code_of_equality χ, (HasDerivAt.fun_sum fun o _ => (binary_coordinate_shear ok.mem (n0 o) _).const_mul _).congr_deriv ?_⟩
      have a := (ok.mapped_linear_sum_bound t φ D.c₀ χ).symm.trans (s2 _ χ)
      simp only [z0, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Sum.elim_inr] at a ⊢
      linear_combination -a
    · exact algebraic_relation_of_cofinite_specializations (hκ' (.inr ⟨χ, rfl⟩)) fun _ => (s2 _ χ).symm
  have p2 : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero _ two_ne_zero
  have V : ∀ j, has_bounded_polynomial_representation y 1 (y · j) := fun j => has_bounded_polynomial_representation.exists_complex_lattice_realization ⟨j, fun _ => rfl⟩
  have F : ∀ j, ∃ h, has_bounded_polynomial_representation y Y h ∧ ∀ s, (∀ o, tendsto_padic_of_pow_dvd_sub M (local_component_lifting D.T) (D.c₀.1 o) (nonpos_of_binary_coordinates D.T o + s • nonpos_of_binary_coordinates Δ o) ≠ 0) →
      HasDerivAt (y · j) ((2 ^ N)⁻¹ * h s) s := by
    have c0 : ∀ a : ℂ, ∃ h, has_bounded_polynomial_representation y Y h ∧ ∀ s, (∀ o, tendsto_padic_of_pow_dvd_sub M (local_component_lifting D.T) (D.c₀.1 o) (nonpos_of_binary_coordinates D.T o + s • nonpos_of_binary_coordinates Δ o) ≠ 0) →
        HasDerivAt (fun _ => a) ((2 ^ N)⁻¹ * h s) s := fun a =>
      ⟨_, has_bounded_polynomial_representation.is_integral_of_jet_coordinates (n := 0) (Nat.zero_le _), fun s _ => (hasDerivAt_const s a).congr_deriv (by simp)⟩
    rintro (a | ⟨o, b, _ | ⟨i, c⟩⟩ | χ | χ | χ)
    · exact c0 _
    · exact c0 _
    · fin_cases i
      iterate 3 exact c0 _
      obtain ⟨h, a1, a2⟩ := ok.exists_glued_residue_data t (y := y) (by
          rintro (a | _ | ⟨i, c⟩)
          · exact ⟨.inl a, fun _ => rfl⟩
          · exact ⟨.inr (.inl (none, false, none)), fun _ => (polynomial_representation_bound_1 none).symm⟩
          · fin_cases i
            exacts [⟨.inr (.inl (none, false, some (0, c))), fun _ => (polynomial_representation_bound_1 (some (0, c))).symm⟩,
              ⟨.inr (.inl (none, false, some (1, c))), fun _ => (polynomial_representation_bound_1 (some (1, c))).symm⟩,
              ⟨.inr (.inl (none, false, some (2, c))), fun _ => rfl⟩, ⟨.inr (.inl (none, false, some (2, c))), fun _ => rfl⟩])
        (fun p => ⟨.inr (.inl (p.1, true, some (2, p.2))), fun _ => (ok.characteristic_locus_eq_local_eval t p.1 p.2).symm⟩) o (D.c₀.1 o) c
        (z := fun s => nonpos_of_binary_coordinates D.T o + s • nonpos_of_binary_coordinates Δ o) fun e => ⟨.inr (.inl (o, false, some (3, e))), fun _ => rfl⟩
      exact ⟨h, a1.mono (hY (by omega)), fun s hs => (has_deriv_at_theta_ratio τ _ _ (hs o) c).congr_deriv (by
        rw [a2 s (hs o), inv_mul_cancel_left₀ p2])⟩
    · exact ⟨_, ((has_bounded_polynomial_representation.exists_rescaled_parameter_bounds (Y := N)).mul ((V (.inr (.inr (.inl χ)))).mul (V (.inr (.inr (.inr (.inl χ))))))).mono (hY (by omega)),
        fun s hs => (galois_theta_translate_expansion _ _ ok.mem hΔ s1 hs χ).congr_deriv (inv_mul_cancel_left₀ p2 _).symm⟩
    · refine ⟨_, (((has_bounded_polynomial_representation.pol_100 Finset.univ fun o => (has_bounded_polynomial_representation.is_integral_of_jet_coordinates ((ok.e χ).2 o)).mul (has_bounded_polynomial_representation.sq_le_sum_norm_pow_sq (y := y)
        (w := fun s j => y s (.inr (.inl (o, true, j)))) (fun i => ⟨_, fun _ => rfl⟩) (ok.sq (D.c₀.1 o)).1)).mono
          (show _ ≤ 9 * N by rw [Finset.card_univ]; omega)).add
        (((has_bounded_polynomial_representation.exists_rescaled_parameter_bounds (Y := N)).mul (V (.inr (.inr (.inr (.inr χ)))))).mono (by omega))).mono (hY (by omega)),
        fun s hs => (has_deriv_at_deformation _ _ ok.mem hΔ s1 ok.tendsto_diagonal_of_uniform hs (.inr (.inr (.inl χ)))).congr_deriv ?_⟩
      simp only [mul_left_comm _ ((2 : ℂ) ^ N), ← Finset.mul_sum, ← mul_add]
      rw [mul_inv_cancel_left₀ p2]
      refine (map_add _ _ _).trans ?_
      rw [MvPolynomial.aeval_X, map_sum]
      simp only [map_mul, map_intCast, MvPolynomial.aeval_rename]
      rfl
    · exact c0 _
  choose e e1 e2 using E
  choose h h1 h2 using F
  choose P p1 projection_eq_of_bracket_eq_zero using h1
  have frame_residual : y 0 = algebraMap k ℂ ∘ (Sum.elim κ (Sum.elim D.x (D.admissible_weight_valuation_bound_1 δ)) ∘ e) := funext e1
  have ev : ∀ f, algebraMap k ℂ (aeval (Sum.elim κ (Sum.elim D.x (D.admissible_weight_valuation_bound_1 δ)) ∘ e) f) = aeval (y 0) f := fun f =>
    frame_residual ▸ (map_monic_division (v := 0) (algebraMap k ℂ) f).1
  have K := flow _ k Z Y _ P (2 ^ N)⁻¹ (st.comp e ((Nat.le_add_left _ _).trans (ok.card.trans ((PolynomialMatrix_4.term_le_fibre_bound 9 N).trans int_109)))) p1
    (Set.mem_of_eq_of_mem (funext fun j => (algebraMap k ℂ).injective (by
      rw [ev, projection_eq_of_bracket_eq_zero, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_ofNat]
      exact (mul_inv_cancel_left₀ p2 _).symm.trans (congrArg _ ((h2 j 0 n0).unique (e2 j)))))
      (Submodule.smul_mem _ ((2 : k) ^ N) (mem_coordinate_space_comp (mem_span_iff_zero_extension.1 hφ) e))) y frame_residual
    ((eventually_all.2 fun o => eventually_ne_of_injective_fderiv τ _ (nonpos_of_binary_coordinates Δ o) (ok.affine_evaluation_ne_zero D.c₀ o)).mono fun s hs => hasDerivAt_pi.2 fun j => by
      simp only [projection_eq_of_bracket_eq_zero]; exact h2 j s hs)
  have weighted_product_pos_and_bound : ∀ s f, aeval (y s) (MvPolynomial.rename (Sum.map id exists_uniform_adjoint_residual_bound) f) =
      aeval (R := ℤ) (Sum.elim (block_mem_lie_algebra_iff D.a) (adjoin_image_eq_top_of_base_change D.c₀.1 D.e (analytic_at_orbit_coordinates D.T Δ S s))) f := fun s f => by
    rw [MvPolynomial.aeval_rename, ← ci]
    exact congrArg (aeval · f) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  have Q := ok.par Δ S t.1 t.2.1 s1 fun f sf pair_eq_code_of_equality => by
    simp only [← weighted_product_pos_and_bound]
    exact K _ (WeightedIrreducibilityBounds.mono (zero_free_polydisc_rename sf _) (hY (by omega))) ((map_eq_zero _).1 ((ev _).trans (by rw [weighted_product_pos_and_bound, orbit_coordinates_zero, pair_eq_code_of_equality])))
  exact ok.jacobian_power_relation_specialization t fun j => (has_deriv_at_linear_exp_action j).2.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq
    ((Q j).mono fun s hs => (congrFun (ci s) j).trans hs))

end differentiable_function_integral_estimate.rational_matrix_bound
