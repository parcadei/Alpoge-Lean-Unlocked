import P.ExistsFiniteFiberOffExceptionalSet_M37642

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M.IntegralPolynomials_1
open finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.ValuationLinearAlgebra Matrix MvPolynomial AckermannBounds_1
attribute [local irreducible] exists_uniform_valuation_bound_of_is_algebraic
variable {F : ℕ → ℕ} (g : GradedFractionGenerators F) {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {R : ℕ}
include g
theorem exists_finite_valuation_cover_2 (fl : intermediate_field_valuation_bound F) (ne : subst_hom_valuation_extension F) (h : integer_exponent_data m R) (o : m.theta_family_condition ⊤) : Ab (F (F (F R))) fun _ V => m.theta_family_condition V := fun p a b V c i => by
  classical
  have l : R ≤ F R := estimate_of_bounded_index g 0 R
  have evr_100 : 65536 ≤ F R := le_trans h.1 l
  have local_congruence_of_intertwining : ∀ c, aeval m.z (monomial c (1 : Alg_100)) = m.compare_compatible_matrix_images c := fun c => by rw [aeval_monomial, map_one, one_mul]; rfl
  obtain ⟨G, g1, g2⟩ : ∃ G : Finset (MvPolynomial m.κ Alg_100), G.card ≤ F (F R) ∧
      ∀ P, P ∈ G ↔ ZeroFreePolydisc (F R) P ∧ (aeval m.z P = 0 ∨ ∃ c ∈ m.χ, monomial c 1 = P) := by
    obtain ⟨f, n⟩ := estimate_le_of_index_le.finite_polynomial_value_bound (σ := m.κ) (estimate_le_of_index_le.finite_dependent_elements (K := Alg_100) (F R)) (F R)
    exact ⟨f.toFinset.filter _, (Finset.card_filter_le _ _).trans ((Set.ncard_eq_toFinset_card _ f).ge.trans (n.trans ((pow_le_span_bounded_monomials ((estimate_le_of_index_le.ncard_dependent_set_le _).trans
      (Nat.le_add_right _ 2)) ((pow_le_span_bounded_monomials (x := F R) (by omega) (h.2.1.trans (by omega))).trans ((le_iterate_bounded_step 2 _).trans (Nat.le_add_right _ 2)))).trans
        ((special_linear_small_rank (k := 4) evr_100).trans (estimate_of_bounded_index g 1 _))))), fun P => Finset.mem_filter.trans (and_congr_left' f.mem_toFinset)⟩
  obtain ⟨N, u, e⟩ := o i
  choose P q using fun c => m.generated_subring_le (S := (aeval m.z : _ →ₐ[Alg_100] T.R).range.toSubring) (fun c _ => Subalgebra.algebraMap_mem _ c)
    (fun i => ⟨X i, aeval_X _ i⟩) (u c).2
  replace q : ∀ c, aeval m.z (P c) = u c := q
  obtain ⟨x, hx⟩ := Ideal.mem_span_range_iff_exists_fun.1 (show X i ^ N ∈ Ideal.span (Set.range (Subtype.val : G → _)) by
    rw [← sub_add_cancel (X i ^ N) (∑ c ∈ m.χ, P c * monomial c 1)]
    refine add_mem (((ne T m R h).1.trans_le (Ideal.span_mono (t := .range (Subtype.val : G → _)) fun P k =>
      ⟨⟨P, (g2 P).2 ⟨k.1, .inl k.2⟩⟩, rfl⟩)) (RingHom.mem_ker.2 (by
      simp only [map_sub, map_pow, map_sum, map_mul, aeval_X, q, local_congruence_of_intertwining, e, sub_self]))) (sum_mem fun c k => Ideal.mul_mem_left _ _
        (Ideal.subset_span ⟨⟨_, (g2 _).2 ⟨⟨(totalDegree_monomial_le _ _).trans (((m.common_positive_degree.2 c k).trans_le h.2.2.1).trans l), fun d => ?_⟩,
          .inr ⟨c, k, rfl⟩⟩⟩, rfl⟩))
    rw [coeff_monomial]
    split_ifs
    exacts [by simpa using exists_int_eq_coordinate (K := Alg_100) (R := F R) (c := 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega), zero_is_dependent (by omega)])
  replace hx : ∀ j, ((of fun (_ : Unit) (j : G) => j.1) *ᵥ x) j = X i ^ N := fun _ => (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans hx
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := fl m.κ Unit G _ (of fun _ j => j.1) (evr_100.trans (estimate_of_bounded_index g 0 _)) (h.2.1.trans (l.trans (estimate_of_bounded_index g 0 _)))
    ((Fintype.card_coe G).trans_le g1) (fun _ j => closed_projective_embedding_mono ((g2 _).1 j.2).1 (estimate_of_bounded_index g 0 _)) p a b V c ⊤ le_top x fun j d => ⟨by
      rw [hx, X_pow_eq_monomial, coeff_monomial]; split_ifs; exacts [one_mem _, zero_mem _], trivial⟩
  have : m.z i ^ N ∈ Submodule.span (m.A V ⊤) (m.compare_compatible_matrix_images '' m.χ) := by
    rw [← aeval_X (R := Alg_100) m.z i, ← map_pow, ← hx (), ← mixed_anticommutator_eq_scaled_delta, mulVec, dotProduct, map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_mul, mul_comm]
    refine Submodule.smul_mem _ (⟨aeval m.z (y j), ?_⟩ : m.A V ⊤) (?_ : aeval m.z j.1 ∈ _)
    · rw [aeval_def, eval₂_eq]
      exact sum_mem fun d _ => mul_mem (m.derivation_variable_mem_supported (y2 j d).1) (m.mem_submonoid_of_conjugate_period_lattice V d)
    obtain k | ⟨c, k, k'⟩ := ((g2 _).1 j.2).2
    · rw [k]; exact zero_mem _
    · rw [← k', local_congruence_of_intertwining]; exact Submodule.subset_span ⟨c, k, rfl⟩
  exact ⟨N, ((Submodule.mem_span_image_finset_iff_exists_fun' _).1 this).imp fun _ => Eq.symm⟩
omit g in
theorem bounded_automorphy_swap {α β : Type} [WeightedAutomorphyFactor ℂ α] [WeightedAutomorphyFactor ℂ β] {S : β × α → Prop} (h : bounded_automorphy_condition R S) : bounded_automorphy_condition R fun w : α × β => S w.swap := fun _ a _ a' e =>
  have k : ∀ (a : α × β) (P : MvPolynomial (WeightedAutomorphyFactor.ι ℂ (β × α)) ℂ), PolynomialMethods.ev a (rename Sum.swap P) = PolynomialMethods.ev a.swap P := fun a P =>
    (eval_rename _ _ P).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
  h () a.swap () a'.swap fun P Q p q => by
    rw [← k a P, ← k a Q, ← k a' P, ← k a' Q]
    exact e _ _ (zero_free_polydisc_rename Sum.swap_leftInverse.injective p) (zero_free_polydisc_rename Sum.swap_leftInverse.injective q)
theorem integral_and_residue_independent (en : local_field_valuation_condition_2 F) (invariant_eq_prod_one_sub_sq : graded_vanishing_filtration_bound_1 F) (h : integer_exponent_data m R) {m' : T.PadicComplexRealization} (h' : integer_exponent_data m' R) {γ : T.G} {ξ : T.X} (j : GeneralPosition_1 ξ) (s : IndependentResidueFamily m R m' γ) :
    IndependentResidueFamily m' (F (F (F R))) m γ⁻¹ := fun i => by
  have l : R ≤ F R := estimate_of_bounded_index g 0 R
  have w := K.box_parametrization_principle.polynomial_methods_valuation_extension_principle (m'.κ → ℂ) (m.κ → ℂ) (F R) (le_trans h.1 l) (dimension_complex_pi.trans_le (h'.2.1.trans l)) (dimension_complex_pi.trans_le (h.2.1.trans l)) _
    (bounded_automorphy_swap (invariant_eq_prod_one_sub_sq T m R h _ _ h'.2.1 s)) () (smul_mixed_monomial_inl m' (γ • ξ)) (smul_mixed_monomial_inl m ξ) ⟨ξ, Prod.ext rfl (funext fun i => eval_inv_action γ ξ (m'.z i))⟩
  have group_action_of_lie_data := Set.Finite.pi' fun i => exi_113 m' (T.ρ γ (m.z i)) (γ • ξ)
  replace w := arithmetic_projector_data_mono (w.2 (group_action_of_lie_data.countable.mono (by
    rintro b ⟨x, e⟩ i
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    exact ⟨γ • x, (funext fun i => (eval_inv_action γ x (m'.z i)).symm).trans e, T.eval_smul_transform γ (m.z i) x⟩))).1 (estimate_of_bounded_index g 2 (F R))
  refine (en T m' _ (integer_exponent_data_mono h' (l.trans (estimate_of_bounded_index g 0 (F R)))) _).1 (γ • ξ) (fun _ _ e => (T.ρ γ⁻¹).injective (j (by rw [eval_inv_action, eval_inv_action]; exact e))) ?_
  rw [eval_inv_action, inv_smul_smul]
  exact fun _ => w (i, ())
theorem eventually_mem_span_over_subring (subgroup_image_eq_orbit : finite_scale_index.admissible_weight.local_coordinate_bound_of_large_subset) (r1 : parametrization_local_valuation_hypothesis F) (fl : intermediate_field_valuation_bound F) (ne : subst_hom_valuation_extension F) (en : local_field_valuation_condition_2 F) (invariant_eq_prod_one_sub_sq : graded_vanishing_filtration_bound_1 F) : M.local_coordinate_bound_of_large_subset (mem_succ_of_bounded_iteration F) := fun T m R h => by
  have x : ∀ j, j ≤ 99 → F^[j] R ≤ mem_succ_of_bounded_iteration F R := fun j h => projection_sum_smul_eq_self g j h
  refine ⟨fun m' γ h' s => ?_, fun x k p a b V c => witt_coordinate_lift_iff.2 ⟨fun i => ?_, ((m.homogeneous_system_of_integral_extension _).1 ⟨x, rfl⟩).1.imp fun _ => .imp_right fun u i w => ?_⟩,
    fun o => ab_mono (exists_finite_valuation_cover_2 g fl ne h o) (x 3 (by omega))⟩
  rotate_left
  · exact (ValuedPolynomial_2.valuation_of_dependent (z := smul_mixed_monomial_inl m x i) K.box_parametrization_principle.arithmetic_valuation_condition_holds a b c (k (i, ()))).trans_le (by split_ifs <;> simp)
  · exact (map_one _).trans_le ((ValuedPolynomial_2.valuation_of_dependent (z := smul_mixed_monomial_inl m x i) K.box_parametrization_principle.arithmetic_valuation_condition_holds a b c (k (i, ()))).trans (if_neg (u i w))).ge
  have l : R ≤ F R := estimate_of_bounded_index g 0 R
  have exists_square_decomposition_of_quartic : R ≤ F (F R) := l.trans (estimate_of_bounded_index g 0 (F R))
  have cubic_parameter_bound : F (F (F R)) ≤ mem_succ_of_bounded_iteration F R := x 3 (by omega)
  have deformed_anticommutator : F (F R) ≤ mem_succ_of_bounded_iteration F R := x 2 (by omega)
  have evr_100 : ContainsSpecialLinear_1 (F R) := le_trans h.1 l
  have c := dimension_complex_pi.trans_le (h.2.1.trans l)
  have c' := dimension_complex_pi.trans_le (h'.2.1.trans l)
  obtain ⟨-, ⟨ξ, j⟩, -⟩ := ne T m R h
  have definable_coordinate_bounds : ∀ x, ArithmeticProjectorData ℂ (F R) (smul_mixed_monomial_inl m x) (smul_mixed_monomial_inl m' (γ • x)) := fun x i => by
    have := ((en T m R h _).2 (s i.1)).1 x
    rw [eval_inv_action] at this
    exact this ()
  have s' := integral_and_residue_independent g en invariant_eq_prod_one_sub_sq h h' j s
  refine ⟨fun i => lowering_condition_mono (s' i) cubic_parameter_bound, fun f k => lowering_condition_mono ((en T m _ (integer_exponent_data_mono h exists_square_decomposition_of_quartic) _).1 ξ j ?_) cubic_parameter_bound, fun x k i => is_dependent_over_set_mono_1
    (K.box_parametrization_principle.weighted_vanishing_transfer.1 _ _ _ evr_100 c c' (smul_mixed_monomial_inl m x) (smul_mixed_monomial_inl m' (γ • x)) (fun i => is_dependent_over_set_mono_1 (k i) l) (definable_coordinate_bounds x) i) ((estimate_of_bounded_index g 1 (F R)).trans deformed_anticommutator),
    fun p a b V d => ⟨fun f => ⟨fun k => ?_, fun k => ?_⟩, fun x => ?_⟩⟩
  · rw [eval_inv_action]
    exact r1 _ _ _ evr_100 c c' _ _ _ (definable_coordinate_bounds ξ) (projector_data_prod_left (((en T m' R h' f).2 k).1 (γ • ξ)))
  · rw [← commute_or_bounded_common_multiple γ⁻¹ f, inv_inv]
    exact map_mem_generated_algebra (T.ρ γ⁻¹).toAlgHom (fun i => ab_mono ((en T m R h _).2 (s i)).2.1 (exists_square_decomposition_of_quartic.trans deformed_anticommutator) p a b V d) k
  · rw [← inv_inv γ]
    exact map_mem_generated_algebra (T.ρ γ⁻¹⁻¹).toAlgHom (fun i => ab_mono ((en T m' _ (integer_exponent_data_mono h' (exists_square_decomposition_of_quartic.trans (estimate_of_bounded_index g 0 (F (F R))))) _).2 (s' i)).2.1 cubic_parameter_bound p a b V d) k
  have e : ∀ V x, (m'.WittCoordinateLift V (γ • x) ↔ m.WittCoordinateLift V x) ↔ (projections_preserve_neg_eigenspace m'.χ V (fun i => T.ev x (T.ρ γ⁻¹ (m'.z i))) ↔ projections_preserve_neg_eigenspace m.χ V (smul_mixed_monomial_inl m x)) := fun V x => by
    simp only [eval_inv_action, witt_coordinate_lift_iff]; rfl
  exact (e V x).2 (ab_mono (transfer_invariant_valuation_predicate g invariant_eq_prod_one_sub_sq h _ h'.2.1 s (fun V w => projections_preserve_neg_eigenspace m'.χ V w.2 ↔ projections_preserve_neg_eigenspace m.χ V w.1) (fun _ _ _ _ k u =>
    (k.exists_denominator_dual_derivation_basis _ fun i => .inr (i, ())).symm.trans (u.trans (k.exists_denominator_dual_derivation_basis _ fun i => .inl (i, ())))) (ExtensionValuation_1.algebraic_adjoin_of_subset ((subgroup_image_eq_orbit T m m').1 γ)
      fun _ V k x => (e V x).1 (k.2 x))) deformed_anticommutator p a b V d x)
end PolynomialMethods.M.IntegralPolynomials_1
