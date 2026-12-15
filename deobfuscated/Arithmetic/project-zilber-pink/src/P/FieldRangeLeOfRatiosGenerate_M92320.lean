import P.StageBoundMono_M44305
import P.PowMulMemOfSpanMulLe_M31999
import P.IntegralOfWeightedCoordinates_M59506

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.P
open SiegelGeometry is_admissible_matrix MvPolynomial differentiable_function_integral_estimate differentiable_function_integral_estimate.P ArithmeticMatrix ArithmeticMatrix.IndexedLocus
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E Le)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 ht definable_coordinate_bounds integral_differential_tensor_lattice)
open PolynomialMethods (GradedFractionGenerators mem_succ_of_bounded_iteration derivation_finset_prod is_dependent_over_set)
attribute [local irreducible] PolynomialMatrix_4.E
variable {R : ℕ}

structure LocalMatrixApproximation (R : ℕ) where
  (S S' : IndexedLocus)
  CanonicalAnticommutationRelations : S.Bou_100 S'
  p : S.A
  q : S'.A
  (m m' : ℕ)
  𝒢 : Set (MvPolynomial (Fin m ⊕ S.κ) ℤ)
  a : Fin m' → ℂ
  e₁ : Fin m → Fin m'
  e₃ : Fin m'
  i : S.κ
  i' : S'.κ
  G : ValuationGrowthHypotheses
  k : AdmissibleMatrixHypotheses
  pos : 1 ≤ R
  pr : IntegralFieldRealization CanonicalAnticommutationRelations (a e₃) R
  h𝒢 : FiniteMatrixPresentation R 𝒢
  exists_coordinate_slice_degree_lt_three : CanonicalAnticommutationRelations.R p q
  full : S'.sd q + CanonicalAnticommutationRelations.lam ≤ S.sd p
  alg : ∀ i, a i ∈ F.Alg_100
  mem : p ∈ EquivariantFiltrationFamily S.X S.θ 𝒢 (a ∘ e₁)
  off_diagonal_entry_eq_zero : ¬ F.theta_locus_at S.X S.θ S.sp (EquivariantFiltrationFamily S.X S.θ 𝒢 (a ∘ e₁)) p
  ne : S.θ p i ≠ 0 ∧ S'.θ q i' ≠ 0

namespace LocalMatrixApproximation
variable (s : LocalMatrixApproximation R)
def y : s.S.κ → ℂ := F.exists_intermediate_field_with_indep_generators s.S.θ s.i s.p
def y' : s.S'.κ → ℂ := F.exists_intermediate_field_with_indep_generators s.S'.θ s.i' s.q

theorem exists_quartic_duplication_matrix {T T'} (h : s.CanonicalAnticommutationRelations.R T T') (v : T ∈ EquivariantFiltrationFamily s.S.X s.S.θ s.𝒢 (s.a ∘ s.e₁)) (lo : s.p ∈ s.S.exists_equivariant_coordinate_algebra F.Alg_100 T)
    (sd : s.S'.sd T' ≤ s.S'.sd s.q + s.S'.total_degree_aeval_le_sq T') : s.S.total_degree_aeval_le_sq T = 0 ∧ s.S'.total_degree_aeval_le_sq T' = 0 := by
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul, -⟩ := s.CanonicalAnticommutationRelations.mem _ _ h
  have r1 : s.S'.total_degree_aeval_le_sq T' ≤ s.S.total_degree_aeval_le_sq T := rank_le_of_algebraic_relation s.k.hRK (s.S.model.ne _ a1) (s.S'.model.ne _ a2) a3
  have e : s.S.mollify_support_and_fderiv (s.S.exists_equivariant_coordinate_algebra F.Alg_100 T) = s.S.total_degree_aeval_le_sq T := coordinate_derivative_eq_minor s.G s.k a1
  suffices z : s.S.total_degree_aeval_le_sq T = 0 from ⟨z, by omega⟩
  by_contra z
  refine s.off_diagonal_entry_eq_zero ⟨_, matrix_domain_of_algebraically_closed s.G a1, lo, point_closure_subset_closed ((filtration_family_bound _ s.S.θ s.h𝒢 le_rfl (a := s.a ∘ s.e₁) fun i => s.alg _).ofl_100 subset_rfl) v,
    e.ge.trans' (Nat.one_le_iff_ne_zero.2 z), fun τ hτ => (dimension_bounds_of_specialization s.G s.k a1 hτ).1.trans ?_⟩
  have := s.full
  show _ ≤ s.S.sd s.p + s.S.mollify_support_and_fderiv (s.S.exists_equivariant_coordinate_algebra F.Alg_100 T)
  omega

theorem gen {σ : Type} [Fintype σ] {S : σ → ℂ} {I : Ideal (MvPolynomial σ ℂ)} (hI : eval_valuation_subring_compatibility R S I) (ia : Fin s.m' → σ) (h_loc_19286 : s.S.κ → σ)
    (h_arg_5471 : s.S'.κ → σ) (ha : S ∘ ia = s.a) (hy : S ∘ h_loc_19286 = s.y) (hy' : S ∘ h_arg_5471 = s.y') (algebraic_relation_of_cofinite_specializations : ∀ i, X (ia i) - C (s.a i) ∈ I) :
    ∃ (ξ : σ → ℂ) (T : _) (T' : _), (∀ P ∈ I, eval ξ P = 0) ∧ (∀ P, Over F.Alg_100 P → eval ξ P = 0 → P ∈ I) ∧ s.CanonicalAnticommutationRelations.R T T' ∧
      T ∈ EquivariantFiltrationFamily s.S.X s.S.θ s.𝒢 (s.a ∘ s.e₁) ∧ s.p ∈ s.S.exists_equivariant_coordinate_algebra F.Alg_100 T ∧ HomogeneousEliminationData (s.S.θ T) (ξ ∘ h_loc_19286) ∧ HomogeneousEliminationData (s.S'.θ T') (ξ ∘ h_arg_5471) ∧
      ξ (h_loc_19286 s.i) = 1 ∧ ξ (h_arg_5471 s.i') = 1 := by
  obtain ⟨ξ, z, adjoin_image_eq_top_of_base_change⟩ := s.G.f.siegel_polynomial_condition_3 σ I F.Alg_100 hI.1 countable_set_of_algebraic_numbers
  replace z : ∀ P ∈ I, eval ξ P = 0 := fun P h => (mem_zeroLocus_iff.1 z P h :)
  have rel : ∀ f : MvPolynomial σ ℤ, scalar_extension_condition_1.ClosedProjectiveEmbedding f R (2 ^ R) → aeval S f = 0 → aeval ξ f = 0 := fun f a b =>
    (eval_map_int_eq_aeval ξ f).symm.trans (z _ (hI.2.2 f a b))
  have ne : ∀ i, S i ≠ 0 → ξ i ≠ 0 := fun i h k =>
    h ((eval_X i).symm.trans (hI.2.1 _ (adjoin_image_eq_top_of_base_change _ (variable_over_subfield _ i) ((eval_X i).trans k))))
  have complex_linear_part_basis : ξ ∘ ia = s.a := funext fun i => by simpa [sub_eq_zero] using z _ (algebraic_relation_of_cofinite_specializations i)
  have definable_exists_finite_coefficient_data : HomogeneousEliminationData (s.S.θ s.p) (S ∘ h_loc_19286) := by rw [hy]; exact projective_ratio_map s.ne.1
  have ev : ∀ (t : σ → ℂ) (f : MvPolynomial (Unit ⊕ s.S.κ ⊕ s.S'.κ) ℤ), aeval t (rename (Sum.elim (fun _ => ia s.e₃) (Sum.elim h_loc_19286 h_arg_5471)) f) =
      aeval (Sum.elim (fun _ => (t ∘ ia) s.e₃) (Sum.elim (t ∘ h_loc_19286) (t ∘ h_arg_5471))) f := fun t f => by
    rw [aeval_rename, Sum.comp_elim, Sum.comp_elim]; rfl
  obtain ⟨T, T', r, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := s.pr _ _ (S ∘ h_loc_19286) (S ∘ h_arg_5471) (ξ ∘ h_loc_19286) (ξ ∘ h_arg_5471) s.exists_coordinate_slice_degree_lt_three definable_exists_finite_coefficient_data (by rw [hy']; exact projective_ratio_map s.ne.2)
    (fun f a b => by rw [← complex_linear_part_basis, ← ev]; exact rel _ (zero_free_polydisc_rename_2 a _) (by rwa [ev, ha])) (fun _ => ne _) fun _ => ne _
  have one : ∀ j, S j = 1 → 1 ≤ R → ξ j = 1 := fun j e l => by
    simpa [sub_eq_zero] using rel (X j - monomial 0 1) (((scalar_extension_condition_1.ClosedProjectiveEmbedding.X j).fg_adjoin_and_is_transcendence_basis ((zero_free_polydisc_monomial_1 0).mono (by simp) le_rfl)).mono l (by
      have := le_self_pow₀ (one_le_two (α := ℝ)) (show R ≠ 0 by omega)
      linarith)) (by simp [e])
  refine ⟨ξ, T, T', z, adjoin_image_eq_top_of_base_change, r, ⟨(s.CanonicalAnticommutationRelations.mem _ _ r).1, fun P hP => ?_⟩, ⟨s.mem.1, ?_⟩, bracket_quadratic_form_le, definable_formula_exists_arrays,
    one _ ((congrFun hy _).trans (div_self s.ne.1)) s.pos, one _ ((congrFun hy' _).trans (div_self s.ne.2)) s.pos⟩
  · obtain ⟨zero_free_polydisc_iff_ring_bifiltration, k, hk⟩ := s.h𝒢 P hP
    have ev : ∀ t : σ → ℂ, aeval t (rename (Sum.elim (ia ∘ s.e₁) h_loc_19286) P) =
        aeval (Sum.elim ((t ∘ ia) ∘ s.e₁) (t ∘ h_loc_19286)) P := fun t => by
      rw [aeval_rename, Sum.comp_elim]
      rfl
    rw [← weighted_homogeneous_eval_proportional _ hk bracket_quadratic_form_le, ← complex_linear_part_basis, ← ev]
    refine rel _ (zero_free_polydisc_rename_2 zero_free_polydisc_iff_ring_bifiltration _) ?_
    rw [ev, ha, weighted_homogeneous_eval_proportional _ hk definable_exists_finite_coefficient_data]
    exact s.mem.2 P hP
  · rintro _ ⟨k, P, hk, o, rfl⟩ h
    have := hI.2.1 _ (adjoin_image_eq_top_of_base_change _ (polynomial_over_rename o h_loc_19286) (by rw [eval_rename, homogeneous_eval_zero_iff hk bracket_quadratic_form_le]; exact h))
    rwa [eval_rename, homogeneous_eval_zero_iff hk definable_exists_finite_coefficient_data] at this

theorem rational_matrix_bound_of_similitude {κ : Type} {x y : κ → ℂ} (h : HomogeneousEliminationData x y) {i : κ} (e : y i = 1) (k : ∀ c j, x j / x c ∈ F.Alg_100) (j : κ) : y j ∈ F.Alg_100 := by
  have := congrFun (coordinate_estimate_eq h) (j, i)
  rw [← div_one (y j), ← e]
  exact this.symm.subst (motive := (· ∈ F.Alg_100)) (k i j)

theorem right_coordinate_mem_ideal {I} (hI : eval_valuation_subring_compatibility R (Sum.elim (Sum.elim s.a s.y') s.y) I) (algebraic_relation_of_cofinite_specializations : ∀ i, X (.inl i) - C (Sum.elim s.a s.y' i) ∈ I) (j : s.S.κ) :
    X (.inr j) - C (s.y j) ∈ I := by
  obtain ⟨ξ, T, T', z, adjoin_image_eq_top_of_base_change, a1, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, iterate_ack_six_le_ack_eight, o, -⟩ := s.gen hI (fun i => .inl (.inl i)) .inr (fun i => .inl (.inr i))
    rfl rfl rfl fun i => algebraic_relation_of_cofinite_specializations (.inl i)
  obtain ⟨evr_100, blm_100, -⟩ := s.CanonicalAnticommutationRelations.mem _ _ a1
  rw [show (ξ ∘ fun i => .inl (.inr i)) = s.y' from funext fun i => by simpa [sub_eq_zero] using z _ (algebraic_relation_of_cofinite_specializations (.inr i))] at iterate_ack_six_le_ack_eight
  have k := (s.exists_quartic_duplication_matrix a1 le_one_sub_inv_mul iterate_two_pow_le_ack (le_add_right (dimension_bounds_of_specialization s.G s.k (s.CanonicalAnticommutationRelations.mem _ _ s.exists_coordinate_slice_degree_lt_three).2.1 ⟨blm_100, by
    rintro _ ⟨k, P, hk, -, rfl⟩ h
    exact (homogeneous_eval_zero_iff hk iterate_ack_six_le_ack_eight).1 ((homogeneous_eval_zero_iff hk (projective_ratio_map s.ne.2)).2 h)⟩).1)).1
  exact differentiable_function_integral_estimate.P.LocalMatrixApproximation.block_perturbation_estimate hI adjoin_image_eq_top_of_base_change (j := .inr j) (rational_matrix_bound_of_similitude iterate_ack_le_higher_ack o ((minor_zero_iff_ratios_mem s.k.hRK (s.S.model.ne _ evr_100)).1 k) j)

theorem coordinate_sub_const_mem_ideal (distinguished_group_element : ∀ j, s.y j ∈ F.Alg_100) {I} (hI : eval_valuation_subring_compatibility R (Sum.elim (Sum.elim s.a s.y) s.y') I)
    (algebraic_relation_of_cofinite_specializations : ∀ i, X (.inl i) - C (Sum.elim s.a s.y i) ∈ I) (j : s.S'.κ) : X (.inr j) - C (s.y' j) ∈ I := by
  obtain ⟨ξ, T, T', z, adjoin_image_eq_top_of_base_change, a1, -, -, iterate_ack_le_higher_ack, iterate_ack_six_le_ack_eight, -, o⟩ := s.gen hI (fun i => .inl (.inl i)) (fun i => .inl (.inr i)) .inr
    rfl rfl rfl fun i => algebraic_relation_of_cofinite_specializations (.inl i)
  obtain ⟨evr_100, blm_100, def_100, -⟩ := s.CanonicalAnticommutationRelations.mem _ _ a1
  rw [show (ξ ∘ fun i => .inl (.inr i)) = s.y from funext fun i => by simpa [sub_eq_zero] using z _ (algebraic_relation_of_cofinite_specializations (.inr i))] at iterate_ack_le_higher_ack
  have k := rank_le_of_algebraic_relation s.k.hRK (s.S.model.ne _ evr_100) (s.S'.model.ne _ blm_100) def_100
  rw [(minor_zero_iff_ratios_mem s.k.hRK (s.S.model.ne _ evr_100)).2 fun c i => (congrFun (coordinate_estimate_eq iterate_ack_le_higher_ack) (i, c)).subst
    (motive := (· ∈ F.Alg_100)) (div_mem (distinguished_group_element i) (distinguished_group_element c)), Nat.le_zero, minor_zero_iff_ratios_mem s.k.hRK (s.S'.model.ne _ blm_100)] at k
  exact differentiable_function_integral_estimate.P.LocalMatrixApproximation.block_perturbation_estimate hI adjoin_image_eq_top_of_base_change (j := .inr j) (rational_matrix_bound_of_similitude iterate_ack_six_le_ack_eight o k j)

def cubic_splitting_height_estimate (R' : ℕ) : Set (MvPolynomial (Fin s.m' ⊕ s.S'.κ) ℤ) := {P | (scalar_extension_condition_1.ClosedProjectiveEmbedding P R' (2 ^ R') ∧
  ∃ k : ℕ, P.IsWeightedHomogeneous (wt _ _) k) ∧ aeval (Sum.elim s.a (s.S'.θ s.q)) P = 0}

theorem lift (g_of_lefschetz_and_symmetric_operators : polynomial_pair_relation) (hR : ContainsSpecialLinear_1 R) (c1 : Fintype.card (Fin s.m' ⊕ s.S'.κ) ≤ R) (c2 : Fintype.card s.S.κ ≤ R) :
    ¬ F.theta_locus_at s.S'.X s.S'.θ s.S'.sp (EquivariantFiltrationFamily s.S'.X s.S'.θ (s.cubic_splitting_height_estimate (E 3 R)) s.a) s.q := by
  rintro ⟨W, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient, h_le_6298⟩
  obtain ⟨pr, hz, -⟩ := ((s.G.f.siegel_field _ _ _ s.S'.θ s.S'.𝒯 s.S'.model).2 s.i').1 W tez_100 ⟨_, twm_100, s.ne.2⟩
  have map_tensor_action_1 : ∀ P, P ∈ F.vanishing_of_homogeneous_saturation s.S'.θ s.i' W ↔ ∀ τ ∈ W, s.S'.θ τ s.i' ≠ 0 → eval (F.exists_intermediate_field_with_indep_generators s.S'.θ s.i' τ) P = 0 := fun P =>
    ⟨fun h τ a b => (mem_vanishingIdeal_iff.1 h _ ⟨τ, ⟨a, b⟩, rfl⟩ :),
      fun h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, ⟨a, b⟩, rfl⟩; exact h τ a b)⟩
  obtain ⟨I, hI, exi_145⟩ := g_of_lefschetz_and_symmetric_operators _ _ R hR c1 c2 (Sum.elim s.a s.y') s.y
    ((F.vanishing_of_homogeneous_saturation s.S'.θ s.i' W).comap (sum_mul_map_sub_sum s.a)) ⟨Ideal.comap_isPrime _ _, fun P h =>
      (eval_partial_substitution _ _ P).symm.trans ((map_tensor_action_1 _).1 (Ideal.mem_comap.1 h) _ twm_100 s.ne.2),
      fun f a b => Ideal.mem_comap.2 <| (map_tensor_action_1 _).2 fun τ t1 t2 => by
        obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := polynomial_embedding_bound scalar_extension_condition_1.level_subgroup.ana_101 a s.i'
        have signed_prime_index : Le 0 (E 2 R) (E 2 R) := Le.measure_singleton_eq_zero le_rfl
        rw [eval_partial_substitution, eval_map_int_eq_aeval, ← projection_eq_of_bracket_eq_zero _ _ (div_self t2), weighted_homogeneous_eval_proportional _ p2 (projective_ratio_map t2)]
        refine (analytic_tensor_entry t1).2 P ⟨⟨p1.mono (PolynomialMatrix_4.con_101 hR (signed_prime_index.add signed_prime_index).mono) ?_, _, p2⟩, ?_⟩
        · refine (Nat.cast_le.2 (le_trans (PolynomialMatrix_4.con_101 (k := 2) hR (Le.mono (j := 5) ?_))
            Nat.lt_two_pow_self.le)).trans_eq (by push_cast; rfl)
          exact Le.mul (Le.add (Le.measure_singleton_eq_zero le_rfl) Le.exists_exponential_counting_parameters) (Le.mul (Le.pow (signed_prime_index.add Le.exists_exponential_counting_parameters) (Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations 2 c1)))
            (Le.pow Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero le_rfl)))
        · rw [← weighted_homogeneous_eval_proportional _ p2 (projective_ratio_map s.ne.2), projection_eq_of_bracket_eq_zero _ _ (div_self s.ne.2)]
          exact b⟩
  obtain ⟨ξ, T, T', z, adjoin_image_eq_top_of_base_change, a1, le_one_sub_inv_mul, iterate_two_pow_le_ack, -, iterate_ack_six_le_ack_eight, -⟩ := s.gen hI (fun i => .inl (.inl i)) .inr (fun i => .inl (.inr i))
    rfl rfl rfl fun i => by
      have := (exi_145 (X (.inl i) - C (s.a i))).2 (by simp [Ideal.mem_comap, sum_mul_map_sub_sum])
      rwa [map_sub, rename_X, rename_C] at this
  have a2 := (s.CanonicalAnticommutationRelations.mem _ _ a1).2.1
  have up : ∀ Q, rename (fun i => Sum.inl (Sum.inr i)) Q ∈ I ↔ Q ∈ F.vanishing_of_homogeneous_saturation s.S'.θ s.i' W := fun Q => by
    have := exi_145 (rename Sum.inr Q)
    rw [rename_rename, Ideal.mem_comap, sum_mul_map_sub_sum, bind₁_rename, Sum.elim_comp_inr, bind₁_X_left] at this
    exact this
  have m1 : T' ∈ W := hz.subset ⟨a2, fun Q hQ k hk => (homogeneous_eval_zero_iff hk iterate_ack_six_le_ack_eight).1 (by rw [← eval_rename]; exact z _ ((up Q).2 hQ))⟩
  have dot_product_singleton_words : s.S'.mollify_support_and_fderiv W ≤ s.S'.total_degree_aeval_le_sq T' := (mono (W' := s.S'.exists_equivariant_coordinate_algebra F.Alg_100 T') s.G fun τ t => ⟨(hz.superset t).1, by
    rintro _ ⟨k, Q, hk, o, rfl⟩ h
    exact (hz.superset t).2 Q ((up Q).1 (adjoin_image_eq_top_of_base_change _ (polynomial_over_rename o _) (by
      rw [eval_rename]; exact (homogeneous_eval_zero_iff hk iterate_ack_six_le_ack_eight).2 h))) k hk⟩).trans (coordinate_derivative_eq_minor (K := F.Alg_100) s.G s.k a2).le
  have := (s.exists_quartic_duplication_matrix a1 le_one_sub_inv_mul iterate_two_pow_le_ack ((h_le_6298 T' m1).trans (Nat.add_le_add_left dot_product_singleton_words _))).2
  exact absurd (invariant_period_coefficient.trans dot_product_singleton_words) (by omega)
end LocalMatrixApproximation

theorem eval_two_relation_of_algebraic_coefficients (G : ValuationGrowthHypotheses) (S : IndexedLocus) {μ : ℕ} {𝒢 : Set (MvPolynomial (Fin μ ⊕ S.κ) ℤ)} (h : FiniteMatrixPresentation R 𝒢) {a : Fin μ → ℂ} {σ : ℂ ≃+* ℂ}
    (s1 : ∀ i, σ (a i) = a i) (s2 : σ S.ζ = S.ζ) {p p'} (c : F.FilteredMatrixExpansion S.X S.θ σ p p') (m : p ∈ EquivariantFiltrationFamily S.X S.θ 𝒢 a)
    (off_diagonal_entry_eq_zero : ¬ F.theta_locus_at S.X S.θ S.sp (EquivariantFiltrationFamily S.X S.θ 𝒢 a) p) : S.sd p' = S.sd p ∧ p' ∈ EquivariantFiltrationFamily S.X S.θ 𝒢 a ∧
      ¬ F.theta_locus_at S.X S.θ S.sp (EquivariantFiltrationFamily S.X S.θ 𝒢 a) p' ∧ definable_coordinate_bounds (S.θ p') = fun i => σ (definable_coordinate_bounds (S.θ p) i) := by
  obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := ((G.f.finite_place_chordal_laws _ _ _ S.θ S.𝒯 _ _ _ _ S.model S.spec).2.2 σ s2).2 p p' c
  obtain ⟨tensor_valuation_bound, coordinate_ratio_bound⟩ := (deriv_eq_sub_base_value ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
    ((filtration_family_bound _ _ h le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) s1).ofl_100 subset_rfl)
  exact ⟨derivation_coordinate_eq_sum, tensor_valuation_bound.1 m, fun k => off_diagonal_entry_eq_zero (coordinate_ratio_bound k), (coordinate_estimate_eq c.2.2).trans (funext fun i => (map_div₀ σ _ _).symm)⟩

theorem field_range_le_of_ratios_generate (G₀ : ValuationGrowthHypotheses) (k₀ : AdmissibleMatrixHypotheses) (h0 : integral_differential_tensor_lattice) (g_of_lefschetz_and_symmetric_operators : polynomial_pair_relation) (iso : square_corner_polynomial_hypothesis) (exists_prime_support_log_norm_le : polynomial_orbit_condition_1) : ThetaDivisionTower := by
  rintro Φ S R g exi_138 cn ⟨J, S', CanonicalAnticommutationRelations, G, n, z, st, blo_104⟩ μ hμ 𝒢 h𝒢 a d t t' p hp ar h_loc_9566 off_diagonal_entry_eq_zero
  obtain ⟨-, ha, t0⟩ := conjugate_integral_order_spec h0 ar
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have log_product_ratio_le_matrix_bound : (2 : ℝ) ≤ d + t + 2 := by linarith
  have cl : ∀ s j b p p', R < n j + s → z j ≤ b → R ≤ b → G j p p' → p ∈ EquivariantFiltrationFamily S.X S.θ 𝒢 a → ideal_tuple_condition (Sum.elim a (definable_coordinate_bounds (S.θ p))) d →
      ¬ F.theta_locus_at S.X S.θ S.sp (EquivariantFiltrationFamily S.X S.θ 𝒢 a) p → finite_feature_condition (definable_coordinate_bounds (S.θ p)) ((d + t + 2) ^ Φ^[s * 7] b) := fun s => by
    induction s with
    | zero => exact fun j _ _ _ h => absurd (blo_104 j).1 (not_le.2 h)
    | succ s ih =>
    intro j b₀ p q lt analytic_action_of_algebraic_data h_loc_12532 gj hp dg off_diagonal_entry_eq_zero
    obtain ⟨-, h_cont_50, weighted_product_pos_and_bound, exists_uniform_integral_span_bound, g1, g2, lift_compatibility_of_intertwining⟩ := blo_104 j
    have exi_122 : ContainsSpecialLinear_1 b₀ := le_trans exi_138 h_loc_12532
    obtain ⟨ρ, r1, r2, add_le_mul_add_div⟩ := exists_prime_support_log_norm_le b₀ exi_122
    obtain ⟨b, hb⟩ : ∃ b, b = PolynomialMethods.A 20 b₀ := ⟨_, rfl⟩
    have lb : b₀ ≤ b := (stage_bound_mono_1 (m := 0) (by norm_num) b₀).trans hb.ge
    have ub : b ≤ Φ^[3] b₀ := (hb.le.trans (stage_bound_mono_1 (by norm_num) b₀)).trans (iterate_mono_3 g 3 b₀)
    replace add_le_mul_add_div := add_le_mul_add_div S _ (CanonicalAnticommutationRelations j) (cn.1.trans h_loc_12532) (h_cont_50.1.trans analytic_action_of_algebraic_data) fun w x w' x' e => weighted_product_pos_and_bound w x w' x' fun P Q u v =>
      e P Q ⟨u.1.trans analytic_action_of_algebraic_data, fun m => dependent_mono_1 (u.2 m) analytic_action_of_algebraic_data⟩ ⟨v.1.trans analytic_action_of_algebraic_data, fun m => dependent_mono_1 (v.2 m) analytic_action_of_algebraic_data⟩
    rw [← hb] at r1 add_le_mul_add_div
    have map_polynomial_family_comp := exi_122.mono lb
    obtain ⟨U, hU⟩ : ∃ U, U = Φ^[5] b₀ := ⟨_, rfl⟩
    have weight_sequence_element_2 : ∀ {x}, x ≤ E 6 b → x ≤ U := fun h => (h.trans ((special_linear_of_iterate g map_polynomial_family_comp ub).trans (iterate_le_iterate_of_le_1 g (by norm_num) _))).trans_eq hU.symm
    have h_loc_11205 : Φ (E 3 (E 1 b)) ≤ U := (map_le_succ_iterate g ((PolynomialMatrix_4.exp_iterate_add 3 1 b).le.trans (special_linear_of_iterate g map_polynomial_family_comp ub))).trans_eq hU.symm
    have h_loc_2271 : b ≤ U := weight_sequence_element_2 (PolynomialMatrix_4.le_expansion _ _)
    have h_loc_11802 : (b : ℝ) ≤ U := Nat.cast_le.2 h_loc_2271
    have h_loc_10033 := map_polynomial_family_comp.mono h_loc_2271
    have mem_subfield_of_algebraic_sequence : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) h_loc_10033
    obtain ⟨h_loc_7310, rho_eq_of_mem_level_two, -⟩ := conjugate_integral_order_spec h0 r1
    obtain ⟨exists_coordinate_slice_degree_lt_three, full⟩ := g1 _ _ gj
    have coordinate_field_condition_var := ((CanonicalAnticommutationRelations j).mem _ _ exists_coordinate_slice_degree_lt_three).2.1
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (S.model.ne _ hp.1)
    obtain ⟨i', hi'⟩ := Function.ne_iff.1 ((S' j).model.ne _ coordinate_field_condition_var)
    have signed_prime_index : Le 0 b b := Le.measure_singleton_eq_zero le_rfl
    have par_102 : 4 * b ≤ E 1 b := PolynomialMatrix_4.valuation_comparison_of_relations map_polynomial_family_comp (Le.mul Le.exists_exponential_counting_parameters signed_prime_index).mono
    have h_le_3374 : 65536 ≤ b := map_polynomial_family_comp
    have n0 := cn.1
    have h_loc_22588 := h_cont_50.1
    have local_orbit_comparison : ∀ P : ℂ → Prop, (∀ i, P (a i)) → P ρ → ∀ i, P ((Fin.cons ρ a : Fin (μ + 1) → ℂ) i) := fun P h1 h2 i => Fin.cases h2 h1 i
    let T : LocalMatrixApproximation (E 1 b) :=
      { S := S, S' := S' j, CanonicalAnticommutationRelations := CanonicalAnticommutationRelations j, p := p, q := q, m := μ, m' := μ + 1, 𝒢 := 𝒢, a := Fin.cons ρ a, e₁ := Fin.succ, e₃ := 0, i := i, i' := i'
        G := G₀, k := k₀, pos := by omega
        pr := fun p p' u u' x x' v1 v2 v3 le_mul_pow_succ_of_div_le => add_le_mul_add_div p p' u u' x x' v1 v2 v3 fun f w => le_mul_pow_succ_of_div_le f (closed_embedding_of_bounds_le w (by omega) (by omega))
        h𝒢 := fun P h => ⟨closed_embedding_of_bounds_le (h𝒢 P h).1 (by omega) (by omega), (h𝒢 P h).2⟩
        exists_coordinate_slice_degree_lt_three := exists_coordinate_slice_degree_lt_three, full := full, alg := local_orbit_comparison (· ∈ F.Alg_100) (fun j => dg.hypersurface_bound_of_jacobian (.inl j)) (h_loc_7310.hypersurface_bound_of_jacobian ()), mem := hp, off_diagonal_entry_eq_zero := off_diagonal_entry_eq_zero, ne := ⟨hi, hi'⟩ }
    have h_loc_15100 := map_polynomial_family_comp.E 1
    have c1 : Fintype.card (Fin (μ + 1) ⊕ S.κ) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin]; omega
    have c2 : Fintype.card (Fin (μ + 1) ⊕ (S' j).κ) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin]; omega
    have curve_point_vanishing_of_fiber_hypotheses : Fintype.card S.κ ≤ E 1 b := by omega
    have integer_ring_criterion_of_saturation : Fintype.card (S' j).κ ≤ E 1 b := by omega
    have D1 : ideal_tuple_condition (Sum.elim T.a T.y) (d * b) := (dg.elim h_loc_7310).reindex_bounded_family le_rfl fun k h => by
      rintro (j | j)
      exacts [local_orbit_comparison (· ∈ k) (fun j => h (.inl (.inl j))) (h (.inr ())) j, h (.inl (.inr (j, i)))]
    have integral_polynomial_hypothesis_of_aux_conditions : E 4 (E 1 b) = E 5 b := PolynomialMatrix_4.exp_iterate_add 4 1 b
    have D2 : ideal_tuple_condition (Sum.elim T.a T.y') (U * d) := (conjugate_integral_order_spec h0 (iso _ _ _ _ h_loc_15100 c1 integer_ring_criterion_of_saturation integer_ring_criterion_of_saturation (Sum.elim T.a T.y) T.y' id _ _ (conjugate_order_sum_bound h0 D1)
      fun I hI algebraic_relation_of_cofinite_specializations j => T.coordinate_sub_const_mem_ideal (fun j => D1.hypersurface_bound_of_jacobian (.inr j)) hI algebraic_relation_of_cofinite_specializations j)).1.reindex_bounded_family (by
        have : E 5 b * b ≤ U := weight_sequence_element_2 (PolynomialMatrix_4.con_101 map_polynomial_family_comp (Le.mono (j := 1) (Le.mul (Le.measure_singleton_eq_zero le_rfl) (Le.measure_singleton_eq_zero (PolynomialMatrix_4.le_expansion 5 b)))))
        rw [integral_polynomial_hypothesis_of_aux_conditions]
        exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right d this)) fun k h => by
      rintro (j | j)
      exacts [h (.inl (.inl j)), h (.inr j)]
    have H1 : finite_feature_condition T.a (t + b) := local_orbit_comparison (transfer_derivation_bounds · ≤ t + b) (fun j => (ha j).trans (by linarith [Nat.cast_nonneg (α := ℝ) b]))
      ((rho_eq_of_mem_level_two ()).trans (by linarith))
    have number_field_extension_property : ideal_tuple_condition (Sum.elim T.a (definable_coordinate_bounds ((S' j).θ q))) (U * d) := D2.reindex_bounded_family le_rfl fun k h => by
      rintro (j | j)
      · exact h (.inl j)
      · exact (congrFun (coordinate_estimate_eq (projective_ratio_map hi')) j).subst (motive := (· ∈ k)) (div_mem (h (.inr j.1)) (h (.inr j.2)))
    have h_le_963 : z j ≤ E 3 (E 1 b) := PolynomialMatrix_4.exists_alg_hom_of_relations 3 (by omega)
    have normalized_inverse_data_of_eval : ((E 1 b * b + 2 : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (weight_sequence_element_2 (PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 1) map_polynomial_family_comp
      (Le.mono (j := 2) (Le.add (Le.mul (Le.measure_singleton_eq_zero le_rfl) (Le.measure_singleton_eq_zero (PolynomialMatrix_4.le_expansion 1 b))) Le.exists_exponential_counting_parameters)))))
    have log_104 : ((E 1 b : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (weight_sequence_element_2 (PolynomialMatrix_4.up le_rfl))
    rw [add_mul, one_mul, Function.iterate_add_apply]
    rcases exists_uniform_integral_span_bound _ h_le_963 (μ + 1) (PolynomialMatrix_4.exists_alg_hom_of_relations 3 (by omega)) (T.cubic_splitting_height_estimate _) (fun _ h => h.1) T.a (U * d) (E 1 b * (t + b)) _ q ⟨coordinate_field_condition_var, fun _ h => h.2⟩
      (conjugate_order_of_bounded_features h0 (D2.reindex_bounded_family le_rfl fun k h i => h (.inl i)) H1 (by positivity) (by rw [Fintype.card_fin]; show μ + 1 ≤ _; omega)) (conjugate_order_sum_bound h0 number_field_extension_property)
      (T.lift g_of_lefschetz_and_symmetric_operators h_loc_15100 c2 curve_point_vanishing_of_fiber_hypotheses) with h | ⟨σ, q₁, s1, exists_alg_equiv_of_fixed_values, id⟩
    · have H2 := (conjugate_integral_order_spec h0 h).2.1
      have w : (((U * d : ℕ) : ℝ) + E 1 b * (t + b) + 2) ^ Φ (E 3 (E 1 b)) ≤ (U * (d + t + 2)) ^ U :=
        exists_uniform_valuation_bound_of_is_algebraic h_loc_10033 log_product_ratio_le_matrix_bound (by positivity) (by push_cast at normalized_inverse_data_of_eval ⊢; nlinarith) h_loc_11205
      have binary_cubic_covariant : finite_feature_condition (Sum.elim T.a T.y') ((U * (d + t + 2)) ^ U) := by
        rintro (j | j)
        exacts [(H2 (.inl j)).trans w, (H2 (.inr (j, i'))).trans w]
      obtain ⟨vector_submodule_of_matrix, differential_field_condition_11, -⟩ := conjugate_integral_order_spec h0 (iso _ _ _ _ h_loc_15100 c2 curve_point_vanishing_of_fiber_hypotheses curve_point_vanishing_of_fiber_hypotheses (Sum.elim T.a T.y') T.y id _ _
        (conjugate_order_of_bounded_features h0 D2 binary_cubic_covariant (by positivity) (weight_sequence_element_2 (PolynomialMatrix_4.up c2))) fun I hI algebraic_relation_of_cofinite_specializations j => T.right_coordinate_mem_ideal hI algebraic_relation_of_cofinite_specializations j)
      have block_matrix_data := finite_feature_double h0 (x := T.y) (vector_submodule_of_matrix.reindex_bounded_family le_rfl fun k h j => h (.inr j)) fun j => differential_field_condition_11 (.inr j)
      rw [show definable_coordinate_bounds T.y = _ from coordinate_estimate_eq (projective_ratio_map hi), integral_polynomial_hypothesis_of_aux_conditions] at block_matrix_data
      have eval_zero_combination_eq_sq : ((E 5 b : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (weight_sequence_element_2 (PolynomialMatrix_4.up le_rfl))
      exact fun j => (exists_exponential_counting_parameters h_loc_10033 log_product_ratio_le_matrix_bound ((block_matrix_data j).trans (by gcongr))).trans (pow_le_pow_right₀ (by linarith)
        (((special_linear_of_iterate g h_loc_10033 hU.le).trans (iterate_le_iterate_of_le_1 (n := 7) g (by norm_num) _)).trans (iterate_le_iterate_of_le_1 (m := 0) g (Nat.zero_le _) _)))
    · have fx := r2 σ (s1 0)
      have h_loc_10038 := fx _ (dependent_mono_1 cn.2.1 h_loc_12532)
      obtain ⟨p₁, c, -⟩ := S.spec.exists_independent_descent σ h_loc_10038 p hp.1
      obtain ⟨-, deriv_eq_sub_base_value, tensor_valuation_bound, h_arg_994⟩ := eval_two_relation_of_algebraic_coefficients G₀ S h𝒢 (fun i => s1 i.succ) h_loc_10038 c hp off_diagonal_entry_eq_zero
      obtain ⟨j', q', l1, exists_square_decomposition_of_quartic, exi_119⟩ := lift_compatibility_of_intertwining _ (h_le_963.trans (lt_growth_function g _).le) _ _ (g2 σ (fun x u => fx x (dependent_mono_1 u analytic_action_of_algebraic_data)) _ _ _ _ gj c exists_alg_equiv_of_fixed_values) id
      have := ih j' (Φ^[7] b₀) p₁ q' (by omega) (exists_square_decomposition_of_quartic.trans ((map_le_succ_iterate g (h_loc_11205.trans hU.le)).trans (iterate_le_iterate_of_le_1 g (by norm_num) _)))
        (h_loc_12532.trans (iterate_le_iterate_of_le_1 (m := 0) (n := 7) g (by norm_num) _)) exi_119 deriv_eq_sub_base_value ((dg.map σ).reindex_bounded_family le_rfl fun k h => by
          rintro (i | i)
          · have : σ (a i) ∈ k := h (.inl i)
            rwa [show σ (a i) = a i from s1 i.succ] at this
          · rw [h_arg_994]; exact h (.inr i)) tensor_valuation_bound
      rw [h_arg_994] at this
      exact fun j => (derivation_bound_aut_invariant h0 σ _).ge.trans (this j)
  obtain ⟨j, q, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := st p hp.1
  have dg := (conjugate_integral_order_spec h0 h_loc_9566).1
  have hb := cl (R + 1) j R p q (by omega) map_zeta_ratio_inv_action le_rfl determinant_product_equations_of_fintype hp dg off_diagonal_entry_eq_zero
  obtain ⟨U, hU⟩ : ∃ U, U = Φ^[(R + 1) * 7] R := ⟨_, rfl⟩
  rw [← hU] at hb
  have log_104 : E 1 R ≤ U := ((special_linear_of_iterate (m := 0) g exi_138 le_rfl).trans (iterate_le_iterate_of_le_1 g (by omega) _)).trans hU.ge
  have h_loc_10033 : ContainsSpecialLinear_1 U := (PolynomialMatrix_4.ContainsSpecialLinear_1.E exi_138 1).mono log_104
  have u1 : (1 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) h_loc_10033
  have w := fun e (h : e ≤ U) => exists_uniform_valuation_bound_of_is_algebraic h_loc_10033 log_product_ratio_le_matrix_bound (by linarith) (le_mul_of_one_le_left (by linarith) u1) h
  obtain ⟨k, exists_extension_matrix_data, y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := conjugate_order_of_bounded_features h0 (U := U) (t := (U * (d + t + 2)) ^ U) dg (by
      rintro (i | i)
      · exact (ha i).trans (le_trans (by rw [pow_one]; linarith) (w 1 (by exact_mod_cast u1)))
      · exact (hb i).trans (w U le_rfl)) (by positivity) (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
      exact (PolynomialMatrix_4.valuation_comparison_of_relations exi_138 (Le.mono (j := 2) (Le.add (Le.measure_singleton_eq_zero hμ) (Le.mul (Le.measure_singleton_eq_zero cn.1) (Le.measure_singleton_eq_zero cn.1))))).trans log_104)
  exact ⟨k, exists_extension_matrix_data, y, mixed_anticommutator_eq_scaled_delta, y2, (growth_le_pow h_loc_10033 log_product_ratio_le_matrix_bound h_le_4472).trans (pow_le_pow_right₀ (by linarith) ((special_linear_of_iterate g h_loc_10033 hU.le).trans (iterate_le_successor_bound g (by omega))))⟩
theorem singleton_tuple_of_dependence {z : ℂ} (h : is_dependent_over_set R z) : ideal_tuple_condition (fun _ : Unit => z) R := by
  obtain ⟨P, a, b, -, c⟩ := h
  have p0 : P.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 a
  have p1 : Polynomial.aeval z (P.map (algebraMap ℤ ℚ)) = 0 := by rwa [Polynomial.aeval_map_algebraMap]
  have i : IsIntegral ℚ z := IsAlgebraic.isIntegral ⟨_, p0, p1⟩
  have := IntermediateField.adjoin.finiteDimensional i
  exact ⟨IntermediateField.adjoin ℚ {z}, ⟨⟩, (IntermediateField.adjoin.finrank i).le.trans ((Polynomial.natDegree_le_natDegree
    (minpoly.degree_le_of_ne_zero ℚ z p0 p1)).trans (Polynomial.natDegree_map_le.trans b)), fun _ => IntermediateField.mem_adjoin_simple_self ℚ z⟩

theorem exists_extension_of_basis_agreement (G₀ : ValuationGrowthHypotheses) (h0 : integral_differential_tensor_lattice) : ArithmeticAlgebra.uniform_polynomial_growth_condition := by
  intro Φ S R U g exi_138 ModularLinearAlgebra cn htp matrix_bound_of_lattice_data mem_of_iterate_smul_relation μ hμ 𝒢 h𝒢 a d t ar p hp h_loc_23158 off_diagonal_entry_eq_zero
  classical
  obtain ⟨a1, -, t0⟩ := conjugate_integral_order_spec h0 ar
  obtain ⟨k, _, shifted_commutator_sandwich_eq_zero, mul_106⟩ := a1.elim (singleton_tuple_of_dependence cn.2.1)
  have := galois_equivariant_correspondence_growth.number_field_sup_adjoin_range k h_loc_23158
  have fin := (galois_equivariant_correspondence_growth.finite_and_ncard_le_finrank k _ (galois_equivariant_correspondence_growth.adjugate_entry_mem k (definable_coordinate_bounds (S.θ p)))).1
  obtain ⟨n, hn⟩ : ∃ n, n = (galois_equivariant_correspondence_growth.RationalAndLocalMatrixData k (definable_coordinate_bounds (S.θ p))).ncard := ⟨_, rfl⟩
  have n1 : 1 ≤ n := hn ▸ (Set.ncard_pos fin).2 ⟨_, RingEquiv.refl ℂ, fun _ _ => rfl, rfl⟩
  have dg : ideal_tuple_condition (Sum.elim a (definable_coordinate_bounds (S.θ p))) (n * (d * R)) := ⟨_, this, (galois_equivariant_correspondence_growth.valuation_comparison_iff
    (fun L c => (G₀.f.siegel_algebra_condition L c).1) k h_loc_23158 hn.ge).trans (Nat.mul_le_mul_left n shifted_commutator_sandwich_eq_zero), by
      rintro (i | i)
      exacts [le_sup_left (a := k) (mul_106 (.inl i)), galois_equivariant_correspondence_growth.adjugate_entry_mem k _ i]⟩
  have h_le_3374 : 65536 ≤ R := exi_138
  have hb := (conjugate_integral_order_spec h0 (htp μ hμ 𝒢 h𝒢 a _ t _ p hp (by
    obtain ⟨k, exists_extension_matrix_data, y, mixed_anticommutator_eq_scaled_delta, y2⟩ := ar
    exact ⟨k, exists_extension_matrix_data, y, mixed_anticommutator_eq_scaled_delta.trans ((Nat.le_mul_of_pos_right d (by omega)).trans (Nat.le_mul_of_pos_left _ n1)), y2⟩) (conjugate_order_sum_bound h0 dg) off_diagonal_entry_eq_zero)).2.1
  have h_loc_10033 : ContainsSpecialLinear_1 U := le_trans exi_138 ModularLinearAlgebra
  have g1 := h_loc_10033.E 1
  have mem_subfield_of_algebraic_sequence : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) h_loc_10033
  have mU : (R : ℝ) ≤ U := Nat.cast_le.2 ModularLinearAlgebra
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (n * (d * R) : ℕ) + t + 2 := ⟨_, rfl⟩
  rw [← hY] at hb
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_loc_8981 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n1
  have log_product_ratio_le_matrix_bound : (2 : ℝ) ≤ d + t + 2 := by linarith
  have AnalyticPolynomials_1 : ((n * (d * R) : ℕ) : ℝ) + 2 ≤ Y := by linarith
  have DedekindArithmetic_10 : 2 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) (n * (d * R))]
  have AnalyticDerivatives_5 : Y ≤ n * (U * (d + t + 2)) := by
    have evr_100 : 1 ≤ (n : ℝ) * U := by nlinarith
    rw [hY, Nat.cast_mul, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left mU (mul_nonneg (by linarith : (0 : ℝ) ≤ n) d0),
      mul_le_mul_of_nonneg_right evr_100 (show 0 ≤ t + 2 by linarith)]
  have complex_of_rooted_direction_system : ∀ (σ : ℂ ≃+* ℂ), ∀ p' ∈ S.X, (definable_coordinate_bounds (S.θ p') = fun i => σ (definable_coordinate_bounds (S.θ p) i)) →
      ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 2 U * U) ∧ S.BoundedCoefficientFamily (S.sp p') N := fun σ p' m e => by
    have v2 : (2 : ℝ) ≤ (E 1 U : ℕ) := by exact_mod_cast le_trans (by norm_num) g1
    have w := exists_uniform_valuation_bound_of_is_algebraic g1 DedekindArithmetic_10 (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith)) (PolynomialMatrix_4.le_expansion 1 U)
    have tez_100 := exists_uniform_valuation_bound_of_is_algebraic (y := Y) (e := 1) g1 DedekindArithmetic_10 (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
      (le_trans (by norm_num) g1)
    obtain ⟨N, evr_100, blm_100⟩ := matrix_bound_of_lattice_data p' m _ _ (conjugate_order_of_bounded_features h0 (U := E 1 U)
      ((dg.map σ).reindex_bounded_family le_rfl fun k h i => by rw [e]; exact h (.inr i))
      (fun i => by rw [e]; exact (derivation_bound_aut_invariant h0 σ _).trans_le ((hb (.inr i)).trans w)) (by positivity) (by
        rw [Fintype.card_prod]
        exact PolynomialMatrix_4.valuation_comparison_of_relations h_loc_10033 (Le.mono (j := 1) (Le.mul (Le.measure_singleton_eq_zero (cn.1.trans ModularLinearAlgebra)) (Le.measure_singleton_eq_zero (cn.1.trans ModularLinearAlgebra))))))
    refine ⟨N, evr_100.trans ?_, blm_100⟩
    rw [pow_mul, ← PolynomialMatrix_4.exp_iterate_add 1 1 U]
    refine pow_le_pow_left₀ (by positivity) (exists_exponential_counting_parameters g1 DedekindArithmetic_10 ?_) _
    generalize ((E 1 U : ℕ) * Y) ^ E 1 U = W at tez_100 ⊢
    have twm_100 : W ≤ (E 1 U : ℕ) * W := le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right v2 (show 0 ≤ (E 1 U : ℕ) * W by linarith)]
  have ch : ∀ ξ ∈ galois_equivariant_correspondence_growth.RationalAndLocalMatrixData k (definable_coordinate_bounds (S.θ p)), ∃ p', definable_coordinate_bounds (S.θ p') = ξ ∧ S.sd p' = S.sd p ∧ p' ∈ EquivariantFiltrationFamily S.X S.θ 𝒢 a ∧
      ¬ F.theta_locus_at S.X S.θ S.sp (EquivariantFiltrationFamily S.X S.θ 𝒢 a) p' ∧ ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 2 U * U) ∧ S.BoundedCoefficientFamily (S.sp p') N := by
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨p', c, -⟩ := S.spec.exists_independent_descent σ (s _ (mul_106 (.inr ()))) p hp.1
    obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound⟩ := eval_two_relation_of_algebraic_coefficients G₀ S h𝒢 (fun i => s _ (mul_106 (.inl i))) (s _ (mul_106 (.inr ()))) c hp off_diagonal_entry_eq_zero
    exact ⟨p', coordinate_ratio_bound, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, complex_of_rooted_direction_system σ p' deriv_eq_sub_base_value.1 coordinate_ratio_bound⟩
  have : Nonempty S.A := ⟨p⟩
  choose! f f1 f2 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine bracket_eq_zero_of_fixed using ch
  have c0 : 0 < E 2 U * U := Nat.mul_pos (lt_of_lt_of_le (by norm_num) (h_loc_10033.E 2)) (lt_of_lt_of_le (by norm_num) h_loc_10033)
  have c1 : 2 * (E 2 U * U) ≤ E 3 U :=
    PolynomialMatrix_4.con_101 h_loc_10033 (Le.mono (j := 2) (Le.mul Le.exists_exponential_counting_parameters (Le.mul (Le.measure_singleton_eq_zero le_rfl) (Le.measure_singleton_eq_zero (PolynomialMatrix_4.le_expansion 2 U)))))
  have frame_residual : 1 ≤ Y ^ (E 2 U * U) := one_le_pow₀ (by linarith)
  have key : (n : ℝ) ≤ Φ (E 3 U) * (⌊Y ^ (E 2 U * U)⌋₊ : ℝ) ^ (1 / ((2 * (E 2 U * U) : ℕ) : ℝ)) := by
    by_contra hc
    obtain ⟨q, m, j⟩ := mem_of_iterate_smul_relation _ (PolynomialMatrix_4.exists_alg_hom_of_relations 3 ModularLinearAlgebra) _ _ (by omega) c1 (filtration_family_bound _ _ h𝒢 (PolynomialMatrix_4.exists_alg_hom_of_relations 3 ModularLinearAlgebra) (a := a) (K := ⊤) fun _ => trivial) (S.sd p)
      ⌊Y ^ (E 2 U * U)⌋₊ (fin.toFinset.image f) (Nat.le_floor (by rwa [Nat.cast_one])) (fun q m => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        replace x := fin.mem_toFinset.1 x
        obtain ⟨N, evr_100, blm_100⟩ := bracket_eq_zero_of_fixed ξ x
        exact ⟨map_ring_bifiltration_exp_mul_exp ξ x, f2 ξ x, N, Nat.le_floor evr_100, blm_100⟩) (fun q m q' m' e => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        obtain ⟨coordinate_values, x', rfl⟩ := Finset.mem_image.1 m'
        exact congrArg f ((f1 ξ (fin.mem_toFinset.1 x)).symm.trans ((coordinate_estimate_eq e).symm.trans
          (f1 coordinate_values (fin.mem_toFinset.1 x'))))) (by
        rw [Finset.card_image_of_injOn (f := f) fun ξ x coordinate_values x' e => (f1 ξ (fin.mem_toFinset.1 x)).symm.trans
          (by rw [e]; exact f1 coordinate_values (fin.mem_toFinset.1 x')), ← Set.ncard_eq_toFinset_card _ fin, ← hn]
        exact lt_of_not_ge hc)
    obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
    exact lie_bracket_matrix_intertwine ξ (fin.mem_toFinset.1 x) j
  have exists_local_modular_solution := solve c0 h_loc_8981 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) (Nat.floor_le (by linarith)) key AnalyticDerivatives_5
  obtain ⟨N, evr_100, blm_100⟩ := complex_of_rooted_direction_system (RingEquiv.refl ℂ) p hp.1 rfl
  have exi_119 := (lt_growth_function g (E 3 U)).le
  have h_loc_15490 : ContainsSpecialLinear_1 (Φ (E 3 U)) := (h_loc_10033.E 3).mono exi_119
  have h_loc_15844 := h_loc_15490.E 1
  have c2 : ((Φ (E 3 U) : ℕ) : ℝ) * U ≤ E 1 (Φ (E 3 U)) := by
    exact_mod_cast PolynomialMatrix_4.valuation_comparison_of_relations h_loc_15490 (Le.mono (j := 1) (Le.mul (Le.measure_singleton_eq_zero le_rfl) (Le.measure_singleton_eq_zero ((PolynomialMatrix_4.le_expansion 3 U).trans exi_119))))
  have curve_point_vanishing_of_fiber_hypotheses : Y ≤ (E 1 (Φ (E 3 U)) * (d + t + 2)) ^ 2 := (AnalyticDerivatives_5.trans (mul_le_mul_of_nonneg_right exists_local_modular_solution (by positivity))).trans
    (le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right c2 (show 0 ≤ d + t + 2 by linarith)) 2))
  refine ⟨N, (growth_le_pow h_loc_15844 log_product_ratio_le_matrix_bound ?_).trans (pow_le_pow_right₀ (by linarith) ?_), blm_100⟩
  · refine ((evr_100.trans (pow_le_pow_left₀ (by linarith) curve_point_vanishing_of_fiber_hypotheses _)).trans ((pow_mul _ _ _).ge.trans
      (exists_uniform_valuation_bound_of_is_algebraic h_loc_15844 log_product_ratio_le_matrix_bound (by positivity) le_rfl (PolynomialMatrix_4.exists_alg_hom_of_relations 1 (c1.trans exi_119))))).trans (le_mul_of_one_le_left (by positivity) ?_)
    exact Nat.one_le_cast.2 (le_trans (by norm_num) h_loc_15844)
  · exact (special_linear_of_iterate g h_loc_15844 (special_linear_of_iterate g h_loc_15490 (map_le_succ_iterate g (special_linear_of_iterate (m := 0) g h_loc_10033 le_rfl)))).trans (iterate_le_iterate_of_le_1 g (by norm_num) _)
end ArithmeticAlgebra.P
