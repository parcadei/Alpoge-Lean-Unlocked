import P.ExistsExponentialCountingParameters_M18742

set_option autoImplicit false

noncomputable section
namespace differentiable_function_integral_estimate.P
open SiegelGeometry is_admissible_matrix Matrix Complex MvPolynomial
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E exists_ring_maps_with_nilpotent_images Le)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 ht definable_coordinate_bounds complex_vector_height integral_differential_tensor_lattice)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M R : ℕ}

def graded_polynomial_bound_1 (g r M b : ℕ) : Prop := ∀ c₀ : is_admissible_complex_matrix g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (is_admissible_complex_matrix g r M)) ℤ),
  (∀ f ∈ 𝓔, scalar_extension_condition_1.ClosedProjectiveEmbedding f b (2 ^ b) ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.co M T c₀ ≠ 0 →
    aeval (fun o : Option (is_admissible_complex_matrix g r M) => o.elim (galois_equivariant_correspondence_growth.dou_100 M) (F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) c₀ T)) f = 0) ∧
  ∀ x : is_admissible_complex_matrix g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (is_admissible_complex_matrix g r M) => o.elim (galois_equivariant_correspondence_growth.dou_100 M) x) f = 0) → uniform_polynomial_criterion (relation_witness_subsets g M) x →
    ∃ T ∈ theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.co M T c₀ ≠ 0 ∧ F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) c₀ T = x

theorem compatible_images_preserve_relation {𝔲 : Sub r} (D : dist_le_of_observable_family_close g r M 𝔲) (i₀ : Fin D.n) {x y : is_admissible_complex_matrix g r M → ℂ} (h : HomogeneousEliminationData x y) :
    HomogeneousEliminationData (compare_compatible_matrix_images D.α x) (compare_compatible_matrix_images D.α y) := by
  obtain ⟨s, s0, rfl⟩ := h
  refine ⟨s ^ (D.α i₀).degree, pow_ne_zero _ s0, funext fun i => ?_⟩
  simp only [compare_compatible_matrix_images, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← (D.hom i i₀).1, Finsupp.degree_apply]

theorem right_coordinate_ne_zero {κ : Type} {x y : κ → ℂ} (h : HomogeneousEliminationData x y) (i : κ) : y i ≠ 0 ↔ x i ≠ 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  simp [s0]

theorem exists_chart_for_parameter_fiber (eq : graded_polynomial_bound_1 g r M R) {𝔲 : Sub r} (D : dist_le_of_observable_family_close g r M 𝔲) (dg : ∀ i, (D.α i).degree + 1 ≤ R) {p : WittCoordinateLift (g + r)}
    (hp : p ∈ theta_coordinate_value_pow_four_transform g r) (off : uniform_polynomial_criterion (relation_witness_subsets g M) (is_admissible_matrix.co M p)) {c : is_admissible_complex_matrix g r M} (hc : is_admissible_matrix.co M p c ≠ 0) {i₀ : Fin D.n}
    (hi : D.θ p i₀ ≠ 0) {σ : Type} {S ξ : σ → ℂ}
    (rel : ∀ f : MvPolynomial σ ℤ, scalar_extension_condition_1.ClosedProjectiveEmbedding f R (2 ^ R) → aeval S f = 0 → aeval ξ f = 0) (ne : ∀ i, S i ≠ 0 → ξ i ≠ 0)
    {polynomial_index_of_pair : σ} {reindex_sigma_of_admissible : is_admissible_complex_matrix g r M → σ} {h_loc_19286 : Fin D.n → σ} (hz : S polynomial_index_of_pair = galois_equivariant_correspondence_growth.dou_100 M) (hz' : ξ polynomial_index_of_pair = galois_equivariant_correspondence_growth.dou_100 M)
    (hx : S ∘ reindex_sigma_of_admissible = F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) c p) (hy : S ∘ h_loc_19286 = F.exists_intermediate_field_with_indep_generators D.θ i₀ p) :
    ∃ T ∈ theta_coordinate_value_pow_four_transform g r, HomogeneousEliminationData (is_admissible_matrix.co M T) (ξ ∘ reindex_sigma_of_admissible) ∧ D.θ T i₀ ≠ 0 ∧ F.exists_intermediate_field_with_indep_generators D.θ i₀ T = ξ ∘ h_loc_19286 := by
  obtain ⟨𝓔, e1, e2⟩ := eq c
  have p1 : HomogeneousEliminationData (is_admissible_matrix.co M p) (S ∘ reindex_sigma_of_admissible) := hx ▸ projective_ratio_map hc
  have nz : ∀ k, is_admissible_matrix.co M p k ≠ 0 → (ξ ∘ reindex_sigma_of_admissible) k ≠ 0 := fun k h => ne _ ((right_coordinate_ne_zero p1 k).2 h)
  have el : ∀ t : σ → ℂ, (t ∘ fun o : Option (is_admissible_complex_matrix g r M) => o.elim polynomial_index_of_pair reindex_sigma_of_admissible) = fun o => o.elim (t polynomial_index_of_pair) (t ∘ reindex_sigma_of_admissible) :=
    fun t => funext fun o => by cases o <;> rfl
  obtain ⟨T, t1, t2, matrix_submodule_bound_combined⟩ := e2 (ξ ∘ reindex_sigma_of_admissible) (fun f hf => by
      have := rel _ (zero_free_polydisc_rename_2 (e1 f hf).1 fun o => o.elim polynomial_index_of_pair reindex_sigma_of_admissible) (by
        rw [aeval_rename, el, hz, hx]; exact (e1 f hf).2 p hp hc)
      rwa [aeval_rename, el, hz'] at this)
    ⟨off.1.imp fun U h => ⟨h.1, Finset.prod_ne_zero_iff.2 fun k hk => nz _ (Finset.prod_ne_zero_iff.1 h.2 k hk)⟩,
      fun o => (off.2 o).imp fun k => nz _⟩
  have p2 : HomogeneousEliminationData (is_admissible_matrix.co M T) (ξ ∘ reindex_sigma_of_admissible) := matrix_submodule_bound_combined ▸ projective_ratio_map t2
  have m0 : compare_compatible_matrix_images D.α (ξ ∘ reindex_sigma_of_admissible) i₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (nz k fun z =>
    Finset.prod_ne_zero_iff.1 hi k hk (show is_admissible_matrix.co M p k ^ _ = 0 by
      rw [z]; exact zero_pow (Finsupp.mem_support_iff.1 hk)))
  refine ⟨T, t1, p2, (right_coordinate_ne_zero (compatible_images_preserve_relation D i₀ p2) i₀).1 m0, funext fun i => ?_⟩
  have ev : ∀ t : σ → ℂ, aeval t (X (h_loc_19286 i) * rename reindex_sigma_of_admissible (monomial (D.α i₀) (1 : ℤ)) - rename reindex_sigma_of_admissible (monomial (D.α i) 1)) =
      (t ∘ h_loc_19286) i * compare_compatible_matrix_images D.α (t ∘ reindex_sigma_of_admissible) i₀ - compare_compatible_matrix_images D.α (t ∘ reindex_sigma_of_admissible) i := fun t => by
    simp only [map_sub, map_mul, aeval_X, aeval_rename, aeval_monomial, map_one, one_mul, compare_compatible_matrix_images, Function.comp_apply]
  have := rel _ (((((scalar_extension_condition_1.ClosedProjectiveEmbedding.X (h_loc_19286 i)).mul (zero_free_polydisc_rename_2 (zero_free_polydisc_monomial_1 (D.α i₀)) reindex_sigma_of_admissible)).mono (by have := dg i₀; omega) le_rfl).fg_adjoin_and_is_transcendence_basis
    ((zero_free_polydisc_rename_2 (zero_free_polydisc_monomial_1 (D.α i)) reindex_sigma_of_admissible).mono (by have := dg i; omega) le_rfl)).mono le_rfl (by
      have := le_self_pow₀ (one_le_two (α := ℝ)) (show R ≠ 0 by have := dg i; omega)
      linarith)) (by
    rw [ev, hy, sub_eq_zero, ← eq_div_iff ((right_coordinate_ne_zero (compatible_images_preserve_relation D i₀ p1) i₀).2 hi)]
    exact (congrFun (coordinate_estimate_eq (compatible_images_preserve_relation D i₀ p1)) (i, i₀)).symm)
  rw [ev, sub_eq_zero, ← eq_div_iff m0] at this
  exact (congrFun (coordinate_estimate_eq (compatible_images_preserve_relation D i₀ p2)) (i, i₀)).symm.trans this.symm

structure LocalMatrixApproximation (g r M R : ℕ) where
  (𝔲 admissible_subobject : Sub r)
  D : dist_le_of_observable_family_close g r M 𝔲
  D₁ : dist_le_of_observable_family_close g r M admissible_subobject
  (𝔮 𝔟 h_arg_4013 : Lie (g + r))
  (p q : WittCoordinateLift (g + r))
  (m n m' b : ℕ)
  𝒢 : Set (MvPolynomial (Fin m ⊕ Fin D.n) ℤ)
  𝒬 : Set (MvPolynomial (Fin n ⊕ is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M) ℤ)
  a : Fin m' → ℂ
  e₁ : Fin m → Fin m'
  e₂ : Fin n → Fin m'
  e₃ : Fin m'
  (c c' : is_admissible_complex_matrix g r M)
  i : Fin D.n
  i' : Fin D₁.n
  G : ValuationGrowthHypotheses
  l : ComplexMatrixIdentities
  rk : weierstrass_rational_function_3
  eq : graded_polynomial_bound_1 g r M R
  off : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, uniform_polynomial_criterion (relation_witness_subsets g M) (is_admissible_matrix.co M T)
  al : D.NaturalScalarFamilyCondition ∧ D₁.NaturalScalarFamilyCondition
  total_degree_aeval_le_sq : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, D.total_degree_aeval_le_sq T = is_admissible_matrix.exi_111 F.Alg_100 (D.θ T) ∧ D₁.total_degree_aeval_le_sq T = is_admissible_matrix.exi_111 F.Alg_100 (D₁.θ T)
  exists_invariant_of_bounded_degree : ∀ T T', is_admissible_matrix.SmallRangeSequence 𝔮 T → T' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔟 T → is_admissible_matrix.SmallRangeSequence h_arg_4013 T' → coordinate_field_relation_1 F.Alg_100 (D.θ T) (D₁.θ T')
  dg : (∀ i, (D.α i).degree + 1 ≤ R) ∧ ∀ i, (D₁.α i).degree + 1 ≤ R
  sl : LieSubalgebraReduction 𝔮 𝔟 h_arg_4013 admissible_subobject
  hu : bounded_doubled_coordinates g 𝔲 ≤ 𝔟
  hp : is_admissible_matrix.SmallRangeSequence 𝔮 p
  hq : is_admissible_matrix.SmallRangeSequence h_arg_4013 q
  exists_coordinate_slice_degree_lt_three : q ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔟 p
  full : is_admissible_matrix.dyadic_quadratic_valuation_bound 𝔟 p ≤ is_admissible_matrix.dyadic_quadratic_valuation_bound (𝔟 ⊓ witt_lie_lift 𝔲 p) p
  hb : 2 * b ≤ R
  h𝒢 : FiniteMatrixPresentation b 𝒢
  coordinate_pairing : FiniteMatrixPresentation b 𝒬
  pair : ∀ p ∈ theta_coordinate_value_pow_four_transform g r, ∀ p' ∈ theta_coordinate_value_pow_four_transform g r, (∀ F ∈ 𝒬, aeval (Sum.elim (a ∘ e₂) fun k : is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M =>
    is_admissible_matrix.co M p k.1 * is_admissible_matrix.co M p' k.2) F = 0) ↔ ∃ δ ∈ iterated_ratio_analytic_criterion g r M, ∃ δ' ∈ iterated_ratio_analytic_criterion g r M,
      is_admissible_matrix.SmallRangeSequence 𝔮 (arithmeticAction_1 δ.1 p) ∧ is_admissible_matrix.SmallRangeSequence h_arg_4013 (arithmeticAction_1 δ'.1 p') ∧ arithmeticAction_1 δ'.1 p' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔟 (arithmeticAction_1 δ.1 p)
  alg : ∀ i, a i ∈ F.Alg_100
  dou_100 : a e₃ = galois_equivariant_correspondence_growth.dou_100 M
  mem : p ∈ EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 (a ∘ e₁)
  off_diagonal_entry_eq_zero : ¬ D.theta_locus_at (EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 (a ∘ e₁)) p
  ne : is_admissible_matrix.co M p c ≠ 0 ∧ is_admissible_matrix.co M q c' ≠ 0 ∧ D.θ p i ≠ 0 ∧ D₁.θ q i' ≠ 0

theorem chart_bound_le_of_column_choice (G : ValuationGrowthHypotheses) {𝔲 : Sub r} {D : dist_le_of_observable_family_close g r M 𝔲} (al : D.NaturalScalarFamilyCondition) {T τ : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r)
    (h : τ ∈ D.exists_column_choice_for_det_product F.Alg_100 T) : D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le τ) ≤ D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le T) :=
  D.support_bound_mono G ((al.1.least τ h.1).2 ⟨(al.1.least T hT).1.1,
    ((G.f.finite_place_chordal_laws _ _ _ D.θ D.𝒯 _ _ _ _ D.model al.1).2.1 F.Alg_100 inferInstance T hT).1 h⟩)

namespace LocalMatrixApproximation
variable (s : LocalMatrixApproximation g r M R)
def x : is_admissible_complex_matrix g r M → ℂ := F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) s.c s.p
def x' : is_admissible_complex_matrix g r M → ℂ := F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) s.c' s.q
def y : Fin s.D.n → ℂ := F.exists_intermediate_field_with_indep_generators s.D.θ s.i s.p
def y' : Fin s.D₁.n → ℂ := F.exists_intermediate_field_with_indep_generators s.D₁.θ s.i' s.q

theorem exists_quartic_duplication_matrix {T T' : WittCoordinateLift (g + r)} (h : is_admissible_matrix.SmallRangeSequence s.𝔮 T) (h' : is_admissible_matrix.SmallRangeSequence s.h_arg_4013 T') (w : T' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses s.𝔟 T)
    (v : T ∈ EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) s.D.θ s.𝒢 (s.a ∘ s.e₁)) (lo : s.p ∈ s.D.exists_column_choice_for_det_product F.Alg_100 T)
    (sd : s.D₁.mollify_support_and_fderiv (s.D₁.map_aeval_eq_zero_of_ker_le T') ≤ s.D₁.mollify_support_and_fderiv (s.D₁.map_aeval_eq_zero_of_ker_le s.q) + s.D₁.total_degree_aeval_le_sq T') : s.D.total_degree_aeval_le_sq T = 0 ∧ s.D₁.total_degree_aeval_le_sq T' = 0 := by
  have r1 := rank_le_of_algebraic_relation s.rk (s.D.eval_ne_zero_iff_eventually h.1) (s.D₁.eval_ne_zero_iff_eventually h'.1) (s.exists_invariant_of_bounded_degree T T' h w h')
  rw [← (s.total_degree_aeval_le_sq T h.1).1, ← (s.total_degree_aeval_le_sq T' h'.1).2] at r1
  suffices z : s.D.total_degree_aeval_le_sq T = 0 from ⟨z, by omega⟩
  by_contra z
  refine s.off_diagonal_entry_eq_zero ⟨s.D.exists_column_choice_for_det_product F.Alg_100 T, ((s.G.f.binary_polynomial_1 _ _ _ s.D.θ s.D.𝒯 s.D.model).2 (s.al.1.1.sub _ s.al.1.1.top).2 F.Alg_100
    inferInstance T h.1).1, lo, point_closure_subset_closed ((filtration_family_bound _ s.D.θ s.h𝒢 le_rfl (a := s.a ∘ s.e₁) fun i => s.alg _).ofl_100
      subset_rfl) v,
    Nat.one_le_iff_ne_zero.2 z, fun τ hτ => (chart_bound_le_of_column_choice s.G s.al.1 h.1 hτ).trans ?_⟩
  show _ ≤ s.D.mollify_support_and_fderiv (s.D.map_aeval_eq_zero_of_ker_le s.p) + s.D.total_degree_aeval_le_sq T
  obtain ⟨a1, a2, -⟩ := s.l.modular_compatibility_1 g r _ _ _ _ _ _ _ s.sl s.hu h w h'
  obtain ⟨evr_100, blm_100, -⟩ := s.l.modular_compatibility_1 g r _ _ _ _ _ _ _ s.sl s.hu s.hp s.exists_coordinate_slice_degree_lt_three s.hq
  have c1 := s.hp.twice_valuation_bound_eq_lift_add_finrank s.l h
  have c2 := s.hq.twice_valuation_bound_eq_lift_add_finrank s.l h'
  have curve_point_vanishing_of_fiber_hypotheses := dyadic_bound_mono (inf_le_left : s.𝔟 ⊓ witt_lie_lift s.𝔲 T ≤ s.𝔟) T
  have integer_ring_criterion_of_saturation := s.full
  have d1 := dist_le_of_observable_family_close.finrank_eq_lift_bound s.l s.al.1 h.1
  have d2 := dist_le_of_observable_family_close.finrank_eq_lift_bound s.l s.al.1 s.hp.1
  have d3 := dist_le_of_observable_family_close.finrank_eq_lift_bound s.l s.al.2 h'.1
  have analytic_complexity_bound := dist_le_of_observable_family_close.finrank_eq_lift_bound s.l s.al.2 s.hq.1
  omega

theorem gen {σ : Type} [Fintype σ] {S : σ → ℂ} {I : Ideal (MvPolynomial σ ℂ)} (hI : eval_valuation_subring_compatibility R S I)
    (ia : Fin s.m' → σ) (reindex_sigma_of_admissible h_loc_2788 : is_admissible_complex_matrix g r M → σ) (h_loc_19286 : Fin s.D.n → σ)
    (h_arg_5471 : Fin s.D₁.n → σ) (ha : S ∘ ia = s.a) (hx : S ∘ reindex_sigma_of_admissible = s.x) (hx' : S ∘ h_loc_2788 = s.x') (hy : S ∘ h_loc_19286 = s.y)
    (hy' : S ∘ h_arg_5471 = s.y') (algebraic_relation_of_cofinite_specializations : ∀ i, X (ia i) - C (s.a i) ∈ I) :
    ∃ (ξ : σ → ℂ) (T T' : WittCoordinateLift (g + r)), (∀ P ∈ I, eval ξ P = 0) ∧ (∀ P, Over F.Alg_100 P → eval ξ P = 0 → P ∈ I) ∧
      is_admissible_matrix.SmallRangeSequence s.𝔮 T ∧ is_admissible_matrix.SmallRangeSequence s.h_arg_4013 T' ∧ T' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses s.𝔟 T ∧ T ∈ EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) s.D.θ s.𝒢 (s.a ∘ s.e₁) ∧
      s.p ∈ s.D.exists_column_choice_for_det_product F.Alg_100 T ∧ (s.D.θ T s.i ≠ 0 ∧ F.exists_intermediate_field_with_indep_generators s.D.θ s.i T = ξ ∘ h_loc_19286) ∧
      s.D₁.θ T' s.i' ≠ 0 ∧ F.exists_intermediate_field_with_indep_generators s.D₁.θ s.i' T' = ξ ∘ h_arg_5471 := by
  obtain ⟨ξ, z, adjoin_image_eq_top_of_base_change⟩ := s.G.f.siegel_polynomial_condition_3 σ I F.Alg_100 hI.1 countable_set_of_algebraic_numbers
  replace z : ∀ P ∈ I, eval ξ P = 0 := fun P h => (mem_zeroLocus_iff.1 z P h :)
  have rel : ∀ f : MvPolynomial σ ℤ, scalar_extension_condition_1.ClosedProjectiveEmbedding f R (2 ^ R) → aeval S f = 0 → aeval ξ f = 0 := fun f a b =>
    (eval_map_int_eq_aeval ξ f).symm.trans (z _ (hI.2.2 f a b))
  have ne : ∀ i, S i ≠ 0 → ξ i ≠ 0 := fun i h k =>
    h ((eval_X i).symm.trans (hI.2.1 _ (adjoin_image_eq_top_of_base_change _ (variable_over_subfield _ i) ((eval_X i).trans k))))
  have complex_linear_part_basis : ξ ∘ ia = s.a := funext fun i => by simpa [sub_eq_zero] using z _ (algebraic_relation_of_cofinite_specializations i)
  have map_zeta_ratio_inv_action : S (ia s.e₃) = _ := (congrFun ha s.e₃).trans s.dou_100
  have determinant_product_equations_of_fintype : ξ (ia s.e₃) = _ := (congrFun complex_linear_part_basis s.e₃).trans s.dou_100
  obtain ⟨T, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := exists_chart_for_parameter_fiber s.eq s.D s.dg.1 s.hp.1 (s.off _ s.hp.1) s.ne.1 s.ne.2.2.1 rel ne map_zeta_ratio_inv_action determinant_product_equations_of_fintype hx hy
  obtain ⟨T', u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := exists_chart_for_parameter_fiber s.eq s.D₁ s.dg.2 s.hq.1 (s.off _ s.hq.1) s.ne.2.1 s.ne.2.2.2 rel ne map_zeta_ratio_inv_action determinant_product_equations_of_fintype hx' hy'
  have evr_100 := s.hb
  have pp : ∀ {x y x' y' : is_admissible_complex_matrix g r M → ℂ}, HomogeneousEliminationData x y → HomogeneousEliminationData x' y' →
      HomogeneousEliminationData (fun k : is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M => x k.1 * x' k.2) fun k => y k.1 * y' k.2 := by
    rintro x _ x' _ ⟨c, c0, rfl⟩ ⟨c', h_loc_2249, rfl⟩
    exact ⟨c * c', mul_ne_zero c0 h_loc_2249, funext fun k => mul_mul_mul_comm _ _ _ _⟩
  obtain ⟨δ, d1, δ', d2, d3, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc⟩ := (s.pair T t1 T' u1).1 fun P hP => by
    obtain ⟨zero_free_polydisc_iff_ring_bifiltration, k, hk⟩ := s.coordinate_pairing P hP
    have ev : ∀ t : σ → ℂ, aeval t (aeval (Sum.elim (fun i => X (ia (s.e₂ i))) fun k : is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M =>
        (X (reindex_sigma_of_admissible k.1) * X (h_loc_2788 k.2) : MvPolynomial σ ℤ)) P) =
        aeval (Sum.elim ((t ∘ ia) ∘ s.e₂) fun k : is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M => (t ∘ reindex_sigma_of_admissible) k.1 * (t ∘ h_loc_2788) k.2) P := fun t => by
      rw [comp_aeval_apply]
      refine congrArg (fun u => aeval u P) (funext fun i => ?_)
      rcases i with i | i <;> simp
    rw [← weighted_homogeneous_eval_proportional _ hk (pp t2 mem_subfield_of_algebraic_sequence), ← complex_linear_part_basis, ← ev]
    refine rel _ (closed_embedding_of_bounds_le (b' := s.b) ((zero_free_polydisc_iff_ring_bifiltration.comp (E := 2) le_rfl ?_).mono le_rfl (by simp)) evr_100 (by omega)) ?_
    · rintro (i | i)
      exacts [(scalar_extension_condition_1.ClosedProjectiveEmbedding.X _).mono one_le_two le_rfl, ((scalar_extension_condition_1.ClosedProjectiveEmbedding.X _).mul (scalar_extension_condition_1.ClosedProjectiveEmbedding.X _)).mono le_rfl (one_mul _).le]
    · rw [ev, ha, hx, hx', x, x', weighted_homogeneous_eval_proportional _ hk (pp (projective_ratio_map s.ne.1) (projective_ratio_map s.ne.2.1))]
      exact (s.pair _ s.hp.1 _ s.hq.1).2 ⟨1, one_mem _, 1, one_mem _, by
        simpa only [one_matrix_action] using And.intro s.hp (And.intro s.hq s.exists_coordinate_slice_degree_lt_three)⟩ P hP
  have bracket_quadratic_form_le := s.D.arithmetic_action_compatibility s.G s.l d1 t1
  have definable_formula_exists_arrays := s.D₁.arithmetic_action_compatibility s.G s.l d2 u1
  have eva_104 : HomogeneousEliminationData (s.D.θ T) (ξ ∘ h_loc_19286) := integral_base_of_positive_level ▸ projective_ratio_map matrix_submodule_bound_combined
  have definable_exists_finite_coefficient_data : HomogeneousEliminationData (s.D.θ s.p) (S ∘ h_loc_19286) := by rw [hy]; exact projective_ratio_map s.ne.2.2.1
  refine ⟨ξ, _, _, z, adjoin_image_eq_top_of_base_change, d3, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc, ⟨d3.1, fun P hP => ?_⟩, ⟨s.hp.1, ?_⟩, ⟨(right_coordinate_ne_zero bracket_quadratic_form_le _).2 matrix_submodule_bound_combined,
    Eq.trans (funext fun i => congrFun (coordinate_estimate_eq bracket_quadratic_form_le) (i, s.i)) integral_base_of_positive_level⟩, (right_coordinate_ne_zero definable_formula_exists_arrays _).2 triple_sub_one_mul_eq_zero,
    Eq.trans (funext fun i => congrFun (coordinate_estimate_eq definable_formula_exists_arrays) (i, s.i')) u4⟩
  · obtain ⟨zero_free_polydisc_iff_ring_bifiltration, k, hk⟩ := s.h𝒢 P hP
    have ev : ∀ t : σ → ℂ, aeval t (rename (Sum.elim (ia ∘ s.e₁) h_loc_19286) P) =
        aeval (Sum.elim ((t ∘ ia) ∘ s.e₁) (t ∘ h_loc_19286)) P := fun t => by
      rw [aeval_rename, Sum.comp_elim]
      rfl
    rw [weighted_homogeneous_eval_proportional _ hk bracket_quadratic_form_le, ← weighted_homogeneous_eval_proportional _ hk eva_104, ← complex_linear_part_basis, ← ev]
    refine rel _ (closed_embedding_of_bounds_le (zero_free_polydisc_rename_2 zero_free_polydisc_iff_ring_bifiltration _) (by omega) (by omega)) ?_
    rw [ev, ha, weighted_homogeneous_eval_proportional _ hk definable_exists_finite_coefficient_data]
    exact s.mem.2 P hP
  · rintro _ ⟨k, P, hk, o, rfl⟩ h
    have := hI.2.1 _ (adjoin_image_eq_top_of_base_change _ (polynomial_over_rename o h_loc_19286) (by rw [eval_rename, homogeneous_eval_zero_iff hk eva_104, ← homogeneous_eval_zero_iff hk bracket_quadratic_form_le]; exact h))
    rwa [eval_rename, homogeneous_eval_zero_iff hk definable_exists_finite_coefficient_data] at this

theorem block_perturbation_estimate {σ : Type} {S ξ : σ → ℂ} {I : Ideal (MvPolynomial σ ℂ)} (hI : eval_valuation_subring_compatibility R S I)
    (adjoin_image_eq_top_of_base_change : ∀ P, Over F.Alg_100 P → eval ξ P = 0 → P ∈ I) {j : σ} (h : ξ j ∈ F.Alg_100) : X j - C (S j) ∈ I := by
  have m := adjoin_image_eq_top_of_base_change _ (over_variable_sub_constant j h) (by simp)
  have e : S j = ξ j := by simpa [sub_eq_zero] using hI.2.1 _ m
  rwa [e]

theorem right_coordinate_mem_ideal {I} (hI : eval_valuation_subring_compatibility R (Sum.elim (Sum.elim s.a s.y') (Sum.elim (Sum.elim s.x s.x') s.y)) I)
    (algebraic_relation_of_cofinite_specializations : ∀ i, X (.inl i) - C (Sum.elim s.a s.y' i) ∈ I) (j : Fin s.D.n) : X (.inr (.inr j)) - C (s.y j) ∈ I := by
  obtain ⟨ξ, T, T', z, adjoin_image_eq_top_of_base_change, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, ⟨-, iterate_ack_le_higher_ack⟩, a7, iterate_ack_six_le_ack_eight⟩ := s.gen hI (fun i => .inl (.inl i))
    (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inl (.inr i))) (fun i => .inr (.inr i)) (fun i => .inl (.inr i))
    rfl rfl rfl rfl rfl fun i => algebraic_relation_of_cofinite_specializations (.inl i)
  have e : F.exists_intermediate_field_with_indep_generators s.D₁.θ s.i' T' = s.y' := iterate_ack_six_le_ack_eight.trans (funext fun i => by simpa [sub_eq_zero] using z _ (algebraic_relation_of_cofinite_specializations (.inr i)))
  have k := (s.exists_quartic_duplication_matrix a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack (le_add_right (chart_bound_le_of_column_choice s.G s.al.2 s.hq.1 ⟨a2.1, by
    rintro _ ⟨k, P, hk, -, rfl⟩ h
    exact (homogeneous_eval_zero_iff hk (projective_ratio_map a7)).1 (by rw [e]; exact (homogeneous_eval_zero_iff hk (projective_ratio_map s.ne.2.2.2)).2 h)⟩))).1
  rw [(s.total_degree_aeval_le_sq T a1.1).1, minor_zero_iff_ratios_mem s.rk (s.D.eval_ne_zero_iff_eventually a1.1)] at k
  exact block_perturbation_estimate hI adjoin_image_eq_top_of_base_change (j := .inr (.inr j)) ((congrFun iterate_ack_le_higher_ack j).subst (motive := (· ∈ F.Alg_100)) (k s.i j))

theorem coordinate_sub_const_mem_ideal (distinguished_group_element : ∀ j, s.y j ∈ F.Alg_100) {I}
    (hI : eval_valuation_subring_compatibility R (Sum.elim (Sum.elim s.a s.y) (Sum.elim (Sum.elim s.x s.x') s.y')) I)
    (algebraic_relation_of_cofinite_specializations : ∀ i, X (.inl i) - C (Sum.elim s.a s.y i) ∈ I) (j : Fin s.D₁.n) : X (.inr (.inr j)) - C (s.y' j) ∈ I := by
  obtain ⟨ξ, T, T', z, adjoin_image_eq_top_of_base_change, a1, a2, a3, -, -, ⟨iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩, -, iterate_ack_six_le_ack_eight⟩ := s.gen hI (fun i => .inl (.inl i))
    (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inl (.inr i))) (fun i => .inl (.inr i)) (fun i => .inr (.inr i))
    rfl rfl rfl rfl rfl fun i => algebraic_relation_of_cofinite_specializations (.inl i)
  have e : F.exists_intermediate_field_with_indep_generators s.D.θ s.i T = s.y := iterate_ack_le_higher_ack.trans (funext fun i => by simpa [sub_eq_zero] using z _ (algebraic_relation_of_cofinite_specializations (.inr i)))
  have k := rank_le_of_algebraic_relation s.rk (s.D.eval_ne_zero_iff_eventually a1.1) (s.D₁.eval_ne_zero_iff_eventually a2.1) (s.exists_invariant_of_bounded_degree T T' a1 a3 a2)
  rw [(minor_zero_iff_ratios_mem s.rk (s.D.eval_ne_zero_iff_eventually a1.1)).2 fun c i => (congrFun (coordinate_estimate_eq (projective_ratio_map iterate_two_pow_le_ack)) (i, c)).subst
    (motive := (· ∈ F.Alg_100)) (by rw [e]; exact div_mem (distinguished_group_element i) (distinguished_group_element c)), Nat.le_zero,
    minor_zero_iff_ratios_mem s.rk (s.D₁.eval_ne_zero_iff_eventually a2.1)] at k
  exact block_perturbation_estimate hI adjoin_image_eq_top_of_base_change (j := .inr (.inr j)) ((congrFun iterate_ack_six_le_ack_eight j).subst (motive := (· ∈ F.Alg_100)) (k s.i' j))

def cubic_splitting_height_estimate (R' : ℕ) : Set (MvPolynomial (Fin s.m' ⊕ Fin s.D₁.n) ℤ) := {P | (scalar_extension_condition_1.ClosedProjectiveEmbedding P R' (2 ^ R') ∧
  ∃ k : ℕ, P.IsWeightedHomogeneous (wt _ _) k) ∧ aeval (Sum.elim s.a (s.D₁.θ s.q)) P = 0}

theorem lift (g_of_lefschetz_and_symmetric_operators : polynomial_pair_relation) (hR : ContainsSpecialLinear_1 R) (c1 : Fintype.card (Fin s.m' ⊕ Fin s.D₁.n) ≤ R)
    (c2 : Fintype.card ((is_admissible_complex_matrix g r M ⊕ is_admissible_complex_matrix g r M) ⊕ Fin s.D.n) ≤ R) :
    ¬ s.D₁.theta_locus_at (EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) s.D₁.θ (s.cubic_splitting_height_estimate (E 3 R)) s.a) s.q := by
  rintro ⟨W, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient, h_le_6298⟩
  obtain ⟨pr, hz, -⟩ := ((s.G.f.siegel_field _ _ _ s.D₁.θ s.D₁.𝒯 s.D₁.model).2 s.i').1 W tez_100 ⟨_, twm_100, s.ne.2.2.2⟩
  have map_tensor_action_1 : ∀ P, P ∈ F.vanishing_of_homogeneous_saturation s.D₁.θ s.i' W ↔ ∀ τ ∈ W, s.D₁.θ τ s.i' ≠ 0 → eval (F.exists_intermediate_field_with_indep_generators s.D₁.θ s.i' τ) P = 0 := fun P =>
    ⟨fun h τ a b => (mem_vanishingIdeal_iff.1 h _ ⟨τ, ⟨a, b⟩, rfl⟩ :),
      fun h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, ⟨a, b⟩, rfl⟩; exact h τ a b)⟩
  obtain ⟨I, hI, exi_145⟩ := g_of_lefschetz_and_symmetric_operators _ _ R hR c1 c2 (Sum.elim s.a s.y') (Sum.elim (Sum.elim s.x s.x') s.y)
    ((F.vanishing_of_homogeneous_saturation s.D₁.θ s.i' W).comap (sum_mul_map_sub_sum s.a)) ⟨Ideal.comap_isPrime _ _, fun P h =>
      (eval_partial_substitution _ _ P).symm.trans ((map_tensor_action_1 _).1 (Ideal.mem_comap.1 h) _ twm_100 s.ne.2.2.2),
      fun f a b => Ideal.mem_comap.2 <| (map_tensor_action_1 _).2 fun τ t1 t2 => by
        obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := polynomial_embedding_bound scalar_extension_condition_1.level_subgroup.ana_101 a s.i'
        have signed_prime_index : Le 0 (E 2 R) (E 2 R) := Le.measure_singleton_eq_zero le_rfl
        rw [eval_partial_substitution, eval_map_int_eq_aeval, ← projection_eq_of_bracket_eq_zero _ _ (div_self t2), weighted_homogeneous_eval_proportional _ p2 (projective_ratio_map t2)]
        refine (analytic_tensor_entry t1).2 P ⟨⟨p1.mono (PolynomialMatrix_4.con_101 hR (signed_prime_index.add signed_prime_index).mono) ?_, _, p2⟩, ?_⟩
        · refine (Nat.cast_le.2 (le_trans (PolynomialMatrix_4.con_101 (k := 2) hR (Le.mono (j := 5) ?_))
            Nat.lt_two_pow_self.le)).trans_eq (by push_cast; rfl)
          exact Le.mul (Le.add (Le.measure_singleton_eq_zero le_rfl) Le.exists_exponential_counting_parameters) (Le.mul (Le.pow (signed_prime_index.add Le.exists_exponential_counting_parameters) (Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations 2 c1)))
            (Le.pow Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero le_rfl)))
        · rw [← weighted_homogeneous_eval_proportional _ p2 (projective_ratio_map s.ne.2.2.2), projection_eq_of_bracket_eq_zero _ _ (div_self s.ne.2.2.2)]
          exact b⟩
  obtain ⟨ξ, T, T', z, adjoin_image_eq_top_of_base_change, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, -, a7, iterate_ack_six_le_ack_eight⟩ := s.gen hI (fun i => .inl (.inl i))
    (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inl (.inr i))) (fun i => .inr (.inr i)) (fun i => .inl (.inr i))
    rfl rfl rfl rfl rfl fun i => by
      have := (exi_145 (X (.inl i) - C (s.a i))).2 (by simp [Ideal.mem_comap, sum_mul_map_sub_sum])
      rwa [map_sub, rename_X, rename_C] at this
  have up : ∀ Q, rename (fun i => Sum.inl (Sum.inr i)) Q ∈ I ↔ Q ∈ F.vanishing_of_homogeneous_saturation s.D₁.θ s.i' W := fun Q => by
    have := exi_145 (rename Sum.inr Q)
    rw [rename_rename, Ideal.mem_comap, sum_mul_map_sub_sum, bind₁_rename, Sum.elim_comp_inr, bind₁_X_left] at this
    exact this
  have m1 : T' ∈ W := hz.subset ⟨a2.1, fun Q hQ k hk => (homogeneous_eval_zero_iff hk (projective_ratio_map a7)).1 (by
    rw [iterate_ack_six_le_ack_eight, ← eval_rename]; exact z _ ((up Q).2 hQ))⟩
  have dot_product_singleton_words : s.D₁.mollify_support_and_fderiv W ≤ s.D₁.total_degree_aeval_le_sq T' := s.D₁.support_bound_mono s.G fun τ t => ⟨(hz.superset t).1, by
    rintro _ ⟨k, Q, hk, o, rfl⟩ h
    exact (hz.superset t).2 Q ((up Q).1 (adjoin_image_eq_top_of_base_change _ (polynomial_over_rename o _) (by
      rw [eval_rename, ← iterate_ack_six_le_ack_eight]; exact (homogeneous_eval_zero_iff hk (projective_ratio_map a7)).2 h))) k hk⟩
  have := (s.exists_quartic_duplication_matrix a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack ((h_le_6298 T' m1).trans (Nat.add_le_add_left dot_product_singleton_words _))).2
  exact absurd (invariant_period_coefficient.trans dot_product_singleton_words) (by omega)

end LocalMatrixApproximation
end differentiable_function_integral_estimate.P
