import P.BoundedPolynomialSpecialization_M85094
import P.ExistsFractionOfAdjoinEq_M52390
import P.UniformPolynomialBound_M34645
import P.ExistsExponentialCountingParameters_M66790
import P.LocalOrbitComparison_M84186

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.K.NormalizedWeightCoordinates
open MvPolynomial finite_scale_index.W finite_scale_index.W.IntegralPolynomials_2 finite_scale_index.polynomial_differential_condition_15.A finite_scale_index.polynomial_differentiation_condition_1.field_predicate
variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {e Δ : ℕ} [IsDomain (BoundedProductRing Y 1 z)]

theorem exists_finite_order_perturbation (hd : PolynomialGrowthFiltration Y 1 z e Δ) : ∃ a : Option (Fin (e + 1)) × κ → ℂ, coordinate_linear_map_2 Y z a := by
  classical
  obtain ⟨M, -, m⟩ := proj (τ := Fin (e + 1)) (fun i => bilinear_indexed_matrix Y 1 z (X i)) ((e + 1) * (Δ * (e + 1) ^ e)) (fun M i => by
    obtain ⟨F, pair_eq_code_of_equality, f1, -, f2⟩ := count_1 hd 1 (fun o => o.elim (X i) (affine_lie_morphism_of_torsion_fixed M X)) fun o =>
      o.rec (isHomogeneous_X ℂ i) (polynomial_lift_weighted_homogeneous 1 M X (isHomogeneous_X ℂ))
    rw [mul_one, show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 from extend_one_1] at f1
    have := aeval_vanishes_of_map_eq_zero (bilinear_indexed_matrix Y 1 z) (eval_germ_of_proportional_coordinates.2 f2)
    simp only [map_polynomial_lift] at this
    exact ⟨F, pair_eq_code_of_equality, f1, this⟩) Finset.univ
  refine ⟨fun p => p.1.elim 0 fun j => M j p.2, fun T t s => gen T fun i => m T t (fun j => ?_) i (Finset.mem_univ i)⟩
  simpa [affine_lie_morphism_of_torsion_fixed, sum_mul_map_sub_sum, L] using s j

theorem exists_finite_bihomogeneous_relations (hd : PolynomialGrowthFiltration Y 1 z e Δ) {γ : Fin (e + 1) → BoundedProductRing Y 1 z} (hγ : AlgebraicIndependent ℂ γ) {R : ℕ} (r1 : 16 ≤ R) (r2 : e + 1 ≤ R)
    (add_le_mul_add_div : Δ * (e + 1) ^ e ≤ R) : ∃ δ ≤ Δ * (e + 1) ^ e, ∃ D : MvPolynomial κ ℂ, D.IsHomogeneous δ ∧ bilinear_indexed_matrix Y 1 z D ≠ 0 ∧
      ∀ x, (exists_fraction_of_adjoin_eq (bilinear_indexed_matrix Y 1 z)).IsIntegralElem x → ∃ (m : ℕ) (c T : Fin m → _), (∀ a, (T a).totalDegree ≤ (ack 5)^[7] R + R ∧
        grid_data_condition (bilinear_indexed_matrix Y 1 z) (T a) D) ∧ x = exists_fraction_of_adjoin_eq (bilinear_indexed_matrix Y 1 z) (∑ a, T a * c a) / exists_fraction_of_adjoin_eq (bilinear_indexed_matrix Y 1 z) D := by
  obtain ⟨a, nn⟩ := exists_finite_order_perturbation hd
  let _ := (aeval (sum_mul_map_sub_sum Y z a) : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin (e + 1)) ℂ) (BoundedProductRing Y 1 z) := IsScalarTower.of_algebraMap_eq fun r => ((aeval _).commutes r).symm
  have : FaithfulSMul (MvPolynomial (Fin (e + 1)) ℂ) (BoundedProductRing Y 1 z) := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraic_independent_of_generation _ _ hγ nn 0).1
  have : Algebra.IsIntegral (MvPolynomial (Fin (e + 1)) ℂ) (BoundedProductRing Y 1 z) := ⟨nn.int⟩
  have : Algebra.FiniteType ℂ (BoundedProductRing Y 1 z) := .of_surjective (bilinear_indexed_matrix Y 1 z) bilinear_matrix_surjective
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℂ (MvPolynomial (Fin (e + 1)) ℂ) (BoundedProductRing Y 1 z)
  have : Module.Finite (MvPolynomial (Fin (e + 1)) ℂ) (BoundedProductRing Y 1 z) := Algebra.IsIntegral.finite
  obtain ⟨b, hb⟩ := exists_bounded_conjugate_fields (P := MvPolynomial (Fin (e + 1)) ℂ) (fun i => bilinear_indexed_matrix Y 1 z (X i)) fun T hT => gen (T.restrictScalars ℂ) hT
  obtain ⟨-, n, n1, H, local_congruence_of_intertwining, exists_monic_division_degree_bound⟩ := exists_map_of_cone_preserving hd _ hγ 1 (L (weighted_coloring_bound a b)) (fun o => by rw [extend_one_1]; exact linear_form_is_homogeneous_3 _ o) nn
  have tr : ∀ H, (optionEquivLeft ℂ _ H).aeval (bilinear_indexed_matrix Y 1 z (L (weighted_coloring_bound a b) none)) = bilinear_indexed_matrix Y 1 z (aeval (L (weighted_coloring_bound a b)) H) := fun H => by
    refine (opt _ _ H).trans ?_
    rw [comp_aeval_apply]
    exact congrArg (aeval · H) (funext fun o => by cases o <;> rfl)
  have hb := hb (bilinear_indexed_matrix Y 1 z (L (weighted_coloring_bound a b) none)) (by
    simp only [L, map_sum, algebraMap_smul, ← smul_eq_C_mul, map_smul]
    rfl) (exists_fraction_of_adjoin_eq (bilinear_indexed_matrix Y 1 z) (L (weighted_coloring_bound a b) none)) rfl
  have valuation_int_eq_one_of_not_dvd_1 := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin (e + 1)) ℂ) (bilinear_indexed_matrix Y 1 z (L (weighted_coloring_bound a b) none))
  have ir := minpoly.irreducible valuation_int_eq_one_of_not_dvd_1
  have z0 := (tr H).trans ((exists_monic_division_degree_bound H).2 dvd_rfl)
  rw [Polynomial.eq_of_monic_of_associated (minpoly.monic valuation_int_eq_one_of_not_dvd_1) local_congruence_of_intertwining.mon (associated_of_dvd_dvd (minpoly.isIntegrallyClosed_dvd valuation_int_eq_one_of_not_dvd_1 z0) (by
    obtain ⟨F, hF⟩ := (optionEquivLeft ℂ _).surjective (minpoly (MvPolynomial (Fin (e + 1)) ℂ) (bilinear_indexed_matrix Y 1 z (L (weighted_coloring_bound a b) none)))
    rw [← hF]
    exact map_dvd _ ((exists_monic_division_degree_bound F).1 (by rw [← tr, hF, minpoly.aeval]))))] at hb ir
  have t2 : ∀ H, (optionEquivLeft ℂ _ H).aeval (exists_fraction_of_adjoin_eq (bilinear_indexed_matrix Y 1 z) (L (weighted_coloring_bound a b) none)) = exists_fraction_of_adjoin_eq (bilinear_indexed_matrix Y 1 z) (aeval (L (weighted_coloring_bound a b)) H) := fun H =>
    (Polynomial.aeval_algebraMap_apply _ _ _).trans (congrArg _ (tr H))
  have fa : ∀ g, exists_fraction_of_adjoin_eq (bilinear_indexed_matrix Y 1 z) (aeval (fun j => L a (some j)) g) = algebraMap (MvPolynomial (Fin (e + 1)) ℂ) _ g := fun g =>
    (congrArg (algebraMap (BoundedProductRing Y 1 z) _) (comp_aeval_apply _ (bilinear_indexed_matrix Y 1 z) g)).trans (IsScalarTower.algebraMap_apply _ (BoundedProductRing Y 1 z) _ g).symm
  have no := bounded_polynomial_specialization (b := (ack 5)^[7] R) (exists_fraction_of_adjoin_eq (bilinear_indexed_matrix Y 1 z) (L (weighted_coloring_bound a b) none)) _ r1 (by simpa using r2) (FaithfulSMul.algebraMap_injective _ _)
    local_congruence_of_intertwining.mon ir (by rw [local_congruence_of_intertwining.deg]; omega) (fun i => (local_congruence_of_intertwining.co i).totalDegree_le.trans (by omega)) ((t2 H).trans (finrank_map_of_injective_on.2 ((exists_monic_division_degree_bound H).2 dvd_rfl))) le_rfl
  rw [← option_equiv_left_pderiv_none, t2] at hb no
  refine ⟨n - 1, by omega, _, homogeneous_linear_substitution (weighted_coloring_bound a b) (IsHomogeneous.pderiv (i := none) (φ := H) (by
    simpa only [extend_one_1, mul_one, IsHomogeneous] using local_congruence_of_intertwining.hom)), fun e0 => ?_, fun x ⟨p, p1, p2⟩ => ?_⟩
  · have h1 := map_dvd (optionEquivLeft ℂ _) ((exists_monic_division_degree_bound _).1 e0)
    have h2 := (local_congruence_of_intertwining.deg ▸ local_congruence_of_intertwining.pos).ne'
    rw [option_equiv_left_pderiv_none] at h1
    exact h2 (Polynomial.derivative_eq_zero.1 (Polynomial.eq_zero_of_dvd_of_natDegree_lt h1 (Polynomial.natDegree_derivative_lt h2)))
  have hx : IsIntegral (MvPolynomial (Fin (e + 1)) ℂ) x := isIntegral_trans (A := BoundedProductRing Y 1 z) x
    ⟨p.map (bilinear_indexed_matrix Y 1 z).toRingHom, p1.map _, (Polynomial.eval₂_map _ _ _).trans p2⟩
  obtain ⟨g, rfl⟩ := hb x hx
  obtain ⟨m, c, w, rfl⟩ := Submodule.mem_span_set'.1 (no g hx)
  refine ⟨m, fun t => aeval (fun j => L a (some j)) (c t), fun t => ∑ i, aeval (fun j => L a (some j)) ((w t).1 i) *
    L (weighted_coloring_bound a b) none ^ (i : ℕ), fun t => ⟨totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (add_le_add
      ((base_change_of_transcendence_basis (fun j => linear_form_is_homogeneous_3 a _) _).trans ((w t).2.2 i)) (((linear_form_is_homogeneous_3 _ _).pow _).totalDegree_le.trans ?_)), ?_⟩, congrArg (· / _) ?_⟩
  · have := i.2.trans_eq local_congruence_of_intertwining.deg
    omega
  · obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (w t).2.1
    refine ⟨q.map (aeval fun j => L a (some j)).toRingHom, bracket_quadratic_form_le.map _, ?_⟩
    rw [Polynomial.eval₂_map, show RingHom.comp _ _ = algebraMap (MvPolynomial (Fin (e + 1)) ℂ) _ from RingHom.ext fa]
    simpa only [map_sum, map_mul, map_pow, fa, Algebra.smul_def] using definable_formula_exists_arrays
  · simp only [map_sum, map_mul, map_pow, fa, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Algebra.smul_def, map_mul]; ring

theorem ackermann_polynomial_bound : uniform_polynomial_bound_2 fun e Δ => (ack 5)^[8] (Δ * (e + 1) ^ e + e + 16) := by
  intro e Δ A κ _ Y z minimal_relation_of_independent_eval hd ⟨M, ind⟩
  have : IsDomain (BoundedProductRing Y 1 z) := bounded_product_ring_is_domain minimal_relation_of_independent_eval (by_contra fun hn => one_ne_zero (ind 0 1 (isHomogeneous_one _ _) fun y hy => absurd ⟨y, hy⟩ hn))
  obtain ⟨δ, h_le_8259, D, d, d0, h⟩ := exists_finite_bihomogeneous_relations (Y := Y) (z := z) (R := Δ * (e + 1) ^ e + e + 16) hd ((algebraic_independent_iff_eval_matrix (g := L fun p => M p.1 p.2) (linear_form_is_homogeneous_3 _)).2 (by
    simp only [eval_linear_form_1]; exact ind)) (by omega) (by omega) (by omega)
  have zc : ∀ y ∈ Y, ∀ l : ℂ, l • z y ∈ hypersurface_coefficient_family Y 1 z := fun y m l P hP => hP _ ⟨y, m, l, by simp [funext_iff]⟩
  refine ⟨δ, D, h_le_8259, d, by simpa using mt (weighted_matrix_eq_zero_iff d).2 d0, fun k f i P Q ⟨H, h1, h2, h3⟩ hP hQ ⟨y₀, m₀, q₀⟩ hf => ?_⟩
  have q0 : bilinear_indexed_matrix Y 1 z Q ≠ 0 := fun c => q₀ ((weighted_matrix_eq_zero_iff hQ).1 c y₀ m₀)
  obtain ⟨m, j, c, T, t1, t2⟩ := homogeneous_fraction_of_integrality (fun P => restriction_eq_zero_iff_vanishes) local_parameter_nsmul_1 d d0 h hP hQ q0 ((integral_relation_iff_monic_scale_roots q0).2 ⟨H, h1, cayley_transform_eq_iff.2 (by
    rintro _ ⟨y, hy, l, rfl⟩
    rw [show (fun o => l ^ (1 : κ → ℕ) o * z y o) = l • z y by simp [funext_iff], ← Polynomial.eval₂_at_apply,
      show eval (l • z y) P = eval (l • z y) Q * (l ^ k * f y) by rw [ev_algebra_map_mul hP, ev_algebra_map_mul hQ, ← hf y hy]; ring]
    exact Polynomial.scaleRoots_eval₂_eq_zero _ ((ValuedFieldIntegration.eval_weighted_homogeneous_smul_1 (RingHom.id ℂ) (fun m => (h2 m).1) l (f y) (z y)).trans
      (mul_eq_zero_of_right _ (h3 y hy))))⟩)
  refine ⟨m, j, c, T, fun a => ?_, fun y hy q => mul_right_cancel₀ q ?_⟩
  · obtain ⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := t1 a
    obtain ⟨G, g1, g2⟩ := (integral_relation_iff_monic_scale_roots d0).1 iterate_two_pow_le_ack
    refine ⟨a1.trans ?_, a2, a3, le_one_sub_inv_mul, finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8.hint g1 fun y hy l analytic_at_of_local_condition => ?_⟩
    · have : _ ≤ _ := Function.id_le_iterate_of_id_le (f := ack 5) (fun n => (lt_ack_right 5 n).le) 7 (Δ * (e + 1) ^ e + e + 16)
      exact ((Nat.add_le_add_left this _).trans ((two_mul _).ge.trans (Nat.le_add_right _ 3))).trans
        ((ack_lower_bounds 2 _).2.trans (Function.iterate_succ_apply' _ 7 _).ge)
    · have := (sum_mul_pow_eq_pow_mul_sum (eval (l • z y)) G (T a) D (by rw [ev_algebra_map_mul d]; exact mul_ne_zero (pow_ne_zero _ analytic_at_of_local_condition) hy.2)).1
        (restriction_eq_zero_iff_vanishes.1 g2 _ (zc y hy.1 l))
      rwa [ev_algebra_map_mul d, ev_algebra_map_mul le_one_sub_inv_mul, pow_add, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ analytic_at_of_local_condition), mul_div_assoc] at this
  · have := restriction_eq_zero_iff_vanishes.1 t2 _ (zc y hy 1)
    simp only [one_smul, map_sub, map_mul, map_sum, ← hf y hy] at this
    linear_combination this

end PolynomialMethods.K.NormalizedWeightCoordinates
