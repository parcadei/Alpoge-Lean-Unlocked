import P.FieldHeightConstantLeSum_M42450
import P.ExistsPrimeLeOfDerivativeDetNotMem_M93313
import P.ValuationOfDirectionalDifference_M11271
import P.IsTranscendenceBasisSumElim_M65531
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.AevalPreservesCongruence_M79556

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.ConjugateIntegralOrder
open MvPolynomial Height finite_scale_index finite_scale_index.Z.Ari_100 finite_scale_index.Z.PolynomialExpressionBound IntermediateField
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 definable_coordinate_bounds ht matrix_subspace_map_condition integral_differential_tensor_lattice ht_nonneg_of_number_field)
open is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation (padic_series_coeff padic_series_coeff_nonneg padic_coeff_eq_of_cast_eq coefficient_le_height)
open PolynomialMethods (A is_dependent_over_set ZeroFreePolydisc ArithmeticProjectorData WeightedAutomorphyFactor ContainsSpecialLinear_1 GradedFractionGenerators mem_succ_of_bounded_iteration HeightGrowthBounds Ari_100)
open PolynomialMethods.NumberFieldPolynomials_5 (polynomial_sum_range_bound algebraic_relation_of_cofinite_specializations ad exists_bounded_conjugate_cocharacter exists_uniform_valuation_bound_of_is_algebraic)
section
variable {k : Equ_100} [NumberField k] {ι : Type} {s : Finset ι} {H : ℝ} {b : ℕ} {x : k}
theorem padic_coeff_sum_le {f : ι → k} (h : ∀ i ∈ s, padic_series_coeff (f i) ≤ H) : padic_series_coeff (∑ i ∈ s, f i) ≤ s.card * (1 + H) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [padic_series_coeff]
  | insert a s n ih =>
    rw [Finset.sum_insert n, Finset.card_insert_of_notMem n, Nat.cast_succ]
    linarith [log_height_add_le_3 (f a) (∑ i ∈ s, f i), h a (Finset.mem_insert_self _ _), ih fun i m => h i (Finset.mem_insert_of_mem m),
      Real.log_two_lt_d9]
theorem padic_coeff_prod_pow_le {w : ι → k} (e : ι → ℕ) (h : ∀ i, padic_series_coeff (w i) ≤ H) : padic_series_coeff (∏ i ∈ s, w i ^ e i) ≤ (∑ i ∈ s, e i : ℕ) * H := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [padic_series_coeff]
  | insert a s n ih =>
    rw [Finset.prod_insert n, Finset.sum_insert n, Nat.cast_add, add_mul]
    refine (complex_transform_mul _ _).trans (add_le_add ?_ ih)
    rw [padic_series_coeff, logHeight₁_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h a) (Nat.cast_nonneg _)
theorem norm_root_le_coeff_sum {f : Polynomial k} (pair_eq_code_of_equality : f ≠ 0) (e : f.eval x = 0) (d : f.natDegree ≤ b) (h : ∀ i, padic_series_coeff (f.coeff i) ≤ H) :
    padic_series_coeff x ≤ b * (1 + 2 * H) := by
  have H0 := (padic_series_coeff_nonneg _).trans (h 0)
  have a : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 pair_eq_code_of_equality
  rw [Polynomial.eval_eq_sum_range] at e
  generalize f.natDegree = n at a e d
  cases n with
  | zero => exact (a (by simpa using e)).elim
  | succ n =>
    have := div_le_div_of_nonneg_right (is_admissible_matrix.galois_equivariant_correspondence_growth.K.log_height_le_sum_coeff_heights (x := x) (n := n) (c := fun i => f.coeff i / f.coeff (n + 1)) (by
      rw [Finset.sum_range_succ] at e
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [eq_neg_of_add_eq_zero_left e, neg_div, mul_div_cancel_left₀ _ a, neg_add_cancel])) (adjoin_right_coordinate_eq_one (k := k)).le
    rw [add_div, mul_div_cancel_right₀ _ adjoin_right_coordinate_eq_one.ne', Finset.sum_div] at this
    refine (this.trans (add_le_add (mul_le_of_le_one_right n.cast_nonneg (by linarith [Real.log_two_lt_d9]))
      (Finset.sum_le_card_nsmul _ _ (H + H) fun i _ => (padic_series_coeff_div_le _ _).trans (add_le_add (h _) (h _))))).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 d) (by linarith)))
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
    linarith
theorem padic_series_coeff_int_cast_le {n : ℤ} (h : |n| ≤ b) : padic_series_coeff (n : k) ≤ b := by
  have a : ∀ m : ℕ, padic_series_coeff (m : k) ≤ m := fun m => by
    simpa using padic_coeff_sum_le (k := k) (s := Finset.range m) (f := fun _ => 1) (H := 0) fun _ _ => by simp [padic_series_coeff]
  refine le_trans ?_ ((a n.natAbs).trans (Nat.cast_le.2 (Nat.cast_le.1 ((Int.natCast_natAbs n).trans_le h))))
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp [padic_series_coeff, logHeight₁_neg]
theorem padic_height_le_of_dependent (h : is_dependent_over_set b (x : ℂ)) : padic_series_coeff x ≤ b * (1 + 2 * b) := by
  obtain ⟨P, p, d, c, e⟩ := h
  exact norm_root_le_coeff_sum ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ k) Int.cast_injective).2 p) ((Polynomial.eval_map_algebraMap _ _).trans
    ((map_eq_zero (algebraMap k ℂ)).1 ((Polynomial.aeval_algebraMap_apply ℂ x P).symm.trans e))) (Polynomial.natDegree_map_le.trans d)
    fun i => by rw [Polynomial.coeff_map]; exact padic_series_coeff_int_cast_le (c i)
theorem padic_height_le_of_arithmetic [Fintype ι] (cont_diff_at_smul_fderiv_apply : ∀ z : ℂ, is_dependent_over_set b z → z ∈ k) {w : ι → k} (c : Fintype.card ι ≤ b) (H0 : 0 ≤ H) (hw : ∀ i, padic_series_coeff (w i) ≤ H)
    (h : ArithmeticProjectorData ℂ b (fun i => (w i : ℂ)) (x : ℂ)) : padic_series_coeff x ≤ (b * (1 + 2 * ((b + 1) ^ (b + 1) * (1 + (b * (1 + 2 * b) + b)))) : ℕ) * (H + 1) := by
  classical
  have q : ∀ t : ℂ, WeightedAutomorphyFactor.e (K := ℂ) ((fun i => (w i : ℂ)), t) = Sum.elim (fun i : ι × Unit => (w i.1 : ℂ)) fun _ : Unit => t := fun t =>
    funext (by rintro (i | ⟨⟩) <;> rfl)
  obtain ⟨P, ⟨d, p⟩, e, t, n⟩ : ∃ P : MvPolynomial (ι × Unit ⊕ Unit) ℂ, ZeroFreePolydisc b P ∧ eval (Sum.elim (fun i => (w i.1 : ℂ)) fun _ => x) P = 0 ∧
      ∃ t, eval (Sum.elim (fun i => (w i.1 : ℂ)) fun _ => t) P ≠ 0 := (h ()).imp fun P u =>
    ⟨u.1, (congrArg (eval · P) (q x)).symm.trans u.2.1, u.2.2.imp fun t v => (congrArg (eval · P) (q t)).symm.trans_ne v⟩
  have dg : ∀ m ∈ P.support, ∑ i, m (.inl i) + m (.inr ()) ≤ b := fun m u => by
    have := (le_totalDegree u).trans d
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_unique fun a : Unit => m (.inr a)] at this
  obtain ⟨f, hf⟩ : ∃ f : Polynomial k, f = ∑ m ∈ P.support,
    Polynomial.monomial (m (.inr ())) (⟨P.coeff m, cont_diff_at_smul_fderiv_apply _ (p m)⟩ * ∏ i, w i.1 ^ m (.inl i)) := ⟨_, rfl⟩
  have ev : ∀ t : ℂ, Polynomial.aeval t f = eval (Sum.elim (fun i => (w i.1 : ℂ)) fun _ => t) P := fun t => by
    rw [hf, map_sum, eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Polynomial.aeval_monomial, Fintype.prod_sum_type, Fintype.prod_unique, map_mul, map_prod, map_pow, mul_assoc]
    rfl
  have N : (P.support.card : ℝ) ≤ (b + 1) ^ (b + 1) := by
    exact_mod_cast (PolynomialMethods.estimate_le_of_index_le.support_card_le_degree_pow d).trans (Nat.pow_le_pow_right b.succ_pos (by simpa using c))
  refine (norm_root_le_coeff_sum (f := f) (b := b) (H := (b + 1) ^ (b + 1) * (1 + (b * (1 + 2 * b) + b * H))) (fun z => n (by rw [← ev, z, map_zero]))
    ((map_eq_zero (algebraMap k ℂ)).1 ((Polynomial.aeval_algebraMap_apply ℂ x f).symm.trans ((ev x).trans e)))
    (hf ▸ Polynomial.natDegree_sum_le_of_forall_le _ _ fun m u => (Polynomial.natDegree_monomial_le _).trans (le_add_self.trans (dg m u)))
    fun i => ?_).trans ?_
  · rw [hf, Polynomial.finset_sum_coeff]
    refine (padic_coeff_sum_le fun m u => ?_).trans (mul_le_mul_of_nonneg_right N (by positivity))
    rw [Polynomial.coeff_monomial]
    split_ifs
    · exact (complex_transform_mul _ _).trans (add_le_add (padic_height_le_of_dependent (p m)) ((padic_coeff_prod_pow_le _ fun i => hw _).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_self_add.trans (dg m u))) H0)))
    · exact le_of_eq_of_le (by simp [padic_series_coeff]) (by positivity : (0 : ℝ) ≤ _)
  push_cast
  have : (0 : ℝ) ≤ b * (H + 2 * ((b + 1) ^ (b + 1) * ((1 + b * (1 + 2 * b)) * H + b))) := by positivity
  generalize ((b : ℝ) + 1) ^ (b + 1) = N at this ⊢
  linarith
end
theorem val_100 {O : ValuationSubring ℂ} (h : ¬ ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) {N : ℕ} (n : 0 < N) : O.valuation (N : ℂ) = 1 := by
  induction N using induction_on_primes with
  | zero => exact n.false.elim
  | one => rw [Nat.cast_one, map_one]
  | prime_mul p a q ih => rw [Nat.cast_mul, map_mul, ih (Nat.pos_of_mul_pos_left n), mul_one,
      ((O.valuation_le_one_iff _).2 (natCast_mem O p)).eq_of_not_lt fun u => h ⟨p, q, u⟩]
attribute [local irreducible] A
open PolynomialMethods.Z PolynomialMethods.Z.ContinuousSubspaceActions in
theorem bounded_size_one {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (g : GradedFractionGenerators F) (nm : PolynomialMethods.ExplicitInequalities_1 F S) (red : PolynomialMethods.valuation_reduction_principle F) {D : IsHypersurfacePresentation} {M R : ℕ} (sd : HeightGrowthBounds D R) (l : Ari_100 M R) :
    BoundedSignedLevelModel (S.C D) (F (F R)) M fun _ : Fin (0 + 1) => 1 := by
  have le : ∀ R, R ≤ F R := fun R => (polynomial_sum_range_bound le_rfl).trans (g.le R)
  have s2 := height_growth_bounds_mono sd (le R)
  have l' : Ari_100 M (F R) := ⟨l.1, l.2.1, l.2.2.trans (le _)⟩
  have exi_119 : Ari_100 3 R := ⟨three_pos, dvd_rfl, PolynomialMethods.K.P.exists_rescaled_parameter_bounds sd.1⟩
  have z0 : ∀ {R}, HeightGrowthBounds D R → PolynomialMethods.dependent_automorphy_entries ℝ R (0 : complex_coordinate_condition D.n ℝ) := fun s _ => PolynomialMethods.AckermannBounds_1.zero_is_dependent (PolynomialMethods.K.P.exists_rescaled_parameter_bounds s.1)
  have valuation_prime_pow_mul_le := nm.nm D M _ sd l
  have polynomial_bound_by_sixth_power := nm.nm D 3 _ sd exi_119
  obtain ⟨k', -, -, -, h_loc_15331, -⟩ := valuation_prime_pow_mul_le.bs
  have dq : H.BoundedPolynomialData D 1 1 := ⟨ordered_family_iso_one, fun i j => by rw [Matrix.one_apply]; split_ifs <;> rfl⟩
  refine ⟨⟨⟨l.1, ⟨1, l.2.1, fun _ => ⟨dq, by rwa [inv_one]⟩⟩, fun _ γ u => ⟨γ, generated_le_of_subset l.2.1 u, by rw [one_mul, mul_one]⟩⟩, rfl⟩,
    ⟨(PolynomialMethods.NumberFieldPolynomials_5.up (ad (j := 2) s2.1 (ad (j := 1) s2.1 (ad (j := 0) s2.1 (polynomial_sum_range_bound l'.2.2) (polynomial_sum_range_bound valuation_prime_pow_mul_le.r)) (polynomial_sum_range_bound polynomial_bound_by_sixth_power.r)) (polynomial_sum_range_bound s2.2.1.1))).trans (g.le _),
      is_dependent_over_set_mono valuation_prime_pow_mul_le.ζ (le _), is_dependent_over_set_mono polynomial_bound_by_sixth_power.ζ (le _)⟩, fun i => ?_, fun γ hγ => ?_⟩
  · rw [theta_joint_value_relation]
    exact expression_bound_mono (nm.transfer_invariant_valuation_predicate D D _ 0 M 3 _ sd sd l exi_119 (fun i j => by
      rw [Matrix.one_apply]
      split_ifs
      exacts [PolynomialMethods.AckermannBounds_1.exists_int_eq_coordinate (c := 1) (by exact_mod_cast l.1.trans_le l.2.2) (l.1.trans_le l.2.2), PolynomialMethods.AckermannBounds_1.zero_is_dependent (l.1.trans_le l.2.2)])
      (z0 sd) (exists_map_of_cone_preserving ordered_family_iso_one)) (le _)
  · obtain ⟨t, st, t1, hδ⟩ := ((red D _ sd).2.2 M l.1 l.2.2).2 γ (determinant_fiber_bound_1 hγ fun _ _ => one_dvd _)
    have e : theta_height_comparison (S.C D) M M (inv_height_bound_iff_mul_mem γ) = theta_height_comparison (S.C D) M M (inv_height_bound_iff_mul_mem t) := funext fun u => propext
      ⟨fun p => by simpa using valuation_of_directional_difference h_loc_15331 (inv_mem hδ) p, fun p => by simpa using valuation_of_directional_difference h_loc_15331 hδ p⟩
    rw [e, theta_joint_value_relation]
    exact nm.transfer_invariant_valuation_predicate D D _ 0 M M _ s2 s2 l' l' (fun i j => PolynomialMethods.AckermannBounds_1.exists_int_eq_coordinate (st i j).1 (PolynomialMethods.K.P.exists_rescaled_parameter_bounds s2.1)) (z0 s2) (exists_map_of_cone_preserving (congruence_subgroup_decomposition t1))
theorem valuation_bound_of_graded_generators (a : EmbeddingWeightHypotheses) (homogeneous_relation_of_graded_vanishing : Z.theta_congruence_up_to_sign) (r2 : Z.prime_dvd_discr_of_nontrivial_action) (fl : PolynomialMethods.K.power_series_valuation_hypothesis) (valuation_condition_of_domain_vector : PolynomialMethods.Z.residue_specialization_mem_principle) (frobenius_period_isogeny : PolynomialMethods.Z.level_membership_of_coordinate_closeness) {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (g : GradedFractionGenerators F)
    (nm : PolynomialMethods.ExplicitInequalities_1 F S) (red : PolynomialMethods.valuation_reduction_principle F) : ArithmeticAlgebra.number_field_valuation_comparison_1 (mem_succ_of_bounded_iteration F) S := fun D M R sd l y m k _ η unit_equation_ratio_height_le blo_106 hη => by
  have BranchedFiberData := bounded_size_one g nm red sd l
  obtain ⟨M0, lie_word_functional_list, -⟩ := l
  have B : ContainsSpecialLinear_1 (F (F R)) := le_trans sd.1 (PolynomialMethods.Z.map_mul_eq_trace_mul g (j := 0) (k := 2) (by omega) R)
  have N : A 30 (F (F R)) ≤ mem_succ_of_bounded_iteration F R := (PolynomialMethods.Z.graded_fraction_bound_1 g 4 2 R (by omega)).trans (PolynomialMethods.Z.map_mul_eq_trace_mul g (by omega) R)
  generalize mem_succ_of_bounded_iteration F R = Z at N ⊢
  generalize F (F R) = b at BranchedFiberData B N
  generalize S.C D = C at η unit_equation_ratio_height_le blo_106 hη BranchedFiberData ⊢
  have sz := BranchedFiberData.sz.1
  obtain ⟨-, -, ζ, -, polynomial_index_of_pair, e, -, W⟩ := fl (A 7 b) {z | is_dependent_over_set (A 7 b) z} (PolynomialMethods.NumberFieldPolynomials_5.exi_138 B) fun _ => id
  rw [← e] at W
  haveI := adjoin.finiteDimensional (polynomial_index_of_pair.tower_top (A := ℚ))
  haveI : NumberField ℚ⟮ζ⟯ := {}
  replace e : ∀ z : ℂ, is_dependent_over_set (A 7 b) z → z ∈ ℚ⟮ζ⟯ := fun z h => e.ge (subset_adjoin _ _ h)
  refine ⟨?_, fun y' m' O v ⟨σ, s, eval_sum_smul_basis⟩ => ?_⟩
  · have u : ∀ i, definable_coordinate_bounds (C.θ 3 y) i ∈ k := fun i => mem_adjoin_of_fixed a.G k fun σ s => (congrFun (exists_prime_le_of_derivative_det_not_mem C M0 lie_word_functional_list (s _ unit_equation_ratio_height_le) (s _ blo_106) m m
      (funext fun j => (s _ (hη j ▸ (η j).2)).symm)) i).symm
    obtain ⟨ξ, hξ⟩ : ∃ ξ : _ → k, ∀ i, (ξ i : ℂ) = definable_coordinate_bounds (C.θ 3 y) i := ⟨fun i => ⟨_, u i⟩, fun _ => rfl⟩
    refine ⟨ξ, ⟨⟨m, inferInstance, unit_equation_ratio_height_le, fun i j => u (i, j)⟩, hξ⟩, ?_⟩
    obtain ⟨c₁, n₁⟩ := Function.ne_iff.1 ((def_100 C).model.ne y m)
    obtain ⟨k', _, le, z⟩ : ∃ (k' : Equ_100) (_ : NumberField k'), k ≤ k' ∧ ζ ∈ k' := ⟨_, is_admissible_matrix.galois_equivariant_correspondence_growth.number_field_sup_adjoin_range k (η := fun _ : Unit => ζ)
      fun _ => (polynomial_index_of_pair.tower_top (A := ℚ)).isAlgebraic, le_sup_left, is_admissible_matrix.galois_equivariant_correspondence_growth.adjugate_entry_mem k (fun _ : Unit => ζ) ()⟩
    have h0 := ht_nonneg_of_number_field ξ
    have analytic_slice_decomposition := PolynomialMethods.NumberFieldPolynomials_5.exi_138 (j := 7) B
    have o : ∀ {j}, 1 ≤ A j (A 7 b) := algebraic_relation_of_cofinite_specializations analytic_slice_decomposition (by decide)
    have t : ∀ {j}, 2 ≤ A j (A 7 b) := algebraic_relation_of_cofinite_specializations analytic_slice_decomposition (by decide)
    have i : ∀ {j}, A 7 b ≤ A j (A 7 b) := polynomial_sum_range_bound le_rfl
    have r : ∀ {j}, C.r M ≤ A j (A 7 b) := polynomial_sum_range_bound (polynomial_sum_range_bound (by omega))
    have n := (exists_bounded_conjugate_cocharacter (j := 9) analytic_slice_decomposition (exists_bounded_conjugate_cocharacter (j := 8) analytic_slice_decomposition r r) (exists_bounded_conjugate_cocharacter (j := 8) analytic_slice_decomposition i (ad (j := 7) analytic_slice_decomposition o (exists_bounded_conjugate_cocharacter (j := 6) analytic_slice_decomposition t (exists_bounded_conjugate_cocharacter (j := 5) analytic_slice_decomposition
      (exists_uniform_valuation_bound_of_is_algebraic (j := 4) analytic_slice_decomposition (ad (j := 3) analytic_slice_decomposition i o) (ad (j := 3) analytic_slice_decomposition i o)) (ad (j := 4) analytic_slice_decomposition o (ad (j := 3) analytic_slice_decomposition (exists_bounded_conjugate_cocharacter (j := 2) analytic_slice_decomposition i (ad (j := 1) analytic_slice_decomposition o
        (exists_bounded_conjugate_cocharacter (j := 0) analytic_slice_decomposition t i))) i))))))).trans (PolynomialMethods.NumberFieldPolynomials_5.iterate_bound_add.le.trans ((PolynomialMethods.NumberFieldPolynomials_5.level_bound_mono (by decide)).trans N))
    have hw : ∀ i, padic_series_coeff (⟨_, le (ξ (i, c₁)).2⟩ : k') ≤ ht ξ := fun i =>
      (padic_coeff_eq_of_cast_eq a.h0 (x := (⟨_, le (ξ (i, c₁)).2⟩ : k')) (x' := ξ (i, c₁)) rfl).trans_le (coefficient_le_height ξ (i, c₁))
    have rr : ∀ j, ArithmeticProjectorData ℂ (A 7 b) (fun i => (ξ (i, c₁) : ℂ)) (η j : ℂ) := fun j => by
      simp only [hη, hξ]
      exact (valuation_condition_of_domain_vector D C b M _ _ B BranchedFiberData c₁).2 y m n₁ j.2 (.inl j.1)
    have := fun j => (padic_coeff_eq_of_cast_eq a.h0 (x := η j) (x' := (⟨_, le (η j).2⟩ : k')) rfl).trans_le (padic_height_le_of_arithmetic
      (fun t h => adjoin_simple_le_iff.2 z (e t h)) ((Fintype.card_fin _).trans_le (polynomial_sum_range_bound (by omega))) h0 hw (rr j))
    refine (is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation.height_eq_of_complex_coordinates_eq η).trans_le ((Finset.sum_le_card_nsmul _ _ _ fun j _ => this j).trans ?_)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 n) (by linarith)
  have exi_138 : ∀ p : ℕ, p.Prime → O.valuation (p : ℂ) < 1 → A 30 b < p := fun p q u =>
    not_le.1 fun l => u.ne (valuation_eq_one_of_dvd O (Nat.dvd_factorial q.pos (l.trans N)) v)
  have fx : ∀ z ∈ ℚ⟮ζ⟯, σ z = z := by
    by_cases h : ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1
    · obtain ⟨p, q, u⟩ := h
      exact fun z w => by_contra fun n => (exi_138 p q u).not_ge ((Nat.cast_le.1 ((Int.le_of_dvd (abs_pos.2 (NumberField.discr_ne_zero _))
        ((dvd_abs _ _).2 (r2 _ p O σ q u s ⟨z, w, n⟩))).trans W.2)).trans (PolynomialMethods.NumberFieldPolynomials_5.iterate_bound_add.le.trans (PolynomialMethods.NumberFieldPolynomials_5.level_bound_mono (by decide))))
    · obtain ⟨N', exists_symplectic_action_with_shift, exists_level_fixing_number_field⟩ := is_admissible_matrix.galois_equivariant_correspondence_growth.PowerSeriesFrobeniusLift.exists_level_fixing_number_field ℚ⟮ζ⟯
      exact exists_level_fixing_number_field O σ (val_100 h exists_symplectic_action_with_shift) s
  refine ⟨⟨σ, s, exists_prime_le_of_derivative_det_not_mem C M0 lie_word_functional_list (fx _ (e _ (PolynomialMethods.Z.is_dependent_over_set_mono BranchedFiberData.sz.2.2 (polynomial_sum_range_bound le_rfl)))) (fx _ (e _ (PolynomialMethods.Z.is_dependent_over_set_mono BranchedFiberData.sz.2.1 (polynomial_sum_range_bound le_rfl)))) m m' eval_sum_smul_basis⟩, ?_⟩
  rintro nb ⟨γ, hγ, x, rfl, rfl⟩
  obtain ⟨t, t1, t2⟩ := valuation_le_of_norm_identity O ((C.base M M0 lie_word_functional_list).1.model.ne x m)
  have matrix_submodule_bound_combined : C.θ M (arithmeticAction_1 γ x) t ≠ 0 := fun u => by simpa [definable_coordinate_bounds, u, t1] using congrFun eval_sum_smul_basis (t, t)
  have integral_base_of_positive_level : ∀ i, exists_intermediate_field_with_indep_generators (C.θ M) t x i ∈ O ∧ O.valuation (exists_intermediate_field_with_indep_generators (C.θ M) t (arithmeticAction_1 γ x) i - exists_intermediate_field_with_indep_generators (C.θ M) t x i) < 1 := fun i => ⟨t2 i, by
    rw [show exists_intermediate_field_with_indep_generators (C.θ M) t (arithmeticAction_1 γ x) i = _ from congrFun eval_sum_smul_basis (i, t)]
    exact s _ (hη (i, t) ▸ isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (η (i, t)))) (t2 i)⟩
  refine ⟨γ, ?_, x, rfl, rfl⟩
  by_cases h : ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1
  · obtain ⟨p, q, u⟩ := h
    exact frobenius_period_isogeny D C b M _ _ B BranchedFiberData p q (exi_138 p q u) O u x m γ hγ t nb t1 matrix_submodule_bound_combined integral_base_of_positive_level
  · obtain ⟨N', exists_symplectic_action_with_shift, hN⟩ := homogeneous_relation_of_graded_vanishing D C M M0 lie_word_functional_list
    exact hN x m γ hγ O t (val_100 h exists_symplectic_action_with_shift) nb t1 matrix_submodule_bound_combined integral_base_of_positive_level
end ArithmeticMatrix.ConjugateIntegralOrder
