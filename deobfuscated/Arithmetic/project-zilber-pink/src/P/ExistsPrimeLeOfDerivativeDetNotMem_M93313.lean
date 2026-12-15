import P.EmbeddingWeightHypotheses_M35156
import P.HomogeneousRelationOfGradedVanishing_M28702
import P.EvalFrobeniusScaling_M04418
import P.ExistsExponentialCountingParameters_M43507
import P.BoundedMatrixComparison_M76950
import P.ExistsConjugatePreservingSubspace_M58029
import P.NumberFieldCoordinateConditions_M98241

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.ConjugateIntegralOrder
open Filter MvPolynomial Height finite_scale_index finite_scale_index.Z.Ari_100 finite_scale_index.Z.PolynomialExpressionBound
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 definable_coordinate_bounds ht matrix_subspace_map_condition integral_differential_tensor_lattice coordinate_estimate_eq homogeneous_of_coordinate_eq coordinate_estimates_map ht_nonneg_of_number_field)
open is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation (padic_series_coeff padic_series_coeff_nonneg padic_coeff_eq_of_cast_eq coefficient_le_height)
variable {κ : Type} [Fintype κ]

section
variable {k : Equ_100} [NumberField k] (x y : k)
theorem adjoin_right_coordinate_eq_one : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
theorem complex_transform_mul : padic_series_coeff (x * y) ≤ padic_series_coeff x + padic_series_coeff y := (div_le_div_of_nonneg_right (logHeight₁_mul_le x y) adjoin_right_coordinate_eq_one.le).trans_eq (add_div _ _ _)
theorem padic_series_coeff_div_le : padic_series_coeff (x / y) ≤ padic_series_coeff x + padic_series_coeff y := by
  rw [div_eq_mul_inv]
  exact (complex_transform_mul _ _).trans_eq (by simp only [padic_series_coeff, logHeight₁_inv])
theorem log_height_add_le_3 : padic_series_coeff (x + y) ≤ Real.log 2 + padic_series_coeff x + padic_series_coeff y := (div_le_div_of_nonneg_right (logHeight₁_add_le x y) adjoin_right_coordinate_eq_one.le).trans_eq (by
  rw [NumberField.totalWeight_eq_finrank, add_div, add_div, mul_div_cancel_left₀ _ adjoin_right_coordinate_eq_one.ne']; rfl)
end
theorem height_eval_le_2 (h0 : integral_differential_tensor_lattice) (P : MvPolynomial κ ℚ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (k : Equ_100) [NumberField k] (w : κ → k),
    padic_series_coeff (aeval w P) ≤ c * (ht w + 1) := by
  have l := Real.log_nonneg one_le_two
  induction P using MvPolynomial.induction_on with
  | C q =>
    haveI : NumberField (⊥ : Equ_100) := {}
    refine ⟨padic_series_coeff (q : (⊥ : Equ_100)), padic_series_coeff_nonneg _, fun k _ w => (padic_coeff_eq_of_cast_eq h0 (by simp)).trans_le (le_mul_of_one_le_right (padic_series_coeff_nonneg _) ?_)⟩
    linarith [ht_nonneg_of_number_field w]
  | add p q hp hq =>
    obtain ⟨⟨c, c0, hp⟩, c', c1, hq⟩ := And.intro hp hq
    refine ⟨Real.log 2 + c + c', by linarith, fun k _ w => ?_⟩
    rw [map_add]
    nlinarith [log_height_add_le_3 (aeval w p) (aeval w q), hp k w, hq k w, ht_nonneg_of_number_field w]
  | mul_X p i hp =>
    obtain ⟨c, c0, hp⟩ := hp
    refine ⟨c + 1, by linarith, fun k _ w => ?_⟩
    rw [map_mul, aeval_X]
    linarith [complex_transform_mul (aeval w p) (w i), hp k w, coefficient_le_height w i]
theorem root_height_le_coeff_height (h0 : integral_differential_tensor_lattice) (A : ℕ → MvPolynomial κ ℚ) (n : ℕ) : ∃ c : ℝ, ∀ (k : Equ_100) [NumberField k] (w : κ → k) (x : k),
    aeval w (A n) ≠ 0 → ∑ i ∈ Finset.range (n + 1), aeval w (A i) * x ^ i = 0 → padic_series_coeff x ≤ c * (ht w + 1) := by
  choose c c0 hc using fun i => height_eval_le_2 h0 (A i)
  cases n with
  | zero => exact ⟨0, fun k _ w x a b => (a (by simpa using b)).elim⟩
  | succ n =>
    refine ⟨n * Real.log 2 + ∑ i ∈ Finset.range (n + 1), (c i + c (n + 1)), fun k _ w x a b => ?_⟩
    have := div_le_div_of_nonneg_right (is_admissible_matrix.galois_equivariant_correspondence_growth.K.log_height_le_sum_coeff_heights (x := x) (n := n) (c := fun i => aeval w (A i) / aeval w (A (n + 1))) (by
      rw [Finset.sum_range_succ] at b
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [eq_neg_of_add_eq_zero_left b, neg_div, mul_div_cancel_left₀ _ a, neg_add_cancel])) (adjoin_right_coordinate_eq_one (k := k)).le
    rw [add_div, mul_div_cancel_right₀ _ adjoin_right_coordinate_eq_one.ne', Finset.sum_div] at this
    rw [add_mul, Finset.sum_mul]
    exact this.trans (add_le_add (le_mul_of_one_le_right (mul_nonneg n.cast_nonneg (Real.log_nonneg one_le_two))
      (by linarith [ht_nonneg_of_number_field w])) (Finset.sum_le_sum fun i _ => (padic_series_coeff_div_le _ _).trans
        ((add_le_add (hc i k w) (hc _ k w)).trans_eq (add_mul _ _ _).symm)))

theorem mem_adjoin_of_fixed (G : is_admissible_matrix.ValuationGrowthHypotheses) (k : Equ_100) [NumberField k] {t : ℂ} (h : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → σ t = t) : t ∈ k := by
  have al : ∀ a ∈ k, IsAlgebraic ℚ a := fun a m => IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨a, m⟩ : k))
  have a1 : IsAlgebraic k t := (G.f.siegel_algebra_condition_1 k.toSubfield (SiegelGeometry.ArithmeticMatrixTheory.countable_algebraic_subfield _ al)).2.1 t
    ((Set.countable_singleton t).mono fun _ ⟨σ, s, e⟩ => e.trans (h σ s))
  have a2 : ∀ _ : Unit, IsAlgebraic ℚ t := fun _ => a1.restrictScalars ℚ
  have := is_admissible_matrix.galois_equivariant_correspondence_growth.number_field_sup_adjoin_range k a2
  have a3 := is_admissible_matrix.galois_equivariant_correspondence_growth.valuation_comparison_iff (SiegelGeometry.ArithmeticMatrixTheory.transformation_condition_of_mem G.f.siegel_algebra_condition) k a2 (c := 1) ((Set.ncard_le_ncard (t := {fun _ => t})
    (by rintro _ ⟨σ, s, e⟩; exact e.trans (funext fun _ => h σ s))).trans_eq (Set.ncard_singleton _))
  exact (IntermediateField.eq_of_le_of_finrank_le le_sup_left (a3.trans_eq (one_mul _))).ge (is_admissible_matrix.galois_equivariant_correspondence_growth.adjugate_entry_mem k _ ())

variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {M : ℕ} (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M)
include lie_word_functional_list in
theorem generated_le_of_subset : D.norm_kronecker_eq_mul M ≤ D.norm_kronecker_eq_mul 3 := fun _ g => determinant_fiber_bound_1 g fun i j => (Int.natCast_dvd_natCast.2 lie_word_functional_list).trans (exists_entry_sub_one_eq_mul g i j)
include M0 lie_word_functional_list
theorem exists_prime_le_of_derivative_det_not_mem {σ : ℂ ≃+* ℂ} (unit_equation_ratio_height_le : σ (C.ζ 3) = C.ζ 3) (blo_106 : σ (C.ζ M) = C.ζ M) {y y' : complex_coordinate_condition D.n ℝ} (m : y ∈ D.X) (m' : y' ∈ D.X)
    (e : definable_coordinate_bounds (C.θ M y') = fun i => σ (definable_coordinate_bounds (C.θ M y) i)) : definable_coordinate_bounds (C.θ 3 y') = fun i => σ (definable_coordinate_bounds (C.θ 3 y) i) := by
  obtain ⟨x, u, a, b⟩ := (C.ex M σ M0 lie_word_functional_list blo_106).1 y m
  have c := (C.ex M σ M0 lie_word_functional_list blo_106).2 _ _ _ a b
  have B := (C.base M M0 lie_word_functional_list).1
  obtain ⟨γ, g, rfl⟩ := (B.sep x c.2.1 y' m').1 (homogeneous_of_coordinate_eq (B.model.ne x c.2.1) (e.trans (coordinate_estimates_map c).symm))
  rw [coordinate_estimate_eq (elimination_data_of_arithmetic_action (def_100 C) (generated_le_of_subset lie_word_functional_list g) c.2.1), coordinate_estimates_map ((C.ex 3 σ three_pos dvd_rfl unit_equation_ratio_height_le).2 _ _ _ a (C.wf _ _ _ _ a).2.2.1)]

theorem height_bound_of_theta_relations (a : EmbeddingWeightHypotheses) (b : LieHeightHypotheses) (norm_kronecker_eq_mul : Z.multivariate_polynomial_condition_14) : ∃ c : ℝ, ∀ y (k : Equ_100) [NumberField k] (η : Fin (C.r M) × Fin (C.r M) → k) ξ,
    (∀ i, (η i : ℂ) = definable_coordinate_bounds (C.θ M y) i) → equivariant_coordinate_condition_1 C y k ξ → ht η ≤ c * (ht ξ + 1) := by
  classical
  by_contra h
  simp only [not_exists, not_forall] at h
  choose y k exists_extension_matrix_data η ξ hη hξ h using fun m : ℕ => h m
  have B := (C.base M M0 lie_word_functional_list).1
  have m := fun m => (hξ m).1.1
  obtain ⟨⟨c₀, c₁, T⟩, n⟩ := Ultrafilter.eventually_exists_iff.1 (show ∀ᶠ j in (hyperfilter ℕ : Filter ℕ),
      ∃ p : _ × _ × _, C.θ M (y j) p.1 ≠ 0 ∧ C.θ 3 (y j) p.2.1 ≠ 0 ∧ p.2.2 ∈ C.𝒯 M ∧ ∏ i ∈ p.2.2, C.θ M (y j) i ≠ 0 from
    .of_forall fun j =>
      let ⟨c₀, u⟩ := Function.ne_iff.1 (B.model.ne _ (m j))
      let ⟨c₁, v⟩ := Function.ne_iff.1 ((def_100 C).model.ne _ (m j))
      let ⟨T, w⟩ := B.model.exists_bounded_eliminant_of_invariant_family _ (m j)
      ⟨(c₀, c₁, T), u, v, w⟩)
  obtain ⟨s, Q, hQ⟩ := SiegelGeometry.Count_1.exists_finite_equivalent_equations {P : MvPolynomial (Fin (C.r M) ⊕ Fin (C.r 3)) ℂ | ∀ e, (∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧
    e ∘ .inl = exists_intermediate_field_with_indep_generators (C.θ M) c₀ x ∧ e ∘ .inr = exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (H.aeval_preserves_congruence D 1 x)) → eval e P = 0}
  obtain ⟨z, l⟩ := (a.k.differential_data _ (Subfield.closure (Set.range fun p : _ × _ => (Q p.1).coeff p.2)) (hyperfilter ℕ)
    (fun j => Sum.elim (exists_intermediate_field_with_indep_generators (C.θ M) c₀ (y j)) (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y j))) (Cardinal.mk_le_aleph0_iff.1
      ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.countable_range _).le_aleph0 le_rfl)))).1
  have zc := (hQ z).1 fun i => (l _ fun d => Subfield.subset_closure ⟨(i, d), rfl⟩).2 (n.mono fun j u =>
    (hQ _).2 (fun P v => v _ ⟨_, m j, u.1, rfl, by rw [one_action_eq]; rfl⟩) i)
  obtain ⟨p, p1, p2, projection_eq_of_bracket_eq_zero⟩ := exists_point_of_nonvanishing_product B (c₀ := c₀) (hypersurface_coefficient_family.map zc .inl fun e ⟨x, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, _⟩ => ⟨x, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩)
    ⟨T, n.exists.elim fun _ u => u.2.2.1, (dependent_finset_prod_1 l T .inl).2 (n.mono fun j u => Finset.prod_ne_zero_iff.2 fun i hi =>
      div_ne_zero (Finset.prod_ne_zero_iff.1 u.2.2.2 i hi) u.1)⟩
  have transpose_mul_form_eq_form_mul := exists_extension_of_frame b.cone (b.analytic_condition_of_graded_generators D).choose ordered_family_iso_one (fun γ g => ⟨γ, generated_le_of_subset lie_word_functional_list g, by rw [one_mul, mul_one]⟩) C M0 lie_word_functional_list zc p1 p2 projection_eq_of_bracket_eq_zero
  rw [one_action_eq] at transpose_mul_form_eq_form_mul
  have closed_pair_orbit_bound : C.θ 3 p c₁ ≠ 0 := fun e => by
    simpa [exists_intermediate_field_with_indep_generators, e] using (congrFun transpose_mul_form_eq_form_mul c₁).symm.trans ((eq_one_iff_eventually_eq_one l (.inr c₁)).2 (n.mono fun j u => div_self u.2.1))
  choose c hc using fun j => show ∃ c : ℝ, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), padic_series_coeff (η i (j, c₀)) ≤ c * (ht (ξ i) + 1) by
    obtain ⟨P, P0, e⟩ := (norm_kronecker_eq_mul D C M 0 Fin.elim0 c₀ ⟨M0, ⟨1, by simpa using lie_word_functional_list, fun i => i.elim0⟩, fun i => i.elim0⟩ p p1 p2).2
      c₁ (.inl j) closed_pair_orbit_bound
    choose A hA using fun i => (Algebra.adjoin_range_eq_range_aeval ℚ _).le (P.coeff i).2
    replace hA : ∀ i, aeval (z ∘ .inr) (A i) = P.coeff i := fun i => (congrArg (aeval · _) transpose_mul_form_eq_form_mul).trans (hA i)
    have l' := fun R : MvPolynomial _ ℚ => is_algebraic_union_iff_dependent.1 l (map (algebraMap ℚ _) R)
    simp only [aeval_map_algebraMap] at l'
    obtain ⟨c, hc⟩ := root_height_le_coeff_height a.h0 (fun i => rename (·, c₁) (A i)) P.natDegree
    have ev : ∀ i t, ((aeval (ξ i) (rename (·, c₁) (A t)) : k i) : ℂ) = aeval (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y i)) (A t) := fun i t => by
      rw [aeval_rename]
      exact (comp_aeval_apply _ (k i).val _).trans (congrArg (aeval · _) (funext fun u => (hξ i).2 _))
    refine ⟨c, ?_⟩
    filter_upwards [Ultrafilter.eventually_not.2 (mt (l' (rename .inr (A P.natDegree))).2 (by
      rw [aeval_rename, hA]; exact fun u => P0 (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext u)))),
      (l' (∑ t ∈ Finset.range (P.natDegree + 1), rename .inr (A t) * X (.inl j) ^ t)).1 (by
        simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X, hA]
        rw [Polynomial.aeval_eq_sum_range] at e
        exact (congrFun projection_eq_of_bracket_eq_zero j).symm.subst (motive := fun u => ∑ t ∈ _, (P.coeff t : ℂ) * u ^ t = 0) e)] with i u v
    refine hc _ _ _ (fun w => u ?_) (Subtype.ext ?_)
    · rw [aeval_rename, Sum.elim_comp_inr, ← ev, w]
      rfl
    · simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X, Sum.elim_comp_inr, ← ev, Sum.elim_inl,
        show exists_intermediate_field_with_indep_generators (C.θ M) c₀ (y i) j = definable_coordinate_bounds (C.θ M (y i)) (j, c₀) from rfl] at v
      push_cast
      simpa only [hη, aeval_rename] using v
  obtain ⟨N, hN⟩ := exists_nat_ge (∑ e : Fin (C.r M) × Fin (C.r M), (c e.1 + c e.2))
  obtain ⟨i, u, v, w⟩ := ((eventually_all.2 hc).and (n.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop N)))).exists
  refine h i (le_trans ?_ (mul_le_mul_of_nonneg_right (hN.trans (Nat.cast_le.2 w)) (by linarith [ht_nonneg_of_number_field (ξ i)])))
  rw [is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation.height_eq_of_complex_coordinates_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [show η i e = η i (e.1, c₀) / η i (e.2, c₀) from Subtype.ext (by
    push_cast; rw [hη, hη, hη]; exact (div_div_div_cancel_right₀ v.1 _ _).symm), add_mul]
  exact (padic_series_coeff_div_le _ _).trans (add_le_add (u _) (u _))

omit M0 lie_word_functional_list in
theorem exists_period_growth_index (a : EmbeddingWeightHypotheses) (b : LieHeightHypotheses) (norm_kronecker_eq_mul : Z.multivariate_polynomial_condition_14) (homogeneous_relation_of_graded_vanishing : Z.theta_congruence_up_to_sign) : level_orbit_membership_transfer := fun D C M M0 lie_word_functional_list => by
  obtain ⟨c, hc⟩ := height_bound_of_theta_relations C M0 lie_word_functional_list a b norm_kronecker_eq_mul
  obtain ⟨N, is_compatible_lie_extension, hN⟩ := homogeneous_relation_of_graded_vanishing D C M M0 lie_word_functional_list
  haveI : NumberField (⊥ : Equ_100) := {}
  have := is_admissible_matrix.galois_equivariant_correspondence_growth.number_field_sup_adjoin_range ⊥ (η := ![C.ζ 3, C.ζ M]) (Fin.forall_fin_two.2 ⟨(C.base 3 three_pos dvd_rfl).2, (C.base M M0 lie_word_functional_list).2⟩)
  obtain ⟨N', exists_symplectic_action_with_shift, exists_level_fixing_number_field⟩ := is_admissible_matrix.galois_equivariant_correspondence_growth.PowerSeriesFrobeniusLift.exists_level_fixing_number_field (⊥ ⊔ IntermediateField.adjoin ℚ (Set.range ![C.ζ 3, C.ζ M]))
  refine ⟨c, N * N', Nat.mul_pos is_compatible_lie_extension exists_symplectic_action_with_shift, fun y m k _ η unit_equation_ratio_height_le blo_106 hη => ⟨?_, fun y' m' O v ⟨σ, s, e⟩ => ⟨⟨σ, s, exists_prime_le_of_derivative_det_not_mem C M0 lie_word_functional_list
    (exists_level_fixing_number_field O σ (valuation_eq_one_of_dvd O (dvd_mul_left _ _) v) s _ (is_admissible_matrix.galois_equivariant_correspondence_growth.adjugate_entry_mem _ _ 0))
    (exists_level_fixing_number_field O σ (valuation_eq_one_of_dvd O (dvd_mul_left _ _) v) s _ (is_admissible_matrix.galois_equivariant_correspondence_growth.adjugate_entry_mem _ _ 1)) m m' e⟩, ?_⟩⟩⟩
  · have u : ∀ i, definable_coordinate_bounds (C.θ 3 y) i ∈ k := fun i => mem_adjoin_of_fixed a.G k fun σ s => (congrFun (exists_prime_le_of_derivative_det_not_mem C M0 lie_word_functional_list (s _ unit_equation_ratio_height_le) (s _ blo_106) m m
      (funext fun j => (s _ (hη j ▸ (η j).2)).symm)) i).symm
    have w : equivariant_coordinate_condition_1 C y k fun i => ⟨_, u i⟩ := ⟨⟨m, inferInstance, unit_equation_ratio_height_le, fun i j => u (i, j)⟩, fun _ => rfl⟩
    exact ⟨_, w, hc y k η _ hη w⟩
  rintro nb ⟨γ, g, x, rfl, rfl⟩
  obtain ⟨t, t1, t2⟩ := valuation_le_of_norm_identity O ((C.base M M0 lie_word_functional_list).1.model.ne x m)
  refine ⟨γ, hN x m γ g O t (valuation_eq_one_of_dvd O (dvd_mul_right _ _) v) nb t1 (fun u => ?_) fun i => ⟨t2 i, ?_⟩, x, rfl, rfl⟩
  · simpa [definable_coordinate_bounds, u, t1] using congrFun e (t, t)
  · rw [show exists_intermediate_field_with_indep_generators (C.θ M) t (arithmeticAction_1 γ x) i = _ from congrFun e (i, t)]
    exact s _ (hη (i, t) ▸ IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (η (i, t)))) (t2 i)

end ArithmeticMatrix.ConjugateIntegralOrder
