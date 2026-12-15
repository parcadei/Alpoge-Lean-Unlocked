import P.FgAdjoinAndIsTranscendenceBasis_M15935

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.period_block_projection
open SiegelGeometry Matrix MvPolynomial differentiable_function_integral_estimate
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart Le con_101 valuation_comparison_of_relations le_expansion exp_bound_mono exp_iterate_add)
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem is_algebraic_of_specialized_root_1 {κ : Type} {K : Subfield ℂ} {f : (Option κ → ℂ) → ℂ} (h : indexed_substitution_condition K f) {x : κ → ℂ} (hx : ∀ i, x i ∈ K) {y t : ℂ}
    (h0 : f (fun o => o.elim y x) = 0) (h1 : f (fun o => o.elim t x) ≠ 0) : IsAlgebraic K y := by
  obtain ⟨_, o, e⟩ := h
  obtain ⟨Q, rfl⟩ := spec_stalk_over_iff.1 o
  let u : Option κ → Polynomial K := fun o => o.elim Polynomial.X fun i => Polynomial.C ⟨x i, hx i⟩
  have ev : ∀ t : ℂ, Polynomial.aeval t (aeval u Q) = f fun o => o.elim t x := fun t => by
    rw [e, eval_map, ← AlgHom.comp_apply, comp_aeval, aeval_def]
    congr 1
    ext (_ | i) <;> simp [u]; rfl
  exact ⟨aeval u Q, fun z => h1 (by rw [← ev, z, map_zero]), (ev y).trans h0⟩
theorem indexed_substitution_pow {σ : Type} {K : Subfield ℂ} {f : (σ → ℂ) → ℂ} (h : indexed_substitution_condition K f) (n : ℕ) : indexed_substitution_condition K fun x => f x ^ n := by
  simpa using indexed_substitution_condition.witt_filtration_finset_prod (Finset.range n) fun _ => h
theorem eval_eq_sum_bounded_monomials {κ : Type} [Fintype κ] [DecidableEq κ] {δ : ℕ} {P : MvPolynomial κ ℂ} (h : P.totalDegree ≤ δ) :
    ∃ a : (κ → Fin (δ + 1)) → ℂ, ∀ x, eval x P = ∑ m, a m * ∏ i, x i ^ (m i : ℕ) := by
  choose k shifted_commutator_sandwich_eq_zero mul_106 using fun i : Fin (P.totalDegree + 1) => (⟨i, Nat.le_of_lt_succ i.2 |>.trans h,
    homogeneousComponent_isHomogeneous i P⟩ : ∃ k ≤ δ, (homogeneousComponent i P).IsHomogeneous k)
  refine ⟨fun m => ∑ i : Fin (P.totalDegree + 1), (homogeneousComponent i P).coeff
    (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)), fun x => ?_⟩
  conv_lhs => rw [← sum_homogeneousComponent P, map_sum, Finset.sum_range]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => differentiable_function_integral_estimate.subfield_descent.aeval_eq_sum_bounded_exponents (mul_106 i) (shifted_commutator_sandwich_eq_zero i) x
theorem exists_nonzero_homogeneous_relation {σ : Type} {Z : ℕ} {f : MvPolynomial σ ℤ} (pair_eq_code_of_equality : f ≠ 0) (b : PolarizedPeriodData Z f) {u : σ → ℂ}
    (h : ∀ t : ℂ, aeval (t • u) f = 0) (s : ℂ) : ∃ f : MvPolynomial σ ℤ, f ≠ 0 ∧ PolarizedPeriodData Z f ∧ (∃ k, f.IsHomogeneous k) ∧
      aeval (s • u) f = 0 := by
  classical
  have hs : ∀ (k : ℕ) (t : ℂ), aeval (t • u) (homogeneousComponent k f) = t ^ k * aeval u (homogeneousComponent k f) :=
    fun k t => by rw [← valuation_sum_monomials_le_one, ← valuation_sum_monomials_le_one, homogeneous_ideal_vanishes_smul ((homogeneousComponent_isHomogeneous k f).map _)]
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_homogeneousComponent f).trans_ne pair_eq_code_of_equality)
  have z : (∑ i ∈ Finset.range (f.totalDegree + 1), Polynomial.monomial i (aeval u (homogeneousComponent i f))) = 0 :=
    Polynomial.funext fun t => by
      rw [Polynomial.eval_zero, ← h t]
      conv_rhs => rw [← sum_homogeneousComponent f, map_sum]
      simp only [Polynomial.eval_finset_sum, Polynomial.eval_monomial, hs, mul_comm]
  have z' := congrArg (Polynomial.coeff · k) z
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', shifted_commutator_sandwich_eq_zero, if_true,
    Polynomial.coeff_zero] at z'
  refine ⟨_, mul_106, ⟨(homogeneousComponent_isHomogeneous k f).totalDegree_le.trans
    ((Nat.le_of_lt_succ (Finset.mem_range.1 shifted_commutator_sandwich_eq_zero)).trans b.1), fun m => ?_⟩, ⟨k, homogeneousComponent_isHomogeneous k f⟩,
    by rw [hs, z', mul_zero]⟩
  rw [coeff_homogeneousComponent]
  split_ifs
  exacts [b.2 m, by rw [abs_zero]; positivity]

section
variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ}
theorem exists_finite_polynomial_system {V : Set A} {δ R : ℕ} (h : is_relative_polynomial_zero_locus Y θ Set.univ δ V) (h1 : δ + 1 ≤ R) (h2 : (δ + 1) ^ Fintype.card κ ≤ R) :
    ∃ μ ≤ R * R, ∃ (n : ℕ) (e : Fin n → κ) (a : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin n) ℤ)),
      (∀ F ∈ 𝒢, ClosedProjectiveEmbedding F R (2 ^ R)) ∧ ∀ T ∈ Y, ∀ x, HomogeneousEliminationData (θ T) x →
        (T ∈ V ↔ ∀ F ∈ 𝒢, aeval (Sum.elim a fun i => x (e i)) F = 0) := by
  classical
  obtain ⟨𝒢, g1, rfl⟩ := h
  obtain ⟨μ, m1, a, 𝒢', dot_product_singleton_words, -, number_field_polynomial_data_2⟩ := differentiable_function_integral_estimate.subfield_descent.exists_bounded_homogeneous_reduction (Fintype.equivFin κ).symm 𝒢 (fun P h => (g1 P h).1) h1 h2
  refine ⟨μ, m1.trans (Nat.mul_le_mul h2 h2), _, _, a, 𝒢', fun F h => (dot_product_singleton_words F h).1, fun T t x ⟨s, s0, eval_sum_smul_basis⟩ =>
    ((and_iff_right t).trans (forall₂_congr fun P h => ?_)).trans (number_field_polynomial_data_2 x).symm⟩
  obtain ⟨k, -, y⟩ := (g1 P h).1
  change _ ↔ eval x P = 0
  simp [eval_sum_smul_basis, homogeneous_ideal_vanishes_smul y, s0]
end

theorem double_pair_locus_pow_eq_one {M : ℕ} (hM : 0 < M) : galois_equivariant_correspondence_growth.dou_100 M ^ (8 * M ^ 2) = 1 := by
  have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [galois_equivariant_correspondence_growth.dou_100, ← ex_nat_mul_2, show ((8 * M ^ 2 : ℕ) : ℂ) * (1 / (8 * M ^ 2)) = 1 by push_cast; field_simp, ex, mul_one]
  exact Complex.exp_two_pi_mul_I
def optional_place_transition {α₀ α β : Type} {j M : ℕ} (c : is_admissible_complex_matrix g r M) (a₀ : α₀ → ℂ) (a : α → ℂ) (b : β → ℂ) (p : Fin j → WittCoordinateLift (g + r)) :
    (α₀ ⊕ α) ⊕ β ⊕ Fin j × is_admissible_complex_matrix g r M → ℂ := Sum.elim (Sum.elim a₀ a) (Sum.elim b fun x => F.exists_intermediate_field_with_indep_generators (co M) c (p x.1) x.2)
theorem exists_ratio_generators (g_of_lefschetz_and_symmetric_operators : polynomial_pair_relation) (symmetric_shear_conjugation : F.frame_zilber_pink_height_bound) {α₀ α β : Type} [Fintype α₀] [Fintype α] [Fintype β] {R j M : ℕ} (h_loc_15100 : PolynomialMatrix_4.ContainsSpecialLinear_1 R)
    (hM : 0 < M) (combine_algebra_blocks : ThetaMonodromyCriterion g r M (relation_witness_subsets g M)) (eq : matrix_representation_condition g r M R) (c0 : 8 * M ^ 2 ≤ R) (c1 : Fintype.card (α₀ ⊕ α) ≤ R)
    (c2 : Fintype.card β + j * Fintype.card (is_admissible_complex_matrix g r M) + 1 ≤ R) (K : Subfield ℂ) [Countable K] [IsAlgClosed K]
    (c : is_admissible_complex_matrix g r M) (a₀ : α₀ → ℂ) (a : α → ℂ) (b : β → ℂ) {p : Fin j → WittCoordinateLift (g + r)}
    (hp : ∀ i, p i ∈ theta_coordinate_value_pow_four_transform g r ∧ co M (p i) c ≠ 0) : (∃ f : MvPolynomial (α₀ ⊕ α) ℤ, ClosedProjectiveEmbedding f (E 2 R) (2 ^ E 2 R) ∧
      aeval (Sum.elim a₀ a) f = 0 ∧ ∃ y, aeval (Sum.elim a₀ y) f ≠ 0) ∨ ∃ a' b' p', AlgebraicIndependent K a' ∧
      (∀ i, p' i ∈ theta_coordinate_value_pow_four_transform g r ∧ co M (p' i) c ≠ 0) ∧ (∀ f, SmoothHypersurfaces_1 R f → f (optional_place_transition c a₀ a b p) = 0 → f (optional_place_transition c a₀ a' b' p') = 0) ∧
      ∀ f, indexed_substitution_condition K f → f (optional_place_transition c a₀ a' b' p') = 0 → f (optional_place_transition c a₀ a b p) = 0 := by
  refine (geometric_reduction_of_coordinate_realization g_of_lefschetz_and_symmetric_operators symmetric_shear_conjugation h_loc_15100 c1 (β := Option (β ⊕ Fin j × is_admissible_complex_matrix g r M)) (by simpa using c2) K a₀ a
    fun o => o.elim (galois_equivariant_correspondence_growth.dou_100 M) (Sum.elim b fun x => F.exists_intermediate_field_with_indep_generators (co M) c (p x.1) x.2)).imp_right ?_
  rintro ⟨a', b', h1, h2, h3⟩
  have maximal_valuation_difference : 1 ≤ R := le_trans (by norm_num) h_loc_15100
  have map_zeta_ratio_inv_action : b' none ^ (8 * M ^ 2) - 1 = 0 := h2 _ (SmoothHypersurfaces_1.fg_adjoin_and_is_transcendence_basis (((complex_function_degree_condition.exists_complex_lattice_realization (Sum.inr none)).pow _).mono c0)
    (complex_function_degree_condition.tendsto_of_flat_valuation_transfer.mono (Nat.zero_le _)) maximal_valuation_difference) (sub_eq_zero.2 (double_pair_locus_pow_eq_one hM))
  have determinant_product_equations_of_fintype : galois_equivariant_correspondence_growth.dou_100 M - b' none = 0 := h3 _ ((indexed_substitution_condition.exists_complex_lattice_realization (Sum.inr none)).fg_adjoin_and_is_transcendence_basis (indexed_substitution_condition.const (algebraic_closure_le_factor_field K (mem_algebraic_numbers_iff_1.2
    (IsAlgebraic.of_pow (by positivity : 0 < 8 * M ^ 2) (by rw [sub_eq_zero.1 map_zeta_ratio_inv_action]; exact isAlgebraic_one)))))) (sub_self _)
  obtain ⟨𝓔, e1, e2⟩ := eq c
  choose p' p1 p2 projection_eq_of_bracket_eq_zero using fun i => e2 (fun k => b' (some (Sum.inr (i, k)))) (fun f hf => by
    have key := h2 _ (SmoothHypersurfaces_1.comp (d := 1) (e1 f hf).1 (σ := (α₀ ⊕ α) ⊕ Option (β ⊕ Fin j × is_admissible_complex_matrix g r M))
      (e := fun x o => o.elim (x (Sum.inr none)) fun k => x (Sum.inr (some (Sum.inr (i, k)))))
      (fun o => by cases o <;> exact complex_function_degree_condition.exists_complex_lattice_realization _) (by omega) le_rfl)
    simp only [Sum.elim_inr, Option.elim_none, Option.elim_some, ← sub_eq_zero.1 determinant_product_equations_of_fintype] at key
    exact key ((e1 f hf).2 _ (hp i).1 (hp i).2)) (by
    obtain ⟨⟨U, u1, mem_subfield_of_algebraic_sequence⟩, triple_sub_one_mul_eq_zero⟩ := combine_algebra_blocks.off _ (hp i).1
    have nz : ∀ k, co M (p i) k ≠ 0 → b' (some (Sum.inr (i, k))) ≠ 0 := fun k h z =>
      div_ne_zero h (hp i).2 (h3 _ (indexed_substitution_condition.exists_complex_lattice_realization (Sum.inr (some (Sum.inr (i, k))))) z)
    exact ⟨⟨U, u1, Finset.prod_ne_zero_iff.2 fun x hx => nz _ (Finset.prod_ne_zero_iff.1 mem_subfield_of_algebraic_sequence x hx)⟩,
      fun o => (triple_sub_one_mul_eq_zero o).imp fun x => nz _⟩)
  have s1 : optional_place_transition c a₀ a' (fun i => b' (some (Sum.inl i))) p' = fun i => Sum.elim (Sum.elim a₀ a') b' (Sum.map id some i) := by
    ext (i | i | i)
    exacts [rfl, rfl, congrFun (projection_eq_of_bracket_eq_zero i.1) i.2]
  have s2 : optional_place_transition c a₀ a b p = fun i => Sum.elim (Sum.elim a₀ a) (fun o : Option _ => o.elim (galois_equivariant_correspondence_growth.dou_100 M)
      (Sum.elim b fun x : Fin j × is_admissible_complex_matrix g r M => F.exists_intermediate_field_with_indep_generators (co M) c (p x.1) x.2)) (Sum.map id some i) := by
    ext (i | i) <;> rfl
  refine ⟨a', fun i => b' (some (Sum.inl i)), p', h1, fun i => ⟨p1 i, p2 i⟩, fun f hf => ?_, fun f hf => ?_⟩ <;> rw [s1, s2]
  exacts [h2 _ (hf.exists_polynomial_lift_with_support (Sum.map id some)), h3 _ (indexed_substitution_comp hf (Sum.map id some))]
end is_admissible_matrix.period_block_projection
