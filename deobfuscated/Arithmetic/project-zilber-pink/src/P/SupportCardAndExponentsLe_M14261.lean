import P.AffineRelationSystem_M29571

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.rational_matrix_bound
open SiegelGeometry.scalar_extension_condition_1 MvPolynomial
open PolynomialMatrix_4 (ContainsSpecialLinear_1 exists_ring_maps_with_nilpotent_images Le)
variable {ι σ F : Type} [Fintype ι]

theorem support_card_and_exponents_le {f : MvPolynomial ι ℤ} {D : ℕ} (h : f.totalDegree ≤ D) : f.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (D + 1)) (fun μ : ι →₀ ℕ => ⇑μ)
    (fun μ hμ => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
      (((monomial_le_degreeOf i hμ).trans (degreeOf_le_totalDegree f i)).trans h))))
    fun _ _ _ _ e => DFunLike.coe_injective e).trans_eq (by simp)
theorem sum_exponents_le_of_mem_support {f : MvPolynomial ι ℤ} {D : ℕ} (h : f.totalDegree ≤ D) {μ} (hμ : μ ∈ f.support) : ∑ i, μ i ≤ D :=
  ((Finsupp.sum_fintype μ (fun _ e => e) fun _ => rfl).ge.trans (le_totalDegree hμ)).trans h
def hom (D : ℕ) (f : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ μ ∈ f.support, C (f.coeff μ) * (X none ^ (D - ∑ i, μ i) * ∏ i, X (some i) ^ μ i)
theorem homogeneous_eval_embedding_comparison [Field F] (l : F) (x : ι → F) {f : MvPolynomial ι ℤ} {D : ℕ} (h : f.totalDegree ≤ D) :
    aeval (fun o : Option ι => o.elim l fun i => l * x i) (hom D f) = l ^ D * aeval x f := by
  conv_rhs => rw [f.as_sum]
  rw [hom, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (sum_exponents_le_of_mem_support h hμ)
  simp only [aeval_monomial_eq_prod, map_mul, map_pow, map_prod, aeval_C, aeval_X, Option.elim, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Nat.add_sub_cancel_left]
  ring
theorem closed_embedding_homogenization {f : MvPolynomial ι ℤ} {D : ℕ} {B : ℝ} (h : ClosedProjectiveEmbedding f D B) :
    ClosedProjectiveEmbedding (hom D f) D (((D + 1) ^ Fintype.card ι : ℕ) * B) := by
  obtain ⟨h1, h2⟩ := level_subgroup.analytic_composition_bound _ f D B h
  refine (ClosedProjectiveEmbedding.pol_100 _ (B := B) fun μ hμ t ρ r1 r2 => ?_).mono le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (support_card_and_exponents_le h1)) h.nonneg_of_invariant_approximation)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (sum_exponents_le_of_mem_support h1 hμ)
  simp only [map_mul, map_pow, map_prod, aeval_X, norm_mul, norm_pow, norm_prod, Nat.add_sub_cancel_left, eq_intCast,
    map_intCast, Complex.norm_intCast]
  rw [add_comm, pow_add, ← Finset.prod_pow_eq_pow_sum]
  have := h.nonneg_of_invariant_approximation
  gcongr
  exacts [h2 μ, r2 _, r2 _]

omit [Fintype ι] in
theorem finite_adjoin_degree_bound {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (a : ι → L) {n : ℕ}
    (h : ∀ j, ∃ p : Polynomial L, p ≠ 0 ∧ p.natDegree ≤ n ∧ (∀ k, p.coeff k ∈ Set.range (algebraMap K L)) ∧ p.eval (a j) = 0)
    (s : Finset ι) : Module.finrank K (IntermediateField.adjoin K (a '' s)) ≤ n ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty]; simp
  | insert j s hj ih =>
    obtain ⟨p, p0, d, c, e⟩ := h j
    obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts p).1 ((Polynomial.lifts_iff_coeff_lifts p).2 c)
    rw [Polynomial.eval_map_algebraMap] at e
    rw [Polynomial.natDegree_map] at d
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      Finset.card_insert_of_notMem hj, pow_succ']
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ e) (by rintro rfl; simp at p0)).trans d

variable [Fintype σ] [Field F] [CharZero F] {Y Z : ℕ} {z : ι → F} {I : σ → ι} {P : ι → MvPolynomial (Option σ) ℤ}

theorem exists_transcendence_basis_of_valuations [IsAlgClosed F] (h : ScaledLaurentMonomialData Y Z z I P) (hY : ContainsSpecialLinear_1 Y) (m : Fintype.card ι ≤ Y) (int_109 : exists_ring_maps_with_nilpotent_images 20 Y ≤ Z) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ζ : ι → L), IsTranscendenceBasis ℚ (ζ ∘ I) ∧
      (∀ f : MvPolynomial ι ℤ, aeval ζ f = 0 → aeval z f = 0) ∧ ∀ f, WeightedIrreducibilityBounds Y f → aeval z f = 0 → aeval ζ f = 0 := by
  classical
  obtain ⟨L, _, _, _, T, hT⟩ : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : σ → L),
      IsTranscendenceBasis ℚ T := by
    obtain ⟨L, _, _, i, T, h⟩ := IntegralSpecialization_1.derivation_submodule_transfer ℚ (Fintype.card σ)
    exact ⟨L, _, algebraRat.charZero L, i, _, by convert h.comp_equiv (Fintype.equivFin σ); exact Subsingleton.elim _ _⟩
  obtain ⟨ev, exi_115⟩ := (ApproximateDerivation_1.lie_residual_commutes _ L T hT F).1 (z ∘ I)
  have vj : ∀ f, val ev (eval_int_mv_polynomial T f) = eval_int_mv_polynomial (z ∘ I) f := fun f => by
    rw [eval_int_eq_aeval, place_aeval ev (coordinate_mem_generated T), funext exi_115]; rfl
  have d1 : ∀ j, 1 ≤ (U (P j)).natDegree := fun j => Nat.pos_of_ne_zero fun e => h.sep j (by
    rw [aeval_option_eq_eval_extra_variable, univariate_pderiv_none, Polynomial.derivative_of_natDegree_zero e, Polynomial.eval₂_zero])
  have entry_condition : ∀ j, U (P j) ≠ 0 := fun j e => by have := d1 j; simp [e] at this
  let l : ι → MvPolynomial σ ℤ := fun j => (U (P j)).leadingCoeff
  have sl : ∀ j, WeightedIrreducibilityBounds Y (l j) := fun j => projective_embedding_coeff (h.sz j) _
  have mem_span_bounded_kernel_vectors : ∀ j, eval_int_mv_polynomial (z ∘ I) (l j) ≠ 0 := fun j e => Polynomial.leadingCoeff_ne_zero.2 (entry_condition j)
    (h.ind _ ((sl j).mono ((PolynomialMatrix_4.term_le_fibre_bound 20 Y).trans int_109)) e)
  have h_le_7708 : ∀ j, eval_int_mv_polynomial T (l j) ≠ 0 := fun j e => mem_span_bounded_kernel_vectors j (by rw [← vj, e, place_val_zero])
  have local_congruence_of_intertwining := fun j => Polynomial.monic_integralNormalization (entry_condition j)
  have integral_exponent_matrix : ∀ j, ((U (P j)).integralNormalization.map (eval_int_mv_polynomial T)).natDegree = (U (P j)).natDegree := fun j =>
    ((local_congruence_of_intertwining j).natDegree_map _).trans Polynomial.natDegree_integralNormalization
  choose a bound_mono_left a1 a2 using fun j => (ApproximateDerivation_1.lie_residual_commutes _ L T hT F).2 ev _ (eval_int_mv_polynomial (z ∘ I) (l j) * z j) ((local_congruence_of_intertwining j).map (eval_int_mv_polynomial T))
    (fun k => IntegralSpecialization_1.witt_lift_coeff_sum _ (coordinate_mem_generated T) _ k) (by
      simp only [Polynomial.coeff_map, vj, (local_congruence_of_intertwining j).natDegree_map]
      rw [← Polynomial.eval₂_eq_sum_range, Polynomial.integralNormalization_eval₂_leadingCoeff_mul (d1 j)]
      exact mul_eq_zero_of_right _ ((aeval_option_eq_eval_extra_variable (z ∘ option_elim_comp_1 I j) _).symm.trans (h.root j)))
  have ha : ∀ j, finite_place_sum T (a j) Y (2 ^ (Y + Y * Y)) := fun j => (finite_place_sum_of_root (ist_100 (Y * Y)) ((local_congruence_of_intertwining j).map (eval_int_mv_polynomial T)) (a1 j) fun k hk => by
    rw [integral_exponent_matrix] at hk ⊢
    have := nat_degree_le_of_embedding (h.sz j)
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt hk
    rw [Polynomial.coeff_map, Polynomial.integralNormalization_coeff_ne_natDegree hk.ne,
      show (U (P j)).natDegree - 1 - k = i by omega, show (U (P j)).natDegree - k = i + 1 by omega]
    exact finite_place_sum.map_pow_and_aeval_of_map_mul_right (((projective_embedding_coeff (h.sz j) k).mul ((sl j).pow i)).mono (le_of_eq (by ring)) (by
      rw [← pow_succ']; exact ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets Y).pow (by omega)).2))).mono le_rfl
    ((has_normalized_inverse_data.linear_differential_operator_identity ((integral_exponent_matrix j).trans_le (nat_degree_le_of_embedding (h.sz j)))).mul (has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _)).2
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ι → L, ∀ j, a j = eval_int_mv_polynomial T (l j) * ζ j := ⟨fun j => a j / eval_int_mv_polynomial T (l j), fun j =>
    (mul_div_cancel₀ _ (h_le_7708 j)).symm⟩
  have eT : ζ ∘ I = T := funext fun s => by
    have := a1 (I s)
    rw [Polynomial.eval_map, hζ, Polynomial.integralNormalization_eval₂_leadingCoeff_mul (d1 _)] at this
    have := (aeval_option_eq_eval_extra_variable (fun o => o.elim (ζ (I s)) T) _).trans ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (h_le_7708 _)))
    rw [h.free, map_sub, aeval_X, aeval_X] at this
    exact sub_eq_zero.1 this
  have antilinear_part_eq : ∀ j, eval_int_mv_polynomial T (∏ i, l i) * ζ j = eval_int_mv_polynomial T (∏ i ∈ Finset.univ.erase j, l i) * a j := fun j => by
    rw [hζ, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hl : ∀ s : Finset ι, finite_place_sum T (eval_int_mv_polynomial T (∏ i ∈ s, l i)) (Y * Y) (2 ^ (Y * Y)) := fun s => by
    rw [map_prod]
    exact (finite_place_sum.witt_filtration_finset_prod s fun i _ => finite_place_sum.map_pow_and_aeval_of_map_mul_right (sl i)).mono (Nat.mul_le_mul_right Y (s.card_le_univ.trans m))
      ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets Y).pow (s.card_le_univ.trans m)).2
  let b : Option ι → L := fun o => o.elim (eval_int_mv_polynomial T (∏ i, l i)) fun j => eval_int_mv_polynomial T (∏ i, l i) * ζ j
  have hb : ∀ o, finite_place_sum T (b o) (Y * Y + Y) (2 ^ (Y * Y + (Y + Y * Y))) := Option.rec ((hl _).mono (by omega)
    ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _).le (by omega))) fun j => (show b (some j) = _ from antilinear_part_eq j) ▸ ((hl _).mul (ha j)).mono le_rfl (pow_add _ _ _).ge
  have key : ∀ (f : MvPolynomial ι ℤ) D, f.totalDegree ≤ D →
      val ev (aeval b (hom D f)) = eval_int_mv_polynomial (z ∘ I) (∏ i, l i) ^ D * aeval z f := fun f D d => by
    rw [place_aeval ev fun o => (hb o).matrix_relation_of_mem, ← homogeneous_eval_embedding_comparison _ _ d]
    congr 2
    refine funext (Option.rec (vj _) fun j => (congrArg _ (antilinear_part_eq j)).trans ?_)
    rw [residue_congr_mul ev (hl _).matrix_relation_of_mem (bound_mono_left j), vj, a2, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    rfl
  refine ⟨L, _, ‹_›, ‹_›, ζ, eT ▸ hT, fun f e => ?_, fun f s e => ?_⟩
  · have := key f _ le_rfl
    rw [homogeneous_eval_embedding_comparison _ _ le_rfl, e, mul_zero, place_val_zero, map_prod] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => mem_span_bounded_kernel_vectors i))
  have d := (level_subgroup.analytic_composition_bound _ _ _ _ s).1
  have := hT.isAlgebraic_field
  have : FiniteDimensional (matrix_submodule T) (IntermediateField.adjoin (matrix_submodule T) (a '' (Finset.univ : Finset ι))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have map_symplectic_matrix : ∀ f, eval_int_mv_polynomial T f ∈ IntermediateField.adjoin (matrix_submodule T) (a '' (Finset.univ : Finset ι)) := fun f =>
    IntermediateField.algebraMap_mem _ (⟨_, aeval_mem_of_integral_coeffs _ (mem_matrix_submodule T) f⟩ : matrix_submodule T)
  have evr_100 : Le 20 Y (Y ^ Fintype.card ι * ((Y * Y + Y) * Y)) := by with_reducible_and_instances repeat' first | exact .measure_singleton_eq_zero le_rfl | exact .measure_singleton_eq_zero ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .lit (by omega)
  have blm_100 : Le 20 Y (Y ^ Fintype.card ι * ((Y + 1) * Y + Y + (Y * Y + (Y + Y * Y)) * Y + 1)) := by with_reducible_and_instances repeat' first | exact .measure_singleton_eq_zero le_rfl | exact .measure_singleton_eq_zero ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .bounded_projection_nat_cast (by omega)
  have := box_parametrization_principle.star _ L T hT F ev _ _ ((Y + 1) * Y + Y + (Y * Y + (Y + Y * Y)) * Y) (Y ^ Fintype.card ι) Z
    (indep_congr_1 h.ind exi_115) ((finite_place_sum.comp (closed_embedding_homogenization s) (ist_100 _) hb).mono le_rfl (by
      rw [Nat.cast_pow]; exact ((((has_normalized_inverse_data.linear_differential_operator_identity le_rfl).pow m).mul (has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets Y)).mul ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _).pow le_rfl)).2))
    ((minpoly_degree_le_finrank (aeval_mem_of_integral_coeffs _ (Option.rec (map_symplectic_matrix _) fun j => (show b (some j) = _ from antilinear_part_eq j) ▸ mul_mem (map_symplectic_matrix _)
      (IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem a (Finset.mem_univ j)))) _)).trans
      (finite_adjoin_degree_bound a (fun j => ⟨_, ((local_congruence_of_intertwining j).map (eval_int_mv_polynomial T)).ne_zero, (integral_exponent_matrix j).trans_le (nat_degree_le_of_embedding (h.sz j)),
        fun k => ⟨⟨_, IntegralSpecialization_1.witt_lift_coeff_sum (matrix_submodule T) (mem_matrix_submodule T) _ k⟩, rfl⟩, a1 j⟩) _))
    ((evr_100 hY).trans int_109) ((blm_100 hY).trans int_109) (by rw [key f Y d, e, mul_zero])
  rw [homogeneous_eval_embedding_comparison _ _ d, map_prod] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => h_le_7708 i))

end differentiable_function_integral_estimate.rational_matrix_bound
