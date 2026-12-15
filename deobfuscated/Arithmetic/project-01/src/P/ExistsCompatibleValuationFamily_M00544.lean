import P.PowLeSpanBoundedMonomials_M93738
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.K
open MvPolynomial Module Set
open E291425 (base_field)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over sup_coordinate_valuation)
open IntermediateField (adjoin)
noncomputable section
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}

omit [Fintype ι] in
theorem total_degree_aeval_le_of_total_degree_le_one {q : σ → MvPolynomial ι k} (hq : ∀ a, (q a).totalDegree ≤ T) (χ : MvPolynomial σ k) :
    (aeval q χ).totalDegree ≤ χ.totalDegree * T := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun a _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hq a))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (le_totalDegree hd)
omit [Fintype ι] in
theorem exists_compatible_valuation_family_2 [IsAlgClosed Ω] {y' : σ → Ω'} {y : σ → Ω} (h : eval_eq_zero_of_mapped_theta_vanishing k y' ≤ eval_eq_zero_of_mapped_theta_vanishing k y) : ∃ (O : ValuationSubring Ω') (r : Ω' → Ω),
    Over k O ∧ ValuedFieldExtensions_6.spanning_family_vanishing_criterion.IsValuationRingSpecialization k O r ∧ ∀ a, y' a ∈ O ∧ r (y' a) = y a := by
  classical
  let φ := (aeval y' : MvPolynomial σ k →ₐ[k] Ω').toRingHom
  obtain ⟨ξ, hξ⟩ : ∃ ξ : φ.range →+* Ω, ∀ P, ξ (φ.rangeRestrict P) = aeval y P :=
    ⟨φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨(aeval y : _ →ₐ[k] Ω).toRingHom, fun P hP =>
      h (mem_vanishing_ideal_iff_aeval_eq_zero.2 (congrArg Subtype.val (RingHom.mem_ker.1 hP)))⟩, fun P => RingHom.liftOfRightInverse_comp_apply _ _ _ _ _⟩
  obtain ⟨O, hle, ρ, h1, h2⟩ := ValuedFieldExtensions_6.exists_residue_map φ.range ξ
  have e : ∀ (P : MvPolynomial σ k) {a} (_ : aeval y' P = a), ∃ ha : a ∈ O, ρ ⟨a, ha⟩ = aeval y P := by
    rintro P _ rfl
    exact ⟨hle ⟨P, rfl⟩, (h1 (φ.rangeRestrict P)).trans (hξ P)⟩
  exact ⟨O, fun a => if h : a ∈ O then ρ ⟨a, h⟩ else 0, fun c => (e _ (aeval_C _ c)).1, ValuedFieldExtensions_6.spanning_family_vanishing_criterion.specialization_of_residue_map _ ρ
    (fun c => (e _ (aeval_C _ c)).2.trans (aeval_C _ c)) h2 fun a ha => dif_pos ha, fun a => ⟨(e _ (aeval_X _ a)).1,
      (dif_pos (e _ (aeval_X _ a)).1).trans ((e _ (aeval_X _ a)).2.trans (aeval_X _ a))⟩⟩
theorem mat_100 [CharZero k] [IsAlgClosed Ω] (hT : 2 ≤ T) (hS : PolynomialGrowthFiltration S T) {z' : ι → Ω'} (hz : Top S z') {z : ι → Ω}
    (hn : ¬ eval_eq_zero_of_mapped_theta_vanishing k z' ≤ eval_eq_zero_of_mapped_theta_vanishing k z) : ∃ r ∈ eval_eq_zero_of_mapped_theta_vanishing k z', r ∉ eval_eq_zero_of_mapped_theta_vanishing k z ∧ r.totalDegree ≤ T ^ (2 * Fintype.card ι) := by
  obtain ⟨I, -, ist_101, ite_101⟩ := exists_filtered_section_pair (k := k) z' (J := ∅) algebraicIndependent_empty_type
  obtain ⟨c, hc⟩ := homogeneous_ideal_dependence (k := k) ((fun i : I => z' i) ∘ (Fintype.equivFin I).symm) z' fun i => by
    rw [NaturalScalarFamilyCondition, (Equiv.surjective _).range_comp]; exact ite_101 i
  obtain ⟨lin, l1, exists_square_decomposition_of_quartic, exi_119⟩ : ∃ lin : (ι → k) → MvPolynomial ι k, (∀ c, (lin c).totalDegree ≤ 1) ∧
      (∀ c (x : ι → Ω), aeval x (lin c) = ∑ i, c i • x i) ∧ ∀ c, ∑ i, c i • z' i = aeval z' (lin c) :=
    ⟨fun c => ∑ i, c i • X i, fun c => totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le _ _).trans (totalDegree_X i).le,
      fun c x => by simp, fun c => by simp⟩
  simp only [exi_119] at hc
  have int : ∀ i, IsIntegral (Algebra.adjoin k (range fun a => aeval z' (lin (c a)))) (z' i) := fun i => is_integral_adjoin_of_change_generators hc
    (isIntegral_algebraMap (x := (⟨z' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (range z'))))
  have valuation_int_eq_one_of_not_dvd_1 : AlgebraicIndependent k fun a => aeval z' (lin (c a)) := algebraic_independent_iff_eval_matrix.2 ((Nat.cast_le.2 (Fintype.card_fin _).le).trans
    ((algebraic_independent_iff_eval_matrix.1 ist_101).trans (algebraic_of_affine_coordinates (t := fun a => aeval z' (lin (c a))) fun i => (int i.1).isAlgebraic)))
  obtain ⟨d, hd⟩ := ValuedFieldExtensions_6.D.exists_index_of_distinct_coordinates (k := k) _ ((finite_of_encard_le_coe (ValuedFieldExtensions_6.D.integral_adjoin_transfer_1 z' (fun a => lin (c a)) (exists_invertible_matrix_of_composition valuation_int_eq_one_of_not_dvd_1)
    int Ω fun a => aeval z (lin (c a)))).insert z)
  obtain ⟨Y, frame_residual, mixed_anticommutator_eq_scaled_delta, y2⟩ : ∃ Y : Option (Fin (Fintype.card I)) → MvPolynomial ι k, (∀ o, (Y o).totalDegree ≤ 1) ∧ Y none = lin d ∧
    ∀ a, lin (c a) = Y (some a) := ⟨fun o => lin (o.elim d c), fun _ => l1 _, rfl, fun _ => rfl⟩
  simp only [y2] at hc valuation_int_eq_one_of_not_dvd_1 hd
  obtain ⟨R, -, r2, add_le_mul_add_div⟩ := polynomial_growth_of_independent_eval (by omega) hS Y (fun o => (frame_residual o).trans (by omega)) hz valuation_int_eq_one_of_not_dvd_1 fun i => by
    simp only [← y2]; exact (int i).isAlgebraic
  refine ⟨aeval Y R, mem_vanishing_ideal_iff_aeval_eq_zero.2 ((comp_aeval_apply Y (aeval z') R).trans ((add_le_mul_add_div R).2 dvd_rfl)), fun h => hn ?_,
    (total_degree_aeval_le_of_total_degree_le_one frame_residual R).trans ((mul_one _).trans_le (r2.trans (pow_le_span_bounded_monomials hT _)))⟩
  obtain ⟨O, r, o, hr, e⟩ := exists_compatible_valuation_family_2 (k := k) (y' := fun o => aeval z' (Y o)) (y := fun o => aeval z (Y o)) fun P hP =>
    Ideal.mem_of_dvd _ ((add_le_mul_add_div P).1 (mem_vanishing_ideal_iff_aeval_eq_zero.1 hP)) (mem_vanishing_ideal_iff_aeval_eq_zero.2 ((comp_aeval_apply Y (aeval z) R).symm.trans (mem_vanishing_ideal_iff_aeval_eq_zero.1 h)))
  have ev := hr.aeval o (mem_of_sup_coordinate_le (hc O o) fun a => (e (some a)).1)
  have le : eval_eq_zero_of_mapped_theta_vanishing k z' ≤ eval_eq_zero_of_mapped_theta_vanishing k (r ∘ z') := fun P hP =>
    mem_vanishing_ideal_iff_aeval_eq_zero.2 (by rw [ev, mem_vanishing_ideal_iff_aeval_eq_zero.1 hP, ← map_zero (aeval (R := k) z'), ← ev, map_zero])
  have e0 := (ev (Y none)).trans (e none).2
  rw [mixed_anticommutator_eq_scaled_delta, exists_square_decomposition_of_quartic, exists_square_decomposition_of_quartic] at e0
  rwa [hd (Or.inr ⟨le, fun a => (ev (Y (some a))).trans (e (some a)).2⟩) (Or.inl rfl) e0] at le
theorem valuation_extension_with_witnesses : extend_with_witnesses := fun ι _ => ⟨2 * Fintype.card ι + 2 * Fintype.card ι, fun T S Ω _ _ z hT hS hz => by
  obtain ⟨s, r, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := exists_minimal_prime_separators (top_iff_mem_minimal_primes.1 hz) (fun r => r.totalDegree ≤ T ^ (2 * Fintype.card ι)) fun Q hQ hn => by
    obtain ⟨L, _, _, _, z', rfl⟩ := ValuedFieldExtensions_6.D.exi_109 hQ.1.1
    rw [← ValuedFieldExtensions_6.spanning_family_vanishing_criterion.quadratic_annihilator_comp_alg_hom (IsScalarTower.toAlgHom base_field Ω (AlgebraicClosure Ω)) z] at hn ⊢
    exact mat_100 hT hS (top_iff_mem_minimal_primes.2 hQ) hn
  refine ⟨_, (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ s2).trans ?_), mt mem_vanishing_ideal_iff_aeval_eq_zero.2 mul_vec_eq_zero_of_det_ne_zero,
    fun a ha h => determinant_product_equations_of_pos _ (RingHom.ker_isPrime _) (Ideal.span_le.2 ha) (mt mem_vanishing_ideal_iff_aeval_eq_zero.1 h)⟩
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (card_minimal_primes_le hT hS s s1)⟩

end
end AlgebraicCoordinates_1.K
