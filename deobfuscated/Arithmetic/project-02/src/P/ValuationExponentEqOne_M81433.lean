import P.OrdDiv_M74670

noncomputable section
namespace w_arith.UniformTestBounds.ValuationSubmodules
open has_bounded_polynomial_representation.V has_bounded_polynomial_representation.V.ValuationExtension_1 IntermediateField Module

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k] [Mie_100 k F]

theorem valuation_exponent_eq_one_2 (hH : UniformTestBounds.analytic_regularity_condition_8) {x : F} (hx : Transcendental k x) : ∃ T : Finset k, ∀ a, a ∉ T →
    ∀ P : PadicComplexValuation k F, P.1 (x - algebraMap k F a) < 1 → P.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k F a) = 1 := by
  classical
  obtain ⟨T₀, hT⟩ := hH k F x hx
  refine ⟨insert 0 T₀, fun a ha => ?_⟩
  rw [Finset.mem_insert, not_or] at ha
  have x0 : x ≠ 0 := fun e => hx (e ▸ isAlgebraic_zero)
  have h_loc_13999 : Transcendental k (x - algebraMap k F a) := (transcendental_parameter_sub_const (TranscendentalParameter.mk hx) a).tr
  have frame_residual : x - algebraMap k F a ≠ 0 := fun e => h_loc_13999 (e ▸ isAlgebraic_zero)
  have fin : ∀ T : Finset k, {P : PadicComplexValuation k F | 1 < P.1 x ∨ P.ev x ∈ T}.Finite := fun T =>
    ((finite_valuation_ne_one x0).subset fun P h => ne_of_gt h).union (finite_specialized_zero_set_1 hx T.finite_toSet)
  have hZ' : ∀ P : PadicComplexValuation k F, P.1 (x - algebraMap k F a) < 1 ↔ P.ev x = a := fun P => by
    refine ⟨P.eval_eq_quadratic_remainder, fun e => ?_⟩
    have : P.1 x ≤ 1 := not_lt.1 fun c => ha.1 (e ▸ P.eval_eq_zero_of_one_lt c)
    simpa [e] using P.from_spec_eval_of_is_affine_open this
  set Z := (exists_monic_division_degree_bound k (x - algebraMap k F a))⁺.support
  have int_109 : ∀ P, P ∈ Z ↔ P.1 (x - algebraMap k F a) < 1 := fun P => by
    rw [Finsupp.mem_support_iff, posPart_def, Finsupp.sup_apply, local_order_eq_valuation_exponent, Finsupp.zero_apply,
      ← P.valuation_factor_pos_of_finite frame_residual]
    omega
  set A₀ := (fin T₀).toFinset
  set A₁ := (fin (insert a T₀)).toFinset
  have hA : A₁ = A₀ ∪ Z := by
    ext P
    simp only [A₀, A₁, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_union, int_109, hZ',
      Finset.mem_insert]
    tauto
  have hd : Disjoint A₀ Z := Finset.disjoint_left.2 fun P h h' => by
    simp only [A₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    rw [int_109, hZ'] at h'
    rcases h with h | h
    · exact ha.1 (h' ▸ P.eval_eq_zero_of_one_lt h)
    · exact ha.2 (h' ▸ h)
  have e0 := (hT T₀ A₀ fun P => by simp [A₀]).2 le_rfl
  have e1 := (hT (insert a T₀) A₁ fun P => by simp [A₁]).2 (Finset.subset_insert _ _)
  have nat_matrix_cast : (Z.card : ℤ) = finrank k⟮x⟯ F := by
    rw [hA, Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem ha.2] at e1
    push_cast at e1
    linarith
  have sZ : ∑ P ∈ Z, P.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k F a) = finrank k⟮x⟯ F := by
    have m1 : x ∈ k⟮x - algebraMap k F a⟯ := by
      simpa using add_mem (mem_adjoin_simple_self k (x - algebraMap k F a)) (IntermediateField.algebraMap_mem _ a)
    have dot_product_singleton_words : x - algebraMap k F a ∈ k⟮x⟯ :=
      sub_mem (mem_adjoin_simple_self k x) (IntermediateField.algebraMap_mem _ a)
    rw [exists_spanning_families_of_power_bound m1 dot_product_singleton_words, ← positive_divisor_degree_eq_finrank h_loc_13999]
    change _ = ∑ P ∈ Z, _
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [posPart_def, Finsupp.sup_apply, local_order_eq_valuation_exponent, Finsupp.zero_apply]
    have := (P.valuation_factor_pos_of_finite frame_residual).2 ((int_109 P).1 hP)
    omega
  have h1 : ∑ P ∈ Z, (P.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k F a) - 1) = 0 := by
    rw [Finset.sum_sub_distrib, sZ, Finset.sum_const, nsmul_eq_mul, mul_one, nat_matrix_cast, sub_self]
  intro P hP
  have := (Finset.sum_eq_zero_iff_of_nonneg fun Q hQ => by
    have := (Q.valuation_factor_pos_of_finite frame_residual).2 ((int_109 Q).1 hQ); omega).1 h1 P ((int_109 P).2 hP)
  omega

end w_arith.UniformTestBounds.ValuationSubmodules
