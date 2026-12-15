import P.MemPlaceRingIff_M59725

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open Module
open scoped Classical NNReal

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S)

theorem push_eq_fiber_sum (E : CartierDivisor Ω F) (β : S.monodromy_comparison_condition) :
    M.push E β.1 β.2 = E.sum fun x k => if M.sp x = β then k else 0 := by
  refine CartierDivisor.divisor_of_function_apply _ (((E.support.image M.sp).finite_toSet.preimage
    (sigma_mk_injective (β := fun i => Place_1 L (S.K i)) (i := β.1)).injOn).subset fun P hP => ?_) _
  obtain ⟨x, hx, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hx, by by_contra h'; exact h (if_neg h')⟩)

theorem push_add (E E' : CartierDivisor Ω F) : M.push (E + E') = M.push E + M.push E' := by
  funext i
  ext P
  rw [Pi.add_apply, Finsupp.add_apply, push_eq_fiber_sum M _ ⟨i, P⟩, push_eq_fiber_sum M _ ⟨i, P⟩, push_eq_fiber_sum M _ ⟨i, P⟩]
  exact Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp

theorem eventual_estimate_of_galois_measure : M.push 0 = 0 := by simpa using push_add M 0 0

theorem single_divisor_apply (γ β : S.monodromy_comparison_condition) (j : ℤ) :
    (Pi.single γ.1 (Finsupp.single γ.2 j) : ∀ i, CartierDivisor L (S.K i)) β.1 β.2 = if γ = β then j else 0 := by
  obtain ⟨i, P⟩ := γ
  obtain ⟨i', P'⟩ := β
  by_cases h : i = i'
  · subst h
    simp [Finsupp.single_apply]
  · rw [Pi.single_eq_of_ne (Ne.symm h), if_neg fun e => h (congrArg Sigma.fst e)]
    rfl

theorem push_single (x : Place_1 Ω F) (j : ℤ) :
    M.push (Finsupp.single x j) = Pi.single (M.sp x).1 (Finsupp.single (M.sp x).2 j) := by
  funext i
  ext P
  rw [push_eq_fiber_sum M _ ⟨i, P⟩, single_divisor_apply _ ⟨i, P⟩, Finsupp.sum_single_index (by simp)]

theorem multiplicity_eq_fiber_sum (E : CartierDivisor Ω F) (i : S.ι) :
    (M.push E i).finrank_adjoin_le_card_of_galois_labels = E.sum fun x k => if (M.sp x).1 = i then k else 0 := by
  induction E using Finsupp.induction_linear with
  | zero => simp [eventual_estimate_of_galois_measure, CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
  | add E E' h h' =>
    rw [push_add, Pi.add_apply, CartierDivisor.support_partial_degree_add, h, h']
    exact (Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp).symm
  | single x j =>
    rw [push_single, Finsupp.sum_single_index (by simp)]
    split_ifs with h
    · subst h
      simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
    · simp [Pi.single_eq_of_ne (Ne.symm h), CartierDivisor.finrank_adjoin_le_card_of_galois_labels]

theorem sum_degree_push (E : CartierDivisor Ω F) : ∑ i, (M.push E i).finrank_adjoin_le_card_of_galois_labels = E.finrank_adjoin_le_card_of_galois_labels := by
  simp only [multiplicity_eq_fiber_sum, Finsupp.sum]
  rw [Finset.sum_comm]
  simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum]

theorem push_eq_zero_of_avoids_marked {E : CartierDivisor Ω F} (hE : ∀ x, E x ≠ 0 → M.sp x ∉ S.filtration_data_of_injective_cast) {β : S.monodromy_comparison_condition} (hβ : β ∈ S.filtration_data_of_injective_cast) :
    M.push E β.1 β.2 = 0 := by
  rw [push_eq_fiber_sum]
  exact Finset.sum_eq_zero fun x hx => if_neg fun h : M.sp x = β => hE x (Finsupp.mem_support_iff.1 hx) (h ▸ hβ)

theorem sum_single_filter_apply {α : Type} (D : Finset α) (m : ℤ) (p : α → Prop) [DecidablePred p] :
    ((∑ x ∈ D, Finsupp.single x m).sum fun x k => if p x then k else 0) = ∑ x ∈ D, if p x then m else 0 := by
  rw [Finsupp.sum_of_support_subset _ (s := D) _ _ (by simp)]
  · exact Finset.sum_congr rfl fun x hx => by rw [divisor_sum_single_apply, if_pos hx]
  · intro x hx
    by_contra h
    exact Finsupp.mem_support_iff.1 hx (by rw [divisor_sum_single_apply, if_neg h])

theorem push_sum_single_apply {D : Finset (Place_1 Ω F)} (hD : Set.InjOn M.sp D) (m : ℤ) (β : S.monodromy_comparison_condition) :
    M.push (∑ x ∈ D, Finsupp.single x m) β.1 β.2 = if β ∈ D.image M.sp then m else 0 := by
  rw [push_eq_fiber_sum, sum_single_filter_apply D m fun x => M.sp x = β, ← Finset.sum_image (f := fun γ => if γ = β then m else 0) hD]
  simp

variable [Algebra L Ω] [IsCurveFunctionField Ω F] {t : Ω} {X : Frame Ω F} {b : AbsoluteValueExtensionPoint L t} {M}

theorem exists_finite_iterate_representatives (cl : Bou_101) (scaled_det_eq_of_mem_span : GaussSumFactorizationData) (definable_of_prime_presentations : DifferentialExactness) (rr : intermediate_valuation_condition_4) (ht : TrivialPolynomialReduction L t) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F)
    (hM : IntegralProjectiveFamily X b.1 M) (n : ℤ) (E : CartierDivisor Ω F) (T : Set S.ι) (hE : ∀ x, E x ≠ 0 → M.sp x ∉ S.filtration_data_of_injective_cast)
    (h1 : ∀ i ∈ T, S.d i = 0 ∧ prime_matrix_condition_of_siegel_geometry L (S.K i) = 0 ∧ 0 ≤ (M.push E i).finrank_adjoin_le_card_of_galois_labels)
    (h2 : ∀ β ∈ S.filtration_data_of_injective_cast, β.1 ∈ T → (S.adj_100 β).1 ∉ T) (h3 : ∀ i ∉ T, 0 < (n - 1) * S.d i + (M.push E i).finrank_adjoin_le_card_of_galois_labels)
    (h4 : 0 < (n - 1) * (2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) + E.finrank_adjoin_le_card_of_galois_labels) :
    (finrank L (S.FilteredRationalSection n (M.push E)) : ℤ) = (2 * n - 1) * (prime_matrix_condition_of_siegel_geometry Ω F - 1) + E.finrank_adjoin_le_card_of_galois_labels ∧
      ∀ y ∈ S.FilteredRationalSection n (M.push E), ∃ q ∈ X.R n E, (∀ i, M.complex_differentiable_iff_antilinear_zero X n i q ≤ 1) ∧ M.cusp_norm_bounds X n q = y := by
  have e1 := (rr L S n _ T (fun β hβ => push_eq_zero_of_avoids_marked M hE hβ) h1 h2 h3).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_degree_push,
    scaled_det_eq_of_mem_span.degree L Ω F t ht X b S M hM.pre] at e1
  have e2 : (n • X.K + E).finrank_adjoin_le_card_of_galois_labels = n * (2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) + E.finrank_adjoin_le_card_of_galois_labels := by
    rw [CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, cl.algebraic_extension_condition_2]
  have spe_100 := cl.field_algebra_condition_16 Ω F (n • X.K + E) (by linarith)
  refine ⟨by linarith, ((definable_of_prime_presentations L Ω F t ht hg X b S M hM).2.2.2.2 n E hE).2 ?_⟩
  zify
  rw [Frame.R]
  linarith

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
