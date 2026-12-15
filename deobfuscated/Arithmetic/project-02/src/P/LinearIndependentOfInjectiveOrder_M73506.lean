import P.NotRegularOfNegativeOrder_M87775
import P.ReductionZeroIffOrder_M47071
import P.WittRootCeilingBounds_M34041

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

open w_arith.IntermediateFieldIndependence_2 PolynomialGenerators

theorem PolynomialGenerators.linear_independent_of_injective_order {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (hL : Bou_101) (P : Place_1 k F) {ι : Type} [Fintype ι] (w : ι → F) (hw : ∀ i, w i ≠ 0)
    (hinj : Function.Injective fun i => P.valuation_pow_degree_le_of_total_degree_le (w i)) : LinearIndependent k w := by
  classical
  have hM := hL.intermediate_field_polynomial_condition_holds_6
  have hC := hL.field_algebra_condition
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra eva_108
  push Not at eva_108
  obtain ⟨ist_101, hi1⟩ := eva_108
  have hs : (Finset.univ.filter fun i => g i ≠ 0).Nonempty := ⟨ist_101, by simpa using hi1⟩
  obtain ⟨i0, mul_vec_mem_kernel, stable_subspace_of_commuting_span⟩ := (Finset.univ.filter fun i => g i ≠ 0).exists_min_image
    (fun i => P.valuation_pow_degree_le_of_total_degree_le (w i)) hs
  have hg0 : g i0 ≠ 0 := by simpa using mul_vec_mem_kernel
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => g i • w i) (Finset.mem_univ i0)
  rw [hg] at hsplit
  have h_mem_588 : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le (w i0) + 1) (∑ i ∈ Finset.univ.erase i0, g i • w i) := by
    refine P.local_bound_sum hL.to_add_valuation_1 _ _ _ fun i hi => ?_
    by_cases hgi : g i = 0
    · exact Or.inl (by simp [hgi])
    · right
      rw [Algebra.smul_def, P.valuation_mul_constant hM hC hgi]
      have h1 := stable_subspace_of_commuting_span i (by simpa using hgi)
      have h2 : P.valuation_pow_degree_le_of_total_degree_le (w i) ≠ P.valuation_pow_degree_le_of_total_degree_le (w i0) := fun h => (Finset.mem_erase.mp hi).1 (hinj h)
      omega
  have e : g i0 • w i0 = -(∑ i ∈ Finset.univ.erase i0, g i • w i) :=
    eq_neg_of_add_eq_zero_left hsplit
  have hneg := P.local_bound_neg hM h_mem_588
  rw [← e] at hneg
  rcases hneg with h | h
  · exact smul_ne_zero hg0 (hw i0) h
  · rw [Algebra.smul_def, P.valuation_mul_constant hM hC hg0] at h
    omega

theorem polynomial_extension_criterion_1 : algebraic_specialization_condition_3 := by
  unfold algebraic_specialization_condition_3 intermediate_field_equation_condition
  intro hL k F _ _ _ _ a b c x y P ha hb hab hIs Z int_109
  classical
  have hM := hL.intermediate_field_polynomial_condition_holds_6
  have hA := hL.to_add_valuation_1
  have hC := hL.field_algebra_condition
  have hxa : P.valuation_pow_degree_le_of_total_degree_le x < 0 := by rw [hIs.pole.1]; omega
  have hyb : P.valuation_pow_degree_le_of_total_degree_le y < 0 := by rw [hIs.pole.2]; omega
  have hx0 : x ≠ 0 := fun h => by rw [h, P.valuation_eq_exp_neg_order] at hxa; exact lt_irrefl _ hxa
  have hy0 : y ≠ 0 := fun h => by rw [h, P.valuation_eq_exp_neg_order] at hyb; exact lt_irrefl _ hyb
  have h_le_6114 : ∀ (p : Fin 2 → k) (Q : Place_1 k F), (∀ i, Q.finrank_le_sum_local_contributions 1 (![x, y] i - algebraMap k F (p i))) →
      Q ≠ P := by
    rintro p Q hQ rfl
    exact not_regular_of_negative_order Q hxa (regular_of_sub_constant_regular hL Q zero_le_one (by simpa using hQ 0))
  have h_loc_19963 : ∀ (p q : Fin 2 → k) (Q : Place_1 k F),
      (∀ i, Q.finrank_le_sum_local_contributions 1 (![x, y] i - algebraMap k F (p i))) →
      (∀ i, Q.finrank_le_sum_local_contributions 1 (![x, y] i - algebraMap k F (q i))) → p = q := by
    intro p q Q hp hq
    funext i
    have h := Q.local_bound_sub hM hA (hq i) (hp i)
    have e : ![x, y] i - algebraMap k F (q i) - (![x, y] i - algebraMap k F (p i)) =
        algebraMap k F (p i - q i) := by rw [map_sub]; ring
    rw [e] at h
    exact sub_eq_zero.mp (Q.constant_eq_zero_of_vanishing hC h)
  have hloc := fun p (hp : p ∈ Z) => exists_place_with_prescribed_residues hL P ![x, y] p
    (quadratic_presentation_of_coprime hL ha hb hab hIs p (int_109 p hp)) (fun Q hQ => h_le_6114 p Q hQ)
  choose! S τ h_loc_19040 hτ homogeneous_pred using hloc
  set h_loc_20152 := Z.biUnion S with h_mem_2148
  have h_loc_14536 : P ∉ h_loc_20152 := by
    intro h
    obtain ⟨p, hp, hPp⟩ := Finset.mem_biUnion.mp h
    exact h_le_6114 p P (h_loc_19040 p hp P hPp) rfl
  have happ := fun p => hL.finite_field_condition_14 k F h_loc_20152 P
    (fun Q => if Q ∈ S p then τ p Q else 0) (fun _ => 2) h_loc_14536
  choose hf hf1 hf2 using happ
  have hdisj : ∀ p ∈ Z, ∀ q ∈ Z, ∀ Q ∈ S p, Q ∈ S q → p = q := fun p hp q hq Q hQp hQq =>
    h_loc_19963 p q Q (h_loc_19040 p hp Q hQp) (h_loc_19040 q hq Q hQq)
  have h_mem_1463 : ∀ p ∈ Z, ∀ Q : Place_1 k F, Q ≠ P → Q.finrank_le_sum_local_contributions 0 (hf p) := by
    intro p hp Q hQ
    by_cases h_lt_508 : Q ∈ h_loc_20152
    · have h1 := hf1 p Q h_lt_508
      have ht : Q.finrank_le_sum_local_contributions 0 (if Q ∈ S p then τ p Q else 0) := by
        split_ifs with h
        · exact hτ p hp Q h
        · exact Or.inl rfl
      have e : hf p = (hf p - if Q ∈ S p then τ p Q else 0) + if Q ∈ S p then τ p Q else 0 := by
        ring
      rw [e]
      exact hA k F Q 0 _ _ (Q.place_order_antitone (by norm_num) h1) ht
    · exact hf2 p Q h_lt_508 hQ
  set t := b + 2 * prime_matrix_condition_of_siegel_geometry k F + ∑ p ∈ Z, (P.valuation_pow_degree_le_of_total_degree_le (hf p)).natAbs with ht
  set E : CartierDivisor k F := Finsupp.single P ((a * t : ℕ) : ℤ) with h_loc_18443
  have hE : ∀ Q, Q ≠ P → E Q = 0 := fun Q hQ => by
    simp [h_loc_18443, Ne.symm hQ]
  have h_loc_5202 : E P = ((a * t : ℕ) : ℤ) := by rw [h_loc_18443, Finsupp.single_eq_same]
  have exists_weighted_homogeneous_monic_relation : E.finrank_adjoin_le_card_of_galois_labels = ((a * t : ℕ) : ℤ) := by
    rw [h_loc_18443, CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum_single_index rfl]
  have h_loc_3964 : ∀ h : F, (∀ Q, Q ≠ P → Q.finrank_le_sum_local_contributions 0 h) → P.finrank_le_sum_local_contributions (-((a * t : ℕ) : ℤ)) h → h ∈ galois_double_theta_translate k E := by
    intro h h1 h2
    rw [hL.algebraic_extension_condition_1 k F E h]
    intro Q
    by_cases hQ : Q = P
    · rw [hQ, h_loc_5202]; exact h2
    · rw [hE Q hQ, neg_zero]; exact h1 Q hQ
  have global_bound_of_local_estimates : t ≤ a * t := Nat.le_mul_of_pos_left t (by omega)
  have h_loc_23473 : ∀ i j : ℕ, P.valuation_pow_degree_le_of_total_degree_le (x ^ i * y ^ j) = -((a * i + b * j : ℕ) : ℤ) := by
    intro i j
    rw [hM k F P _ _ (pow_ne_zero _ hx0) (pow_ne_zero _ hy0), P.valuation_exponent_pow hM hx0,
      P.valuation_exponent_pow hM hy0, hIs.pole.1, hIs.pole.2]
    push_cast
    ring
  have h_mem_1730 : ∀ m ∈ witt_root_ceiling_bounds a b t, x ^ m.1 * y ^ m.2 ∈ galois_double_theta_translate k E := by
    intro m hm
    have hm' := (Finset.mem_filter.mp hm).2
    refine h_loc_3964 _ (fun Q hQ => ?_) (Or.inr ?_)
    · have e : x ^ m.1 * y ^ m.2 = MvPolynomial.aeval ![x, y]
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ m.1 * MvPolynomial.X 1 ^ m.2) := by simp
      rw [e]
      refine local_bound_aeval hL Q ![x, y] (fun i => ?_) _
      fin_cases i
      · exact (hIs.reg Q hQ).1
      · exact (hIs.reg Q hQ).2
    · rw [h_loc_23473]
      have : a * m.1 + b * m.2 ≤ a * t := hm'
      omega
  have h_mem_2002 : ∀ p ∈ Z, hf p ∈ galois_double_theta_translate k E := by
    intro p hp
    refine h_loc_3964 _ (h_mem_1463 p hp) ?_
    by_cases h0 : hf p = 0
    · exact Or.inl h0
    · right
      have h1 : (P.valuation_pow_degree_le_of_total_degree_le (hf p)).natAbs ≤ t := by
        rw [ht]
        have := Finset.single_le_sum (f := fun p => (P.valuation_pow_degree_le_of_total_degree_le (hf p)).natAbs)
          (fun _ _ => Nat.zero_le _) hp
        omega
      omega
  let w : (witt_root_ceiling_bounds a b t) ⊕ Z → galois_double_theta_translate k E := fun i => match i with
    | Sum.inl m => ⟨x ^ m.1.1 * y ^ m.1.2, h_mem_1730 m.1 m.2⟩
    | Sum.inr p => ⟨hf p.1, h_mem_2002 p.1 p.2⟩
  have h_linIndep_15 : LinearIndependent k fun m : witt_root_ceiling_bounds a b t => x ^ m.1.1 * y ^ m.1.2 := by
    refine linear_independent_of_injective_order hL P _ (fun m => mul_ne_zero (pow_ne_zero _ hx0)
      (pow_ne_zero _ hy0)) ?_
    rintro ⟨⟨i, j⟩, hm⟩ ⟨⟨i', j'⟩, hm'⟩ h
    simp only [h_loc_23473, neg_inj, Nat.cast_inj] at h
    have hj := (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).2
    have hj' := (Finset.mem_product.mp (Finset.mem_filter.mp hm').1).2
    obtain ⟨h1, h2⟩ := coprime_weighted_sum_injective hab (Finset.mem_range.mp hj) (Finset.mem_range.mp hj') h
    subst h1 h2
    rfl
  have hind : LinearIndependent k w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    have hβ : ∀ q : Z, g (Sum.inr q) = 0 := by
      intro q
      obtain ⟨lam, hk, hz, ho⟩ := homogeneous_pred q.1 q.2 E hE
      have h := congrArg lam hg
      rw [map_add, map_sum, map_sum, map_zero] at h
      have h1 : ∑ m : witt_root_ceiling_bounds a b t, lam (g (Sum.inl m) • w (Sum.inl m)) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [map_smul, hk _ ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ m.1.1 * MvPolynomial.X 1 ^ m.1.2,
          by simp [w]⟩,
          smul_zero]
      have h2 : ∑ p : Z, lam (g (Sum.inr p) • w (Sum.inr p)) = g (Sum.inr q) := by
        rw [Finset.sum_eq_single q]
        · rw [map_smul, ho _ fun Q hQ => ?_, smul_eq_mul, mul_one]
          have := hf1 q.1 Q (Finset.mem_biUnion.mpr ⟨q.1, q.2, hQ⟩)
          simpa [w, hQ] using this
        · intro p _ hpq
          rw [map_smul, hz _ fun Q hQ => ?_, smul_zero]
          have hQp : Q ∉ S p.1 := fun h' => hpq (Subtype.ext (hdisj p.1 p.2 q.1 q.2 Q h' hQ))
          have := hf1 p.1 Q (Finset.mem_biUnion.mpr ⟨q.1, q.2, hQ⟩)
          simpa [w, hQp] using this
        · simp
      rw [h1, h2, zero_add] at h
      exact h
    have hα : ∀ m : witt_root_ceiling_bounds a b t, g (Sum.inl m) = 0 := by
      have h0 : ∑ m : witt_root_ceiling_bounds a b t, g (Sum.inl m) • (x ^ m.1.1 * y ^ m.1.2) = 0 := by
        have h := congrArg (fun u : galois_double_theta_translate k E => (u : F)) hg
        simpa [hβ, w] using h
      exact Fintype.linearIndependent_iff.mp h_linIndep_15 _ h0
    rintro (m | q)
    · exact hα m
    · exact hβ q
  have := hL.field_algebra_condition_18 k F E
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hcard
  have h_loc_5812 := hL.field_algebra_condition_16 k F E (by rw [exists_weighted_homogeneous_monic_relation]; push_cast; omega)
  rw [exists_weighted_homogeneous_monic_relation] at h_loc_5812
  have h_loc_18314 := witt_root_card_identity (a := a) (b := b) (t := t) (by omega) (by omega) hab (by omega)
  generalize (a - 1) * (b - 1) = D at h_loc_18314 ⊢
  generalize a * t = n at h_loc_18314 h_loc_5812 hcard ⊢
  omega

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
