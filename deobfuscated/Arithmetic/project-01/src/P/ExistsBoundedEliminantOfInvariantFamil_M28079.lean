import P.ExistsResidueSpecialization_M28273

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.CoefficientValuation
open E291425
variable {k E ν : Type} [Field k] [Field E] [Algebra k E]

theorem residue_representative_unique {v : Place_1 k E} {a : E} {x y : k} (h : v.domain_vector_condition (a - algebraMap k E x) 1) (h' : v.domain_vector_condition (a - algebraMap k E y) 1) : x = y := by
  have := h'.fg_adjoin_and_is_transcendence_basis h
  rw [sub_sub_sub_cancel_left, ← map_sub] at this
  exact sub_eq_zero.1 (v.constant_domain_iff_zero.1 this)

theorem residue_congr_mul {v : Place_1 k E} {a b : E} {x y : k} (h : v.domain_vector_condition (a - algebraMap k E x) 1) (h' : v.domain_vector_condition (b - algebraMap k E y) 1) :
    v.domain_vector_condition (a * b - algebraMap k E (x * y)) 1 := by
  have exi_122 : v.domain_vector_condition b 0 := by simpa using (h'.mono zero_le_one).add (v.constant_regular_at_place y)
  have := (h.mul exi_122).add ((v.constant_regular_at_place x).mul h')
  rw [add_zero] at this
  convert this using 1
  rw [map_mul]; ring

theorem exists_nonzero_scalar_multiple {v : Place_1 k E} {α : ν → E} {e : E} {T t : ν → k} (h : ∀ j, v.domain_vector_condition (α j - algebraMap k E (T j)) 1) (h' : ∀ j, v.domain_vector_condition ((e • α) j - algebraMap k E (t j)) 1)
    (adjoint_relation_of_local_coordinates : T ≠ 0) (t0 : t ≠ 0) : ∃ c ≠ (0 : k), t = c • T := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 adjoint_relation_of_local_coordinates
  have q : t = (t j / T j) • T := funext fun l => by
    have a := residue_congr_mul (h j) (h' l)
    rw [show α j * (e • α) l = α l * (e • α) j by simp only [Pi.smul_apply, smul_eq_mul]; ring] at a
    have b := residue_representative_unique a (residue_congr_mul (h l) (h' j))
    have hj' : T j ≠ 0 := hj
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination b
  exact ⟨_, fun z => t0 (by rw [q, z, zero_smul]), q⟩

open MvPolynomial in
theorem aeval_option_rename {τ : Type} (β : ν → MvPolynomial τ E) (c : k) (R : MvPolynomial (Option ν) k) :
    aeval (fun o : Option τ => o.elim (C (algebraMap k E c)) X) (aeval (fun o : Option ν => o.elim (X none) fun l => rename some (β l)) R : MvPolynomial (Option τ) E) =
      aeval β (aeval (fun o : Option ν => o.elim (C c) X) R : MvPolynomial ν k) := by
  have e (f : MvPolynomial τ E) : aeval (fun o : Option τ => o.elim (C (algebraMap k E c)) X) (rename some f) = f := (aeval_rename _ _ _).trans (aeval_X_left_apply f)
  induction R using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add P Q p q => simp only [map_add, p, q]
  | mul_X P o p =>
    simp only [map_mul, p, aeval_X]
    cases o
    · simp [MvPolynomial.algebraMap_apply]
    · exact congrArg _ ((e _).trans (aeval_X β _).symm)

variable [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k E]

theorem infinite_places_of_negative_order {v : Place_1 k E} {ζ : E} (h : v.valuation_pow_degree_le_of_total_degree_le ζ < 0) : Infinite (Place_1 k E) := by
  have z (c : k) : ∃ w : Place_1 k E, w.domain_vector_condition (ζ - algebraMap k E c) 1 := by
    by_contra! n
    have o (w : Place_1 k E) : w.valuation_pow_degree_le_of_total_degree_le (ζ - algebraMap k E c) ≤ 0 := by
      by_contra! p
      exact n w ((w.valuation_exponent_spec_1 _).mono p)
    have s := (pole_degree_formula (k := k) (ζ - algebraMap k E c)).trans (sum_positive_orders_eq_degree _).symm
    simp only [fun w => max_eq_right (o w), finsum_zero] at s
    have l := single_le_finsum v (finite_support_negative_valuation_part (ζ - algebraMap k E c)) fun _ => le_max_right _ _
    rw [s] at l
    have g : v.domain_vector_condition (ζ - algebraMap k E c) 0 := (v.valuation_exponent_spec_1 _).mono (by have := le_max_left (-v.valuation_pow_degree_le_of_total_degree_le (ζ - algebraMap k E c)) 0; omega)
    have g' : v.domain_vector_condition ζ 0 := by simpa using g.add (v.constant_regular_at_place c)
    rcases v.order_condition_iff_div_uniformizer.1 g' with e | e
    · simp [e] at h
    · omega
  choose w hw using z
  exact .of_injective w fun c c' e => residue_representative_unique (hw c) (e ▸ hw c')

theorem exists_bounded_eliminant_of_invariant_family {g : ℕ} (exists_shift_norm_prod_ge : ∀ D D' : Place_1 k E →₀ ℕ, g + D'.degree ≤ D.degree → ∃ f ≠ (0 : E), ∀ v : Place_1 k E, v.domain_vector_condition f (D' v - D v))
    (P : Place_1 k E) (Z : Finset (Place_1 k E)) (ne : Z.Nonempty) (hP : P ∉ Z) : ∃ χ : E, Transcendental k χ ∧ finrank_adjoin_le_card_of_galois_labels k χ ≤ g + Z.card ∧
      (∀ w : Place_1 k E, w.domain_vector_condition (χ - algebraMap k E 0) 1 → w = P) ∧ ∀ w ∈ Z, w.domain_vector_condition (χ - algebraMap k E 1) 1 := by
  classical
  obtain ⟨ψ, psi_cast_add, h⟩ := exists_shift_norm_prod_ge (.single P (g + Z.card)) (∑ w ∈ Z, .single w 1) (by simp [map_sum])
  have int_109 (w) (hw : w ∈ Z) : w.val ψ < 1 := by
    have n : P ≠ w := fun e => hP (e ▸ hw)
    refine w.order_sub_const_iff.1 ((h w).mono ?_)
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hw, n]
  have h0 (w) (n : w ≠ P) : w.domain_vector_condition (1 + ψ) 0 := w.order_one_iff_nonunit.add ((h w).mono (by simp [Finsupp.single_apply, n.symm]; positivity))
  have h1 : P.domain_vector_condition (1 + ψ) (-((g + Z.card : ℕ) : ℤ)) := (P.order_one_iff_nonunit.mono (by omega)).add ((h P).mono (by rw [Finsupp.single_eq_same]; omega))
  have u1 (w) (hw : w ∈ Z) : w.val (1 + ψ) = 1 := w.val.map_one_add_of_lt (int_109 w hw)
  obtain ⟨wei_121, hw0⟩ := ne
  have u0 : 1 + ψ ≠ 0 := fun e => by simpa [e] using u1 wei_121 hw0
  have e1 : (1 + ψ)⁻¹ - algebraMap k E 1 = -ψ * (1 + ψ)⁻¹ := by rw [map_one]; field_simp; ring
  have f1 (w) (hw : w ∈ Z) : w.domain_vector_condition ((1 + ψ)⁻¹ - algebraMap k E 1) 1 := by
    rw [e1, w.order_sub_const_iff, map_mul, map_inv₀, u1 w hw, Valuation.map_neg]; simpa using int_109 w hw
  have pair_eq_code_of_equality (w : Place_1 k E) (hw : w.domain_vector_condition (1 + ψ)⁻¹ 1) : w = P := by
    by_contra n
    have := (h0 w n).mul hw
    rw [mul_inv_cancel₀ u0, zero_add, w.order_sub_const_iff] at this
    simp at this
  refine ⟨(1 + ψ)⁻¹, E291425.transcendental_alg_equiv_iff.2 fun c e => ?_, ?_, fun w hw => pair_eq_code_of_equality w (by simpa using hw), f1⟩
  · have c1 : c = 1 := residue_representative_unique (v := wei_121) (a := (1 + ψ)⁻¹) (by simp [e]) (f1 wei_121 hw0)
    subst c1
    exact mul_ne_zero (neg_ne_zero.2 psi_cast_add) (inv_ne_zero u0) (e1.symm.trans (by simp [e]))
  · obtain ⟨T, t1, t2⟩ := exists_finset_covering_complex_roots (k := k) (1 + ψ)⁻¹
    have := (P.order_condition_iff_div_uniformizer.1 h1).resolve_left u0
    rcases Finset.subset_singleton_iff.1 (fun w hw => Finset.mem_singleton.2 (pair_eq_code_of_equality w ((w.valuation_exponent_spec_1 _).mono ((t1 w).1 hw))) : T ⊆ {P}) with e | e
    · rw [e, Finset.sum_empty] at t2; omega
    · rw [e, Finset.sum_singleton, Place_1.valuation_exponent_inv_3] at t2; omega

theorem finite_exceptional_valuations_3 [Finite ν] (α : ν → E) : {w : Place_1 k E | ¬ ∃ t : ν → k, ∀ j, w.domain_vector_condition (α j - algebraMap k E (t j)) 1}.Finite := by
  refine (Set.finite_iUnion fun j => finite_support_place_exponents (k := k) (α j)).subset fun w hw => ?_
  by_contra n
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at n
  choose t ht using fun j => w.valuation_specialization_of_injective (n j ▸ w.valuation_exponent_spec_1 (α j))
  exact hw ⟨t, ht⟩

end UniformPoints_1.CoefficientValuation
