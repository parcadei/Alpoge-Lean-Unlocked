import Mathlib
import P.ExistsIntegralCommutatorExpansion_M78230

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.S.FieldDerivation

open AnalyticFieldExtensions_1.S

noncomputable section

theorem derivation_of_nat_eq_zero_2 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)
    (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n : A)) = 0 := by
  rw [← Nat.cast_ofNat (R := A) (n := n)]
  exact D.map_natCast _

theorem adjoin_bound_of_polynomial_relation {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (d : Derivation C K K)
    (l : K) (h0 : l ≠ 0) (h1 : l ≠ 1) :
    d (residue_matrix_condition_6.a l) = -(2 * l - 1) / (2 * l ^ 2 * (l - 1) ^ 2) * d l := by
  have h_loc_21736 : l - 1 ≠ 0 := sub_ne_zero.2 h1
  simp only [residue_matrix_condition_6.a, Derivation.leibniz_div, Derivation.map_one_eq_zero, Derivation.leibniz,
    map_sub, derivation_of_nat_eq_zero_2, smul_eq_mul]
  field_simp
  ring

theorem derivation_one_div_two {C K : Type} [Field C] [Field K] [Algebra C K] (d : Derivation C K K) :
    d (1 / 2 : K) = 0 := by
  rw [Derivation.leibniz_div, Derivation.map_one_eq_zero, derivation_of_nat_eq_zero_2]
  simp

theorem analytic_field_algebra_condition : AnalyticFieldExtensions_1.S.intermediate_field_derivation_condition_2 := by
  intro C F _ _ _ _ D t P Q R e hQR hP hQ hR he
  have hd := congrArg D he
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, derivation_of_nat_eq_zero_2, map_zero,
    smul_eq_mul, nsmul_eq_mul, hQ, hR] at hd
  have eva_108 : e ^ 2 - Q ≠ 0 := by
    intro h0
    apply hQR
    linear_combination (-(Q ^ 2 + Q * e ^ 2 + e ^ 4)) * h0 - (R + e ^ 3) * (he - 3 * e * h0) / 2
  have key : (e ^ 2 - Q) * (D e - D t * (2 * P * e + 2 * e ^ 2 - 4 * Q)) = 0 := by
    linear_combination hd / 3 - D t * (2 * P + 2 * e) * he
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h eva_108
  · exact sub_eq_zero.1 h

theorem analytic_extension_algebraicity : AnalyticFieldExtensions_1.S.intermediate_field_polynomial_condition_14 := by
  intro C K _ _ _ _ t l s r δ hs ht hss hr
  ext j
  fin_cases j <;> simp only [omega, ht, hss, hr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply] <;> field_simp <;> ring

theorem analytic_field_extension_property_2 : AnalyticFieldExtensions_1.S.ternary_matrix_det_eq_half := by
  intro K _ _ t s r hs
  simp [ternary_parameter_matrix, Matrix.det_fin_three]
  field_simp
  ring

theorem analytic_field_compatibility : AnalyticFieldExtensions_1.S.ternary_transform_quadratic_vector := by
  intro K _ _ t s r hs
  ext j
  fin_cases j <;> simp [ternary_coordinate_transform, ternary_parameter_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp <;> ring

theorem analytic_extension_algebraic_relation : AnalyticFieldExtensions_1.S.subfield_polynomial_condition_3 := by
  intro C K _ _ _ _ t l s r f δ δ'
  ext j
  fin_cases j <;> simp [omega] <;> ring

theorem induced_derivation_apply_1 {C F : Type} [Field C] [Field F] [Algebra C F] (D : Derivation C F F)
    (L : IntermediateField C F) (lam : F →ₗ[L] L) (f : L) : derivation_stable D L lam f = lam (D (f : F)) :=
  rfl

theorem intermediate_field_derivation_theorem : AnalyticFieldExtensions_1.S.field_algebra_condition_8 := by
  intro C F _ _ _ D exists_det_difference_representation L ⟨f, h_le_4646, hf⟩
  constructor
  · obtain ⟨lam, homogeneous_pred⟩ : ∃ lam : Module.Dual L F, lam (D f) ≠ 0 := by
      by_contra h
      push_neg at h
      exact hf ((Module.forall_dual_apply_eq_zero_iff L (D f)).1 h)
    refine ⟨lam, fun h0 => homogeneous_pred ?_⟩
    have h1 := congrArg (fun d : Derivation C L L => d ⟨f, h_le_4646⟩) h0
    simpa [induced_derivation_apply_1] using h1
  · intro g hg
    have h_loc_2606 : D (g : F) = 0 := by
      apply (Module.forall_dual_apply_eq_zero_iff L (D (g : F))).1
      intro lam
      have h1 := hg lam
      rwa [induced_derivation_apply_1] at h1
    obtain ⟨c, hc⟩ := exists_det_difference_representation g h_loc_2606
    exact ⟨c, Subtype.ext hc⟩

theorem ternary_matrix_eq {R : Type} [CommRing R] (p : Fin 3 → R) :
    coordinate_matrix_2 p = !![-p 1, p 0, 0; -2 * p 2, 0, 2 * p 0; 0, -p 2, p 1] := by
  ext j m
  fin_cases j <;> fin_cases m <;> simp [coordinate_matrix_2, exists_integral_commutator_expansion, Pi.single_apply]

theorem field_extension_algebraic_bound : AnalyticFieldExtensions_1.S.intermediate_polynomial_condition_8 := by
  intro C K _ _ _ _ t l s r δ δ' hs hlo_200 level_ne_one
  have h_le_5284 : l - 1 ≠ 0 := sub_ne_zero.2 level_ne_one
  have ha := adjoin_bound_of_polynomial_relation δ l hlo_200 level_ne_one
  have ha' := adjoin_bound_of_polynomial_relation δ' l hlo_200 level_ne_one
  ext j
  fin_cases j <;> simp [omega, exists_integral_commutator_expansion, Derivation.commutator_apply] <;>
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, derivation_of_nat_eq_zero_2, derivation_one_div_two,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, ha, ha'] <;>
    simp only [residue_matrix_condition_6.a] <;> field_simp <;> ring

theorem algebraic_extension_condition_4 : AnalyticFieldExtensions_1.S.field_polynomial_condition := by
  intro C K _ _ _ _ t l s r δ hs hlo_200 level_ne_one
  have h_le_5284 : l - 1 ≠ 0 := sub_ne_zero.2 level_ne_one
  rw [ternary_matrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ternary_parameter_matrix, residue_matrix_condition_6.M.parameter_matrix_3, residue_matrix_condition_6.M.ternary_matrix_1, omega, Matrix.mul_apply, Fin.sum_univ_three] <;>
    (try simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, derivation_of_nat_eq_zero_2, derivation_one_div_two,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]) <;>
    (try simp only [residue_matrix_condition_6.a]) <;> (try field_simp) <;> ring

theorem ramanujan_cubic_root_differential_identities : AnalyticFieldExtensions_1.S.finite_field_family_condition_4 := by
  intro C F _ _ _ _ D t P Q R e0 e1 e2 hQR hP hQ hR h0 h1 h2 hei_103 h_ne_143 h12
  have h_loc_8380 := analytic_field_algebra_condition C F D t P Q R e0 hQR hP hQ hR h0
  have h_loc_9852 := analytic_field_algebra_condition C F D t P Q R e1 hQR hP hQ hR h1
  have h_loc_18452 := analytic_field_algebra_condition C F D t P Q R e2 hQR hP hQ hR h2
  have u0 : e1 - e0 ≠ 0 := sub_ne_zero.2 (Ne.symm hei_103)
  have v0 : e2 - e0 ≠ 0 := sub_ne_zero.2 (Ne.symm h_ne_143)
  have wei_121 : e2 - e1 ≠ 0 := sub_ne_zero.2 (Ne.symm h12)
  have h_loc_10447 : e0 ^ 2 + e0 * e1 + e1 ^ 2 = 3 * Q := by
    have h3 : (e0 - e1) * (e0 ^ 2 + e0 * e1 + e1 ^ 2 - 3 * Q) = 0 := by
      linear_combination h0 - h1
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hei_103)
    linear_combination h4
  have h_loc_7844 : e0 ^ 2 + e0 * e2 + e2 ^ 2 = 3 * Q := by
    have h3 : (e0 - e2) * (e0 ^ 2 + e0 * e2 + e2 ^ 2 - 3 * Q) = 0 := by
      linear_combination h0 - h2
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h_ne_143)
    linear_combination h4
  have hsum : e2 = -e0 - e1 := by
    have h3 : (e1 - e2) * (e0 + e1 + e2) = 0 := by linear_combination h_loc_10447 - h_loc_7844
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h12)
    linear_combination h4
  have hQe : Q = (e0 ^ 2 + e0 * e1 + e1 ^ 2) / 3 := by linear_combination -h_loc_10447 / 3
  have h_loc_23339 : R = (3 * Q * e0 - e0 ^ 3) / 2 := by linear_combination h0 / 2
  have hl : ternary_scalar e0 e1 e2 = (e2 - e0) / (e1 - e0) := by unfold ternary_scalar field_pair_expression; ring
  have level_ne_one : ternary_scalar e0 e1 e2 - 1 = (e2 - e1) / (e1 - e0) := by
    rw [hl]; field_simp; ring
  have ha : residue_matrix_condition_6.a (ternary_scalar e0 e1 e2) = (e1 - e0) ^ 2 / (2 * (e2 - e0) * (e2 - e1)) := by
    unfold residue_matrix_condition_6.a; rw [level_ne_one, hl]; field_simp
  have hr : field_parameter_expression P e0 e1 e2 = P / (e1 - e0) - (2 * ((e2 - e0) / (e1 - e0)) - 1) / 3 := by
    unfold field_parameter_expression field_pair_expression; rw [hl]; ring
  have hs : field_pair_expression e0 e1 = 1 / (e1 - e0) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact one_div_ne_zero u0
  · rw [hl]; exact div_ne_zero v0 u0
  · intro h
    have h3 := level_ne_one
    rw [h, sub_self] at h3
    exact div_ne_zero wei_121 u0 h3.symm
  · rw [ha, hl, hs]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, derivation_of_nat_eq_zero_2, derivation_one_div_two,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, h_loc_8380, h_loc_9852, h_loc_18452, hP]
    field_simp
    subst hsum
    subst h_loc_23339
    subst hQe
    ring
  · rw [ha, hr, hl, hs]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, derivation_of_nat_eq_zero_2, derivation_one_div_two,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, h_loc_8380, h_loc_9852, h_loc_18452, hP]
    field_simp
    subst hsum
    subst h_loc_23339
    subst hQe
    ring
  · rw [ha, hr, hl]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, derivation_of_nat_eq_zero_2, derivation_one_div_two,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, h_loc_8380, h_loc_9852, h_loc_18452, hP]
    field_simp
    subst hsum
    subst h_loc_23339
    subst hQe
    ring
  · have hd : Q ^ 3 - R ^ 2 ≠ 0 := sub_ne_zero.2 hQR
    unfold symmetric_lift_of_box
    rw [level_ne_one, hl]
    field_simp
    subst hsum
    subst h_loc_23339
    subst hQe
    ring

theorem rank_le_of_algebraic_relation {C E : Type} [Field C] [Field E] [Algebra C E] (A B : Set E)
    (h : ∀ a ∈ A, IsAlgebraic (Algebra.adjoin C B) a) : exi_111 C A ≤ exi_111 C B := by
  unfold exi_111
  calc (AlgebraicIndependent.matroid C E).eRk A
      ≤ (AlgebraicIndependent.matroid C E).eRk ((AlgebraicIndependent.matroid C E).closure B) := by
        apply Matroid.eRk_mono
        intro a ha
        rw [AlgebraicIndependent.matroid_closure_eq]
        exact h a ha
    _ = (AlgebraicIndependent.matroid C E).eRk B := Matroid.eRk_closure_eq _ _

theorem algebraic_of_symmetric_lift_mem {C E : Type} [Field C] [Field E] [CharZero E] [Algebra C E] {l : E}
    (hlo_200 : l ≠ 0) (level_ne_one : l ≠ 1) (S : Subalgebra C E) (hx : symmetric_lift_of_box l ∈ S) : IsAlgebraic S l := by
  have h_le_5284 : l - 1 ≠ 0 := sub_ne_zero.2 level_ne_one
  let row_state_condition : S := ⟨symmetric_lift_of_box l, hx⟩
  refine ⟨256 * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3 -
    Polynomial.C row_state_condition * Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2, ?_, ?_⟩
  · intro h
    have h1 := congrArg (Polynomial.eval 0) h
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_zero,
      Polynomial.eval_ofNat] at h1
    have h2 := congrArg (fun z : S => (z : E)) h1
    norm_num at h2
  · simp only [map_sub, map_mul, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      map_one, map_ofNat]
    show 256 * (l ^ 2 - l + 1) ^ 3 - symmetric_lift_of_box l * l ^ 2 * (l - 1) ^ 2 = 0
    unfold symmetric_lift_of_box
    field_simp
    ring

theorem encard_range_le_card {ι F : Type} [Fintype ι] (s : ι → F) :
    (Set.range s).encard ≤ (Fintype.card ι : ℕ∞) := by
  rw [← Set.image_univ]
  refine (Set.encard_image_le _ _).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]

theorem finite_field_family_criterion : AnalyticFieldExtensions_1.S.intermediate_field_lift_condition_1 := by
  intro C F _ _ _ _ ι _ t l s r x hlo_200 level_ne_one hx
  have h_le_2154 : exi_111 C (Set.range l) ≤ exi_111 C (Set.range x) := by
    apply rank_le_of_algebraic_relation
    rintro _ ⟨i, rfl⟩
    exact algebraic_of_symmetric_lift_mem (hlo_200 i) (level_ne_one i) _ (by rw [← hx i]; exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have hs : exi_111 C (Set.range s) ≤ Fintype.card ι :=
    (Matroid.eRk_le_encard _ _).trans (encard_range_le_card s)
  have hr : exi_111 C (Set.range r) ≤ Fintype.card ι :=
    (Matroid.eRk_le_encard _ _).trans (encard_range_le_card r)
  unfold exi_111 at *
  set M := AlgebraicIndependent.matroid C F
  calc M.eRk (Set.range t ∪ Set.range l ∪ Set.range s ∪ Set.range r)
      ≤ M.eRk (Set.range t ∪ Set.range l ∪ Set.range s) + M.eRk (Set.range r) :=
        Matroid.eRk_union_le_eRk_add_eRk _ _ _
    _ ≤ M.eRk (Set.range t ∪ Set.range l) + M.eRk (Set.range s) + M.eRk (Set.range r) := by
        gcongr; exact Matroid.eRk_union_le_eRk_add_eRk _ _ _
    _ ≤ M.eRk (Set.range t) + M.eRk (Set.range l) + M.eRk (Set.range s) + M.eRk (Set.range r) := by
        gcongr; exact Matroid.eRk_union_le_eRk_add_eRk _ _ _
    _ ≤ M.eRk (Set.range t) + M.eRk (Set.range x) + Fintype.card ι + Fintype.card ι := by
        gcongr
    _ = M.eRk (Set.range t) + M.eRk (Set.range x) + 2 * (Fintype.card ι : ℕ∞) := by ring

theorem exists_distinct_depressed_cubic_roots {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (Q R : Ω)
    (hQR : Q ^ 3 ≠ R ^ 2) :
    ∃ e0 e1 : Ω, e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 ∧ e1 ^ 3 - 3 * Q * e1 + 2 * R = 0 ∧
      (-e0 - e1) ^ 3 - 3 * Q * (-e0 - e1) + 2 * R = 0 ∧ e0 ≠ e1 ∧ e0 ≠ -e0 - e1 ∧
      e1 ≠ -e0 - e1 := by
  have hlo_173 : (Polynomial.X ^ 3 - Polynomial.C (3 * Q) * Polynomial.X + Polynomial.C (2 * R) :
      Polynomial Ω).degree = 3 := by compute_degree!
  obtain ⟨e0, he0⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 3 - Polynomial.C (3 * Q) * Polynomial.X + Polynomial.C (2 * R))
    (by rw [hlo_173]; exact ne_of_beq_false rfl)
  have h0 : e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 := by
    have h := he0
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
    linear_combination h
  have has_deriv_at_linear_mul_difference : (Polynomial.X ^ 2 + Polynomial.C e0 * Polynomial.X + Polynomial.C (e0 ^ 2 - 3 * Q) :
      Polynomial Ω).degree = 2 := by compute_degree!
  obtain ⟨e1, he1⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.C e0 * Polynomial.X + Polynomial.C (e0 ^ 2 - 3 * Q))
    (by rw [has_deriv_at_linear_mul_difference]; exact ne_of_beq_false rfl)
  have hq : e1 ^ 2 + e0 * e1 + (e0 ^ 2 - 3 * Q) = 0 := by
    have h := he1
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
    linear_combination h
  have key : Q ^ 3 - R ^ 2 = (e0 - e1) ^ 2 * (e0 + 2 * e1) ^ 2 * (2 * e0 + e1) ^ 2 / 108 := by
    have hQ : Q = (e0 ^ 2 + e0 * e1 + e1 ^ 2) / 3 := by linear_combination -hq / 3
    have hR : R = (3 * Q * e0 - e0 ^ 3) / 2 := by linear_combination h0 / 2
    rw [hR, hQ]
    ring
  refine ⟨e0, e1, h0, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (e1 - e0) * hq + h0
  · linear_combination (-e0 - e1 - e0) * hq + h0
  · intro h
    apply hQR
    rw [h] at key
    linear_combination key
  · intro h
    have h' : e1 = -2 * e0 := by linear_combination h
    subst h'
    apply hQR
    linear_combination key
  · intro h
    have h' : e0 = -2 * e1 := by linear_combination h
    subst h'
    apply hQR
    linear_combination key

theorem exists_scalar_of_algebraic_1 {C E : Type} [Field C] [IsAlgClosed C] [Field E] [Algebra C E] (x : E)
    (h : IsAlgebraic C x) : ∃ c : C, algebraMap C E c = x :=
  RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one C x
    (IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible h.isIntegral)))

theorem minor_rank_image_eq (h_loc_7839 : AnalyticFieldExtensions_1.S.intermediate_field_polynomial_condition_41) {C A B : Type} [Field C] [Field A] [Field B] [Algebra C A]
    [Algebra C B] (φ : A →ₐ[C] B) (S : Set A) : exi_111 C (φ '' S) = exi_111 C S := by
  have h := h_loc_7839 C A B A id (fun a => φ a) (fun p => by
    have e : φ (MvPolynomial.aeval id p) = MvPolynomial.aeval (fun i => φ (id i)) p := by
      rw [← MvPolynomial.comp_aeval]; rfl
    rw [show MvPolynomial.aeval (fun a => φ a) p = MvPolynomial.aeval (fun i => φ (id i)) p from rfl,
      ← e, map_eq_zero_iff φ φ.toRingHom.injective]) S
  simpa [Set.image_id] using h.symm

theorem is_algebraic_of_mem_adjoin {C E : Type} [Field C] [Field E] [Algebra C E] (G : Set E) (y : E)
    (hy : y ∈ IntermediateField.adjoin C G) : IsAlgebraic (Algebra.adjoin C G) y := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  by_cases h0 : s = 0
  · rw [h0, div_zero]; exact isAlgebraic_zero
  · let complex_transform : Algebra.adjoin C G := ⟨s, hs⟩
    let coordinate_relation_splitting : Algebra.adjoin C G := ⟨r, hr⟩
    refine ⟨Polynomial.C complex_transform * Polynomial.X - Polynomial.C coordinate_relation_splitting, ?_, ?_⟩
    · intro h
      have hc : (Polynomial.C complex_transform * Polynomial.X - Polynomial.C coordinate_relation_splitting).coeff 1 = complex_transform := by simp
      rw [h, Polynomial.coeff_zero] at hc
      have h2 := congrArg (fun z : Algebra.adjoin C G => (z : E)) hc
      exact h0 (by simpa [complex_transform] using h2.symm)
    · simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      show s * (r / s) - r = 0
      field_simp
      ring

theorem linear_map_intermediate_mul {C E : Type} [Field C] [Field E] [Algebra C E] (K : IntermediateField C E)
    (lam : E →ₗ[K] K) (k : K) (y : E) : lam ((k : E) * y) = k * lam y := by
  rw [← smul_eq_mul k (lam y), ← map_smul]
  rfl

theorem modular_coefficient_cast {C E : Type} [Field C] [Field E] [CharZero E] [Algebra C E]
    (K : IntermediateField C E) [CharZero K] (x : K) : ((residue_matrix_condition_6.a x : K) : E) = residue_matrix_condition_6.a (x : E) := by
  show K.val (residue_matrix_condition_6.a x) = residue_matrix_condition_6.a (K.val x)
  simp only [residue_matrix_condition_6.a, map_div₀, map_mul, map_sub, map_one, map_ofNat]

theorem symmetric_lift_mem {C E : Type} [Field C] [Field E] [Algebra C E] (K : IntermediateField C E)
    (y : E) (hy : y ∈ K) : symmetric_lift_of_box y ∈ K := by
  have h_loc_22911 : (256 : E) ∈ K := by
    have h := IntermediateField.natCast_mem K 256
    simpa using h
  unfold symmetric_lift_of_box
  exact div_mem (mul_mem h_loc_22911 (pow_mem (add_mem (sub_mem (pow_mem hy 2) hy) (one_mem _)) 3))
    (mul_mem (pow_mem hy 2) (pow_mem (sub_mem hy (one_mem _)) 2))

theorem finite_type_adjoin_finset {C E : Type} [Field C] [Field E] [Algebra C E] (G : Set E)
    (hG : G.Finite) : (⊤ : IntermediateField C (IntermediateField.adjoin C G)).FG := by
  have hT : IntermediateField.adjoin C
      ((IntermediateField.adjoin C G).val ⁻¹' G) = ⊤ := by
    apply le_antisymm le_top
    intro y _
    have h1 : (y : E) ∈ (IntermediateField.adjoin C
        ((IntermediateField.adjoin C G).val ⁻¹' G)).map (IntermediateField.adjoin C G).val := by
      rw [IntermediateField.adjoin_map]
      have h2 : (IntermediateField.adjoin C G).val '' ((IntermediateField.adjoin C G).val ⁻¹' G)
          = G := Set.image_preimage_eq_of_subset (by
            intro g hg; exact ⟨⟨g, IntermediateField.subset_adjoin C G hg⟩, rfl⟩)
      rw [h2]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := h1
    have h3 : z = y := Subtype.ext hzy
    rw [← h3]
    exact hz
  rw [← hT]
  exact IntermediateField.fg_adjoin_of_finite (hG.preimage (fun a _ b _ h => Subtype.ext h))

theorem finite_field_condition_of_polynomial (h_prime_12 : AnalyticFieldExtensions_1.S.intermediate_polynomial_extension_1) (h_loc_7839 : AnalyticFieldExtensions_1.S.intermediate_field_polynomial_condition_41) : AnalyticFieldExtensions_1.S.intermediate_field_polynomial_condition_7 := by
  intro C F _ _ _ _ _ D exists_det_difference_representation ι _ _ t P Q R h_loc_9617 hQR h_loc_2301
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have hroots : ∀ i, ∃ e0 e1 : AlgebraicClosure F,
      e0 ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * e0 +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      e1 ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * e1 +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      (-e0 - e1) ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * (-e0 - e1) +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      e0 ≠ e1 ∧ e0 ≠ -e0 - e1 ∧ e1 ≠ -e0 - e1 := fun i =>
    exists_distinct_depressed_cubic_roots _ _ (fun h => hQR i ((algebraMap F (AlgebraicClosure F)).injective
      (by simpa only [map_pow] using h)))
  choose e0 e1 he using hroots
  let E : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.adjoin F (Set.range e0 ∪ Set.range e1)
  haveI : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap C E).injective
  obtain ⟨D', h_arg_7466, h_le_6901⟩ := h_prime_12 C F E D exists_det_difference_representation
  let φ : F →ₐ[C] E := IsScalarTower.toAlgHom C F E
  have hφ : ∀ f : F, φ f = algebraMap F E f := fun f => rfl
  let eigenspace_inf_finrank_bound : ι → E := fun i => algebraMap F E (t i)
  let scale_growth_condition : ι → E := fun i => algebraMap F E (P i)
  let polynomial_saturation_criterion_1 : ι → E := fun i => algebraMap F E (Q i)
  let RE : ι → E := fun i => algebraMap F E (R i)
  let pair_eq_code_of_equality : ι → E := fun i => ⟨e0 i, IntermediateField.subset_adjoin F _ (Or.inl ⟨i, rfl⟩)⟩
  let f1 : ι → E := fun i => ⟨e1 i, IntermediateField.subset_adjoin F _ (Or.inr ⟨i, rfl⟩)⟩
  let f2 : ι → E := fun i => -pair_eq_code_of_equality i - f1 i
  have hA : ∀ f : F, algebraMap E (AlgebraicClosure F) (algebraMap F E f) =
      algebraMap F (AlgebraicClosure F) f := fun f => (IsScalarTower.algebraMap_apply F E _ f).symm
  have eq_zero_of_rat_mul_integral : ∀ i, algebraMap E (AlgebraicClosure F) (pair_eq_code_of_equality i) = e0 i := fun i => rfl
  have hf1 : ∀ i, algebraMap E (AlgebraicClosure F) (f1 i) = e1 i := fun i => rfl
  have hc0 : ∀ i, pair_eq_code_of_equality i ^ 3 - 3 * polynomial_saturation_criterion_1 i * pair_eq_code_of_equality i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, polynomial_saturation_criterion_1, RE, hA, eq_zero_of_rat_mul_integral]
    exact (he i).1
  have hc1 : ∀ i, f1 i ^ 3 - 3 * polynomial_saturation_criterion_1 i * f1 i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, polynomial_saturation_criterion_1, RE, hA, hf1]
    exact (he i).2.1
  have nor_101 : ∀ i, f2 i ^ 3 - 3 * polynomial_saturation_criterion_1 i * f2 i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, map_neg, polynomial_saturation_criterion_1, RE, hA,
      eq_zero_of_rat_mul_integral, hf1, f2]
    exact (he i).2.2.1
  have h_ne_168 : ∀ i, pair_eq_code_of_equality i ≠ f1 i := fun i h => (he i).2.2.2.1 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    rwa [eq_zero_of_rat_mul_integral, hf1] at h2)
  have h_ne_139 : ∀ i, pair_eq_code_of_equality i ≠ f2 i := fun i h => (he i).2.2.2.2.1 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    simp only [f2, map_sub, map_neg, eq_zero_of_rat_mul_integral, hf1] at h2
    exact h2)
  have h_ne_92 : ∀ i, f1 i ≠ f2 i := fun i h => (he i).2.2.2.2.2 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    simp only [f2, map_sub, map_neg, eq_zero_of_rat_mul_integral, hf1] at h2
    exact h2)
  have h_ne_83 : ∀ i, polynomial_saturation_criterion_1 i ^ 3 ≠ RE i ^ 2 := fun i h =>
    hQR i ((algebraMap F E).injective (by simpa only [map_pow] using h))
  have h_loc_16215 : ∀ i, D' (scale_growth_condition i) = D' (eigenspace_inf_finrank_bound i) * (scale_growth_condition i ^ 2 - polynomial_saturation_criterion_1 i) ∧
      D' (polynomial_saturation_criterion_1 i) = D' (eigenspace_inf_finrank_bound i) * (4 * (scale_growth_condition i * polynomial_saturation_criterion_1 i - RE i)) ∧
      D' (RE i) = D' (eigenspace_inf_finrank_bound i) * (6 * (scale_growth_condition i * RE i - polynomial_saturation_criterion_1 i ^ 2)) := by
    intro i
    simp only [scale_growth_condition, polynomial_saturation_criterion_1, RE, eigenspace_inf_finrank_bound, h_arg_7466, (h_loc_2301 i).1, (h_loc_2301 i).2.1, (h_loc_2301 i).2.2, map_mul, map_sub,
      map_pow, map_ofNat]
    exact ⟨trivial, trivial, trivial⟩
  have h_ne_zero_154 : ∀ i, D' (eigenspace_inf_finrank_bound i) ≠ 0 := fun i h => h_loc_9617 i ((algebraMap F E).injective (by
    rw [map_zero, ← h_arg_7466]; exact h))
  let s : ι → E := fun i => field_pair_expression (pair_eq_code_of_equality i) (f1 i)
  let l : ι → E := fun i => ternary_scalar (pair_eq_code_of_equality i) (f1 i) (f2 i)
  let r : ι → E := fun i => field_parameter_expression (scale_growth_condition i) (pair_eq_code_of_equality i) (f1 i) (f2 i)
  have hb := fun i => ramanujan_cubic_root_differential_identities C E D' (eigenspace_inf_finrank_bound i) (scale_growth_condition i) (polynomial_saturation_criterion_1 i) (RE i) (pair_eq_code_of_equality i) (f1 i) (f2 i) (h_ne_83 i)
    (h_loc_16215 i).1 (h_loc_16215 i).2.1 (h_loc_16215 i).2.2 (hc0 i) (hc1 i) (nor_101 i) (h_ne_168 i) (h_ne_139 i) (h_ne_92 i)

  let G : Set E := Set.range eigenspace_inf_finrank_bound ∪ Set.range l ∪ Set.range s ∪ Set.range r
  let K : IntermediateField C E := IntermediateField.adjoin C G
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
  have h_mem_1157 : ∀ i, eigenspace_inf_finrank_bound i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have h_mem_506 : ∀ i, l i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have eventually_forall_mem_valuation_ring : ∀ i, s i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inr ⟨i, rfl⟩))
  have h_mem_746 : ∀ i, r i ∈ K := fun i => IntermediateField.subset_adjoin C G (Or.inr ⟨i, rfl⟩)
  let conjugate_field_at : ι → K := fun i => ⟨eigenspace_inf_finrank_bound i, h_mem_1157 i⟩
  let h_loc_24946 : ι → K := fun i => ⟨l i, h_mem_506 i⟩
  let extend_matrix_subspace : ι → K := fun i => ⟨s i, eventually_forall_mem_valuation_ring i⟩
  let h_loc_15430 : ι → K := fun i => ⟨r i, h_mem_746 i⟩
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have h_loc_17252 := intermediate_field_derivation_theorem C E D' h_le_6901 K ⟨eigenspace_inf_finrank_bound i0, h_mem_1157 i0, h_ne_zero_154 i0⟩
  have h_loc_5179 : ∀ y : E, D' y ≠ 0 → ¬ IsAlgebraic C y := fun y hy halg => by
    obtain ⟨c, rfl⟩ := exists_scalar_of_algebraic_1 y halg
    exact hy (D'.map_algebraMap c)
  have h_loc_19869 : ∀ i, D' (l i) ≠ 0 := fun i h => h_ne_zero_154 i (by rw [(hb i).2.2.2.1, h, mul_zero])
  have h_loc_10237 : ∀ i, ((residue_matrix_condition_6.a (h_loc_24946 i) : K) : E) = residue_matrix_condition_6.a (l i) := fun i => modular_coefficient_cast K (h_loc_24946 i)
  have hxE : ∀ i, φ (coordinate_combination Q R i) = symmetric_lift_of_box (l i) := fun i => by
    rw [hφ]
    simp only [coordinate_combination, map_div₀, map_mul, map_sub, map_pow, map_ofNat]
    exact (hb i).2.2.2.2.2.2
  refine ⟨K, inferInstance, inferInstance, inferInstance, conjugate_field_at, h_loc_24946, extend_matrix_subspace, h_loc_15430,
    Set.range (fun lam : E →ₗ[K] K => derivation_stable D' K lam), ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i h
      exact (hb i).1 (congrArg Subtype.val h)
    · intro i h
      exact (hb i).2.1 (congrArg Subtype.val h)
    · intro i h
      exact (hb i).2.2.1 (congrArg Subtype.val h)
    · intro i halg
      exact h_loc_5179 (eigenspace_inf_finrank_bound i) (h_ne_zero_154 i) (halg.algHom K.val)
    · intro i halg
      exact h_loc_5179 (l i) (h_loc_19869 i) (halg.algHom K.val)
    · exact finite_type_adjoin_finset G ((((Set.finite_range eigenspace_inf_finrank_bound).union (Set.finite_range l)).union
        (Set.finite_range s)).union (Set.finite_range r))
    · rintro _ ⟨lam, rfl⟩ i
      refine ⟨?_, ?_, ?_⟩
      · have e1 : D' (eigenspace_inf_finrank_bound i) = ((residue_matrix_condition_6.a (h_loc_24946 i) * extend_matrix_subspace i : K) : E) * D' (l i) := by
          push_cast [h_loc_10237]
          exact (hb i).2.2.2.1
        calc derivation_stable D' K lam (conjugate_field_at i) = lam (D' (eigenspace_inf_finrank_bound i)) := rfl
          _ = lam (((residue_matrix_condition_6.a (h_loc_24946 i) * extend_matrix_subspace i : K) : E) * D' (l i)) := by rw [e1]
          _ = residue_matrix_condition_6.a (h_loc_24946 i) * extend_matrix_subspace i * derivation_stable D' K lam (h_loc_24946 i) := linear_map_intermediate_mul K lam _ _
      · have e1 : D' (s i) = ((-2 * residue_matrix_condition_6.a (h_loc_24946 i) * h_loc_15430 i * extend_matrix_subspace i : K) : E) * D' (l i) := by
          push_cast [h_loc_10237]
          exact (hb i).2.2.2.2.1
        calc derivation_stable D' K lam (extend_matrix_subspace i) = lam (D' (s i)) := rfl
          _ = lam (((-2 * residue_matrix_condition_6.a (h_loc_24946 i) * h_loc_15430 i * extend_matrix_subspace i : K) : E) * D' (l i)) := by rw [e1]
          _ = -2 * residue_matrix_condition_6.a (h_loc_24946 i) * h_loc_15430 i * extend_matrix_subspace i * derivation_stable D' K lam (h_loc_24946 i) := linear_map_intermediate_mul K lam _ _
      · have e1 : D' (r i) = ((-(1 / 2 + residue_matrix_condition_6.a (h_loc_24946 i) * h_loc_15430 i ^ 2) : K) : E) * D' (l i) := by
          push_cast [h_loc_10237]
          exact (hb i).2.2.2.2.2.1
        calc derivation_stable D' K lam (h_loc_15430 i) = lam (D' (r i)) := rfl
          _ = lam (((-(1 / 2 + residue_matrix_condition_6.a (h_loc_24946 i) * h_loc_15430 i ^ 2) : K) : E) * D' (l i)) := by rw [e1]
          _ = -(1 / 2 + residue_matrix_condition_6.a (h_loc_24946 i) * h_loc_15430 i ^ 2) * derivation_stable D' K lam (h_loc_24946 i) := linear_map_intermediate_mul K lam _ _
    · obtain ⟨lam, homogeneous_pred⟩ := h_loc_17252.1
      exact ⟨_, ⟨lam, rfl⟩, homogeneous_pred⟩
    · intro f hf
      exact h_loc_17252.2 f (fun lam => hf _ ⟨lam, rfl⟩)
  · have h_loc_24538 := finite_field_family_criterion C E ι eigenspace_inf_finrank_bound l s r (fun i => φ (coordinate_combination Q R i)) (fun i => (hb i).2.1)
      (fun i => (hb i).2.2.1) hxE
    have h1 : exi_111 C (Set.univ : Set K) = exi_111 C (K : Set E) := by
      rw [← minor_rank_image_eq h_loc_7839 K.val Set.univ, Set.image_univ]
      congr 1
      ext y
      simp
    have h2 : exi_111 C (K : Set E) ≤ exi_111 C G :=
      rank_le_of_algebraic_relation _ _ (fun y hy => is_algebraic_of_mem_adjoin G y hy)
    have h3 : Set.range eigenspace_inf_finrank_bound = φ '' Set.range t := by rw [← Set.range_comp]; rfl
    have h4 : Set.range (fun i => φ (coordinate_combination Q R i)) = φ '' Set.range (coordinate_combination Q R) := by
      rw [← Set.range_comp]; rfl
    rw [h1]
    calc exi_111 C (K : Set E) ≤ exi_111 C G := h2
      _ ≤ exi_111 C (Set.range eigenspace_inf_finrank_bound) + exi_111 C (Set.range (fun i => φ (coordinate_combination Q R i))) +
          2 * (Fintype.card ι : ℕ∞) := h_loc_24538
      _ = _ := by rw [h3, h4, minor_rank_image_eq h_loc_7839, minor_rank_image_eq h_loc_7839]
  · intro i k
    calc exi_111 C ({conjugate_field_at i, conjugate_field_at k} : Set K) = exi_111 C (K.val '' {conjugate_field_at i, conjugate_field_at k}) := (minor_rank_image_eq h_loc_7839 K.val _).symm
      _ = exi_111 C (φ '' {t i, t k}) := by rw [Set.image_pair, Set.image_pair]; rfl
      _ = exi_111 C ({t i, t k} : Set F) := minor_rank_image_eq h_loc_7839 φ _
  · intro i k
    calc exi_111 C ({coordinate_combination Q R i, coordinate_combination Q R k} : Set F)
        = exi_111 C (φ '' {coordinate_combination Q R i, coordinate_combination Q R k}) := (minor_rank_image_eq h_loc_7839 φ _).symm
      _ = exi_111 C ({symmetric_lift_of_box (l i), symmetric_lift_of_box (l k)} : Set E) := by rw [Set.image_pair, hxE, hxE]
      _ ≤ exi_111 C ({l i, l k} : Set E) := by
          apply rank_le_of_algebraic_relation
          intro a ha
          apply is_algebraic_of_mem_adjoin
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
          rcases ha with rfl | rfl
          · exact symmetric_lift_mem _ _ (IntermediateField.subset_adjoin C _ (Set.mem_insert _ _))
          · exact symmetric_lift_mem _ _ (IntermediateField.subset_adjoin C _
              (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      _ = exi_111 C (K.val '' {h_loc_24946 i, h_loc_24946 k}) := by rw [Set.image_pair]; rfl
      _ = exi_111 C ({h_loc_24946 i, h_loc_24946 k} : Set K) := minor_rank_image_eq h_loc_7839 K.val _

end

end AnalyticFieldExtensions_1.S.FieldDerivation
