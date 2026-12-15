import P.AdjointComponentWeight_M42929
import P.MemIffSupportWeightLe_M28137
import Q.ArithmeticAction_M31110

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

section Grading
variable {σ τ K : Type} [CommRing K] {M : Type} [AddCommMonoid M]

private theorem weighted_homogeneous_subst {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) {R : MvPolynomial σ K} {n : M}
    (hR : R.IsWeightedHomogeneous w n) : (aeval g R).IsWeightedHomogeneous w' n := by
  classical
  rw [R.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, ← hR (mem_support_iff.1 ha), Finsupp.weight_apply, Finsupp.sum]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hg v).pow _

variable (K) in
private def int_weight_mv_polynomial_complexity_filtration (w : σ → ℤ) : MultivariatePolynomial_2.Mri_100 (MvPolynomial σ K) where
  F z := (weightedHomogeneousSubmodule K w z).toAddSubgroup
  one := isWeightedHomogeneous_one K w
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem mem_grade_iff_weighted_homogeneous {w : σ → ℤ} {z : ℤ} {R : MvPolynomial σ K} :
    R ∈ (int_weight_mv_polynomial_complexity_filtration K w).F z ↔ R.IsWeightedHomogeneous w z := Iff.rfl
end Grading

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def multiplicity_weight (p : ℕ) {ι : Type} {dep : ι → ℕ} : RelationTerm dep → ℤ := fun v => (p : ℤ) ^ v.1.2

private theorem witt_chain_matrix_property (m N : ℕ) (ChainMatrixConditions : Matrix (Fin N) (Fin N) (WittVector p K)) :
    matrix_witt_coordinates p K m N ChainMatrixConditions = MultivariatePolynomial_2.arithmeticAction_1 ChainMatrixConditions (exists_universal_support_polynomial p (fun _ : Fin N => m + 1) K) := by
  funext i
  simp only [matrix_witt_coordinates, MultivariatePolynomial_2.arithmeticAction_1, Matrix.mulVec, dotProduct, Matrix.map_apply, MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations, algebraMap_eq]

private theorem witt_coefficient_of_weight_filtration (m N : ℕ) (l : Fin N) :
    MultivariatePolynomial_2.witt_coefficient_condition (int_weight_mv_polynomial_complexity_filtration K (multiplicity_weight p (dep := fun _ : Fin N => m + 1))) 1 m
        (exists_universal_support_polynomial p (fun _ : Fin N => m + 1) K l) := by
  intro j hj
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mem_grade_iff_weighted_homogeneous, one_mul]
  exact isWeightedHomogeneous_X K _ _

private theorem witt_matrix_coeff_is_weighted_homogeneous (m N : ℕ)
    (ChainMatrixConditions : Matrix (Fin N) (Fin N) (WittVector p K))
    (v : RelationTerm fun _ : Fin N => m + 1) :
    ((matrix_witt_coordinates p K m N ChainMatrixConditions v.1.1).coeff v.1.2).IsWeightedHomogeneous (multiplicity_weight p) (multiplicity_weight p v) := by
  have h := MultivariatePolynomial_2.witt_coefficient_condition.arithmeticAction_1 (Φ := int_weight_mv_polynomial_complexity_filtration K (multiplicity_weight p)) (k := K)
      (fun c => isWeightedHomogeneous_C _ c) ChainMatrixConditions
    (fun l => witt_coefficient_of_weight_filtration m N l) v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mem_grade_iff_weighted_homogeneous, one_mul] at h
  rw [witt_chain_matrix_property]
  exact h
end Frames

section Count
variable {N m : ℕ}

private def relation_term_equiv : Fin N × Fin (m + 1) ≃ RelationTerm (fun _ : Fin N => m + 1) where
  toFun x := ⟨(x.1, x.2.1), x.2.2⟩
  invFun v := (v.1.1, ⟨v.1.2, v.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem bounded_pair_index_apply (x : Fin N × Fin (m + 1)) : relation_term_equiv x = ⟨(x.1, x.2.1), x.2.2⟩ := rfl

private def adjoint_span_equiv_array : Mat_100 (fun _ : Fin N => m + 1) ≃ (Fin N → Fin (m + 1) → ℕ) :=
  Finsupp.equivFunOnFinite.trans
    { toFun := fun f k j => f (relation_term_equiv (k, j))
      invFun := fun α v => α (relation_term_equiv.symm v).1 (relation_term_equiv.symm v).2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem wei_101 {R : Type} [AddCommMonoid R] (w : RelationTerm (fun _ : Fin N => m + 1) → R)
    (a : Mat_100 fun _ : Fin N => m + 1) :
    Finsupp.weight w a = ∑ k : Fin N, ∑ j : Fin (m + 1), adjoint_span_equiv_array a k j • w (relation_term_equiv (k, j)) := by
  calc Finsupp.weight w a = ∑ v, a v • w v := by
        rw [Finsupp.weight_apply]
        exact Finsupp.sum_fintype _ _ fun _ => zero_smul _ _
    _ = ∑ x : Fin N × Fin (m + 1), adjoint_span_equiv_array a x.1 x.2 • w (relation_term_equiv (x.1, x.2)) :=
        (Fintype.sum_equiv relation_term_equiv _ _ fun _ => rfl).symm
    _ = _ := Fintype.sum_prod_type' (fun k j => adjoint_span_equiv_array a k j • w (relation_term_equiv (k, j)))

variable {p : ℕ} [Fact p.Prime]

private theorem weight_eq_sum_component_weights (a : Mat_100 fun _ : Fin N => m + 1) :
    Finsupp.weight (multiplicity_weight p) a = ((∑ k, adjoint_component_weight p (adjoint_span_equiv_array a k) : ℕ) : ℤ) := by
  rw [wei_101]
  simp only [adjoint_component_weight, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp [multiplicity_weight, bounded_pair_index_apply, mul_comm]

private theorem normalized_adjoint_weight_eq_sum (ω : Fin N → ℝ) (a : Mat_100 fun _ : Fin N => m + 1) :
    finrank_adjoin_le_card_of_galois_labels p ω a = (∑ k, ω k * (adjoint_component_weight p (adjoint_span_equiv_array a k) : ℝ)) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [finrank_adjoin_le_card_of_galois_labels, wei_101, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [adjoint_component_weight, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [exists_monic_division_degree_bound, bounded_pair_index_apply, nsmul_eq_mul, pow_succ]
  field_simp

private theorem relation_weight_eq_div_pow (i : Fin N) (a : Mat_100 fun _ : Fin N => m + 1) :
    finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {i}) a = (adjoint_component_weight p (adjoint_span_equiv_array a i) : ℝ) / (p : ℝ) ^ m := by
  rw [normalized_adjoint_weight_eq_sum]
  congr 1
  simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
end Count

theorem witt_relation_condition_holds : witt_relation_condition_1 := by
  classical
  intro h_mem_2065 p _ K _ _ N q b X m θ ChainMatrixConditions hN hb hX hm hθ
  obtain ⟨S, hS, h_loc_18314⟩ := h_mem_2065 p N q b X m θ (Fact.out : p.Prime).two_le hN hb hX hm hθ
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hfin : {a : Fin N → Fin (m + 1) → ℕ | ∑ k, adjoint_component_weight p (a k) = S}.Finite :=
    Set.finite_of_ncard_pos (lt_of_le_of_lt (Nat.zero_le _) h_loc_18314)
  have pairing_sub_left : ∀ i : Fin N, {a : Fin N → Fin (m + 1) → ℕ | ∑ k, adjoint_component_weight p (a k) = S ∧
      (adjoint_component_weight p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m}.Finite := fun i =>
    hfin.subset fun a ha => by
      simp only [Set.mem_setOf_eq] at ha ⊢
      exact ha.1
  obtain ⟨pair_indexed_matrix, weight_le, h_loc_5028⟩ : ∃ pair_indexed_matrix : Finset (Mat_100 fun _ : Fin N => m + 1),
      (∀ a, a ∈ pair_indexed_matrix ↔ ∑ k, adjoint_component_weight p (adjoint_span_equiv_array a k) = S) ∧
      pair_indexed_matrix.card = Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, adjoint_component_weight p (a k) = S} :=
    ⟨hfin.toFinset.map adjoint_span_equiv_array.symm.toEmbedding, fun a => by
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Set.Finite.mem_toFinset, Set.mem_setOf_eq],
      by rw [Finset.card_map, Set.ncard_eq_toFinset_card _ hfin]⟩
  obtain ⟨WeightedIrreducibilityBounds, h_loc_22687, h_arg_4485⟩ : ∃ WeightedIrreducibilityBounds : Fin N → Finset (Mat_100 fun _ : Fin N => m + 1),
      (∀ i a, a ∈ WeightedIrreducibilityBounds i ↔ ∑ k, adjoint_component_weight p (adjoint_span_equiv_array a k) = S ∧
        (adjoint_component_weight p (adjoint_span_equiv_array a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m) ∧
      ∀ i, (WeightedIrreducibilityBounds i).card = Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, adjoint_component_weight p (a k) = S ∧
        (adjoint_component_weight p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m} :=
    ⟨fun i => (pairing_sub_left i).toFinset.map adjoint_span_equiv_array.symm.toEmbedding, fun i a => by
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Set.Finite.mem_toFinset, Set.mem_setOf_eq],
      fun i => by rw [Finset.card_map, Set.ncard_eq_toFinset_card _ (pairing_sub_left i)]⟩
  have hlt : q * ∑ i, (WeightedIrreducibilityBounds i).card < pair_indexed_matrix.card := by
    rw [h_loc_5028]
    simp only [h_arg_4485]
    exact h_loc_18314
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ({a // a ∈ pair_indexed_matrix} → K) →ₗ[K] Pol_101 K fun _ : Fin N => m + 1,
      ∀ c, Φ c = ∑ a, c a • monomial (a : Mat_100 fun _ : Fin N => m + 1) (1 : K) :=
    ⟨Fintype.linearCombination K fun a => monomial (a : Mat_100 fun _ : Fin N => m + 1) (1 : K),
        fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ({a // a ∈ pair_indexed_matrix} → K) →ₗ[K] ((Σ x : Fin q × Fin N, {a // a ∈ WeightedIrreducibilityBounds x.2}) → K),
      ∀ c j, L c j = (ev K (fun _ : Fin N => m + 1) (matrix_witt_coordinates p K m N (ChainMatrixConditions j.1.1)) (Φ c)).coeff
        (j.2 : Mat_100 fun _ : Fin N => m + 1) :=
    ⟨LinearMap.pi fun j => (lcoeff K (j.2 : Mat_100 fun _ : Fin N => m + 1)).comp
      ((ev K (fun _ : Fin N => m + 1) (matrix_witt_coordinates p K m N (ChainMatrixConditions j.1.1))).toLinearMap.comp Φ),
          fun _ _ => rfl⟩
  have blo_104 : Fintype.card (Σ x : Fin q × Fin N, {a // a ∈ WeightedIrreducibilityBounds x.2}) = q * ∑ i, (WeightedIrreducibilityBounds i).card := by
    rw [Fintype.card_sigma, Fintype.sum_prod_type]
    simp only [Fintype.card_coe, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hrank : Module.finrank K ((Σ x : Fin q × Fin N, {a // a ∈ WeightedIrreducibilityBounds x.2}) → K) <
      Module.finrank K ({a // a ∈ pair_indexed_matrix} → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, blo_104,
        Fintype.card_coe]
    exact hlt
  obtain ⟨c, hc, hc0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hrank)
  rw [LinearMap.mem_ker] at hc
  have hcoeff : ∀ a, (Φ c).coeff a = if h : a ∈ pair_indexed_matrix then c ⟨a, h⟩ else 0 := by
    intro a
    rw [hΦ, coeff_sum]
    simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem ⟨a, h⟩ (Finset.mem_univ _) fun b _ hb =>
        if_neg fun e => hb (Subtype.ext e)]
      exact if_pos rfl
    · exact Finset.sum_eq_zero fun b _ => if_neg fun e => h (by rw [← e]; exact b.2)
  have hsupp : ∀ a ∈ (Φ c).support, a ∈ pair_indexed_matrix := fun a ha => by
    by_contra h
    rw [mem_support_iff, hcoeff, dif_neg h] at ha
    exact ha rfl
  have hP0 : Φ c ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hc0
    intro h
    have h' := hcoeff a.1
    rw [h, dif_pos a.2] at h'
    exact ha (by simpa using h'.symm)
  have hhom : (Φ c).IsWeightedHomogeneous (multiplicity_weight p) (S : ℤ) := fun a ha => by
    rw [weight_eq_sum_component_weights, (weight_le a).1 (hsupp a (mem_support_iff.2 ha))]
  refine ⟨Φ c, (S : ℝ) / (p : ℝ) ^ m, hP0, ?_, (div_le_iff₀ hq).2 hS, fun f i => ?_⟩
  · refine mem_weighted_polynomial_subspace_iff.2 fun a ha => ?_
    rw [normalized_adjoint_weight_eq_sum]
    simp only [Pi.one_apply, one_mul]
    rw [← Nat.cast_sum, (weight_le a).1 (hsupp a ha)]
  · refine mem_filtration_iff_support.2 fun a ha => ?_
    have hQ := weighted_homogeneous_subst (witt_matrix_coeff_is_weighted_homogeneous m N (ChainMatrixConditions f)) hhom
    have hw : Finsupp.weight (multiplicity_weight p) a = (S : ℤ) := hQ (mem_support_iff.1 ha)
    rw [weight_eq_sum_component_weights, Nat.cast_inj] at hw
    by_contra eval2_smul_of_is_homogeneous
    have hlt' : (adjoint_component_weight p (adjoint_span_equiv_array a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m := by
      rw [← div_lt_iff₀ hq, ← relation_weight_eq_div_pow i a]
      exact not_le.1 eval2_smul_of_is_homogeneous
    have h0 := congrFun hc ⟨(f, i), ⟨a, (h_loc_22687 i a).2 ⟨hw, hlt'⟩⟩⟩
    rw [hL, Pi.zero_apply] at h0
    exact (mem_support_iff.1 ha) h0

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
