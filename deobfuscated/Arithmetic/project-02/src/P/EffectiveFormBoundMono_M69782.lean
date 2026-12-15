import P.ModelLiftingPrinciples_M15797
import P.SuccSuccSqLeEx_M13837

noncomputable section

open MvPolynomial w_arith.V.EffectiveForm_1
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.PolynomialFactorization
open OppositeUnipotentFactorization
open HahnSeries (single)

variable {g : ℕ}

section Bounded

variable {σ τ : Type}

private theorem sum_abs_coeff_on_superset {P : MvPolynomial σ ℤ} {T : Finset (σ →₀ ℕ)} (hT : P.support ⊆ T) :
    ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ T, (P.coeff a).natAbs :=
  Finset.sum_subset hT fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

private theorem coeff_norm_add_le_1 (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [sum_abs_coeff_on_superset (T := P.support ∪ Q.support) (support_sub σ P Q),
    sum_abs_coeff_on_superset (T := P.support ∪ Q.support) Finset.subset_union_left,
    sum_abs_coeff_on_superset (T := P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [coeff_sub]; exact Int.natAbs_sub_le _ _

private theorem sum_nat_abs_coeff_monomial_le (d : σ →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (monomial d c).support, ((monomial d c).coeff a).natAbs ≤ c.natAbs := by
  classical
  rw [sum_abs_coeff_on_superset (support_monomial_subset), Finset.sum_singleton]
  simp

private theorem coeff_sum_mul_variable (P : MvPolynomial σ ℤ) (i : σ) :
    ∑ a ∈ (P * X i).support, ((P * X i).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  rw [support_mul_X, Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ => by simp only [addRightEmbedding_apply, coeff_mul_X]

theorem effective_form_bound_mono {s s' : ℕ} (h : s ≤ s') {P : MvPolynomial σ ℤ} (hP : Bounded_1 s P) : Bounded_1 s' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem bounded_zero_1 (s : ℕ) : Bounded_1 s (0 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp

theorem degree_coeff_bound_variable {s : ℕ} (hs : 1 ≤ s) (i : σ) : Bounded_1 s (X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X]; exact hs, ?_⟩
  refine (sum_nat_abs_coeff_monomial_le (Finsupp.single i 1) 1).trans ?_
  simpa using Nat.one_le_two_pow

theorem bounded_rename_of_le {f : σ → τ} (hf : Function.Injective f) {s : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded_1 s P) : Bounded_1 s (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun a _ => ?_) hP.2
  rw [coeff_rename_mapDomain f hf]

private theorem bounded_sub_succ_1 {s : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 s P) (hQ : Bounded_1 s Q) :
    Bounded_1 (s + 1) (P - Q) := by
  refine ⟨(totalDegree_sub P Q).trans (max_le (hP.1.trans (Nat.le_succ s)) (hQ.1.trans (Nat.le_succ s))), ?_⟩
  refine (coeff_norm_add_le_1 P Q).trans ?_
  have := hP.2
  have := hQ.2
  rw [pow_succ]
  omega

private theorem bounded_of_variable_or_constant (s : ℕ) : Bounded_1 s (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, C_apply]
  refine (sum_nat_abs_coeff_monomial_le 0 1).trans ?_
  simpa using Nat.one_le_two_pow

theorem bounded_mul_variable_sub_one {s : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 s P) (i : σ) :
    Bounded_1 (s + 2) (P * X i - 1) := by
  have h : Bounded_1 (s + 1) (P * X i) := by
    refine ⟨(totalDegree_mul P (X i)).trans ?_, ?_⟩
    · have := hP.1
      rw [totalDegree_X]; omega
    · rw [coeff_sum_mul_variable]; exact hP.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s))
  exact bounded_sub_succ_1 h (bounded_of_variable_or_constant _)

theorem bounded_variable_sub {s : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 s P) (i : σ) :
    Bounded_1 (s + 2) (X i - P) :=
  bounded_sub_succ_1 (degree_coeff_bound_variable (s := s + 1) (by omega) i) (effective_form_bound_mono (Nat.le_succ s) hP)

theorem bounded_nat_mul_var_sub_one {s n : ℕ} (hn : n ≤ 2 ^ s) (i : σ) :
    Bounded_1 (s + 2) ((n : MvPolynomial σ ℤ) * X i - 1) := by
  have hC : Bounded_1 s (C (n : ℤ) : MvPolynomial σ ℤ) := by
    refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
    rw [C_apply]
    exact (sum_nat_abs_coeff_monomial_le 0 (n : ℤ)).trans (by simpa using hn)
  have e : (n : MvPolynomial σ ℤ) = C (n : ℤ) := (map_natCast C n).symm
  rw [e]
  exact bounded_mul_variable_sub_one hC i

theorem exists_bounded_polynomial_system {T V : Type} [Fintype T] {n s : ℕ} (hT : Fintype.card T ≤ n)
    (E : T → MvPolynomial V ℤ) (hE : ∀ j, Bounded_1 s (E j)) : ∃ P : Fin n → MvPolynomial V ℤ,
      (∀ i, Bounded_1 s (P i)) ∧ ∀ (R : Type) [CommRing R] (v : V → R),
        (∀ i, aeval v (P i) = 0) ↔ ∀ j, aeval v (E j) = 0 := by
  classical
  let e := Fintype.equivFin T
  refine ⟨fun i => if h : (i : ℕ) < Fintype.card T then E (e.symm ⟨i, h⟩) else 0, fun i => ?_,
    fun R _ v => ⟨fun h j => ?_, fun h i => ?_⟩⟩
  · dsimp only
    split_ifs
    · exact hE _
    · exact bounded_zero_1 s
  · have := h ⟨e j, (e j).2.trans_le hT⟩
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at this
    exact this
  · dsimp only
    split_ifs
    · exact h _
    · simp

theorem card_auxiliary_indices_le {N : ℕ} (co : Fin N → ℕ × ℤ) (co_mul_vec_eq_map_of_real_mul_vec : Function.Injective co)
    (hrange : Set.range co = bounded_standard_monomials g) :
    Fintype.card (Fin 3 ⊕ Fin (2 * g) ⊕ Fin (2 * g) ⊕ Fin N) ≤ geometric_bound_le_ack g := by
  classical
  have hN : N = (bounded_standard_monomials g).card := by
    have h_loc_2541 : Finset.univ.image co = bounded_standard_monomials g := by
      apply Finset.coe_injective
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hrange]
    rw [← h_loc_2541, Finset.card_image_of_injective _ co_mul_vec_eq_map_of_real_mul_vec, Finset.card_univ, Fintype.card_fin]
  have height_bound_scaled_monomial : (bounded_standard_monomials g).card = (4 * g + 2) * ((4 * g + 2) ^ 2 + 1 + 2 * g) := by
    rw [bounded_standard_monomials, Finset.card_product, Finset.card_range, Int.card_Icc]
    rw [show ((4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ))) = (((4 * g + 2) ^ 2 + 1 + 2 * g : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  simp only [Fintype.card_sum, Fintype.card_fin]
  rw [hN, height_bound_scaled_monomial]
  set x := 4 * g + 2 with hx
  have hx2 : 2 ≤ x := by omega
  have hg : 2 * g ≤ x := by omega
  have h1 : x ^ 2 + 1 + 2 * g ≤ x ^ 2 + x := by omega
  have h3 : 1 ≤ x ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h4 : x ≤ x ^ 3 := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h5 : x ^ 2 ≤ x ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have abv_100 : 4 ≤ x ^ 2 := by nlinarith
  have h7 : 4 * x ^ 3 ≤ x ^ 8 := by
    calc 4 * x ^ 3 ≤ x ^ 2 * x ^ 3 := Nat.mul_le_mul_right _ abv_100
      _ = x ^ 5 := by ring
      _ ≤ x ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hmul : x * (x ^ 2 + 1 + 2 * g) ≤ x ^ 3 + x ^ 2 := by
    calc x * (x ^ 2 + 1 + 2 * g) ≤ x * (x ^ 2 + x) := Nat.mul_le_mul_left _ h1
      _ = x ^ 3 + x ^ 2 := by ring
  have h_loc_9582 := NatArithmetic_1.linear_pow_add_le_iterate_ex g (k := 2) le_rfl
  have h_loc_102 := NatArithmetic_1.iterate_ex_lt_geometric_bound (g := g) (k := 2) (by omega)
  rw [← hx] at h_loc_9582
  omega

end Bounded

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.PolynomialFactorization
