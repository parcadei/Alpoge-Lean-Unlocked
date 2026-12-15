import Mathlib
import P.IsCurveFunctionField_M20694
import P.LocalFactorCongruence_M08580
import P.ExistsFiniteFiberOffExceptionalSet_M99736

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

open Polynomial

variable {L : Type} [Field L]

namespace C

theorem eval_constant_eq_swap_map (G : L[X][X]) (y : L) :
    G.eval (Polynomial.C y) = (Bivariate.swap G).map (evalRingHom y) := by
  have hc : (evalRingHom y).comp (Polynomial.C : L →+* L[X]) = RingHom.id L :=
    RingHom.ext fun a => by simp
  induction G using Polynomial.induction_on' with
  | add p q hp hq => rw [eval_add, map_add, Polynomial.map_add, hp, hq]
  | monomial n f =>
    rw [Bivariate.swap_monomial, Polynomial.map_mul, Polynomial.map_map, hc, Polynomial.map_id,
      eval_monomial, Polynomial.map_C]
    simp

theorem nat_degree_eval_const_le (G : L[X][X]) (y : L) :
    (G.eval (Polynomial.C y)).natDegree ≤ degree_of_var_sub_const_le_one G := by
  rw [eval_constant_eq_swap_map]
  exact natDegree_map_le

theorem characteristic_eval_ne_zero {m : ℕ} {characteristic_locus : L[X][X]} (h : IsCurveFunctionField m characteristic_locus) (y : L) :
    characteristic_locus.eval (Polynomial.C y) ≠ 0 := by
  rw [eval_constant_eq_swap_map]
  exact characteristic_locus_eval_ne_zero (curve_function_field_swap_iff.mpr h) y

theorem exists_finset_linear_factorization {p : L[X]} (hp : p ≠ 0) {S : Finset L} (hS : ∀ a, a ∈ S ↔ p.eval a = 0)
    (exists_weighted_homogeneous_monic_relation : p.natDegree ≤ S.card) :
    p.natDegree = S.card ∧ p = Polynomial.C p.leadingCoeff * ∏ a ∈ S, (X - Polynomial.C a) := by
  have hle : S.val ≤ p.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro a ha
    exact (mem_roots hp).2 ((hS a).1 ha)
  have h1 : S.card ≤ Multiset.card p.roots := by
    simpa using Multiset.card_le_card hle
  have h2 : Multiset.card p.roots ≤ p.natDegree := card_roots' p
  have heq : S.val = p.roots := Multiset.eq_of_le_of_card_le hle (by simp only [Finset.card_val]; omega)
  have hr : Multiset.card p.roots = p.natDegree := by omega
  refine ⟨by omega, ?_⟩
  symm
  rw [Finset.prod_eq_multiset_prod, heq]
  exact C_leadingCoeff_mul_prod_multiset_X_sub_C hr

theorem degree_det_le_size_mul {k d : ℕ} (M : Matrix (Fin k) (Fin k) L[X][X])
    (hM : ∀ i j, degree_of_var_sub_const_le_one (M i j) ≤ d) : degree_of_var_sub_const_le_one M.det ≤ k * d := by
  unfold degree_of_var_sub_const_le_one
  rw [Matrix.det_apply, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  rw [Units.smul_def, map_zsmul, map_prod, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (Bivariate.swap (M (σ i) i)).natDegree ≤ ∑ _i : Fin k, d :=
        Finset.sum_le_sum (fun i _ => hM _ _)
    _ = k * d := by simp

theorem degree_sylvester_entry_le {m1 dot_product_singleton_words : ℕ} (F G : L[X][X][X]) (d : ℕ)
    (hF : ∀ k, degree_of_var_sub_const_le_one (F.coeff k) ≤ d) (hG : ∀ k, degree_of_var_sub_const_le_one (G.coeff k) ≤ d) (i j : Fin (m1 + dot_product_singleton_words)) :
    degree_of_var_sub_const_le_one (sylvester F G m1 dot_product_singleton_words i j) ≤ d := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hG _
    · simp [degree_of_var_sub_const_le_one]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hF _
    · simp [degree_of_var_sub_const_le_one]

end C

theorem exists_rational_representation {m : ℕ} {h_arg_1119 h_arg_8889 : L[X][X]} (h1 : IsCurveFunctionField m h_arg_1119) (h2 : IsCurveFunctionField m h_arg_8889) :
    ∃ P Q : L[X], P.natDegree ≤ 3 * m ^ 2 ∧ Q.natDegree ≤ 3 * m ^ 2 ∧
      ∀ x : L, Full_1 h_arg_1119 h_arg_8889 x → Q.eval x ≠ 0 ∧ P.eval x = Q.eval x * normalized_coordinate_ratio h_arg_1119 h_arg_8889 x := by
  classical
  obtain ⟨F, h_loc_13165⟩ : ∃ F : L[X][X][X], F = h_arg_1119.map (Polynomial.C : L[X] →+* L[X][X]) := ⟨_, rfl⟩
  obtain ⟨G, h_loc_7129⟩ : ∃ G : L[X][X][X],
      G = h_arg_8889.map (Polynomial.mapRingHom (Polynomial.C : L →+* L[X])) := ⟨_, rfl⟩
  obtain ⟨R, h_loc_18331⟩ : ∃ R : L[X][X], R = resultant F G (bivariate_degree_1 h_arg_1119) (bivariate_degree_1 h_arg_8889) := ⟨_, rfl⟩
  obtain ⟨n, h_arg_14238⟩ : ∃ n : ℕ, n = bivariate_degree_1 h_arg_1119 * degree_of_var_sub_const_le_one h_arg_8889 := ⟨_, rfl⟩
  have hm : 1 ≤ m := le_trans h1.2.1 h1.2.2.1
  have par_101 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hnpos : 0 < n := h_arg_14238 ▸ Nat.mul_pos h1.2.2.2.1 h2.2.1
  have hF : ∀ k, degree_of_var_sub_const_le_one (F.coeff k) ≤ degree_of_var_sub_const_le_one h_arg_1119 := by
    intro k
    rw [h_loc_13165, coeff_map]
    unfold degree_of_var_sub_const_le_one
    rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective]
    exact (C.coefficient_degree_le_iff.mp le_rfl) k
  have hG : ∀ k, degree_of_var_sub_const_le_one (G.coeff k) ≤ degree_of_var_sub_const_le_one h_arg_1119 := by
    intro k
    rw [h_loc_7129, coeff_map, coe_mapRingHom]
    unfold degree_of_var_sub_const_le_one
    rw [Bivariate.swap_map_C, natDegree_C]
    exact Nat.zero_le _
  have hR : degree_of_var_sub_const_le_one R ≤ (bivariate_degree_1 h_arg_1119 + bivariate_degree_1 h_arg_8889) * degree_of_var_sub_const_le_one h_arg_1119 := by
    rw [h_loc_18331]
    exact C.degree_det_le_size_mul _ (C.degree_sylvester_entry_le F G _ hF hG)
  have hbound : (bivariate_degree_1 h_arg_1119 + bivariate_degree_1 h_arg_8889) * degree_of_var_sub_const_le_one h_arg_1119 ≤ 2 * m ^ 2 := by
    calc (bivariate_degree_1 h_arg_1119 + bivariate_degree_1 h_arg_8889) * degree_of_var_sub_const_le_one h_arg_1119 ≤ (m + m) * m :=
          Nat.mul_le_mul (Nat.add_le_add h1.2.2.2.2 h2.2.2.2.2) h1.2.2.1
      _ = 2 * m ^ 2 := by ring
  have hQ : ∀ k, (R.coeff k).natDegree ≤ 2 * m ^ 2 := fun k =>
    (C.coefficient_degree_le_iff.mp (hR.trans hbound)) k
  refine ⟨Polynomial.C (n : L) * X * R.coeff n + R.coeff (n - 1), R.coeff n, ?_, ?_, ?_⟩
  · have e1 : (Polynomial.C (n : L) * X * R.coeff n).natDegree ≤ 1 + 2 * m ^ 2 :=
      natDegree_mul_le.trans (add_le_add ((natDegree_C_mul_le _ _).trans natDegree_X_le) (hQ n))
    have e2 := hQ (n - 1)
    refine (natDegree_add_le _ _).trans (max_le (by omega) (by omega))
  · have := hQ n
    omega
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨pair_eq_code_of_equality, eq_zero_of_rat_mul_integral⟩ : ∃ pair_eq_code_of_equality : L[X], pair_eq_code_of_equality = exi_113 h_arg_1119 x := ⟨_, rfl⟩
  have h_ne_zero_1045 : pair_eq_code_of_equality ≠ 0 := eq_zero_of_rat_mul_integral ▸ C.characteristic_locus_eval_ne_zero h1 x
  obtain ⟨S1, h_arg_12066⟩ : ∃ S1 : Finset L, S1 = homogeneous_system_of_integral_extension h_arg_1119 x := ⟨_, rfl⟩
  have hS1 : ∀ y, y ∈ S1 ↔ pair_eq_code_of_equality.eval y = 0 := fun y => by
    rw [h_arg_12066, eq_zero_of_rat_mul_integral]
    unfold homogeneous_system_of_integral_extension
    rw [Multiset.mem_toFinset, mem_roots (eq_zero_of_rat_mul_integral ▸ h_ne_zero_1045), IsRoot.def]
  have h_le_5071 : S1.card = bivariate_degree_1 h_arg_1119 := h_arg_12066 ▸ hx1
  obtain ⟨-, h_loc_16669⟩ := C.exists_finset_linear_factorization h_ne_zero_1045 hS1
    (by rw [h_le_5071, eq_zero_of_rat_mul_integral]; unfold exi_113; exact natDegree_map_le)
  obtain ⟨g, hg⟩ : ∃ g : L → L[X], ∀ y, g y = exi_113 (Bivariate.swap h_arg_8889) y := ⟨_, fun _ => rfl⟩
  have hgne : ∀ y, g y ≠ 0 := fun y => (hg y) ▸ C.characteristic_locus_eval_ne_zero (C.curve_function_field_swap_iff.mpr h2) y
  obtain ⟨paired_coordinate_locus_1, h_arg_12884⟩ : ∃ paired_coordinate_locus_1 : L → Finset L, ∀ y, paired_coordinate_locus_1 y = homogeneous_system_of_integral_extension (Bivariate.swap h_arg_8889) y :=
    ⟨_, fun _ => rfl⟩
  have hS2 : ∀ y x', x' ∈ paired_coordinate_locus_1 y ↔ (g y).eval x' = 0 := fun y x' => by
    rw [h_arg_12884, hg]
    unfold homogeneous_system_of_integral_extension
    rw [Multiset.mem_toFinset, mem_roots (hg y ▸ hgne y), IsRoot.def]
  have h_le_1152 : ∀ y ∈ S1, (paired_coordinate_locus_1 y).card = degree_of_var_sub_const_le_one h_arg_8889 := by
    intro y hy
    rw [h_arg_12884]
    exact hx2 y (h_arg_12066 ▸ hy)
  have h_mem_526 : ∀ y ∈ S1,
      g y = Polynomial.C (g y).leadingCoeff * ∏ a ∈ paired_coordinate_locus_1 y, (X - Polynomial.C a) := fun y hy =>
    (C.exists_finset_linear_factorization (hgne y) (hS2 y)
      (by rw [h_le_1152 y hy, hg]; unfold exi_113; exact natDegree_map_le)).2
  have hc : (evalRingHom x).comp (Polynomial.C : L →+* L[X]) = RingHom.id L :=
    RingHom.ext fun a => by simp
  have hF' : F.map (Polynomial.mapRingHom (evalRingHom x)) = pair_eq_code_of_equality.map Polynomial.C := by
    rw [h_loc_13165, eq_zero_of_rat_mul_integral]
    unfold exi_113
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun a => by simp
  have hG' : G.map (Polynomial.mapRingHom (evalRingHom x)) = h_arg_8889 := by
    rw [h_loc_7129, Polynomial.map_map]
    have : (Polynomial.mapRingHom (evalRingHom x)).comp
        (Polynomial.mapRingHom (Polynomial.C : L →+* L[X])) = RingHom.id L[X] :=
      RingHom.ext fun c => by simp [hc]
    rw [this, Polynomial.map_id]
  have h_loc_10227 : R.map (evalRingHom x) = resultant (pair_eq_code_of_equality.map Polynomial.C) h_arg_8889 (bivariate_degree_1 h_arg_1119) (bivariate_degree_1 h_arg_8889) := by
    have h := resultant_map_map F G (bivariate_degree_1 h_arg_1119) (bivariate_degree_1 h_arg_8889) (Polynomial.mapRingHom (evalRingHom x))
    rw [hF', hG', coe_mapRingHom] at h
    rw [h, h_loc_18331]
  have h_loc_7604 : pair_eq_code_of_equality.map Polynomial.C = Polynomial.C (Polynomial.C pair_eq_code_of_equality.leadingCoeff) *
      ∏ a ∈ S1, (X - Polynomial.C (Polynomial.C a)) := by
    conv_lhs => rw [h_loc_16669]
    simp [Polynomial.map_prod]
  have h_mem_590 : (∏ a ∈ S1, (X - Polynomial.C (Polynomial.C a) : L[X][X])).natDegree = bivariate_degree_1 h_arg_1119 := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, h_le_5071]
  have h_loc_21614 : R.map (evalRingHom x) =
      Polynomial.C (pair_eq_code_of_equality.leadingCoeff ^ bivariate_degree_1 h_arg_8889) * ∏ a ∈ S1, g a := by
    rw [h_loc_10227, h_loc_7604, resultant_C_mul_left]
    conv_lhs => rw [← h_mem_590]
    rw [resultant_prod_left S1 (fun a => (X - Polynomial.C (Polynomial.C a) : L[X][X])) h_arg_8889 (bivariate_degree_1 h_arg_8889)
      (by simp) le_rfl, map_pow]
    congr 1
    refine Finset.prod_congr rfl (fun a _ => ?_)
    rw [natDegree_X_sub_C, resultant_X_sub_C_left (g := h_arg_8889) (n := bivariate_degree_1 h_arg_8889) (r := Polynomial.C a) le_rfl, hg,
      C.eval_constant_eq_swap_map]
    rfl
  obtain ⟨T, h_arg_14208⟩ : ∃ T : Finset (L × L),
      T = (S1 ×ˢ S1.biUnion paired_coordinate_locus_1).filter (fun p => p.2 ∈ paired_coordinate_locus_1 p.1) := ⟨_, rfl⟩
  have hT : ∀ p, p ∈ T ↔ p.1 ∈ S1 ∧ p.2 ∈ paired_coordinate_locus_1 p.1 := by
    intro p
    rw [h_arg_14208, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨h_loc_21736, _⟩, h2'⟩
      exact ⟨h_loc_21736, h2'⟩
    · rintro ⟨h_loc_21736, h2'⟩
      exact ⟨⟨h_loc_21736, Finset.mem_biUnion.2 ⟨_, h_loc_21736, h2'⟩⟩, h2'⟩
  obtain ⟨c, h_arg_12545⟩ : ∃ c : L, c = pair_eq_code_of_equality.leadingCoeff ^ bivariate_degree_1 h_arg_8889 * ∏ a ∈ S1, (g a).leadingCoeff :=
    ⟨_, rfl⟩
  have h_loc_1941 : c ≠ 0 := by
    rw [h_arg_12545]
    exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.2 h_ne_zero_1045))
      (Finset.prod_ne_zero_iff.2 fun a _ => leadingCoeff_ne_zero.2 (hgne a))
  have hres : R.map (evalRingHom x) = Polynomial.C c * ∏ p ∈ T, (X - Polynomial.C p.2) := by
    rw [h_loc_21614, Finset.prod_congr rfl h_mem_526, Finset.prod_mul_distrib,
      Finset.prod_finset_product T S1 paired_coordinate_locus_1 hT (f := fun p => X - Polynomial.C p.2), h_arg_12545,
      map_mul, map_prod, mul_assoc]
  have hTcard : T.card = n := by
    rw [Finset.card_eq_sum_ones, Finset.sum_finset_product T S1 paired_coordinate_locus_1 hT]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl h_le_1152, Finset.sum_const, smul_eq_mul, h_le_5071, h_arg_14238]
  have h_monic_17 : (∏ p ∈ T, (X - Polynomial.C p.2) : L[X]).Monic :=
    monic_prod_of_monic _ _ (fun p _ => monic_X_sub_C _)
  have exists_weighted_homogeneous_monic_relation : (∏ p ∈ T, (X - Polynomial.C p.2) : L[X]).natDegree = n := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, hTcard]
  have hnext : (∏ p ∈ T, (X - Polynomial.C p.2) : L[X]).nextCoeff = -∑ p ∈ T, p.2 :=
    prod_X_sub_C_nextCoeff (s := T) (fun p => p.2)
  have h_loc_16179 : ∀ k, (R.coeff k).eval x = (R.map (evalRingHom x)).coeff k := fun k => by
    rw [coeff_map, coe_evalRingHom]
  have hQx : (R.coeff n).eval x = c := by
    rw [h_loc_16179, hres, coeff_C_mul, ← exists_weighted_homogeneous_monic_relation, h_monic_17.coeff_natDegree, mul_one]
  have hPx : (R.coeff (n - 1)).eval x = c * (-∑ p ∈ T, p.2) := by
    rw [h_loc_16179, hres, coeff_C_mul, ← hnext, nextCoeff_of_natDegree_pos (by omega), exists_weighted_homogeneous_monic_relation]
  have hsum : ∑ p ∈ T, p.2 = ∑ y ∈ homogeneous_system_of_integral_extension h_arg_1119 x, ∑ x' ∈ homogeneous_system_of_integral_extension (Bivariate.swap h_arg_8889) y, x' := by
    rw [Finset.sum_finset_product T S1 paired_coordinate_locus_1 hT, h_arg_12066]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [h_arg_12884]
  refine ⟨by rw [hQx]; exact h_loc_1941, ?_⟩
  rw [normalized_coordinate_ratio, ← hsum, ← h_arg_14238]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [hQx, hPx]
  ring

end NumberFieldPolynomials_1
