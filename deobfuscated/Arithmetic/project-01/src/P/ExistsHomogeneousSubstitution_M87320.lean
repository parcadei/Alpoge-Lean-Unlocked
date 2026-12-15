import Mathlib
import P.IsCurveFunctionField_M20694
import P.LocalFactorCongruence_M08580

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

open Polynomial

namespace C.matrix_factorization_condition

variable {L : Type} [Field L]

theorem constant_mem_box (h : L[X]) : (C h : L[X][X]) ∈ box h.natDegree 0 := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (C h)).natDegree ≤ h.natDegree
    rw [Bivariate.swap_C]
    exact natDegree_map_le
  · show (C h : L[X][X]).natDegree ≤ 0
    rw [natDegree_C]

theorem map_constant_mem_box (q : L[X]) : (q.map C : L[X][X]) ∈ box 0 q.natDegree := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (q.map C)).natDegree ≤ 0
    rw [Bivariate.swap_map_C, natDegree_C]
  · show (q.map C).natDegree ≤ q.natDegree
    exact natDegree_map_le

theorem one_mem_box : (1 : L[X][X]) ∈ box 0 0 := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (1 : L[X][X])).natDegree ≤ 0
    rw [map_one, natDegree_one]
  · show (1 : L[X][X]).natDegree ≤ 0
    rw [natDegree_one]

theorem pow_mem_box {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) (n : ℕ) :
    G ^ n ∈ box (n * p) (n * q) := by
  induction n with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact one_mem_box
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul, add_mul, one_mul]
    exact NumberFieldPolynomials_1.C.tmul_mul_mem_box ih hG

noncomputable def exists_homogeneous_substitution (m : ℕ) (constantZero_1 vector_submodule_of_matrix q : L[X]) : L[X] :=
  ∑ i ∈ Finset.range (m + 1), C (q.coeff i) * constantZero_1 ^ i * vector_submodule_of_matrix ^ (m - i)

theorem nat_degree_homogeneous_substitution_le {m E : ℕ} {constantZero_1 vector_submodule_of_matrix : L[X]} (h0 : constantZero_1.natDegree ≤ E)
    (h1 : vector_submodule_of_matrix.natDegree ≤ E) (q : L[X]) : (exists_homogeneous_substitution m constantZero_1 vector_submodule_of_matrix q).natDegree ≤ m * E := by
  unfold exists_homogeneous_substitution
  refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (C (q.coeff i) * constantZero_1 ^ i * vector_submodule_of_matrix ^ (m - i)).natDegree
      ≤ (C (q.coeff i) * constantZero_1 ^ i).natDegree + (vector_submodule_of_matrix ^ (m - i)).natDegree := natDegree_mul_le
    _ ≤ (0 + i * E) + (m - i) * E :=
        add_le_add (natDegree_mul_le.trans
          (add_le_add (natDegree_C _).le (natDegree_pow_le_of_le i h0)))
          (natDegree_pow_le_of_le _ h1)
    _ = m * E := by rw [zero_add, ← add_mul, Nat.add_sub_cancel' hi']

theorem eval_homogeneous_substitution_3 {m : ℕ} {constantZero_1 vector_submodule_of_matrix q : L[X]} (hq : q.natDegree ≤ m) (x : L)
    (hx : vector_submodule_of_matrix.eval x ≠ 0) :
    (exists_homogeneous_substitution m constantZero_1 vector_submodule_of_matrix q).eval x = vector_submodule_of_matrix.eval x ^ m * q.eval (constantZero_1.eval x / vector_submodule_of_matrix.eval x) := by
  unfold exists_homogeneous_substitution
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.mul_sum, eval_finsetSum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have ten_101 : vector_submodule_of_matrix.eval x ^ m = vector_submodule_of_matrix.eval x ^ i * vector_submodule_of_matrix.eval x ^ (m - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi']
  simp only [eval_mul, eval_C, eval_pow]
  rw [ten_101, div_pow]
  field_simp

noncomputable def subst (m : ℕ) (constantZero_1 vector_submodule_of_matrix h_le_5114 h_le_5021 : L[X]) (G : L[X][X]) : L[X][X] :=
  ∑ j ∈ Finset.range (m + 1),
    C (exists_homogeneous_substitution m constantZero_1 vector_submodule_of_matrix (G.coeff j)) * (h_le_5114.map C) ^ j * (h_le_5021.map C) ^ (m - j)

theorem subst_eq_homogeneous_substitution {m E : ℕ} {constantZero_1 vector_submodule_of_matrix h_le_5114 h_le_5021 : L[X]} (h0 : constantZero_1.natDegree ≤ E)
    (h1 : vector_submodule_of_matrix.natDegree ≤ E) (h_loc_23187 : h_le_5114.natDegree ≤ E) (h_loc_21736 : h_le_5021.natDegree ≤ E)
    (G : L[X][X]) : subst m constantZero_1 vector_submodule_of_matrix h_le_5114 h_le_5021 G ∈ box (m * E) (m * E) := by
  rw [← NumberFieldPolynomials_1.C.mem_bidegree_iff_box]
  refine Submodule.sum_mem _ (fun j hj => ?_)
  rw [NumberFieldPolynomials_1.C.mem_bidegree_iff_box]
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have a1 : (C (exists_homogeneous_substitution m constantZero_1 vector_submodule_of_matrix (G.coeff j)) : L[X][X]) ∈ box (m * E) 0 :=
    NumberFieldPolynomials_1.C.box_mono_2 (nat_degree_homogeneous_substitution_le h0 h1 _) le_rfl (constant_mem_box _)
  have a2 : (h_le_5114.map C) ^ j ∈ box 0 (j * E) :=
    NumberFieldPolynomials_1.C.box_mono_2 (by simp) (Nat.mul_le_mul_left _ h_loc_23187) (pow_mem_box (map_constant_mem_box h_le_5114) j)
  have a3 : (h_le_5021.map C) ^ (m - j) ∈ box 0 ((m - j) * E) :=
    NumberFieldPolynomials_1.C.box_mono_2 (by simp) (Nat.mul_le_mul_left _ h_loc_21736)
      (pow_mem_box (map_constant_mem_box h_le_5021) (m - j))
  have := NumberFieldPolynomials_1.C.tmul_mul_mem_box (NumberFieldPolynomials_1.C.tmul_mul_mem_box a1 a2) a3
  refine NumberFieldPolynomials_1.C.box_mono_2 (by simp) ?_ this
  have : 0 + j * E + (m - j) * E = (j + (m - j)) * E := by ring
  rw [this, Nat.add_sub_cancel' hj']

theorem eval_subst {m : ℕ} {constantZero_1 vector_submodule_of_matrix h_le_5114 h_le_5021 : L[X]} {G : L[X][X]} (hG : G ∈ box m m)
    (x y : L) (hx : vector_submodule_of_matrix.eval x ≠ 0) (hy : h_le_5021.eval y ≠ 0) :
    evalEval x y (subst m constantZero_1 vector_submodule_of_matrix h_le_5114 h_le_5021 G) = vector_submodule_of_matrix.eval x ^ m * h_le_5021.eval y ^ m *
      evalEval (constantZero_1.eval x / vector_submodule_of_matrix.eval x) (h_le_5114.eval y / h_le_5021.eval y) G := by
  have h_loc_23661 : G.natDegree < m + 1 := Nat.lt_succ_of_le hG.2
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ j, (G.coeff j).natDegree ≤ m := fun j => (NumberFieldPolynomials_1.C.coefficient_degree_le_iff.mp hG.1) j
  unfold subst
  rw [evalEval_finsetSum]
  conv_rhs => rw [evalEval, eval_eq_sum_range' h_loc_23661, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [evalEval_mul, evalEval_mul, evalEval_C, evalEval_pow, evalEval_pow, evalEval_map_C,
    evalEval_map_C, eval_homogeneous_substitution_3 (co_mul_vec_eq_map_of_real_mul_vec j) x hx, eval_mul, eval_pow, eval_C]
  have ten_101 : h_le_5021.eval y ^ m = h_le_5021.eval y ^ j * h_le_5021.eval y ^ (m - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj']
  rw [ten_101, div_pow]
  field_simp


theorem first_degree_one : degree_of_var_sub_const_le_one (1 : L[X][X]) = 0 := by
  unfold degree_of_var_sub_const_le_one
  rw [map_one, natDegree_one]

theorem bidegree_unit (u : (L[X][X])ˣ) : degree_of_var_sub_const_le_one (u : L[X][X]) = 0 ∧ bivariate_degree_1 (u : L[X][X]) = 0 := by
  have h := congrArg (fun G : L[X][X] => (degree_of_var_sub_const_le_one G, bivariate_degree_1 G)) u.mul_inv
  simp only [Prod.mk.injEq] at h
  rw [NumberFieldPolynomials_1.C.first_degree_mul u.ne_zero u⁻¹.ne_zero, NumberFieldPolynomials_1.C.bivariate_degree_mul u.ne_zero u⁻¹.ne_zero, first_degree_one] at h
  have h2 : bivariate_degree_1 (1 : L[X][X]) = 0 := natDegree_one
  rw [h2] at h
  omega

theorem eval_eval_unit_ne_zero (u : (L[X][X])ˣ) (x y : L) : evalEval x y (u : L[X][X]) ≠ 0 := by
  intro h
  have := congrArg (evalEval x y) u.mul_inv
  rw [evalEval_mul, h, zero_mul, evalEval_one] at this
  exact zero_ne_one this

theorem irreducible_degree_sum_pos {f : L[X][X]} (hf : Irreducible f) : 1 ≤ degree_of_var_sub_const_le_one f + bivariate_degree_1 f := by
  by_contra h
  have hX : degree_of_var_sub_const_le_one f = 0 := by omega
  have hY : bivariate_degree_1 f = 0 := by omega
  have h1 : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hY
  have h2 : (f.coeff 0).natDegree = 0 :=
    Nat.le_zero.mp (NumberFieldPolynomials_1.C.coefficient_degree_le_iff.mp (le_of_eq hX) 0)
  have h3 : f.coeff 0 = C ((f.coeff 0).coeff 0) := eq_C_of_natDegree_eq_zero h2
  have hc : (f.coeff 0).coeff 0 ≠ 0 := by
    intro hc
    apply hf.ne_zero
    rw [h1, h3, hc, C_0, C_0]
  apply hf.not_isUnit
  rw [h1, h3]
  exact isUnit_C.mpr (isUnit_C.mpr (Ne.isUnit hc))

theorem card_le_degree_sum_prod (s : Multiset L[X][X]) (hs : ∀ f ∈ s, Irreducible f) :
    s.prod ≠ 0 ∧ Multiset.card s ≤ degree_of_var_sub_const_le_one s.prod + bivariate_degree_1 s.prod := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, by simp⟩
  | cons a s ih =>
    have ha : Irreducible a := hs a (Multiset.mem_cons_self a s)
    obtain ⟨h0, hle⟩ := ih (fun f hf => hs f (Multiset.mem_cons_of_mem hf))
    refine ⟨?_, ?_⟩
    · rw [Multiset.prod_cons]
      exact mul_ne_zero ha.ne_zero h0
    · rw [Multiset.prod_cons, Multiset.card_cons, NumberFieldPolynomials_1.C.first_degree_mul ha.ne_zero h0,
        NumberFieldPolynomials_1.C.bivariate_degree_mul ha.ne_zero h0]
      have := irreducible_degree_sum_pos ha
      omega

theorem bidegree_le_of_dvd {f G : L[X][X]} (hG : G ≠ 0) (h : f ∣ G) :
    degree_of_var_sub_const_le_one f ≤ degree_of_var_sub_const_le_one G ∧ bivariate_degree_1 f ≤ bivariate_degree_1 G := by
  obtain ⟨r, rfl⟩ := h
  have hf : f ≠ 0 := left_ne_zero_of_mul hG
  have hr : r ≠ 0 := right_ne_zero_of_mul hG
  rw [NumberFieldPolynomials_1.C.first_degree_mul hf hr, NumberFieldPolynomials_1.C.bivariate_degree_mul hf hr]
  omega

theorem bivariate_degree_pos_of_many_zeros {m : ℕ} {f : L[X][X]} (hf : f ≠ 0) (hb : degree_of_var_sub_const_le_one f ≤ m)
    (P : Finset (L × L)) (hP : ∀ z ∈ P, z ∈ affine_ratio_polynomial_locus f)
    (hinj : Set.InjOn Prod.fst (↑P : Set (L × L))) (hc : m < P.card) : 1 ≤ bivariate_degree_1 f := by
  classical
  by_contra h
  have hY : bivariate_degree_1 f = 0 := by omega
  have h1 : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hY
  have exists_weighted_homogeneous_monic_relation : (f.coeff 0).natDegree ≤ m := NumberFieldPolynomials_1.C.coefficient_degree_le_iff.mp hb 0
  have hz : f.coeff 0 = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (P.image Prod.fst)
    · intro x hx
      obtain ⟨z, h_loc_3506, rfl⟩ := Finset.mem_image.mp hx
      have := hP z h_loc_3506
      change evalEval z.1 z.2 f = 0 at this
      rw [h1, evalEval_C] at this
      exact this
    · rw [Finset.card_image_of_injOn hinj]
      omega
  apply hf
  rw [h1, hz, C_0]

theorem swap_ne_zero {f : L[X][X]} (hf : f ≠ 0) : Bivariate.swap f ≠ 0 := by
  intro h
  apply hf
  rw [← Bivariate.swap_swap_apply f, h, map_zero]

theorem first_degree_pos_of_many_zeros {m : ℕ} {f : L[X][X]} (hf : f ≠ 0) (hb : bivariate_degree_1 f ≤ m)
    (P : Finset (L × L)) (hP : ∀ z ∈ P, z ∈ affine_ratio_polynomial_locus f)
    (hinj : Set.InjOn Prod.snd (↑P : Set (L × L))) (hc : m < P.card) : 1 ≤ degree_of_var_sub_const_le_one f := by
  classical
  have key := bivariate_degree_pos_of_many_zeros (m := m) (swap_ne_zero hf)
    (by rw [NumberFieldPolynomials_1.C.first_degree_swap]; exact hb) (P.image Prod.swap) ?_ ?_ ?_
  · rwa [NumberFieldPolynomials_1.C.second_degree_swap] at key
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rw [NumberFieldPolynomials_1.C.mem_locus_swap_iff, Prod.swap_swap]
    exact hP w hw
  · intro a ha b hb' hab
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb')
    have : z = w := hinj (Finset.mem_coe.mpr hz) (Finset.mem_coe.mpr hw) hab
    rw [this]
  · rw [Finset.card_image_of_injective _ Prod.swap_injective]
    exact hc

theorem exists_finite_exceptional_specializations_1 (G : L[X][X]) (hG : G ≠ 0) :
    ∃ S : Finset L, S.card ≤ degree_of_var_sub_const_le_one G ∧ ∀ x : L, G.map (evalRingHom x) = 0 → x ∈ S := by
  classical
  have hlc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hG
  refine ⟨G.leadingCoeff.roots.toFinset, ?_, fun x hx => ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (NumberFieldPolynomials_1.C.coefficient_degree_le_iff.mp le_rfl G.natDegree))
  · rw [Multiset.mem_toFinset, mem_roots hlc, IsRoot.def]
    have := congrArg (fun P : L[X] => P.coeff G.natDegree) hx
    simpa [coeff_map] using this

theorem coeff_eval_const_eq_eval_swap_coeff (G : L[X][X]) (y : L) (i : ℕ) :
    (G.eval (C y)).coeff i = ((Bivariate.swap G).coeff i).eval y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, eval_monomial, ← C_pow, coeff_mul_C]
    simp

end C.matrix_factorization_condition

theorem degree_bound_of_mem_box_1 {L : Type} [Field L] {m E : ℕ} {G : L[X][X]} (hG : G ∈ box m m)
    (constantZero_1 vector_submodule_of_matrix h_le_5114 h_le_5021 : L[X]) (h0 : constantZero_1.natDegree ≤ E) (h1 : vector_submodule_of_matrix.natDegree ≤ E)
    (h_loc_23187 : h_le_5114.natDegree ≤ E) (h_loc_21736 : h_le_5021.natDegree ≤ E) :
    ∃ extended_automorphy_subgroup ∈ box (m * E) (m * E), ∀ x y : L, vector_submodule_of_matrix.eval x ≠ 0 → h_le_5021.eval y ≠ 0 →
      evalEval x y extended_automorphy_subgroup = vector_submodule_of_matrix.eval x ^ m * h_le_5021.eval y ^ m *
        evalEval (constantZero_1.eval x / vector_submodule_of_matrix.eval x) (h_le_5114.eval y / h_le_5021.eval y) G :=
  ⟨C.matrix_factorization_condition.subst m constantZero_1 vector_submodule_of_matrix h_le_5114 h_le_5021 G, C.matrix_factorization_condition.subst_eq_homogeneous_substitution h0 h1 h_loc_23187 h_loc_21736 G,
    fun x y hx hy => C.matrix_factorization_condition.eval_subst hG x y hx hy⟩

theorem exists_small_irreducible_factor_set_1 {L : Type} [Field L] {m : ℕ} {EvenAutomorphicFunctionConditions : L[X][X]} (h_loc_2794 : EvenAutomorphicFunctionConditions ≠ 0) (height_bound_scaled_monomial : EvenAutomorphicFunctionConditions ∈ box m m) :
    (∃ F : Finset L[X][X], F.card ≤ 2 * m ∧
      (∀ f ∈ F, Irreducible f ∧ f ∣ EvenAutomorphicFunctionConditions ∧ f ∈ box m m) ∧
      (∀ f ∈ F, ∀ g ∈ F, Associated f g → f = g) ∧
      (∀ g : L[X][X], Irreducible g → g ∣ EvenAutomorphicFunctionConditions → ∃ f ∈ F, Associated g f) ∧
      affine_ratio_polynomial_locus EvenAutomorphicFunctionConditions ⊆ ⋃ f ∈ F, affine_ratio_polynomial_locus f ∧
      (∀ f ∈ F, ∀ P : Finset (L × L), (↑P : Set (L × L)) ⊆ affine_ratio_polynomial_locus f →
        Set.InjOn Prod.fst (↑P : Set (L × L)) → Set.InjOn Prod.snd (↑P : Set (L × L)) →
        m < P.card → IsCurveFunctionField m f)) ∧
    (∃ S : Finset L, S.card ≤ m ∧ ∀ x : L, EvenAutomorphicFunctionConditions.map (evalRingHom x) = 0 → x ∈ S) ∧
    (∃ S : Finset L, S.card ≤ m ∧ ∀ y : L, EvenAutomorphicFunctionConditions.eval (C y) = 0 → y ∈ S) := by
  classical
  set s := UniqueFactorizationMonoid.factors EvenAutomorphicFunctionConditions with hs
  have hirr : ∀ f ∈ s, Irreducible f := UniqueFactorizationMonoid.irreducible_of_factor
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod h_loc_2794
  obtain ⟨hp0, h_le_1129⟩ := C.matrix_factorization_condition.card_le_degree_sum_prod s hirr
  have h_loc_20584 := (C.matrix_factorization_condition.bidegree_unit u)
  have h_loc_10572 : degree_of_var_sub_const_le_one s.prod + bivariate_degree_1 s.prod = degree_of_var_sub_const_le_one EvenAutomorphicFunctionConditions + bivariate_degree_1 EvenAutomorphicFunctionConditions := by
    rw [← hu, NumberFieldPolynomials_1.C.first_degree_mul hp0 u.ne_zero, NumberFieldPolynomials_1.C.bivariate_degree_mul hp0 u.ne_zero, h_loc_20584.1, h_loc_20584.2]
    omega
  let F : Finset L[X][X] := s.toFinset.image (fun q => Quot.out (Associates.mk q))
  have h_loc_322 : ∀ f ∈ F, ∃ q ∈ s, f = Quot.out (Associates.mk q) := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨q, Multiset.mem_toFinset.mp hq, rfl⟩
  have h_mem_800 : ∀ q ∈ s, Quot.out (Associates.mk q) ∈ F := by
    intro q hq
    exact Finset.mem_image.mpr ⟨q, Multiset.mem_toFinset.mpr hq, rfl⟩
  have h_loc_758 : ∀ f ∈ F, Irreducible f ∧ f ∣ EvenAutomorphicFunctionConditions ∧ f ∈ box m m := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := h_loc_322 f hf
    have h_loc_24711 := Associates.mk_quot_out q
    have hI : Irreducible (Quot.out (Associates.mk q)) := h_loc_24711.irreducible_iff.mpr (hirr q hq)
    have hD : Quot.out (Associates.mk q) ∣ EvenAutomorphicFunctionConditions :=
      (h_loc_24711.dvd_iff_dvd_left).mpr (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
    have exists_weighted_homogeneous_monic_relation := C.matrix_factorization_condition.bidegree_le_of_dvd h_loc_2794 hD
    exact ⟨hI, hD, exists_weighted_homogeneous_monic_relation.1.trans height_bound_scaled_monomial.1, exists_weighted_homogeneous_monic_relation.2.trans height_bound_scaled_monomial.2⟩
  refine ⟨⟨F, ?_, h_loc_758, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · calc F.card ≤ s.toFinset.card := Finset.card_image_le
      _ ≤ Multiset.card s := Multiset.toFinset_card_le _
      _ ≤ 2 * m := by
        have := height_bound_scaled_monomial.1
        have := height_bound_scaled_monomial.2
        omega
  · intro f hf g hg hfg
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.mp hg
    have h : Associates.mk q = Associates.mk q' := Associates.mk_eq_mk_iff_associated.mpr
      (((Associates.mk_quot_out q).symm.trans hfg).trans (Associates.mk_quot_out q'))
    simp only [h]
  · intro g hg hdvd
    obtain ⟨q, hq, hgq⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd h_loc_2794 hg hdvd
    exact ⟨Quot.out (Associates.mk q), h_mem_800 q hq, hgq.trans (Associates.mk_quot_out q).symm⟩
  · intro z hz
    change evalEval z.1 z.2 EvenAutomorphicFunctionConditions = 0 at hz
    rw [← hu, evalEval_mul, mul_eq_zero] at hz
    rcases hz with hz | hz
    · rw [evalEval_multiset_prod, Multiset.prod_eq_zero_iff] at hz
      obtain ⟨q, hq, tan_101⟩ := Multiset.mem_map.mp hz
      refine Set.mem_iUnion₂.mpr ⟨Quot.out (Associates.mk q), h_mem_800 q hq, ?_⟩
      obtain ⟨v, wed_100⟩ := (Associates.mk_quot_out q).symm
      change evalEval z.1 z.2 (Quot.out (Associates.mk q)) = 0
      rw [← wed_100, evalEval_mul, tan_101, zero_mul]
    · exact absurd hz (C.matrix_factorization_condition.eval_eval_unit_ne_zero u z.1 z.2)
  · intro f hf P hP h1 h2 hc
    obtain ⟨hI, -, hb⟩ := h_loc_758 f hf
    have hP' : ∀ z ∈ P, z ∈ affine_ratio_polynomial_locus f := fun z hz => hP (Finset.mem_coe.mpr hz)
    exact ⟨hI, C.matrix_factorization_condition.first_degree_pos_of_many_zeros hI.ne_zero hb.2 P hP' h2 hc, hb.1,
      C.matrix_factorization_condition.bivariate_degree_pos_of_many_zeros hI.ne_zero hb.1 P hP' h1 hc, hb.2⟩
  · obtain ⟨S, hS, h_le_2334⟩ := C.matrix_factorization_condition.exists_finite_exceptional_specializations_1 EvenAutomorphicFunctionConditions h_loc_2794
    exact ⟨S, hS.trans height_bound_scaled_monomial.1, h_le_2334⟩
  · obtain ⟨S, hS, h_le_2334⟩ := C.matrix_factorization_condition.exists_finite_exceptional_specializations_1 (Bivariate.swap EvenAutomorphicFunctionConditions) (C.matrix_factorization_condition.swap_ne_zero h_loc_2794)
    refine ⟨S, hS.trans (by rw [NumberFieldPolynomials_1.C.first_degree_swap]; exact height_bound_scaled_monomial.2), fun y hy => h_le_2334 y ?_⟩
    ext i
    rw [coeff_map, coe_evalRingHom, ← C.matrix_factorization_condition.coeff_eval_const_eq_eval_swap_coeff, hy]

end NumberFieldPolynomials_1
