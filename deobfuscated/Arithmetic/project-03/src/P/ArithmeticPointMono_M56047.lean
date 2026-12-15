module
public import P.CoefficientBoundCondition_M43270

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1
open w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 Polynomial IntermediateField Module

namespace IntegralFieldTowers

theorem cardinality_bound_succ (k b : ℕ) : cardinality_bound_1 (k + 1) b = 2 ^ cardinality_bound_1 k b := by
  rw [cardinality_bound_1, cardinality_bound_1, Function.iterate_succ_apply']

theorem cardinality_bound_zero (b : ℕ) : cardinality_bound_1 0 b = b + 1 := rfl

theorem cardinality_bound_monotone (k : ℕ) : Monotone (cardinality_bound_1 k) := fun a c h =>
  (Monotone.iterate (fun x y hxy => Nat.pow_le_pow_right (by norm_num) hxy) k) (Nat.succ_le_succ h)

theorem square_le_cardinality_bound (b : ℕ) : 4 * (b + 1) ^ 2 ≤ cardinality_bound_1 2 b := by
  have h1 : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  have h2 : 2 * (b + 1) ≤ 2 ^ (b + 1) := by rw [pow_succ]; omega
  have h3 : 2 ^ (2 * (b + 1)) ≤ cardinality_bound_1 2 b := by
    rw [cardinality_bound_succ, cardinality_bound_succ, cardinality_bound_zero]; exact Nat.pow_le_pow_right (by norm_num) h2
  have h4 : 2 ^ (2 * (b + 1)) = 4 * (2 ^ b) ^ 2 := by ring
  rw [h4] at h3
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)).trans h3

theorem pow_le_fourth_cardinality_bound (b : ℕ) : b ^ ((2 * b + 1) * (b + 1)) ≤ cardinality_bound_1 4 b := by
  set e := (2 * b + 1) * (b + 1)
  have h0 : b + e ≤ cardinality_bound_1 2 b := le_trans (by simp only [e]; nlinarith) (square_le_cardinality_bound b)
  have h1 : b * e ≤ cardinality_bound_1 3 b := by
    rw [cardinality_bound_succ]
    calc b * e ≤ 2 ^ b * 2 ^ e := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
      _ = 2 ^ (b + e) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h0
  rw [cardinality_bound_succ]
  calc b ^ e ≤ (2 ^ b) ^ e := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (b * e) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h1

theorem le_cardinality_bound_pred {x b : ℕ} (h : x ≤ cardinality_bound_1 4 b) : x ≤ cardinality_bound_1 5 b - 1 := by
  have : cardinality_bound_1 4 b < cardinality_bound_1 5 b := by rw [cardinality_bound_succ]; exact Nat.lt_two_pow_self
  omega

theorem finite_height_bound_eq_iterated_bound (b : ℕ) : cardinality_bound_at_three (cardinality_bound_1 5 b - 1) = finite_height_bound b := by
  have : 0 < cardinality_bound_1 5 b := by rw [cardinality_bound_succ]; positivity
  rw [cardinality_bound_at_three, finite_height_bound, show cardinality_bound_1 3 (cardinality_bound_1 5 b - 1) = (fun x => 2 ^ x)^[3] (cardinality_bound_1 5 b) by
    rw [cardinality_bound_1, Nat.sub_add_cancel this], cardinality_bound_1, cardinality_bound_1, ← Function.iterate_add_apply]

theorem finrank_adjoin_le_prod_degrees {K L : Type*} [Field K] [Field L] [Algebra K L] (s : Finset L)
    (hs : ∀ x ∈ s, IsIntegral K x) :
    finrank K (adjoin K (s : Set L)) ≤ ∏ x ∈ s, (minpoly K x).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, adjoin_empty, IntermediateField.finrank_bot]; simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, adjoin_union, Finset.prod_insert ha]
    refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (adjoin.finrank (hs a (by simp))).le ?_)
    exact ih fun x hx => hs x (by simp [hx])

theorem algebraic_size_bound {K L : Type*} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L)
    [FiniteDimensional K E] {x : L} {p : E[X]} (hp : p ≠ 0) (hx : aeval x p = 0) :
    (minpoly K x).natDegree ≤ finrank K E * p.natDegree := by
  by_cases hxK : IsIntegral K x
  swap
  · simp [minpoly.eq_zero hxK]
  have hxE : IsIntegral E x := IsAlgebraic.isIntegral ⟨p, hp, hx⟩
  have : FiniteDimensional E E⟮x⟯ := adjoin.finiteDimensional hxE
  have : FiniteDimensional K E⟮x⟯ := FiniteDimensional.trans K E E⟮x⟯
  have : FiniteDimensional K (E⟮x⟯.restrictScalars K) := ‹FiniteDimensional K E⟮x⟯›
  have : Module.Free E E⟮x⟯ := Module.Free.of_divisionRing _ _
  have hle : K⟮x⟯ ≤ E⟮x⟯.restrictScalars K := adjoin_simple_le_iff.2 (mem_adjoin_simple_self E x)
  rw [← adjoin.finrank hxK]
  calc finrank K K⟮x⟯ ≤ finrank K (E⟮x⟯.restrictScalars K) := finrank_le_of_le_right hle
    _ = finrank K E * finrank E E⟮x⟯ := (Module.finrank_mul_finrank K E E⟮x⟯).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      rw [adjoin.finrank hxE]; exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E x hp hx))

theorem charpoly_lmul_map_eq_prod {F : Type} [Field F] [NumberField F] (x₀ : F) {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) :
    (Algebra.lmul ℚ F x₀).charpoly.map (algebraMap ℚ ℂ) = ∏ i, (X - C (σ i x₀)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun q : ℚ => (q : ℂ)) Rat.cast_injective
  intro q
  have hq : (q : ℂ) = algebraMap ℚ ℂ q := by simp
  have hl : algebraMap ℚ (Module.End ℚ F) q - Algebra.lmul ℚ F x₀ = Algebra.lmul ℚ F (algebraMap ℚ F q - x₀) := by
    rw [map_sub, AlgHom.commutes]
  show eval _ _ = eval _ _
  rw [eval_map, hq, eval₂_at_apply, LinearMap.eval_charpoly, hl, ← Algebra.norm_apply,
    Algebra.norm_eq_prod_embeddings ℚ ℂ, ← Equiv.prod_comp σ, eval_prod]
  simp

theorem le_cardinality_bound (k x : ℕ) : x ≤ cardinality_bound_1 k x := by
  induction k with
  | zero => rw [cardinality_bound_zero]; omega
  | succ k ih => rw [cardinality_bound_succ]; exact ih.trans Nat.lt_two_pow_self.le

theorem coeff_monic_sum {R : Type*} [Semiring R] (d : ℕ) (c : ℕ → R) (k : ℕ) :
    (X ^ d + ∑ l ∈ Finset.range d, C (c l) * X ^ l).coeff k = (if k = d then 1 else 0) + (if k < d then c k else 0) := by
  simp [coeff_X_pow]

theorem monic_pow_add_sum_lower_terms {R : Type*} [CommRing R] [Nontrivial R] (d : ℕ) (c : ℕ → R) :
    (X ^ d + ∑ l ∈ Finset.range d, C (c l) * X ^ l).Monic := by
  apply monic_X_pow_add
  rw [← Fin.sum_univ_eq_sum_range (fun l => C (c l) * X ^ l)]
  exact degree_sum_fin_lt _

theorem prod_scaled_roots_expansion {K : Type*} [Field K] [Infinite K] {d : ℕ} {g : K} (hg : g ≠ 0) (z : Fin d → K) (a : ℕ → K)
    (h : ∏ i, (X - C (z i)) = X ^ d + ∑ l ∈ Finset.range d, C (a l) * X ^ l) :
    ∏ i, (X - C (g * z i)) = X ^ d + ∑ l ∈ Finset.range d, C (g ^ (d - l) * a l) * X ^ l := by
  apply Polynomial.funext
  intro u
  have hu := congrArg (eval (u / g)) h
  simp only [eval_prod, eval_sub, eval_X, eval_C, eval_add, eval_pow, eval_finsetSum, eval_mul] at hu ⊢
  have e1 : ∏ i, (u - g * z i) = g ^ d * ∏ i, (u / g - z i) := by
    rw [show g ^ d = ∏ _i : Fin d, g by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    field_simp
  rw [e1, hu, mul_add, Finset.mul_sum, ← mul_pow, mul_div_cancel₀ _ hg]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  rw [show g ^ d = g ^ (d - l) * g ^ l by rw [← pow_add, Nat.sub_add_cancel hl.le], div_pow]
  field_simp

section House
variable {X : ℕ} (h_loc_23420 : arithmetic_point_stability) (hX : 2 ≤ X)
include h_loc_23420 hX

theorem arithmetic_point_mono {s a b : ℕ} {y : integral_coordinate_family_1 s} (h : arithmetic_point_condition X a y) (hab : a ≤ b) : arithmetic_point_condition X b y :=
  (h_loc_23420 s X a b y 0 hX).1 h hab

theorem arithmetic_point_add {s a b : ℕ} {y y' : integral_coordinate_family_1 s} (h : arithmetic_point_condition X a y) (h' : arithmetic_point_condition X b y') :
    arithmetic_point_condition X (max a b + 1) (y + y') :=
  (h_loc_23420 s X a b y y' hX).2.2.1 h h'

theorem arithmetic_point_mul {s a b : ℕ} {y y' : integral_coordinate_family_1 s} (h : arithmetic_point_condition X a y) (h' : arithmetic_point_condition X b y') : arithmetic_point_condition X (a + b) (y * y') :=
  (h_loc_23420 s X a b y y' hX).2.2.2.1 h h'

theorem arithmetic_point_of_nat_abs_le {s b : ℕ} (n : ℤ) (hn : n.natAbs ≤ X ^ b) : arithmetic_point_condition X b (n : integral_coordinate_family_1 s) := by
  have hS : projective_point_field_condition X b (MvPolynomial.C n : integral_parameter_space s) := by
    classical
    refine ⟨(MvPolynomial.totalDegree_C n).le.trans (Nat.zero_le _), ?_⟩
    by_cases h0 : n = 0
    · simp [coefficient_height, h0]
    · rw [coefficient_height, MvPolynomial.support_C]
      simp only [h0, ↓reduceIte, Finset.sum_singleton, MvPolynomial.coeff_C]
      exact hn
  simpa using (h_loc_23420 s X 0 b 0 0 hX).2.2.2.2.1 _ hS

theorem integral_coordinate_variable_identity {s : ℕ} (j : Fin s) : arithmetic_point_condition X 1 (restrict_derivation_to_int (MvPolynomial.X j) : integral_coordinate_family_1 s) := by
  have hS : projective_point_field_condition X 1 (MvPolynomial.X j : integral_parameter_space s) := by
    refine ⟨by simp, ?_⟩
    simp [coefficient_height, MvPolynomial.support_X]
    omega
  exact (h_loc_23420 s X 0 1 0 0 hX).2.2.2.2.1 _ hS

theorem integral_coordinate_power_sum_bound {s a : ℕ} {ι : Type*} (u : Finset ι) (f : ι → integral_coordinate_family_1 s) (h : ∀ k ∈ u, arithmetic_point_condition X a (f k)) :
    arithmetic_point_condition X (a + u.card) (∑ k ∈ u, f k) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using arithmetic_point_of_nat_abs_le h_loc_23420 hX (s := s) (b := a) 0 (by simp)
  | insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine arithmetic_point_mono h_loc_23420 hX (arithmetic_point_add h_loc_23420 hX (h i (by simp)) (ih fun k hk => h k (by simp [hk]))) ?_
    omega

end House

theorem exists_root_lift (h_loc_8440 : integral_subfield_condition_2) {s : ℕ} (q : Polynomial (integral_coordinate_family_1 s)) (χ : integral_coordinate_family_1 s →+* ℂ) {c : ℂ}
    (hq : q.Monic) (hc : (q.map χ).IsRoot c) : ∃ y, q.IsRoot y ∧ χ y = c := by
  set l := ((q.map χ).roots).toList
  have hsplit : q.map χ = ∏ k : Fin l.length, (X - C l[k.1]) := by
    rw [Fin.prod_univ_fun_getElem l (fun z => X - C z), ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.map χ) IsAlgClosed.card_roots_eq_natDegree).symm
  obtain ⟨y, hy, hyc⟩ := h_loc_8440 s l.length q χ (fun k => l[k.1]) hq hsplit
  have hmem : c ∈ l := by
    rw [Multiset.mem_toList, mem_roots (hq.map χ).ne_zero]; exact hc
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 hmem
  refine ⟨y k, ?_, by rw [hyc]; exact hk⟩
  rw [hy, IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

theorem cardinality_bound_le_add (k j b : ℕ) : cardinality_bound_1 k b ≤ cardinality_bound_1 (k + j) b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (by rw [← add_assoc, cardinality_bound_succ]; exact Nat.lt_two_pow_self.le)

theorem int_cast_ne_zero_in_index_ring {s : ℕ} {n : ℤ} (hn : n ≠ 0) : (n : integral_index_type s) ≠ 0 := by
  have h : (n : integral_index_type s) = algebraMap (extension_index_2 s) (integral_index_type s) (algebraMap (integral_parameter_space s) (extension_index_2 s) (MvPolynomial.C n)) := by
    simp
  rw [h]
  refine (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective (integral_parameter_space s) (extension_index_2 s))).2 ?_)
  exact (map_ne_zero_iff _ (MvPolynomial.C_injective (Fin s) ℤ)).2 hn

theorem square_bounds_of_norm_ge_one (b : ℕ) : b + 2 ≤ 4 * (b + 1) ^ 2 ∧ b * b + 3 * b + 3 ≤ 4 * (b + 1) ^ 2 :=
  ⟨by nlinarith, by nlinarith⟩

end IntegralFieldTowers

open IntegralFieldTowers

theorem cardinality_estimate : series_bound_condition := by
  intro h_le_822 h_loc_23420 h_mem_2352 h_loc_8440 h_le_7967 G _ hlo_167 N b s r d F _ _ x₀ S σ hfin hsr hd hX hdb
  classical
  have hb : 1 ≤ b := by omega
  set g₀ : ℤ := S.scale with hg₀
  have hg0 : g₀ ≠ 0 := S.scale_ne_zero_and_abs_le.1
  set w : Fin s ⊕ Fin r → ℚ := fun k => ∑ l, (S.left k l : ℚ) * projective_coefficient_polynomial d x₀ l with hw
  obtain ⟨χ, hχ⟩ := h_le_822 s (fun j => (S.exists_embedding_tensor_retraction j : ℂ))
  have h_loc_10935 : χ.comp restrict_derivation_to_int = (algebraMap ℚ ℂ).comp (MvPolynomial.aeval S.exists_embedding_tensor_retraction).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · intro j; simp [hχ]
  have hlift : ∀ i : Fin r, ∃ y : integral_coordinate_family_1 s, ((S.eqn i).map restrict_derivation_to_int).IsRoot y ∧
      χ y = algebraMap ℚ ℂ (g₀ * w (.inr i)) := by
    intro i
    refine exists_root_lift h_loc_8440 _ χ ((S.equation_spec i).1.map _) ?_
    have h0 := congrArg (algebraMap ℚ ℂ) (S.equation_spec i).2.2
    rw [map_zero, hom_eval₂] at h0
    rw [Polynomial.map_map, h_loc_10935, IsRoot, eval_map]
    exact h0
  choose t' h_arg_14220 h_arg_5519 using hlift
  have h_loc_24383 : ∀ i, arithmetic_point_condition N (b + 1) (t' i) := fun i =>
    h_mem_2352 N b s _ _ hX ((S.equation_spec i).1.map _)
      (fun k => by rw [coeff_map]; exact (h_loc_23420 s N 0 b 0 0 hX).2.2.2.2.1 _ ((S.equation_spec i).2.1.2 k)) (h_arg_14220 i)
  set v : Fin s ⊕ Fin r → integral_coordinate_family_1 s := Sum.elim (fun j => (g₀ : integral_coordinate_family_1 s) * restrict_derivation_to_int (MvPolynomial.X j)) t' with wed_100
  have h_loc_2353 : ∀ k, χ (v k) = algebraMap ℚ ℂ (g₀ * w k) := by
    rintro (j | i)
    · simp [wed_100, hχ, hw, RationalShadowApproximation.exists_embedding_tensor_retraction]
    · exact h_arg_5519 i
  have h_loc_8153 : ∀ k, arithmetic_point_condition N (b + 1) (v k) := by
    rintro (j | i)
    · simpa [wed_100] using arithmetic_point_mul h_loc_23420 hX (arithmetic_point_of_nat_abs_le h_loc_23420 hX (s := s) (b := b) g₀ S.scale_ne_zero_and_abs_le.2) (integral_coordinate_variable_identity h_loc_23420 hX j)
    · exact h_loc_24383 i
  set A : Fin d → integral_coordinate_family_1 s := fun l => ∑ k, (S.right l k : integral_coordinate_family_1 s) * v k with hA
  have h_loc_11071 : ∀ l, χ (A l) = algebraMap ℚ ℂ (g₀ * projective_coefficient_polynomial d x₀ l) := by
    intro l
    have h_loc_15577 : ∀ m, ∑ k, (S.right l k : ℚ) * S.left k m = if l = m then 1 else 0 := by
      intro m
      have h := congrFun (congrFun S.inv.2.1 l) m
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact_mod_cast h
    have key : ∑ k, (S.right l k : ℚ) * (g₀ * w k) = g₀ * projective_coefficient_polynomial d x₀ l := by
      calc ∑ k, (S.right l k : ℚ) * (g₀ * w k) = ∑ k, ∑ m, (g₀ : ℚ) * ((S.right l k : ℚ) * S.left k m) * projective_coefficient_polynomial d x₀ m := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [hw, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            ring
        _ = ∑ m, (g₀ : ℚ) * (∑ k, (S.right l k : ℚ) * S.left k m) * projective_coefficient_polynomial d x₀ m := by
            rw [Finset.sum_comm]; simp only [Finset.mul_sum, Finset.sum_mul]
        _ = g₀ * projective_coefficient_polynomial d x₀ l := by simp [h_loc_15577]
    rw [← key]
    simp [hA, h_loc_2353]
  have h_loc_17095 : ∀ l, arithmetic_point_condition N (3 * b + 1) (A l) := by
    intro l
    have h := integral_coordinate_power_sum_bound h_loc_23420 hX (a := b + (b + 1)) Finset.univ (fun k => (S.right l k : integral_coordinate_family_1 s) * v k) fun k _ =>
      arithmetic_point_mul h_loc_23420 hX (arithmetic_point_of_nat_abs_le h_loc_23420 hX (s := s) (b := b) _ (S.inv.2.2.2 l k)) (h_loc_8153 k)
    refine arithmetic_point_mono h_loc_23420 hX h ?_
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  set cN : ℕ → integral_coordinate_family_1 s := fun l => if h : l < d then (g₀ : integral_coordinate_family_1 s) ^ (d - 1 - l) * A ⟨l, h⟩ else 0 with hle_103
  set q : Polynomial (integral_coordinate_family_1 s) := X ^ d + ∑ l ∈ Finset.range d, C (cN l) * X ^ l with h_arg_8980
  have hq : q.Monic := monic_pow_add_sum_lower_terms d cN
  have h_loc_8658 : ∀ l, arithmetic_point_condition N (b * b + 3 * b + 1) (cN l) := by
    intro l
    by_cases hl : l < d
    · have ten_101 : arithmetic_point_condition N (b * b) (((g₀ ^ (d - 1 - l) : ℤ)) : integral_coordinate_family_1 s) := by
        refine arithmetic_point_of_nat_abs_le h_loc_23420 hX _ ?_
        rw [Int.natAbs_pow, pow_mul]
        exact (Nat.pow_le_pow_left S.scale_ne_zero_and_abs_le.2 _).trans
          (Nat.pow_le_pow_right (by positivity) (by omega))
      have h := arithmetic_point_mul h_loc_23420 hX ten_101 (h_loc_17095 ⟨l, hl⟩)
      simp only [hle_103, hl, ↓reduceDIte]
      push_cast at h
      exact arithmetic_point_mono h_loc_23420 hX h (by omega)
    · simp only [hle_103, hl, ↓reduceDIte]
      simpa using arithmetic_point_of_nat_abs_le h_loc_23420 hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
  have h_loc_3663 : ∀ k, arithmetic_point_condition N (b * b + 3 * b + 2) (q.coeff k) := by
    intro k
    rw [h_arg_8980, coeff_monic_sum]
    have h1 : arithmetic_point_condition N (b * b + 3 * b + 1) (if k = d then (1 : integral_coordinate_family_1 s) else 0) := by
      split_ifs
      · simpa using arithmetic_point_of_nat_abs_le h_loc_23420 hX (s := s) (b := b * b + 3 * b + 1) 1 (by simp; exact Nat.one_le_pow _ _ (by omega))
      · simpa using arithmetic_point_of_nat_abs_le h_loc_23420 hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
    have h2 : arithmetic_point_condition N (b * b + 3 * b + 1) (if k < d then cN k else 0) := by
      split_ifs
      · exact h_loc_8658 k
      · simpa using arithmetic_point_of_nat_abs_le h_loc_23420 hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
    simpa using arithmetic_point_add h_loc_23420 hX h1 h2
  set P := (Algebra.lmul ℚ F x₀).charpoly with h_arg_7160
  have hPdeg : (P.map (algebraMap ℚ ℂ)).natDegree = d := by
    rw [(LinearMap.charpoly_monic _).natDegree_map, LinearMap.charpoly_natDegree, hfin]
  have h_loc_1950 : ∏ i, (X - C (σ i x₀)) = X ^ d + ∑ l ∈ Finset.range d, C (algebraMap ℚ ℂ (P.coeff l)) * X ^ l := by
    rw [← charpoly_lmul_map_eq_prod x₀ σ]
    conv_lhs => rw [((LinearMap.charpoly_monic _).map (algebraMap ℚ ℂ)).as_sum, hPdeg]
    simp only [coeff_map]
    rfl
  have h_loc_20922 : q.map χ = ∏ i, (X - C ((g₀ : ℂ) * σ i x₀)) := by
    rw [prod_scaled_roots_expansion (Int.cast_ne_zero.2 hg0) _ _ h_loc_1950, h_arg_8980]
    simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum, Polynomial.map_mul, map_C]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    congr 2
    simp only [hle_103, hl, ↓reduceDIte, map_mul, map_pow, map_intCast, h_loc_11071]
    rw [show d - l = d - 1 - l + 1 by omega, pow_succ]
    simp only [projective_coefficient_polynomial, h_arg_7160]
    ring
  obtain ⟨y, h_loc_14388, h_arg_682⟩ := h_loc_8440 s d q χ (fun i => (g₀ : ℂ) * σ i x₀) hq h_loc_20922
  have h_loc_9631 : ∀ i, q.IsRoot (y i) := fun i => by
    rw [h_loc_14388, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h_loc_12540 : ∀ i, arithmetic_point_condition N (b * b + 3 * b + 3) (y i) := fun i => h_mem_2352 N _ s q (y i) hX hq h_loc_3663 (h_loc_9631 i)
  have hfac : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  have hprim := Complex.isPrimitiveRoot_exp d.factorial hfac
  obtain ⟨ζ, h_arg_8391, h_loc_2443⟩ := exists_root_lift h_loc_8440 (X ^ d.factorial - C (1 : integral_coordinate_family_1 s)) χ (monic_X_pow_sub_C _ hfac)
    (c := Complex.exp (2 * Real.pi * Complex.I / d.factorial)) (by simp [hprim.pow_eq_one])
  have h_loc_13413 : ζ ^ d.factorial = 1 := by
    simpa [sub_eq_zero] using h_arg_8391
  have h_loc_1287 : arithmetic_point_condition N 2 ζ := by
    refine h_mem_2352 N 1 s _ ζ hX (monic_X_pow_sub_C _ hfac) (fun k => ?_) h_arg_8391
    rw [coeff_sub, sub_eq_add_neg]
    have h0 : ∀ p : Prop, [Decidable p] → arithmetic_point_condition N 0 (if p then (1 : integral_coordinate_family_1 s) else 0) := by
      intro p _
      split_ifs
      · simpa using arithmetic_point_of_nat_abs_le h_loc_23420 hX (s := s) (b := 0) 1 (by simp)
      · simpa using arithmetic_point_of_nat_abs_le h_loc_23420 hX (s := s) (b := 0) 0 (by simp)
    have h1 := arithmetic_point_add h_loc_23420 hX (h0 (k = d.factorial)) ((h_loc_23420 s N 0 0 _ 0 hX).2.1 (h0 (k = 0)))
    rw [coeff_X_pow, coeff_C]
    simpa [eq_comm] using h1
  set K := extension_index_2 s
  have hint : ∀ z : integral_coordinate_family_1 s, IsIntegral K (z : integral_index_type s) := fun z => z.2.tower_top
  set E := adjoin K ((Finset.univ.image fun i => (t' i : integral_index_type s) : Finset _) : Set (integral_index_type s)) with hE
  have hEfin : FiniteDimensional K E := finiteDimensional_adjoin fun x hx => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact hint _
  have h_loc_4967 : ∀ i, (minpoly K (t' i : integral_index_type s)).natDegree ≤ b := by
    intro i
    have hm := (S.equation_spec i).1.map (algebraMap (integral_parameter_space s) K)
    refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K _ hm.ne_zero ?_)).trans
      (natDegree_map_le.trans (S.equation_spec i).2.1.1)
    have h := h_arg_14220 i
    rw [IsRoot, eval_map_algebraMap] at h
    rw [aeval_map_algebraMap, show (t' i : integral_index_type s) = (integral_coordinate_family_1 s).val (t' i) from rfl, aeval_algHom_apply, h, map_zero]
  have h_le_6634 : finrank K E ≤ b ^ b := by
    refine (finrank_adjoin_le_prod_degrees _ fun x hx => ?_).trans ((Finset.prod_le_pow_card _ _ _ fun x hx => ?_).trans
      (Nat.pow_le_pow_right hb (Finset.card_image_le.trans (by simp; omega))))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hint _
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact h_loc_4967 i
  set R : Subring (integral_coordinate_family_1 s) := E.toSubalgebra.toSubring.comap (integral_coordinate_family_1 s).val.toRingHom
  have h_mem_2323 : ∀ k, v k ∈ R := by
    rintro (j | i)
    · refine R.mul_mem (intCast_mem R _) ?_
      show ((restrict_derivation_to_int (MvPolynomial.X j) : integral_coordinate_family_1 s) : integral_index_type s) ∈ E
      rw [show ((restrict_derivation_to_int (MvPolynomial.X j) : integral_coordinate_family_1 s) : integral_index_type s) =
        algebraMap K (integral_index_type s) (algebraMap (integral_parameter_space s) K (MvPolynomial.X j)) from
        (IsScalarTower.algebraMap_apply (integral_parameter_space s) K (integral_index_type s) _)]
      exact E.algebraMap_mem _
    · show (t' i : integral_index_type s) ∈ E
      exact subset_adjoin K _ (by simp)
  have h_mem_1276 : ∀ l, cN l ∈ R := by
    intro l
    by_cases hl : l < d
    · simp only [hle_103, hl, ↓reduceDIte, hA]
      exact R.mul_mem (R.pow_mem (intCast_mem R _) _) (R.sum_mem fun k _ => R.mul_mem (intCast_mem R _) (h_mem_2323 k))
    · simp only [hle_103, hl, ↓reduceDIte]
      exact R.zero_mem
  have h_loc_1986 : ∀ i, (minpoly K (y i : integral_index_type s)).natDegree ≤ b ^ b * b := by
    intro i
    have hlifts : q.map (algebraMap (integral_coordinate_family_1 s) (integral_index_type s)) ∈ lifts (algebraMap E (integral_index_type s)) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      rw [coeff_map, h_arg_8980, coeff_monic_sum]
      have hmem : (if n = d then (1 : integral_coordinate_family_1 s) else 0) + (if n < d then cN n else 0) ∈ R := by
        refine R.add_mem ?_ ?_ <;> split_ifs
        exacts [R.one_mem, R.zero_mem, h_mem_1276 n, R.zero_mem]
      exact ⟨⟨_, hmem⟩, rfl⟩
    obtain ⟨p, h_loc_4767, hpdeg, h_arg_7476⟩ := lifts_and_natDegree_eq_and_monic hlifts (hq.map _)
    have h_loc_14663 : q.natDegree = d := by
      rw [h_loc_14388, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
    have hpe : aeval (y i : integral_index_type s) p = 0 := by
      rw [aeval_def, ← eval_map, h_loc_4767, eval_map,
        show (y i : integral_index_type s) = algebraMap (integral_coordinate_family_1 s) (integral_index_type s) (y i) from rfl, eval₂_at_apply, (h_loc_9631 i).eq_zero,
        map_zero]
    refine (algebraic_size_bound E h_arg_7476.ne_zero hpe).trans ?_
    rw [hpdeg, (hq.natDegree_map _), h_loc_14663]
    exact Nat.mul_le_mul h_le_6634 hdb
  have h_loc_9863 : (minpoly K (ζ : integral_index_type s)).natDegree ≤ b ^ b := by
    have hm : (X ^ d.factorial - C (1 : K)).Monic := monic_X_pow_sub_C _ hfac
    refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K _ hm.ne_zero ?_)).trans ?_
    · have h : ((ζ : integral_index_type s)) ^ d.factorial = 1 := by
        rw [← SubmonoidClass.coe_pow, h_loc_13413]; rfl
      simp [h]
    · rw [natDegree_X_pow_sub_C]
      exact d.factorial_le_pow.trans ((Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb))
  set exists_uniform_exponent_for_matrix_coefficients : Fin (d + 1) → integral_coordinate_family_1 s := Fin.snoc (α := fun _ => integral_coordinate_family_1 s) y ζ with h_loc_6259
  have h_loc_16999 : ∀ k, (minpoly K (exists_uniform_exponent_for_matrix_coefficients k : integral_index_type s)).natDegree ≤ b ^ b * b * b ^ b := by
    intro k
    induction k using Fin.lastCases with
    | last => simp only [h_loc_6259, Fin.snoc_last]; exact h_loc_9863.trans (Nat.le_mul_of_pos_left _ (by positivity))
    | cast i => simp only [h_loc_6259, Fin.snoc_castSucc]; exact (h_loc_1986 i).trans (Nat.le_mul_of_pos_right _ (by positivity))
  set b' := cardinality_bound_1 5 b - 1 with hb'
  have submodule_criterion_eq : cardinality_bound_1 2 b ≤ cardinality_bound_1 4 b := cardinality_bound_le_add 2 2 b
  have hsq : 4 * (b + 1) ^ 2 ≤ b' := le_cardinality_bound_pred ((square_le_cardinality_bound b).trans submodule_criterion_eq)
  obtain ⟨h_le_7972, h_le_7863⟩ := square_bounds_of_norm_ge_one b
  have hrank : finrank K (adjoin K (Set.range fun k => (exists_uniform_exponent_for_matrix_coefficients k : integral_index_type s))) ≤ b' := by
    have hT : Set.range (fun k => (exists_uniform_exponent_for_matrix_coefficients k : integral_index_type s)) = ↑(Finset.univ.image fun k => (exists_uniform_exponent_for_matrix_coefficients k : integral_index_type s)) := by simp
    rw [hT]
    refine (finrank_adjoin_le_prod_degrees _ fun x hx => ?_).trans
      ((Finset.prod_le_pow_card _ _ (b ^ b * b * b ^ b) fun x hx => ?_).trans ?_)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hint _
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact h_loc_16999 i
    · calc (b ^ b * b * b ^ b) ^ (Finset.univ.image fun k => (exists_uniform_exponent_for_matrix_coefficients k : integral_index_type s)).card ≤ (b ^ b * b * b ^ b) ^ (d + 1) :=
            pow_le_pow_right₀ (Nat.one_le_iff_ne_zero.2 (by positivity)) (Finset.card_image_le.trans (by simp))
        _ ≤ b' := ?_
      refine le_cardinality_bound_pred (le_trans ?_ (pow_le_fourth_cardinality_bound b))
      rw [show b ^ b * b * b ^ b = b ^ (2 * b + 1) by ring, ← pow_mul]
      exact Nat.pow_le_pow_right hb (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨Θ, h_arg_8716, h_arg_10982, h_arg_7603⟩ := h_le_7967 cardinality_bound_at_three (cardinality_bound_monotone 3) (fun _ => le_rfl) N b' s (d + 1) exists_uniform_exponent_for_matrix_coefficients hX
    (by omega) (fun k => by
      induction k using Fin.lastCases with
      | last => simp only [h_loc_6259, Fin.snoc_last]; exact arithmetic_point_mono h_loc_23420 hX h_loc_1287 (by omega)
      | cast i => simp only [h_loc_6259, Fin.snoc_castSucc]; exact arithmetic_point_mono h_loc_23420 hX (h_loc_12540 i) (by omega)) hrank
  rw [finite_height_bound_eq_iterated_bound] at h_arg_8716
  have h_le_1622 : b' ≤ G b := (Nat.sub_le _ _).trans ((cardinality_bound_le_add 5 3 b).trans (hlo_167 b))
  have hbG : b ≤ G b := le_trans (by omega) h_le_1622
  refine ⟨⟨Θ, ⟨arithmetic_point_mono h_loc_23420 hX h_arg_8716 (hlo_167 b), h_arg_10982.trans h_le_1622⟩, χ, hχ, g₀,
    ⟨hg0, S.scale_ne_zero_and_abs_le.2.trans (Nat.pow_le_pow_right (by omega) hbG)⟩, y,
    fun i => ⟨by have h := h_arg_7603 (Fin.castSucc i); simp only [h_loc_6259, Fin.snoc_castSucc] at h; exact h, arithmetic_point_mono h_loc_23420 hX (h_loc_12540 i) (by omega), h_arg_682 i⟩,
    ζ, ⟨by have h := h_arg_7603 (Fin.last d); simp only [h_loc_6259, Fin.snoc_last] at h; exact h, h_loc_13413, by rw [h_loc_2443]; exact hprim⟩, fun j => ?_⟩⟩
  set ι := algebraMap (integral_coordinate_family_1 s) (integral_index_type s) with hι
  have scaled_degree_difference_correction : ((g₀ : ℤ) : integral_index_type s) ≠ 0 := int_cast_ne_zero_in_index_ring hg0
  have h_loc_1915 : ∏ i, (X - C (ι (y i))) = X ^ d + ∑ l ∈ Finset.range d, C (ι (cN l)) * X ^ l := by
    have h := congrArg (Polynomial.map ι) h_loc_14388
    rw [h_arg_8980] at h
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_sum, Polynomial.map_mul] at h
    exact h.symm
  set x : Fin d → integral_index_type s := fun i => ((g₀ : ℤ) : integral_index_type s)⁻¹ * ι (y i) with h_arg_5451
  have hx := prod_scaled_roots_expansion (inv_ne_zero scaled_degree_difference_correction) (fun i => ι (y i)) (fun l => ι (cN l)) h_loc_1915
  have h_loc_16179 : ∀ l : Fin d, (∏ i, (X - C (x i))).coeff l = ι (A l) / (g₀ : integral_index_type s) := by
    intro l
    rw [hx, coeff_monic_sum]
    simp only [l.2, l.2.ne, ↓reduceIte, ↓reduceDIte, hle_103, zero_add, map_mul, map_pow, map_intCast, Fin.eta]
    rw [show d - l = d - 1 - l + 1 by omega, pow_succ]
    field_simp
    rw [← mul_pow, one_div, inv_mul_cancel₀ scaled_degree_difference_correction, one_pow, one_mul]
  have h_loc_23635 : ∀ l : Fin d, (∏ i, (X - C (x i))).coeff l =
      (-1) ^ (d - l) * MvPolynomial.aeval x (MvPolynomial.esymm (Fin d) ℤ (d - l)) := by
    intro l
    have hp : ∏ i, (X - C (x i)) = ((Finset.univ.val.map x).map fun t => X - C t).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    have hcard : Multiset.card (Finset.univ.val.map x) = d := by simp
    rw [hp, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact l.2.le), hcard, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have h_loc_21243 : ∑ l, (S.left (.inl j) l : integral_index_type s) * ι (A l) = (g₀ : integral_index_type s) * ι (restrict_derivation_to_int (MvPolynomial.X j)) := by
    have h_loc_16342 : ∀ k, ∑ l, (S.left (.inl j) l : integral_coordinate_family_1 s) * S.right l k = if Sum.inl j = k then 1 else 0 := by
      intro k
      have h := congrFun (congrFun S.inv.1 (.inl j)) k
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact_mod_cast h
    have h : ∑ l, (S.left (.inl j) l : integral_coordinate_family_1 s) * A l = (g₀ : integral_coordinate_family_1 s) * restrict_derivation_to_int (MvPolynomial.X j) := by
      simp only [hA, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, h_loc_16342]
      simp [wed_100]
    simpa [map_sum, map_mul, map_intCast] using congrArg ι h
  refine ⟨∑ l : Fin d, MvPolynomial.C (S.left (.inl j) l * (-1) ^ (d - (l : ℕ))) *
    MvPolynomial.esymm (Fin d) ℤ (d - l), ?_⟩
  have h_loc_17981 : (fun i => (y i : integral_index_type s) / (g₀ : integral_index_type s)) = x := funext fun i => by
    simp [h_arg_5451, hι, div_eq_inv_mul]
  rw [h_loc_17981]
  simp only [map_sum, map_mul, map_intCast, map_pow, map_neg, map_one, eq_intCast]
  calc ∑ l : Fin d, (S.left (.inl j) l : integral_index_type s) * (-1) ^ (d - (l : ℕ)) *
        MvPolynomial.aeval x (MvPolynomial.esymm (Fin d) ℤ (d - l))
      = ∑ l : Fin d, (S.left (.inl j) l : integral_index_type s) * (ι (A l) / (g₀ : integral_index_type s)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_assoc, ← h_loc_23635, h_loc_16179]
    _ = (restrict_derivation_to_int (MvPolynomial.X j) : integral_index_type s) := by
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div, h_loc_21243, mul_div_cancel_left₀ _ scaled_degree_difference_correction]
        rfl

end w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1
