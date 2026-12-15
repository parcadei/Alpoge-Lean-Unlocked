import P.ProjectiveImageCriterion_M41258
import P.TwistedShiftApply_M06562

noncomputable section
namespace w_arith.IntegralPoints_1.AllDegrees_1.ProjectiveImageCriterion
open Polynomial NumberField w_arith.IntegralPoints_1.ProjectiveImageCriterion

section Quotient
variable {R : Type} [CommRing R]

def adjoin_root_taylor_equiv (G : R[X]) (u : R) : AdjoinRoot (taylor u G) ≃ₐ[R] AdjoinRoot G :=
  Ideal.quotientEquivAlg (Ideal.span {taylor u G}) (Ideal.span {G}) (taylorEquiv u).symm (by
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
    exact ((taylorEquiv u).symm_apply_apply G).symm)

theorem norm_taylor_adjoin_root (G H : R[X]) (u : R) :
    Algebra.norm R (AdjoinRoot.mk (taylor u G) (taylor u H)) = Algebra.norm R (AdjoinRoot.mk G H) := by
  rw [← Algebra.norm_eq_of_algEquiv (adjoin_root_taylor_equiv G u) (AdjoinRoot.mk (taylor u G) (taylor u H))]
  congr 1
  exact congrArg (Ideal.Quotient.mk (Ideal.span {G})) ((taylorEquiv u).symm_apply_apply H)

theorem irreducible_taylor [IsDomain R] {G : R[X]} (hG : Irreducible G) (u : R) : Irreducible (taylor u G) :=
  (MulEquiv.irreducible_iff (f := (taylorEquiv u).toRingEquiv.toMulEquiv)).2 hG

end Quotient

section valuation_tower_compatibility_4
variable {K : Type} [Field K]

theorem vandermonde_derivation_product_rule (u v : K[X][X]) : D.det_eq_vandermonde_sum (u * v) = D.det_eq_vandermonde_sum u * v + u * D.det_eq_vandermonde_sum v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, D.coeff_coefficient_derivative, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

theorem coeff_derivation_variable_eq_zero : D.det_eq_vandermonde_sum (X : K[X][X]) = 0 := by
  have h := D.vandermonde_transform_mul_variable (1 : K[X][X])
  rwa [one_mul, ← C_1, D.vandermonde_operator_on_constants, derivative_one, C_0, zero_mul] at h

theorem coeff_derivation_taylor (u : K[X]) (G : K[X][X]) :
    D.det_eq_vandermonde_sum (taylor u G) = taylor u (D.det_eq_vandermonde_sum G) + C (derivative u) * taylor u (derivative G) := by
  have hY : D.det_eq_vandermonde_sum (X + C u : K[X][X]) = C (derivative u) := by rw [D.vandermonde_sum_additive, coeff_derivation_variable_eq_zero, D.vandermonde_operator_on_constants, zero_add]
  refine Polynomial.induction_on G (fun b => ?_) (fun p q hp hq => ?_) (fun n b h => ?_)
  · rw [taylor_C, D.vandermonde_operator_on_constants, taylor_C, derivative_C, map_zero, mul_zero, add_zero]
  · rw [map_add, D.vandermonde_sum_additive, hp, hq, D.vandermonde_sum_additive, map_add, derivative_add, map_add]
    ring
  · have e : C b * X ^ (n + 1) = C b * X ^ n * X := by ring
    have hd : derivative (C b * X ^ n * X) = derivative (C b * X ^ n) * X + C b * X ^ n := by
      rw [derivative_mul, derivative_X, mul_one]
    rw [e, taylor_mul, taylor_X, vandermonde_derivation_product_rule, h, hY, D.vandermonde_transform_mul_variable, hd]
    simp only [map_add, taylor_mul, taylor_X]
    ring

theorem derivative_taylor {R : Type} [CommRing R] (u : R) (G : R[X]) :
    derivative (taylor u G) = taylor u (derivative G) := by
  rw [taylor_apply, taylor_apply, derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]

def finite_polynomial_system_estimate (l : K) (G : K[X][X]) : K[X][X] := taylor (-(C l * X)) G

theorem polynomial_estimate_mul (l : K) (G H : K[X][X]) : finite_polynomial_system_estimate l (G * H) = finite_polynomial_system_estimate l G * finite_polynomial_system_estimate l H := taylor_mul _ _ _

theorem polynomial_estimate_constant (l : K) (p : K[X]) : finite_polynomial_system_estimate l (C p) = C p := taylor_C _ _

theorem coeff_derivation_shear (l : K) (G : K[X][X]) :
    D.det_eq_vandermonde_sum (finite_polynomial_system_estimate l G) = finite_polynomial_system_estimate l (D.det_eq_vandermonde_sum G) - C (C l) * finite_polynomial_system_estimate l (derivative G) := by
  rw [finite_polynomial_system_estimate, coeff_derivation_taylor, derivative_neg, derivative_C_mul_X, map_neg, neg_mul, ← sub_eq_add_neg]
  rfl

theorem derivative_shear (l : K) (G : K[X][X]) : derivative (finite_polynomial_system_estimate l G) = finite_polynomial_system_estimate l (derivative G) :=
  derivative_taylor _ _

theorem determinant_semi_invariant_comparison (l : K) (G H : K[X][X]) : isi_100 (finite_polynomial_system_estimate l G) (finite_polynomial_system_estimate l H) = isi_100 G H :=
  norm_taylor_adjoin_root G H _

theorem coeff_degree_shear_le {a N : ℕ} (ha : 1 ≤ a) {G : K[X][X]} (hS : ValuativeRankOneBounds a N G) (l : K) (i : ℕ) :
    ((finite_polynomial_system_estimate l G).coeff i).natDegree ≤ a * (N - i) := by
  have hlt : (hasseDeriv i G).natDegree < N + 1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le G i).trans ((Nat.sub_le _ _).trans hS.deg.le))
  have hu : (-(C l * X) : K[X]).natDegree ≤ 1 := by
    rw [natDegree_neg]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  rw [finite_polynomial_system_estimate, taylor_coeff, eval_eq_sum_range' hlt]
  refine natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
  rw [hasseDeriv_coeff]
  by_cases hm : m + i ≤ N
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
    have h1 : ((((m + i).choose i : ℕ) : K[X]) * G.coeff (m + i)).natDegree ≤ a * (N - (m + i)) := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_natCast, zero_add]
      exact hS.wt _
    have h2 := natDegree_pow_le_of_le m hu
    refine natDegree_mul_le.trans ((add_le_add h1 h2).trans ?_)
    have e1 : N - (m + i) = k := by omega
    have e2 : N - i = m + k := by omega
    rw [e1, e2]
    nlinarith
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hS.deg]; omega), mul_zero, zero_mul, natDegree_zero]
    exact Nat.zero_le _

theorem rank_one_bounds_shear {a N : ℕ} (ha : 1 ≤ a) {G : K[X][X]} (hS : ValuativeRankOneBounds a N G) (l : K) : ValuativeRankOneBounds a N (finite_polynomial_system_estimate l G) :=
  ⟨by rw [Monic, finite_polynomial_system_estimate, leadingCoeff_taylor]; exact hS.monic, by rw [finite_polynomial_system_estimate, natDegree_taylor]; exact hS.deg,
    coeff_degree_shear_le ha hS l⟩

theorem data_shear_to_zero {a N l : ℕ} {G : K[X][X]} (hD : Data_1 a N l G) : Data_1 a N 0 (finite_polynomial_system_estimate (l : K) G) := by
  have e1 : isi_100 (finite_polynomial_system_estimate (l : K) G) (derivative (finite_polynomial_system_estimate (l : K) G)) = isi_100 G (derivative G) := by
    rw [derivative_shear, determinant_semi_invariant_comparison]
  have e2 : isi_100 (finite_polynomial_system_estimate (l : K) G) (((0 : ℕ) : K[X][X]) * derivative (finite_polynomial_system_estimate (l : K) G) - D.det_eq_vandermonde_sum (finite_polynomial_system_estimate (l : K) G)) =
      isi_100 G ((l : K[X][X]) * derivative G - D.det_eq_vandermonde_sum G) := by
    rw [← determinant_semi_invariant_comparison (l : K) G ((l : K[X][X]) * derivative G - D.det_eq_vandermonde_sum G)]
    congr 1
    have hl : ((l : ℕ) : K[X][X]) = C (C (l : K)) := by simp
    rw [coeff_derivation_shear, hl]
    simp only [finite_polynomial_system_estimate, map_sub, taylor_mul, taylor_C, Nat.cast_zero, zero_mul]
    ring
  refine ⟨hD.a1, hD.N2, rank_one_bounds_shear hD.a1 hD.shape _, by rw [e1]; exact hD.ne, fun h h1 h2 => ?_⟩
  rw [e1] at h1 ⊢
  rw [e2] at h2
  exact hD.R h h1 h2

theorem irreducible_map_shear {L : Type} [Field L] (ι : K →+* L) {G : K[X][X]}
    (hG : Irreducible (G.map (mapRingHom ι))) (l : K) : Irreducible ((finite_polynomial_system_estimate l G).map (mapRingHom ι)) := by
  rw [finite_polynomial_system_estimate, map_taylor]
  exact irreducible_taylor hG _

theorem eval_eval_eq_map_eval (G : K[X][X]) (q : K[X]) (t : K) :
    (G.eval q).eval t = (G.map (evalRingHom t)).eval (q.eval t) := by
  rw [eval_map]
  change evalRingHom t (eval₂ (RingHom.id _) q G) = _
  rw [hom_eval₂, RingHom.comp_id]
  rfl

theorem eval_shear_cancel (l : K) (G : K[X][X]) (s t : K) : D.aeval_section_eq_inv_smul (finite_polynomial_system_estimate l G) t (s + l * t) = D.aeval_section_eq_inv_smul G t s := by
  simp only [D.aeval_section_eq_inv_smul]
  rw [finite_polynomial_system_estimate, taylor_eval, eval_eval_eq_map_eval, eval_eval_eq_map_eval]
  congr 1
  simp only [eval_add, eval_C, eval_neg, eval_mul, eval_X]
  ring

theorem data_scale_roots {a N : ℕ} {c : K} {G : K[X][X]} (hD : Data_1 a N 0 G) (hc : c ≠ 0) :
    Data_1 a N 0 (G.scaleRoots (C c)) := by
  have h_monic_17 := hD.shape.monic
  have exists_weighted_homogeneous_monic_relation := hD.shape.deg
  have hN : 1 ≤ N := by have := hD.N2; omega
  have hk : IsUnit (C c) := Polynomial.isUnit_C.2 (Ne.isUnit hc)
  have e1 : isi_100 (G.scaleRoots (C c)) (derivative (G.scaleRoots (C c))) =
      Algebra.norm K[X] (AdjoinRoot.of G (C c ^ (N - 1))) * isi_100 G (derivative G) := by
    show Algebra.norm K[X] _ = _
    rw [norm_scale_roots G _ hk, derivative_scale_roots_comp exists_weighted_homogeneous_monic_relation, norm_const_mul]
    rfl
  have e2 : isi_100 (G.scaleRoots (C c)) (((0 : ℕ) : K[X][X]) * derivative (G.scaleRoots (C c)) -
      D.det_eq_vandermonde_sum (G.scaleRoots (C c))) =
      Algebra.norm K[X] (AdjoinRoot.of G (C c ^ N)) * isi_100 G (((0 : ℕ) : K[X][X]) * derivative G - D.det_eq_vandermonde_sum G) := by
    simp only [Nat.cast_zero, zero_mul, zero_sub]
    show Algebra.norm K[X] _ = _
    rw [norm_scale_roots G _ hk, neg_comp, vandermonde_scale_roots exists_weighted_homogeneous_monic_relation, ← mul_neg, norm_const_mul]
    rfl
  have hu1 := is_unit_norm_of_unit G (hk.pow (N - 1))
  have hu2 := is_unit_norm_of_unit G (hk.pow N)
  have h_loc_5648 : ∀ {v : K[X]} (x : K[X]), IsUnit v → (v * x).natDegree = x.natDegree := fun x wed_100 => by
    obtain ⟨e, he, rfl⟩ := Polynomial.isUnit_iff.1 wed_100
    exact natDegree_C_mul he.ne_zero
  refine ⟨hD.a1, hD.N2, ⟨(monic_scaleRoots_iff _).2 h_monic_17, by rw [natDegree_scaleRoots, exists_weighted_homogeneous_monic_relation], fun i => ?_⟩,
    ?_, fun h h1 h2 => ?_⟩
  · rw [coeff_scaleRoots, ← C_pow]
    exact (natDegree_mul_C_le _ _).trans (hD.shape.wt i)
  · rw [e1]
    exact mul_ne_zero hu1.ne_zero hD.ne
  · rw [e1] at h1 ⊢
    rw [e2] at h2
    rw [h_loc_5648 _ hu1]
    exact hD.R h (hu1.dvd_mul_left.1 h1) (hu2.dvd_mul_left.1 h2)

end valuation_tower_compatibility_4

section CommonModulusApproximation_1
variable {F : Type} [Field F] [NumberField F]

theorem transformed_coeff_mem (S : Subring F) {G : F[X][X]} {N l : ℕ} (hG : G.natDegree ≤ N) {B : ℝ} (hB0 : 0 ≤ B)
    (hS : ∀ i k, (G.coeff i).coeff k ∈ S) (hB : ∀ i k, house ((G.coeff i).coeff k) ≤ B) (i k : ℕ) :
    ((finite_polynomial_system_estimate (l : F) G).coeff i).coeff k ∈ S ∧
      house (((finite_polynomial_system_estimate (l : F) G).coeff i).coeff k) ≤ (N + 1) * ((2 * (l + 1)) ^ N * B) := by
  have hlt : (hasseDeriv i G).natDegree < N + 1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le G i).trans ((Nat.sub_le _ _).trans hG))
  have h_loc_5629 : ∀ m, ((hasseDeriv i G).coeff m * (-(C (l : F) * X)) ^ m).coeff k =
      (((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m * (if m ≤ k then (G.coeff (m + i)).coeff (k - m) else 0) := by
    intro m
    have hc : ((((m + i).choose i : ℕ)) : F[X]) = C ((((m + i).choose i : ℕ)) : F) := (map_natCast C _).symm
    have e : (hasseDeriv i G).coeff m * (-(C (l : F) * X)) ^ m =
        C ((((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m) * (G.coeff (m + i) * X ^ m) := by
      rw [hasseDeriv_coeff, hc, C_mul, C_pow, C_neg]
      ring
    rw [e, coeff_C_mul, coeff_mul_X_pow']
  have hsum : ((finite_polynomial_system_estimate (l : F) G).coeff i).coeff k = ∑ m ∈ Finset.range (N + 1),
      (((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m * (if m ≤ k then (G.coeff (m + i)).coeff (k - m) else 0) := by
    rw [finite_polynomial_system_estimate, taylor_coeff, eval_eq_sum_range' hlt, finsetSum_coeff]
    exact Finset.sum_congr rfl fun m _ => h_loc_5629 m
  have hl : house (-(l : F)) = l := by
    rw [show -(l : F) = ((-(l : ℤ) : ℤ) : F) by push_cast; ring, house_intCast]
    simp
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  have h_loc_16046 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  rw [hsum]
  refine ⟨S.sum_mem fun m _ => S.mul_mem (S.mul_mem (natCast_mem S _) (S.pow_mem (S.neg_mem (natCast_mem S l)) _))
    (by split_ifs; exacts [hS _ _, S.zero_mem]), ?_⟩
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ m ∈ Finset.range (N + 1), house ((((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m *
        (if m ≤ k then (G.coeff (m + i)).coeff (k - m) else 0))
      ≤ ∑ _m ∈ Finset.range (N + 1), (2 * ((l : ℝ) + 1)) ^ N * B := Finset.sum_le_sum fun m hm => ?_
    _ = (N + 1) * ((2 * (l + 1)) ^ N * B) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
  rw [Finset.mem_range] at hm
  by_cases uniform_intermediate_valuation_condition_1 : m ≤ k ∧ m + i ≤ N
  · simp only [uniform_intermediate_valuation_condition_1.1, ↓reduceIte]
    have h1 : (((m + i).choose i : ℕ) : ℝ) ≤ 2 ^ N := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) uniform_intermediate_valuation_condition_1.2)
    have h2 : (l : ℝ) ^ m ≤ ((l : ℝ) + 1) ^ N :=
      (pow_le_pow_left₀ h_loc_16046 (by linarith) m).trans (pow_le_pow_right₀ (by linarith) (by omega))
    calc house ((((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m * (G.coeff (m + i)).coeff (k - m))
        ≤ house ((((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m) * house ((G.coeff (m + i)).coeff (k - m)) :=
          house_mul_le _ _
      _ ≤ ((((m + i).choose i : ℕ) : ℝ) * (l : ℝ) ^ m) * B := by
          refine mul_le_mul ((house_mul_le _ _).trans ?_) (hB _ _) (house_nonneg _) (by positivity)
          rw [w_arith.D.house_nat_cast_1, ← hl]
          exact mul_le_mul_of_nonneg_left (house_pow _ _).le (Nat.cast_nonneg _)
      _ ≤ (2 ^ N * ((l : ℝ) + 1) ^ N) * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) hB0
      _ = (2 * ((l : ℝ) + 1)) ^ N * B := by rw [mul_pow]
  · have hz : (if m ≤ k then (G.coeff (m + i)).coeff (k - m) else 0) = 0 := by
      split_ifs with h
      · have h' := not_and.1 uniform_intermediate_valuation_condition_1 h
        rw [coeff_eq_zero_of_natDegree_lt (p := G) (n := m + i) (by omega), coeff_zero]
      · rfl
    rw [hz, mul_zero, h0]
    positivity

end CommonModulusApproximation_1

end w_arith.IntegralPoints_1.AllDegrees_1.ProjectiveImageCriterion
