import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace exists_nonzero_specialization

open MvPolynomial

section
variable {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B] [Algebra A k]
  [Algebra B k] [IsScalarTower A B k] {n : ℕ}
  (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n))

def value_1 : MvPolynomial (Fin (n + 1)) A →ₐ[A] k :=
  (IsScalarTower.toAlgHom A B k).comp (aeval P.val)

lemma point_value_eq_map_aeval (p : MvPolynomial (Fin (n + 1)) A) :
    value_1 P p = algebraMap B k (aeval P.val p) := rfl

def map_of_equiv_add_smul (z : Fin (n + 1) → k) : MvPolynomial (Fin (n + 1)) A →ₗ[A] k :=
  ∑ j, z j • ((value_1 (k := k) P).toLinearMap ∘ₗ (pderiv (R := A) j).toLinearMap)

lemma directional_deriv_eq_sum_pderiv (z : Fin (n + 1) → k) (p : MvPolynomial (Fin (n + 1)) A) :
    map_of_equiv_add_smul P z p = ∑ j, z j * value_1 P (pderiv j p) := by
  simp [map_of_equiv_add_smul, smul_eq_mul]

lemma matrix_product_eval_row (z : Fin (n + 1) → k) (p q : MvPolynomial (Fin (n + 1)) A) :
    map_of_equiv_add_smul P z (p * q) = value_1 P p * map_of_equiv_add_smul P z q + value_1 P q * map_of_equiv_add_smul P z p := by
  simp only [directional_deriv_eq_sum_pderiv, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma value_coordinate (a : Fin n) : value_1 (k := k) P (P.relation a) = 0 := by
  simp [point_value_eq_map_aeval]

lemma map_add_smul_eq_zero {z : Fin (n + 1) → k} (hz : ∀ a, map_of_equiv_add_smul P z (P.relation a) = 0)
    (p : MvPolynomial (Fin (n + 1)) A) (hp : aeval P.val p = 0) : map_of_equiv_add_smul P z p = 0 := by
  have hmem : p ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val]
    exact hp
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  simp [map_sum, matrix_product_eval_row, hz, value_coordinate]

lemma map_eq_of_aeval_eq {z : Fin (n + 1) → k} (hz : ∀ a, map_of_equiv_add_smul P z (P.relation a) = 0)
    {p q : MvPolynomial (Fin (n + 1)) A} (h : aeval P.val p = aeval P.val q) :
    map_of_equiv_add_smul P z p = map_of_equiv_add_smul P z q := by
  have := map_add_smul_eq_zero P hz (p - q) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

def aev_100 (z : Fin (n + 1) → k) (hz : ∀ a, map_of_equiv_add_smul P z (P.relation a) = 0) :
    Derivation A B k where
  toFun b := map_of_equiv_add_smul P z (P.σ b)
  map_add' b c := by
    rw [← map_add]
    exact map_eq_of_aeval_eq P hz (by simp)
  map_smul' a b := by
    rw [RingHom.id_apply, ← map_smul]
    exact map_eq_of_aeval_eq P hz (by simp [map_smul])
  map_one_eq_zero' := by
    change map_of_equiv_add_smul P z (P.σ 1) = 0
    rw [map_eq_of_aeval_eq P hz (q := 1) (by simp)]
    simp [directional_deriv_eq_sum_pderiv]
  leibniz' a b := by
    change map_of_equiv_add_smul P z (P.σ (a * b)) = a • map_of_equiv_add_smul P z (P.σ b) + b • map_of_equiv_add_smul P z (P.σ a)
    rw [map_eq_of_aeval_eq P hz (q := P.σ a * P.σ b) (by simp), matrix_product_eval_row]
    simp [point_value_eq_map_aeval, Algebra.smul_def]

lemma eval_coordinate (z : Fin (n + 1) → k) (hz : ∀ a, map_of_equiv_add_smul P z (P.relation a) = 0)
    (m : Fin (n + 1)) : aev_100 P z hz (P.val m) = z m := by
  change map_of_equiv_add_smul P z (P.σ (P.val m)) = z m
  rw [map_eq_of_aeval_eq P hz (q := MvPolynomial.X m) (by simp), directional_deriv_eq_sum_pderiv]
  simp [pderiv_X, Pi.single_apply]

lemma exists_nonzero_relation_solution (δ : Derivation A B B)
    (hP : ∀ p, δ (aeval P.val p) = aeval P.val (auxiliary_polynomial_transform P.relation p))
    (hk : ∀ b, algebraMap B k (δ b) = 0) (i : Fin (n + 1)) :
    ∃ z : Fin (n + 1) → k, z ≠ 0 ∧ z i = 0 ∧ ∀ a, map_of_equiv_add_smul P z (P.relation a) = 0 := by
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) A) :=
    Matrix.of fun a b =>
      pderiv b (Fin.cons (α := fun _ => _) (MvPolynomial.X i) P.relation a) with hM
  have dif_105 : ((value_1 (k := k) P).toRingHom.mapMatrix M).det = 0 := by
    rw [← RingHom.map_det (value_1 (k := k) P).toRingHom M]
    have h := hk (aeval P.val (MvPolynomial.X (R := A) i))
    rw [hP] at h
    exact h
  obtain ⟨z, h_loc_8439, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 dif_105
  refine ⟨z, h_loc_8439, ?_, fun a => ?_⟩
  · have h0 := congrFun hz 0
    simpa [Matrix.mulVec, dotProduct, hM, pderiv_X, Pi.single_apply] using h0
  · have ha := congrFun hz a.succ
    simp only [Matrix.mulVec, dotProduct, hM, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Fin.cons_succ, Pi.zero_apply] at ha
    rw [directional_deriv_eq_sum_pderiv, ← ha]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end

end exists_nonzero_specialization

theorem exists_nonzero_specialization : quantitative_bound_condition := by
  intro _ A B _ _ _ δ hδ k _ _ _ _ hk
  obtain ⟨n, P, hP⟩ := hδ
  obtain ⟨z, h_loc_8439, -, hz⟩ := exists_nonzero_specialization.exists_nonzero_relation_solution P δ hP hk 0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h_loc_8439
  obtain ⟨w, hw0, h_loc_4901, hw⟩ := exists_nonzero_specialization.exists_nonzero_relation_solution P δ hP hk j
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hw0
  refine ⟨exists_nonzero_specialization.aev_100 P z hz, exists_nonzero_specialization.aev_100 P w hw, P.val j, P.val l, ?_⟩
  rw [exists_nonzero_specialization.eval_coordinate, exists_nonzero_specialization.eval_coordinate, exists_nonzero_specialization.eval_coordinate, exists_nonzero_specialization.eval_coordinate, h_loc_4901,
    mul_zero]
  exact mul_ne_zero hj hl

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
