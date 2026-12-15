import P.AnalyticLocalSection_M37608

noncomputable section

open Metric Set Filter Topology Complex

namespace w_arith.Hyperbolic_1.DifferentialIntegration.polynomial_elimination_auxiliary_hypothesis.ContinuousLinearIndependence

variable {N n : ℕ}

lemma quadratic_value_smul_eq_sq_mul (c : ℂ) (y : Space_1 N) : exists_bounded_radical_certificate (c • y) = ‖c‖ ^ 2 * exists_bounded_radical_certificate y := by
  simp only [exists_bounded_radical_certificate, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

lemma radical_bound_pos_of_unit {y : Space_1 N} (hy : y ≠ 0) : 0 < exists_bounded_radical_certificate y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩

lemma cons_smul_1 (c : ℂ) (y : Space_1 N) (V : Fin n → Space_1 N) :
    (Fin.cons (c • y) (c • V) : Fin (n + 1) → Space_1 N) = c • (Fin.cons y V : Fin (n + 1) → Space_1 N) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp

lemma inner_product_diagonal_scaling (hG : PrimeFamilyEstimates) {k : ℕ} (c : ℂ) (B : Fin k → Space_1 N) :
    sum_100 (c • B) = ‖c‖ ^ (2 * k) * sum_100 B := by
  have h := (hG N k).1 B |>.2.2 (c • (1 : Matrix (Fin k) (Fin k) ℂ))
  have hB : (fun a => ∑ b, (c • (1 : Matrix (Fin k) (Fin k) ℂ)) a b • B b) = c • B := by
    funext a
    simp [Matrix.smul_apply, Matrix.one_apply, ite_smul, Finset.sum_ite_eq]
  rw [hB] at h
  rw [h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, norm_pow, ← pow_mul, mul_comm k 2]

lemma continuous_hermitian_quadratic_potential {k : ℕ} :
    Continuous fun p : (Fin k → Fin k → ℂ) × Space_1 k => exists_hermitian_quadratic_potential (Matrix.of p.1) p.2 := by
  simp only [exists_hermitian_quadratic_potential, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply]
  fun_prop

lemma continuous_complex_coordinate_function : Continuous fun v : Space_1 N => exists_bounded_radical_certificate v := by
  unfold exists_bounded_radical_certificate
  fun_prop

lemma continuous_inner_product_bound {k : ℕ} : Continuous fun B : Fin k → Space_1 N => sum_100 B := by
  unfold sum_100
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.of_apply, dotProduct, Pi.star_apply]
  fun_prop

lemma continuous_at_fiber_integral_of_ne_zero {y V : Space_1 N} (hy : y ≠ 0) :
    ContinuousAt (fun q : Space_1 N × Space_1 N => measurable_fiber_integral_sum q.1 q.2) (y, V) := by
  have h1 : Continuous fun q : Space_1 N × Space_1 N => exists_bounded_radical_certificate q.1 * exists_bounded_radical_certificate q.2 - ‖star q.1 ⬝ᵥ q.2‖ ^ 2 := by
    unfold exists_bounded_radical_certificate
    simp only [dotProduct, Pi.star_apply]
    fun_prop
  have h2 : Continuous fun q : Space_1 N × Space_1 N => exists_bounded_radical_certificate q.1 ^ 2 :=
    (continuous_complex_coordinate_function.comp continuous_fst).pow 2
  exact h1.continuousAt.div h2.continuousAt (pow_ne_zero _ (radical_bound_pos_of_unit hy).ne')

lemma homogeneous_opposite_map_smul {C : Cone N n} {y V : Space_1 N} (h : C.HomogeneousOppositeMap y V) (c : ℂ) :
    C.HomogeneousOppositeMap y (c • V) := by
  intro j
  rw [dotProduct_smul, h j, smul_zero]

lemma inner_product_bound_change_basis (hG : PrimeFamilyEstimates) {k : ℕ} {B : Fin k → Space_1 N}
    (hB : LinearIndependent ℂ B) (M : Matrix (Fin k) (Fin k) ℂ) (hM : M.det ≠ 0) :
    LinearIndependent ℂ (fun a => ∑ b, M a b • B b) ∧
      sum_100 (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * sum_100 B := by
  have h := (hG N k).1 B
  have hg : sum_100 (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * sum_100 B := h.2.2 M
  refine ⟨?_, hg⟩
  have h' := ((hG N k).1 fun a => ∑ b, M a b • B b).2.1
  rw [← h', hg]
  exact mul_pos (by positivity) (h.2.1.mpr hB)

end w_arith.Hyperbolic_1.DifferentialIntegration.polynomial_elimination_auxiliary_hypothesis.ContinuousLinearIndependence
