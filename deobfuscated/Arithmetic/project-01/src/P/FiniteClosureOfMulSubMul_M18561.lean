import Mathlib
import P.ExistsPolynomialSpecialization_M38989
import P.IsOpenMatrixCompatibility_M54433
import P.ExistsQuarticDuplicationMatrix_M28201
import P.EvalAddEqMul_M24904
import P.ExistsUniformJetBound_M81923

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.A.PolynomialDifferentiation_3

open Complex Metric Polynomial

theorem differentiable_on_weighted_sum {N δ : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (w : Fin (δ + 1) → Fin N → ℂ) : DifferentiableOn ℂ (weighted_complex_sum g w) matrix_point_compatibility := by
  intro u hu
  have h_ne_zero_181 : ∀ j, DifferentiableAt ℂ (fun v => g j (eval_product_coeff_relation v)) u := fun j =>
    ((hg j).differentiableAt (isOpen_ball.mem_nhds (place_parameter_mem_unit_ball hu))).comp u (differentiable_product_coeff_relation u)
  apply DifferentiableAt.differentiableWithinAt
  unfold weighted_complex_sum
  refine DifferentiableAt.fun_sum (fun i _ => ?_)
  refine DifferentiableAt.mul (by fun_prop) ?_
  exact DifferentiableAt.fun_sum (fun j _ => (h_ne_zero_181 j).const_mul _)

theorem growth_of_translate_zero {μ : ℕ} {κ ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ}
    (h : complex_function_growth_condition μ κ ρ (fun v => f (ζ + v)) 0) : complex_function_growth_condition μ κ ρ f ζ := by
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := h
  have complex_structure_intertwine_map : ∀ m, complex_structure_intertwine m (fun v => f (ζ + v)) 0 = complex_structure_intertwine m f ζ := by
    intro m
    unfold complex_structure_intertwine
    rw [iteratedDeriv_comp_const_add]
    simp
  refine ⟨h1, ?_, l, hl, by rwa [← complex_structure_intertwine_map], fun t ht => ?_⟩
  · have hc := hd.comp (s := ball ζ (2 * ρ)) (f := fun t => t - ζ) (by fun_prop)
      (fun t ht => by simpa [mem_ball, dist_eq_norm] using ht)
    exact hc.congr (fun t _ => by simp)
  · have := hb (t - ζ) (by simpa [mem_closedBall, dist_eq_norm] using ht)
    rw [← complex_structure_intertwine_map]
    simpa using this

theorem complex_operator_add {f g : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) {ζ : ℂ} (hζ : ζ ∈ s)
    (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s) (l : ℕ) :
    complex_structure_intertwine l (fun v => f v + g v) ζ = complex_structure_intertwine l f ζ + complex_structure_intertwine l g ζ := by
  unfold complex_structure_intertwine
  rw [iteratedDeriv_fun_add ((hf.contDiffOn hs).contDiffAt (hs.mem_nhds hζ))
    ((hg.contDiffOn hs).contDiffAt (hs.mem_nhds hζ)), smul_add]

theorem exists_translated_weights {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (ζ : ℂ) :
    ∃ w' : Fin (δ + 1) → Fin N → ℂ, ∀ v : ℂ,
      weighted_complex_sum g w (ζ + v) = ∑ j : Fin (δ + 1), v ^ (j : ℕ) * weighted_function_value g w' j (eval_product_coeff_relation ζ * eval_product_coeff_relation v) := by
  set P : Fin (δ + 1) → Fin (δ + 1) → ℂ := fun i j => ((X + C ζ) ^ (i : ℕ)).coeff j with hP
  have ten_101 : ∀ (i : Fin (δ + 1)) (v : ℂ),
      (ζ + v) ^ (i : ℕ) = ∑ j : Fin (δ + 1), P i j * v ^ (j : ℕ) := by
    intro i v
    have h := eval_eq_sum_range' (p := (X + C ζ) ^ (i : ℕ)) (n := δ + 1)
      (by rw [natDegree_pow_X_add_C]; omega) v
    have h2 := Fin.sum_univ_eq_sum_range (fun j => ((X + C ζ) ^ (i : ℕ)).coeff j * v ^ j) (δ + 1)
    rw [← h2] at h
    simp only [eval_pow, eval_add, eval_X, eval_C] at h
    rw [add_comm]
    exact h
  refine ⟨fun j k => ∑ i, P i j * w i k, fun v => ?_⟩
  calc weighted_complex_sum g w (ζ + v)
      = ∑ i : Fin (δ + 1), ∑ k : Fin N, ∑ j : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (eval_product_coeff_relation ζ * eval_product_coeff_relation v)) := by
        simp only [weighted_complex_sum, eval_add_eq_mul, ten_101, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ =>
          Finset.sum_congr rfl (fun j _ => by ring)))
    _ = ∑ k : Fin N, ∑ i : Fin (δ + 1), ∑ j : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (eval_product_coeff_relation ζ * eval_product_coeff_relation v)) := Finset.sum_comm
    _ = ∑ k : Fin N, ∑ j : Fin (δ + 1), ∑ i : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (eval_product_coeff_relation ζ * eval_product_coeff_relation v)) :=
        Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
    _ = ∑ j : Fin (δ + 1), ∑ k : Fin N, ∑ i : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (eval_product_coeff_relation ζ * eval_product_coeff_relation v)) := Finset.sum_comm
    _ = ∑ j : Fin (δ + 1), v ^ (j : ℕ) * weighted_function_value g (fun j k => ∑ i, P i j * w i k) j (eval_product_coeff_relation ζ * eval_product_coeff_relation v) := by
        simp only [weighted_function_value, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ =>
          Finset.sum_congr rfl (fun i _ => by ring)))

noncomputable def finite_closure_of_mul_sub_mul (δ K : ℕ) (i : Fin ((δ + 1) * (K + 1))) (v : ℂ) : ℂ :=
  v ^ ((finProdFinEquiv.symm i).1 : ℕ) * eval_product_coeff_relation ((((finProdFinEquiv.symm i).2 : ℕ) : ℂ) * v)

theorem differentiable_exponential_monomial (δ K : ℕ) (i : Fin ((δ + 1) * (K + 1))) : Differentiable ℂ (finite_closure_of_mul_sub_mul δ K i) := by
  unfold finite_closure_of_mul_sub_mul eval_product_coeff_relation
  fun_prop

theorem sum_basis_eq_double_sum (δ K : ℕ) (c : Fin ((δ + 1) * (K + 1)) → ℂ) (v : ℂ) :
    ∑ i, c i * finite_closure_of_mul_sub_mul δ K i v = ∑ j : Fin (δ + 1),
      v ^ (j : ℕ) * ∑ k : Fin (K + 1), c (finProdFinEquiv (j, k)) * eval_product_coeff_relation v ^ (k : ℕ) := by
  rw [← finProdFinEquiv.sum_comp (fun i => c i * finite_closure_of_mul_sub_mul δ K i v), Fintype.sum_prod_type]
  simp only [finite_closure_of_mul_sub_mul, Equiv.symm_apply_apply, product_coeff_relation_nat_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))

theorem is_open_shifted_half_plane : IsOpen {v : ℂ | -1 < v.im} := isOpen_lt continuous_const Complex.continuous_im

theorem is_connected_shifted_half_plane : IsConnected {v : ℂ | -1 < v.im} :=
  ⟨⟨0, by simp⟩, (convex_halfSpace_im_gt (r := -1)).isPreconnected⟩

theorem ball_subset_shifted_half_plane : ball (0 : ℂ) (2 * (1 / 4)) ⊆ {v : ℂ | -1 < v.im} := by
  intro v wed_100
  have h1 : ‖v‖ < 2 * (1 / 4) := by simpa using wed_100
  have h2 := abs_le.1 (Complex.abs_im_le_norm v)
  show -1 < v.im
  linarith

theorem linear_independent_exponential_monomials (δ K : ℕ) :
    LinearIndependent ℂ (fun i => fun u : ({v : ℂ | -1 < v.im} : Set ℂ) => finite_closure_of_mul_sub_mul δ K i u) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hz : ∀ u ∈ matrix_point_compatibility, ∑ j : Fin (δ + 1), u ^ (j : ℕ) *
      (fun j q => ∑ k : Fin (K + 1), c (finProdFinEquiv (j, k)) * q ^ (k : ℕ)) j (eval_product_coeff_relation u) = 0 := by
    intro u hu
    have h0 : 0 < u.im := hu
    have hu' : -1 < u.im := by linarith
    have h := congrFun hc ⟨u, hu'⟩
    have h' : ∑ i, c i * finite_closure_of_mul_sub_mul δ K i u = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
    rw [sum_basis_eq_double_sum] at h'
    exact h'
  have h7 := EllipticFunctionArithmetic.A.elliptic_family_criterion δ
    (fun j q => ∑ k : Fin (K + 1), c (finProdFinEquiv (j, k)) * q ^ (k : ℕ)) hz
  intro i
  have hc0 := coeff_eq_zero_of_infinite_roots
    (fun k => c (finProdFinEquiv ((finProdFinEquiv.symm i).1, k))) _ infinite_range_imaginary_samples (by
      rintro z ⟨m, rfl⟩
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      refine h7 (finProdFinEquiv.symm i).1 _ ?_
      show 0 < (Complex.I * ((m : ℂ) + 1)).im
      simpa [Complex.mul_im] using hm)
  have hh := hc0 (finProdFinEquiv.symm i).2
  simp only [Prod.mk.eta, Equiv.apply_symm_apply] at hh
  exact hh

noncomputable def extended_function_family {N δ : ℕ} (g : Fin N → ℂ → ℂ) (p : Fin ((δ + 1) * N)) (u : ℂ) : ℂ :=
  u ^ ((finProdFinEquiv.symm p).1 : ℕ) * g (finProdFinEquiv.symm p).2 (eval_product_coeff_relation u)

theorem sum_extended_family_reindex {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    ∑ p, w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 * extended_function_family (δ := δ) g p u =
      weighted_complex_sum g w u := by
  rw [← finProdFinEquiv.sum_comp (fun p => w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 *
    extended_function_family (δ := δ) g p u), Fintype.sum_prod_type]
  simp only [extended_function_family, Equiv.symm_apply_apply, weighted_complex_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem differentiable_on_extended_family {N δ : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (p : Fin ((δ + 1) * N)) : DifferentiableOn ℂ (extended_function_family (δ := δ) g p) matrix_point_compatibility := by
  intro u hu
  apply DifferentiableAt.differentiableWithinAt
  unfold extended_function_family
  refine DifferentiableAt.mul (by fun_prop) ?_
  exact ((hg _).differentiableAt (isOpen_ball.mem_nhds (place_parameter_mem_unit_ball hu))).comp u
    (differentiable_product_coeff_relation u)

theorem is_preconnected_matrix_domain : IsConnected matrix_point_compatibility :=
  ⟨⟨Complex.I, by simp [matrix_point_compatibility]⟩, EllipticFunctionArithmetic.A.LogarithmicDerivative.is_preconnected_matrix_point_locus⟩

def is_admissible_complex_vector (S : ℝ) : Set ℂ := {u | -1 ≤ u.re ∧ u.re ≤ 2 ∧ 3 / 4 ≤ u.im ∧ u.im ≤ S}

theorem is_compact_admissible_set (S : ℝ) : IsCompact (is_admissible_complex_vector S) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · simp only [is_admissible_complex_vector, Set.ofPred_and]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const)))
  · refine isBounded_iff_forall_norm_le.2 ⟨2 + |S|, fun u hu => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hu
    have twisted_real_part_cosine_bound : |u.re| ≤ 2 := abs_le.2 ⟨by linarith, h2⟩
    have has_fderiv_at_im_of_has_deriv_at : |u.im| ≤ |S| := by
      rw [abs_of_nonneg (by linarith)]
      exact le_trans h4 (le_abs_self S)
    linarith [Complex.norm_le_abs_re_add_abs_im u]

theorem add_mem_of_mem_half_ball {ζ v : ℂ} (hζ : 3 / 4 ≤ ζ.im) (wed_100 : v ∈ ball (0 : ℂ) (1 / 2)) : ζ + v ∈ matrix_point_compatibility := by
  have h1 : ‖v‖ < 1 / 2 := by simpa using wed_100
  have h2 := abs_le.1 (Complex.abs_im_le_norm v)
  show 0 < (ζ + v).im
  rw [Complex.add_im]
  linarith

theorem ball_subset_compatible_domain (S : ℝ) {ζ : ℂ} (hζ : ζ ∈ is_admissible_complex_vector S) : ball ζ (2 * (1 / 4)) ⊆ matrix_point_compatibility := by
  intro z hz
  have h : z = ζ + (z - ζ) := by ring
  rw [h]
  have hz' : ‖z - ζ‖ < 2 * (1 / 4) := by simpa [dist_eq_norm] using hz
  exact add_mem_of_mem_half_ball hζ.2.2.1 (by rw [mem_ball_zero_iff]; linarith)

end EllipticFunctionArithmetic.A.PolynomialDifferentiation_3
