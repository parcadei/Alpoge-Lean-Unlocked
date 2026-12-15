import P.ExistsBoundedAnnihilatorOfAeval_M79234

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction
open Matrix Complex finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A Filter Topology
open NormedSpace (exp)
open W (BoundedCentralizerWitness)
open analytic_on_complex_ball (differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators smooth_continuity_condition_2)
open analytic_on_complex_ball.P (exists_computable_bound E exists_bounded_polynomial_coefficients)
open N (ProductFieldAutomorphism real_pair_transform_condition)
open Z.PolynomialDifferentials_2 (product_automorphism_of_real_1 real_pair_transform_of_mul_vec finite_family_condition_mul)

section
variable {n : ℕ} {P A B : transform_compatible n ℂ}
theorem det_restriction_mul (p : P * P = P) (b : P * B * P = B * P) : (exists_computable_bound P (A * B)).det = (exists_computable_bound P A).det * (exists_computable_bound P B).det := by
  rw [← det_mul, ← analytic_on_complex_ball.P.matrix_action_mul_eq_comp p]
  exact congrArg det (analytic_on_complex_ball.P.compression_eq_of_sandwich_eq (by simp only [mul_assoc] at b ⊢; rw [b]))
theorem coordinate_derivative_of_simple_root {μ : ℂ} : μ ∈ A.charpoly.roots ↔ ∃ v ≠ 0, A *ᵥ v = μ • v := by
  rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm (b := A *ᵥ _)]
theorem root_eq_one_or_common_eigenvector (p : P * P = P) (a : P * A * P = A * P) {μ : ℂ} (m : μ ∈ (exists_computable_bound P A).charpoly.roots) :
    μ = 1 ∨ ∃ v ≠ 0, P *ᵥ v = v ∧ A *ᵥ v = μ • v := by
  obtain ⟨v, v0, e⟩ := coordinate_derivative_of_simple_root.1 m
  have k := congrArg (P *ᵥ ·) e
  simp only [exists_computable_bound, a, mulVec_mulVec, mul_add, mul_sub, ← mul_assoc, p, mul_one, sub_self, add_zero, mulVec_smul] at k
  rw [exists_computable_bound, a, add_mulVec, k, sub_mulVec, one_mulVec] at e
  refine (smul_eq_zero.1 (show (μ - 1) • (P *ᵥ v - v) = 0 by linear_combination (norm := module) e)).imp sub_eq_zero.1 fun f => ?_
  rw [← mulVec_mulVec, sub_eq_zero.1 f] at k
  exact ⟨v, v0, sub_eq_zero.1 f, k⟩
theorem det_restriction_mem_of_eigenvalues (S : Submonoid ℂ) (p : P * P = P) (a : P * A * P = A * P) (h : ∀ μ v, v ≠ 0 → A *ᵥ v = μ • v → μ ∈ S) :
    (exists_computable_bound P A).det ∈ S := by
  rw [det_eq_prod_roots_charpoly]
  exact multiset_prod_mem _ fun μ m => (root_eq_one_or_common_eigenvector p a m).elim (· ▸ one_mem S) fun ⟨v, v0, _, e⟩ => h μ v v0 e
end
theorem constant_of_local_ad_invariance {H : IsHypersurfacePresentation} {P : transform_compatible H.n ℝ → Prop} (o : P 1) (m : ∀ g x, P g → P (g * exp (ad H.L ℝ x))) {g : transform_compatible H.n ℝ} (hg : g ∈ BoundedCentralizerWitness H) :
    P g := by
  refine (isPreconnected_connectedComponentIn.induction₂' (fun a b => P a → P b) (fun a ha => ?_) (fun _ _ _ _ _ _ p r => r ∘ p)
    one_mem_bounded_centralizer hg) o
  have u := (finite_family_of_mem_centralizer ha).1.1
  have c : Tendsto (a⁻¹ * ·) (𝓝[BoundedCentralizerWitness H] a) (𝓝 1) :=
    ((continuous_const.matrix_mul continuous_id).tendsto' a 1 (nonsing_inv_mul a u)).mono_left nhdsWithin_le_nhds
  filter_upwards [c.eventually (mab_100 univ_mem), self_mem_nhdsWithin] with b k hb
  obtain ⟨x, -, e⟩ := k (finite_family_of_mem_centralizer (bounded_centralizer_mul_mem (bounded_centralizer_inv ha) hb)).1
  obtain rfl : a * exp (ad H.L ℝ x) = b := by rw [e, mul_nonsing_inv_cancel_left _ _ u]
  exact ⟨m a x, fun p => by simpa only [mul_assoc, ad_neg_2, exp_mul_exp_neg, mul_one] using m _ (-x) p⟩

variable {H D : IsHypersurfacePresentation} {φ : Matrix (Fin D.n) (Fin H.n) ℝ} {z : complex_coordinate_condition D.n ℝ} {q : ℝ} {x y : complex_coordinate_condition H.n ℝ} {a b : ℕ} {g k : transform_compatible D.n ℝ}
  {g' k' : transform_compatible H.n ℝ}
def matrix_transform_compatible (D : IsHypersurfacePresentation) {m : ℕ} (φ : Matrix (Fin D.n) (Fin m) ℂ) (P : transform_compatible D.n ℂ) : Prop :=
  P * P = P ∧ ∀ Z, P * ad D.L ℂ (φ *ᵥ Z) * P = ad D.L ℂ (φ *ᵥ Z) * P
structure Lift (H D : IsHypersurfacePresentation) (φ : Matrix (Fin D.n) (Fin H.n) ℝ) (z : complex_coordinate_condition D.n ℝ) (a b : ℕ) (g : transform_compatible D.n ℝ) (g' : transform_compatible H.n ℝ) : Prop where
  bounded_relation_complexity_of_section_coordinate : differential_height_family_condition D g ∧ differential_height_family_condition H g'
  differential_subsystem_condition : g * φ = φ * g' ∧ g *ᵥ z = z
  j : ∀ y ∈ H.X, ad_intertwine_mul_vec D g (φ *ᵥ y + z) ^ b = ad_intertwine_mul_vec H g' y ^ a
  st : ∀ P, matrix_transform_compatible D (φ.map ofReal) P → P * g.map ofReal * P = g.map ofReal * P ∧ (exists_computable_bound P (g.map ofReal)).det = 1
  cm : ∀ T, analytic_matrix_data.MatrixNorms.ind_102 D T → g * T = T * g
theorem mul_vec_affine_eq (i : g * φ = φ * g' ∧ g *ᵥ z = z) (y : complex_coordinate_condition H.n ℝ) : g *ᵥ (φ *ᵥ y + z) = φ *ᵥ g' *ᵥ y + z := by
  rw [mulVec_add, intertwine_mul_vec i.1, i.2]
namespace AffineLieEmbedding
variable (h : AffineLieEmbedding H D φ z q)
include h
theorem mul (l : Lift H D φ z a b g g') (m : Lift H D φ z a b k k') : Lift H D φ z a b (g * k) (g' * k') where
  bounded_relation_complexity_of_section_coordinate := ⟨finite_family_condition_mul l.bounded_relation_complexity_of_section_coordinate.1 m.bounded_relation_complexity_of_section_coordinate.1, finite_family_condition_mul l.bounded_relation_complexity_of_section_coordinate.2 m.bounded_relation_complexity_of_section_coordinate.2⟩
  differential_subsystem_condition := ⟨intertwine_mul l.differential_subsystem_condition.1 m.differential_subsystem_condition.1, by rw [← mulVec_mulVec, m.differential_subsystem_condition.2, l.differential_subsystem_condition.2]⟩
  j y hy := by
    rw [ad_intertwine_mul_vec, ad_intertwine_mul_vec, of_real_matrix_mul_1, of_real_matrix_mul_1, automorphy_factor_mul_map_of_real m.bounded_relation_complexity_of_section_coordinate.1 (h.mem y hy), automorphy_factor_mul_map_of_real m.bounded_relation_complexity_of_section_coordinate.2 hy, mul_pow, mul_pow, m.j y hy, mul_vec_affine_eq m.differential_subsystem_condition]
    exact congrArg (· * _) (l.j _ (m.bounded_relation_complexity_of_section_coordinate.2.2 y hy))
  st P p := by
    rw [of_real_matrix_mul_1, det_restriction_mul p.1 (m.st P p).1, (m.st P p).2, (l.st P p).2, mul_assoc, mul_assoc, ← (m.st P p).1]
    exact ⟨by simp only [← mul_assoc, (l.st P p).1], mul_one _⟩
  cm T t := by rw [mul_assoc, m.cm T t, ← mul_assoc, l.cm T t, mul_assoc]
theorem ex (x : complex_coordinate_condition H.n ℝ) : exp (ad D.L ℝ (φ *ᵥ x)) * φ = φ * exp (ad H.L ℝ x) ∧ exp (ad D.L ℝ (φ *ᵥ x)) *ᵥ z = z :=
  ⟨exp_pair_mem (intertwiner_subalgebra φ) (h.hom x), funext fun i => by
    have : _ * _ = _ * _ := exp_pair_mem (intertwiner_subalgebra (replicateCol (Fin 1) z)) (A := ad D.L ℝ (φ *ᵥ x)) (B := 0)
      (show _ * _ = _ * _ from Matrix.ext fun i j => (congrFun (h.local_parameter x) i).trans (by simp))
    rw [NormedSpace.exp_zero, Matrix.mul_one] at this
    exact congrFun (congrFun this i) 0⟩
variable (cn : smooth_continuity_condition_2) (bs : D.y₀ = φ *ᵥ H.y₀ + z) (norm_bound_operator_action : b * q = a)
include cn bs norm_bound_operator_action
theorem lift_adjoint_exponential (x : complex_coordinate_condition H.n ℝ) : Lift H D φ z a b (exp (ad D.L ℝ (φ *ᵥ x))) (exp (ad H.L ℝ x)) := by
  have d := relative_derivation_exp_real_matrix (ad D.L ℝ (φ *ᵥ x))
  have d' := relative_derivation_exp_real_matrix (ad H.L ℝ x)
  rw [← ad_complexification] at d d'
  rw [complexify_mul_vec_1] at d
  refine ⟨⟨exp_ad_preserves_locus D _, exp_ad_preserves_locus H _⟩, h.ex x, fun y hy => ?_, fun P p => ?_, fun T t => exp_pair_mem (intertwiner_subalgebra T) (t _)⟩
  · simpa only [one_smul, ad_intertwine_mul_vec] using h.exists_integral_curve_on_compact cn bs norm_bound_operator_action d d' hy fun t _ => by
      rw [← ad_smul_of_comm_ring, ← ad_smul_of_comm_ring, ← mulVec_smul]
      exact ⟨product_automorphism_of_real_1 (exp_ad_preserves_locus D _).1, product_automorphism_of_real_1 (exp_ad_preserves_locus H _).1, _, real_pair_transform_of_mul_vec (exp_ad_preserves_locus H _) hy,
        mul_vec_affine_eq (h.ex (t • x)) y ▸ real_pair_transform_of_mul_vec (exp_ad_preserves_locus D _) (h.mem y hy)⟩
  let S : Subalgebra ℝ (transform_compatible D.n ℝ × transform_compatible D.n ℝ) :=
    { carrier := {M | P * M.1.map ofReal * P = M.1.map ofReal * P}
      mul_mem' := fun {M N} (u : _ = _) (v : _ = _) => show P * (M.1 * N.1).map _ * P = (M.1 * N.1).map _ * P by
        rw [of_real_matrix_mul_1, mul_assoc, mul_assoc, ← v]; simp only [← mul_assoc, u]
      add_mem' := fun {M N} (u : _ = _) (v : _ = _) => show P * (M.1 + N.1).map _ * P = (M.1 + N.1).map _ * P by
        rw [Matrix.map_add _ ofReal_add, mul_add, add_mul, add_mul, u, v]
      algebraMap_mem' := fun c => show P * (diagonal fun _ => c).map _ * P = (diagonal fun _ => c).map _ * P by
        rw [diagonal_map ofReal_zero, ← smul_one_eq_diagonal]; simp [p.1] }
  have s : ∀ t : ℝ, _ * _ = _ * _ := fun t => exp_pair_mem S (A := t • ad D.L ℝ (φ *ᵥ x)) (B := t • 0) (S.smul_mem (x := (ad D.L ℝ (φ *ᵥ x), 0))
    (show _ * _ = _ * _ by rw [← ad_complexification, complexify_mul_vec_1]; exact p.2 _) t)
  have t := has_deriv_at_compressed_det d (show P * 1 * P = P by rw [mul_one, p.1])
  replace t := t.congr_deriv (eq_zero_of_orthogonal_brackets (((traceLinearMap _ ℂ ℂ).comp ((LinearMap.mulRight ℂ P).comp ((LinearMap.mulLeft ℂ P).comp
    (LinearMap.mulRight ℂ 1)))).comp ((matrix_to_derivation_polynomial D.L ℂ).comp (φ.map ofReal).mulVecLin)) (fun u v => by
      change trace (P * (ad D.L ℂ (_ *ᵥ _) * 1) * P) = 0
      rw [← intertwine_mul_vec (h.adjoint_embedding_intertwines u).1, ad_mul_vec_eq_commutator, mul_one, mul_sub, sub_mul, trace_sub, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← p.2,
        ← p.2 u, sub_eq_zero]
      simp only [← mul_assoc]
      rw [trace_mul_comm _ P, trace_mul_comm _ P]
      simp only [← mul_assoc, p.1]
      rw [mul_assoc, trace_mul_comm, ← mul_assoc]) (block_mem_lie_algebra_iff x))
  simp only [mul_one] at t
  have := algebraic_relation_of_cofinite_specializations (ψ := fun t => (exists_computable_bound P ((exp (t • ad D.L ℝ (φ *ᵥ x))).map ofReal)).det) fun u _ => ⟨_, t, fun v =>
    (congrArg (fun M => (exists_computable_bound P M).det) (d.2.1 v u)).trans (det_restriction_mul p.1 (s u))⟩
  exact ⟨by simpa only [one_smul] using s 1, by simpa [exists_computable_bound, p.1] using this⟩
theorem lift (m : g' ∈ BoundedCentralizerWitness H) : ∃ g, Lift H D φ z a b g g' :=
  constant_of_local_ad_invariance (P := fun g' => ∃ g, Lift H D φ z a b g g') ⟨_, by simpa only [ad_zero_2, NormedSpace.exp_zero] using h.lift_adjoint_exponential cn bs norm_bound_operator_action 0⟩
    (fun _ x ⟨_, l⟩ => ⟨_, h.mul l (h.lift_adjoint_exponential cn bs norm_bound_operator_action x)⟩) m
theorem sum_100 (hy : y ∈ H.X) : sum_100 D (φ *ᵥ y + z) ^ b = sum_100 H y ^ a := by
  obtain ⟨v, -, rfl, -⟩ := exists_polynomial_inverse_family exists_bounded_polynomial_coefficients hy
  have l := h.lift_adjoint_exponential cn bs norm_bound_operator_action v
  have p := parabolic_automorphism_fixed_vector l.bounded_relation_complexity_of_section_coordinate.1 (h.mem _ exists_bounded_polynomial_coefficients)
  have r := parabolic_automorphism_fixed_vector l.bounded_relation_complexity_of_section_coordinate.2 exists_bounded_polynomial_coefficients
  rw [mul_vec_affine_eq l.differential_subsystem_condition, analytic_on_complex_ball.sum_100.eq_1 D (φ *ᵥ H.y₀ + z), ← bs, automorphy_factor_base_eq_one cn exists_bounded_polynomial_coefficients, bs, norm_one] at p
  rw [analytic_on_complex_ball.sum_100.eq_1 H H.y₀, automorphy_factor_base_eq_one cn exists_bounded_polynomial_coefficients, norm_one] at r
  rw [eq_inv_of_mul_eq_one_right p, eq_inv_of_mul_eq_one_right r, inv_pow, inv_pow, pow_right_comm, ← norm_pow, l.j _ exists_bounded_polynomial_coefficients,
    norm_pow, pow_right_comm]
end AffineLieEmbedding
end finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction
