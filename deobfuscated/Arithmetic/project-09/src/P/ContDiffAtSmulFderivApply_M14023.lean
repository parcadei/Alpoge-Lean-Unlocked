module

public import P.ExistsUniformTraceBound_M44118

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.MultivariateSpecialization
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

abbrev aeval_preserves_congruence (ξ : PolynomialElimination_2.WittCoordinateLift p ι K) (I : PolynomialElimination_2.Mat_100 dep) : K := PolynomialElimination_2.ev K dep ξ (monomial I 1)

def eigenvalue_valuation_eq_of_integral_left_mul (ξ : PolynomialElimination_2.WittCoordinateLift p ι K) : (PolynomialElimination_2.Mat_100 dep →₀ V) →ₗ[K] V := Finsupp.lsum K fun I => aeval_preserves_congruence ξ I • LinearMap.id

omit [Fact p.Prime] in
theorem witt_evaluation_eq_finsupp_sum (ξ : PolynomialElimination_2.WittCoordinateLift p ι K) (x : PolynomialElimination_2.Mat_100 dep →₀ V) : eigenvalue_valuation_eq_of_integral_left_mul ξ x = x.sum fun I v => aeval_preserves_congruence ξ I • v := rfl

omit [Fact p.Prime] in
theorem eval_finsupp_single (ξ : PolynomialElimination_2.WittCoordinateLift p ι K) (I : PolynomialElimination_2.Mat_100 dep) (v : V) : eigenvalue_valuation_eq_of_integral_left_mul ξ (Finsupp.single I v) = aeval_preserves_congruence ξ I • v := by
  rw [witt_evaluation_eq_finsupp_sum]
  exact Finsupp.sum_single_index (smul_zero _)

omit [Fact p.Prime] in
theorem weighted_eval_on_finset (ξ : PolynomialElimination_2.WittCoordinateLift p ι K) (s : Finset (PolynomialElimination_2.Mat_100 dep)) (f : PolynomialElimination_2.Mat_100 dep → V) (h : ∀ I, f I ≠ 0 → I ∈ s) :
    eigenvalue_valuation_eq_of_integral_left_mul ξ (Finsupp.onFinset s f h) = ∑ I ∈ s, aeval_preserves_congruence ξ I • f I := by
  rw [witt_evaluation_eq_finsupp_sum, Finsupp.onFinset_sum _ fun _ => smul_zero _]

omit [Fact p.Prime] in
theorem map_range_commutes_eigenvalue (φ : V →ₗ[K] V') (ξ : PolynomialElimination_2.WittCoordinateLift p ι K) (x : PolynomialElimination_2.Mat_100 dep →₀ V) :
    φ (eigenvalue_valuation_eq_of_integral_left_mul ξ x) = eigenvalue_valuation_eq_of_integral_left_mul ξ (Finsupp.mapRange φ (map_zero φ) x) := by
  rw [witt_evaluation_eq_finsupp_sum, witt_evaluation_eq_finsupp_sum, Finsupp.sum_mapRange_index fun _ => smul_zero _, map_finsuppSum]
  simp only [map_smul]

omit [Fact p.Prime] in
theorem valuation_eigenvalue_image_mem {N : Submodule K V} (φ : V' →ₗ[K] V) {x : PolynomialElimination_2.Mat_100 dep →₀ V'} (h : ∀ I, φ (x I) ∈ N)
    (ξ : PolynomialElimination_2.WittCoordinateLift p ι K) : φ (eigenvalue_valuation_eq_of_integral_left_mul ξ x) ∈ N := by
  rw [witt_evaluation_eq_finsupp_sum, map_finsuppSum]
  exact N.sum_mem fun I _ => by simpa only [map_smul] using N.smul_mem _ (h I)

theorem eval_zero_eq_constant (x : PolynomialElimination_2.Mat_100 dep →₀ V) : eigenvalue_valuation_eq_of_integral_left_mul (0 : PolynomialElimination_2.WittCoordinateLift p ι K) x = x 0 := by
  classical
  rw [witt_evaluation_eq_finsupp_sum, Finsupp.sum_eq_single 0]
  · rw [aeval_preserves_congruence, PolynomialElimination_2.finite_place_approximation, constantCoeff_monomial, ite_eq_left rfl, one_smul]
  · intro I _ hI
    rw [aeval_preserves_congruence, PolynomialElimination_2.finite_place_approximation, constantCoeff_monomial, ite_eq_right hI, zero_smul]
  · intro _
    exact smul_zero _

def cont_diff_at_smul_fderiv_apply (Q : PolynomialElimination_2.Pol_101 K dep) (v : V) : PolynomialElimination_2.Mat_100 dep →₀ V :=
  Finsupp.onFinset Q.support (fun I => Q.coeff I • v) fun _ h => mem_support_iff.2 (left_ne_zero_of_smul h)

theorem jacobian_coordinate_eq_coeff_smul (Q : PolynomialElimination_2.Pol_101 K dep) (v : V) (I : PolynomialElimination_2.Mat_100 dep) : cont_diff_at_smul_fderiv_apply Q v I = Q.coeff I • v := rfl

omit [Fact p.Prime] in
theorem eval_polynomial_vector (ξ : PolynomialElimination_2.WittCoordinateLift p ι K) (Q : PolynomialElimination_2.Pol_101 K dep) (v : V) : eigenvalue_valuation_eq_of_integral_left_mul ξ (cont_diff_at_smul_fderiv_apply Q v) = PolynomialElimination_2.ev K dep ξ Q • v := by
  rw [cont_diff_at_smul_fderiv_apply, weighted_eval_on_finset]
  conv_rhs => rw [Q.as_sum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [smul_smul, mul_comm, ← smul_eq_mul (Q.coeff I), ← map_smul, smul_monomial, smul_eq_mul, mul_one]

def shift (p : ℕ) [Fact p.Prime] (a : PolynomialElimination_2.Mat_100 dep) (Q : PolynomialElimination_2.Pol_101 K dep) (v : V) : PolynomialElimination_2.Mat_100 dep →₀ PolynomialElimination_2.Mat_100 dep →₀ V :=
  Finsupp.onFinset (PolynomialElimination_2.eventually_distance_bound_of_rationality p dep K Q).support (fun J => cont_diff_at_smul_fderiv_apply (monomial a 1 * PolynomialElimination_2.D p K J Q) v) fun J h =>
    mem_support_iff.2 fun h0 => h (by ext I; simp [jacobian_coordinate_eq_coeff_smul, PolynomialElimination_2.derivation_eq_sum_pderiv_1, h0])

theorem twisted_shift_apply (a J I : PolynomialElimination_2.Mat_100 dep) (Q : PolynomialElimination_2.Pol_101 K dep) (v : V) :
    shift p a Q v J I = (monomial a 1 * PolynomialElimination_2.D p K J Q).coeff I • v := rfl

theorem translate_polynomial_eval_smul (ξ ε : PolynomialElimination_2.WittCoordinateLift p ι K) (a : PolynomialElimination_2.Mat_100 dep) (Q : PolynomialElimination_2.Pol_101 K dep) (v : V) :
    eigenvalue_valuation_eq_of_integral_left_mul ξ (eigenvalue_valuation_eq_of_integral_left_mul ε (shift p a Q v)) = (aeval_preserves_congruence ξ a * PolynomialElimination_2.ev K dep (ξ + ε) Q) • v := by
  rw [shift, weighted_eval_on_finset, map_sum, PolynomialElimination_2.exists_eval_sub_eq_sum ξ ε Q subset_rfl, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, eval_polynomial_vector, smul_smul, map_mul]
  congr 1
  ring

omit [Fact p.Prime] in
theorem refinement_add [DecidableEq ι] (a b : PolynomialElimination_2.Mat_100 dep) : PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p (a + b) = PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p a + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p b :=
  funext fun _ => map_add _ _ _

theorem valuation_weight_add [DecidableEq ι] {a b J I : PolynomialElimination_2.Mat_100 dep} {v : V} (h : shift p a (monomial b (1 : K)) v J I ≠ 0) :
    PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p a + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p b = PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p J := by
  have h1 : I ∈ (monomial a (1 : K) * PolynomialElimination_2.D p K J (monomial b 1)).support :=
    mem_support_iff.2 (left_ne_zero_of_smul h)
  obtain ⟨a', ha', I', hI', rfl⟩ := Finset.mem_add.1 (support_mul _ _ h1)
  obtain ⟨b', hb', e⟩ := PolynomialElimination_2.exists_support_of_derivative_support hI'
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), refinement_add, add_assoc, ← e,
    Finset.mem_singleton.1 (support_monomial_subset hb')]

variable [Infinite K]

omit [Fact p.Prime] in
private theorem eq_zero_of_eval_zero {Q : PolynomialElimination_2.Pol_101 K dep} (h : ∀ ξ : PolynomialElimination_2.WittCoordinateLift p ι K, PolynomialElimination_2.ev K dep ξ Q = 0) : Q = 0 := by
  refine MvPolynomial.funext fun x => ?_
  let ξ : PolynomialElimination_2.WittCoordinateLift p ι K := fun l => WittVector.mk p fun j => if h : j < dep l then x ⟨(l, j), h⟩ else 0
  have hξ : PolynomialElimination_2.ev K dep ξ = aeval x := by
    refine algHom_ext fun v => ?_
    rw [PolynomialElimination_2.ev_variable, aeval_X]
    simp only [ξ, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have := h ξ
  rw [hξ] at this
  rw [map_zero]
  exact this

omit [Fact p.Prime] in
theorem local_approximation_of_place_bounds (φ : V →ₗ[K] V') {x : PolynomialElimination_2.Mat_100 dep →₀ V} (h : ∀ ξ : PolynomialElimination_2.WittCoordinateLift p ι K, φ (eigenvalue_valuation_eq_of_integral_left_mul ξ x) = 0)
    (I : PolynomialElimination_2.Mat_100 dep) : φ (x I) = 0 := by
  classical
  rw [← Module.forall_dual_apply_eq_zero_iff K]
  intro ℓ
  have h0 : (∑ L ∈ x.support, monomial L (ℓ (φ (x L))) : PolynomialElimination_2.Pol_101 K dep) = 0 := by
    refine eq_zero_of_eval_zero (p := p) fun ξ => ?_
    rw [← map_zero ℓ, ← h ξ, witt_evaluation_eq_finsupp_sum, Finsupp.sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  have h1 := congrArg (fun Q : PolynomialElimination_2.Pol_101 K dep => Q.coeff I) h0
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  split_ifs at h1 with hI
  · exact h1
  · rw [Finsupp.notMem_support_iff.1 hI, map_zero, map_zero]

omit [Fact p.Prime] in
theorem etale_eval_mem_minimal_prime {N : Submodule K V} (φ : V' →ₗ[K] V) {x : PolynomialElimination_2.Mat_100 dep →₀ V'}
    (h : ∀ ξ : PolynomialElimination_2.WittCoordinateLift p ι K, φ (eigenvalue_valuation_eq_of_integral_left_mul ξ x) ∈ N) (I : PolynomialElimination_2.Mat_100 dep) : φ (x I) ∈ N :=
  (Submodule.Quotient.mk_eq_zero N).1 <|
    local_approximation_of_place_bounds (N.mkQ ∘ₗ φ) (fun ξ => (Submodule.Quotient.mk_eq_zero N).2 (h ξ)) I

omit [Fact p.Prime] in
theorem valuation_eigenvalue_injective {x y : PolynomialElimination_2.Mat_100 dep →₀ V} (h : ∀ ξ : PolynomialElimination_2.WittCoordinateLift p ι K, eigenvalue_valuation_eq_of_integral_left_mul ξ x = eigenvalue_valuation_eq_of_integral_left_mul ξ y) : x = y := by
  refine sub_eq_zero.1 (Finsupp.ext fun I => ?_)
  exact local_approximation_of_place_bounds (p := p) (LinearMap.id (R := K)) (x := x - y)
    (fun ξ => by rw [map_sub, h, sub_self, map_zero]) I

end Ari_102.Pri_101.prime_power_bound_condition.MultivariateSpecialization
