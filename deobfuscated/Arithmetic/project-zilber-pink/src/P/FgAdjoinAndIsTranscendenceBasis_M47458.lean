import P.EmbeddingWeightHypotheses_M35156
import P.ScaledSpanPowMulMem_M85523
import P.ExistsBoundedDegreeMap_M93542

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.T
open MvPolynomial finite_scale_index finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison
open Finsupp (degree mapDomain)
open SiegelGeometry (WittCoordinateLift HomogeneousEliminationData)
open SiegelGeometry.F (Closed_1 exists_valuation_comparison_family)
open is_admissible_matrix.C (local_congruence_of_intertwining monomial_mul_1 monomial_map_domain eval_monomial_eq_coeff_mul exists_bounded_degree_map)
variable {A A' κ κ' ι : Type} {X W : Set A}

abbrev sum_vanishes_iff_on_uniqueness_sets (a : κ → ℂ) (b : ι → ℂ) (i : κ × ι) : ℂ := a i.1 * b i.2
theorem coordinate_product_ne_zero {a : κ → ℂ} {b : ι → ℂ} (u : a ≠ 0) (v : b ≠ 0) : sum_vanishes_iff_on_uniqueness_sets a b ≠ 0 :=
  let ⟨i, u⟩ := Function.ne_iff.1 u
  let ⟨j, v⟩ := Function.ne_iff.1 v
  Function.ne_iff.2 ⟨(i, j), mul_ne_zero u v⟩
theorem homogeneous_elimination_sum {a a' : κ → ℂ} {b b' : ι → ℂ} : HomogeneousEliminationData a a' → HomogeneousEliminationData b b' → HomogeneousEliminationData (sum_vanishes_iff_on_uniqueness_sets a b) (sum_vanishes_iff_on_uniqueness_sets a' b') := by
  rintro ⟨s, u, rfl⟩ ⟨t, v, rfl⟩
  exact ⟨s * t, mul_ne_zero u v, funext fun _ => mul_mul_mul_comm _ _ _ _⟩
theorem coordinate_ratio_mem {K : Subfield ℂ} {a : κ → ℂ} {b : ι → ℂ} (u : ∀ i j, a i / a j ∈ K) (v : ∀ i j, b i / b j ∈ K) (i j) :
    sum_vanishes_iff_on_uniqueness_sets a b i / sum_vanishes_iff_on_uniqueness_sets a b j ∈ K := by
  rw [sum_vanishes_iff_on_uniqueness_sets, sum_vanishes_iff_on_uniqueness_sets, mul_div_mul_comm]
  exact mul_mem (u _ _) (v _ _)
theorem product_monomial_factor (a : κ → ℂ) (b : ι → ℂ) (d : κ × ι →₀ ℕ) :
    local_congruence_of_intertwining (sum_vanishes_iff_on_uniqueness_sets a b) d = local_congruence_of_intertwining a (mapDomain Prod.fst d) * local_congruence_of_intertwining b (mapDomain Prod.snd d) := by rw [monomial_map_domain, monomial_map_domain, ← monomial_mul_1]
theorem total_degree_map_le_2 (f : κ → ι) (d : κ →₀ ℕ) : degree (mapDomain f d) = degree d := by
  induction d using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, map_zero, map_zero]
  | add a b u v => rw [Finsupp.mapDomain_add, map_add, map_add, u, v]
  | single k e => simp
theorem sum_exponents_le_of_mem_support {P : MvPolynomial κ ℂ} {n : ℕ} (h : P.IsHomogeneous n) {d} (a : d ∈ P.support) : degree d = n :=
  by_contra fun n => mem_support_iff.1 a (h.coeff_eq_zero n)
theorem saturation_of_divisor_data {θ : A → κ → ℂ} : Closed_1 X (exists_valuation_comparison_family θ) W ↔ W ⊆ X ∧ ∀ p ∈ X, p ∉ W →
    ∃ (n : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous n ∧ (∀ q ∈ W, eval (θ q) P = 0) ∧ eval (θ p) P ≠ 0 := by
  refine ⟨?_, fun ⟨s, h⟩ => ⟨{f ∈ exists_valuation_comparison_family θ | ∀ q ∈ W, f q = 0}, fun _ h => h.1, subset_antisymm (fun q m => ⟨s m, fun f a => a.2 q m⟩)
    fun p m => by_contra fun n => let ⟨k, P, a, b, c⟩ := h p m.1 n; c (m.2 _ ⟨⟨k, P, a, fun _ => trivial, rfl⟩, b⟩)⟩⟩
  rintro ⟨T, s, rfl⟩
  refine ⟨fun _ h => h.1, fun p m n => by_contra fun c => n ⟨m, fun f a => by_contra fun z => c ?_⟩⟩
  obtain ⟨k, P, u, -, rfl⟩ := s a
  exact ⟨k, P, u, fun q h => h.2 _ a, z⟩
theorem exists_polynomial_lift_with_support {X' S : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} (c : Closed_1 X' (exists_valuation_comparison_family θ') S) (J : A → A') (f : κ' → κ) (s : W ⊆ X)
    (h : ∀ p ∈ X, J p ∈ X' ∧ (∀ i, θ p (f i) = θ' (J p) i) ∧ (p ∈ W ↔ J p ∈ S)) : Closed_1 X (exists_valuation_comparison_family θ) W := saturation_of_divisor_data.2 ⟨s, fun p m n => by
  obtain ⟨k, P, u, v, w⟩ := (saturation_of_divisor_data.1 c).2 _ (h p m).1 (mt (h p m).2.2.2 n)
  have e : ∀ q ∈ X, eval (θ q) (rename f P) = eval (θ' (J q)) P := fun q a =>
    (eval_rename _ _ _).trans (congrArg (eval · P) (funext (h q a).2.1))
  exact ⟨k, _, u.rename_isHomogeneous, fun q a => (e q (s a)).trans (v _ ((h q (s a)).2.2.1 a)), (e p m).trans_ne w⟩⟩
theorem closed_of_reindex {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (c : Closed_1 X (exists_valuation_comparison_family θ') W) (f : κ' → κ) (h : ∀ p i, θ p (f i) = θ' p i) :
    Closed_1 X (exists_valuation_comparison_family θ) W := exists_polynomial_lift_with_support c id f (saturation_of_divisor_data.1 c).1 fun p m => ⟨m, h p, Iff.rfl⟩
theorem generic_point_degree_comparison {τ : Type} (s : Finset τ) (Q : τ → MvPolynomial κ ℂ) (R : τ → MvPolynomial ι ℂ) {m n : ℕ}
    (h : ∀ t ∈ s, (Q t).IsHomogeneous m ∧ (R t).IsHomogeneous n) (i : κ) (j : ι) : ∃ G : MvPolynomial (κ × ι) ℂ,
    G.IsHomogeneous (m + n) ∧ ∀ a b, eval (sum_vanishes_iff_on_uniqueness_sets a b) G = b j ^ m * a i ^ n * ∑ t ∈ s, eval a (Q t) * eval b (R t) := by
  refine ⟨∑ t ∈ s, rename (·, j) (Q t) * rename (i, ·) (R t), IsHomogeneous.sum _ _ _ fun t a =>
    (h t a).1.rename_isHomogeneous.mul (h t a).2.rename_isHomogeneous, fun a b => ?_⟩
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t u => ?_
  rw [map_mul, eval_rename, eval_rename, show (sum_vanishes_iff_on_uniqueness_sets a b ∘ (·, j)) = b j • a from funext fun _ => mul_comm _ _,
    show (sum_vanishes_iff_on_uniqueness_sets a b ∘ (i, ·)) = a i • b from rfl, BoundedIntegralSolution.homogeneous_ideal_vanishes_smul (h t u).1, BoundedIntegralSolution.homogeneous_ideal_vanishes_smul (h t u).2]
  ring
theorem fg_adjoin_and_is_transcendence_basis (φ : A → κ → ℂ) {φ' : A → κ' → ℂ} {ψ : A → ι → ℂ} (s : W ⊆ X) (h : ∀ p ∈ X, p ∉ W → φ' p ≠ 0 ∧ ψ p ≠ 0 ∧
    ∃ (t : Finset (κ × ι →₀ ℕ)) (c : (κ × ι →₀ ℕ) → ℂ) (n m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧ (∀ d ∈ t, degree d = n ∧
      ∃ Q : MvPolynomial κ' ℂ, Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (φ' q) Q = μ q * local_congruence_of_intertwining (φ q) (mapDomain Prod.fst d)) ∧
      (∀ q ∈ W, ∑ d ∈ t, c d * local_congruence_of_intertwining (sum_vanishes_iff_on_uniqueness_sets (φ q) (ψ q)) d = 0) ∧ ∑ d ∈ t, c d * local_congruence_of_intertwining (sum_vanishes_iff_on_uniqueness_sets (φ p) (ψ p)) d ≠ 0) :
    Closed_1 X (exists_valuation_comparison_family fun p => sum_vanishes_iff_on_uniqueness_sets (φ' p) (ψ p)) W := saturation_of_divisor_data.2 ⟨s, fun p a b => by
  obtain ⟨u, v, t, c, n, m, μ, m0, k, z, z0⟩ := h p a b
  obtain ⟨i, u⟩ := Function.ne_iff.1 u
  obtain ⟨j, v⟩ := Function.ne_iff.1 v
  choose! k Q hQ complex_auxiliary_function_1 using k
  obtain ⟨G, hG, e⟩ := generic_point_degree_comparison t Q (fun d => monomial (mapDomain Prod.snd d) (c d))
    (fun d a => ⟨hQ d a, isHomogeneous_monomial _ ((total_degree_map_le_2 _ d).trans (k d a))⟩) i j
  have e' : ∀ q ∈ X, eval (sum_vanishes_iff_on_uniqueness_sets (φ' q) (ψ q)) G = ψ q j ^ m * φ' q i ^ n * (μ q * ∑ d ∈ t, c d * local_congruence_of_intertwining (sum_vanishes_iff_on_uniqueness_sets (φ q) (ψ q)) d) := fun q a => by
    rw [e, Finset.mul_sum _ _ (μ q)]
    exact congrArg _ (Finset.sum_congr rfl fun d b => by rw [complex_auxiliary_function_1 d b q a, eval_monomial_eq_coeff_mul, product_monomial_factor]; ring)
  exact ⟨_, G, hG, fun q w => by rw [e' q (s w), z q w, mul_zero, mul_zero],
    (e' p a).trans_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u)) (mul_ne_zero m0 z0))⟩⟩
theorem eval_eq_sum_coeff_mul_monomial_1 (y : κ → ℂ) (P : MvPolynomial κ ℂ) : eval y P = ∑ d ∈ P.support, P.coeff d * local_congruence_of_intertwining y d := eval_eq _ _

theorem bounded_generated_family_transfer (l : is_admissible_matrix.ComplexMatrixIdentities) (evr_100 : is_admissible_matrix.vector_submodule_of_matrix) {g r M : ℕ} {𝔲 : is_admissible_matrix.Sub r} (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) (t : A → WittCoordinateLift (g + r)) {ψ : A → ι → ℂ}
    (ht : ∀ p ∈ X, t p ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r ∧ ψ p ≠ 0) (st : ∀ p ∈ W, ∀ T ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) (t p), ∃ q ∈ W, t q = T ∧ ψ q = ψ p)
    (c : Closed_1 X (exists_valuation_comparison_family fun p => sum_vanishes_iff_on_uniqueness_sets (is_admissible_matrix.co M (t p)) (ψ p)) W) : Closed_1 X (exists_valuation_comparison_family fun p => sum_vanishes_iff_on_uniqueness_sets (D.θ (t p)) (ψ p)) W := by
  classical
  obtain ⟨s, c⟩ := saturation_of_divisor_data.1 c
  refine fg_adjoin_and_is_transcendence_basis (fun p => is_admissible_matrix.co M (t p)) s fun p a b => ⟨D.model.ne _ (ht p a).1, (ht p a).2, ?_⟩
  obtain ⟨n, P, hP, z, z0⟩ := c p a b
  rw [eval_eq_sum_coeff_mul_monomial_1, ← Finset.sum_fiberwise_of_maps_to fun d => Finset.mem_image_of_mem fun d => exists_bounded_degree_map 𝔲 (mapDomain Prod.fst d)] at z0
  obtain ⟨f, matrix_coordinate_polynomial_of_nondegenerate, z0⟩ := Finset.exists_ne_zero_of_sum_ne_zero z0
  obtain ⟨δ, m, n0, hj⟩ := D.gen _ (ht p a).1 ((P.support.filter fun d => exists_bounded_degree_map 𝔲 (mapDomain Prod.fst d) = f).image (mapDomain Prod.fst)) (by
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    exact fun d u d' u' => is_admissible_matrix.C.monomial_compatibility_of_equal_maps (by rw [total_degree_map_le_2, total_degree_map_le_2, sum_exponents_le_of_mem_support hP u.1, sum_exponents_le_of_mem_support hP u'.1]) (u.2.trans u'.2.symm))
  refine ⟨_, _, n, m, fun q => local_congruence_of_intertwining (is_admissible_matrix.co M (t q)) δ, is_admissible_matrix.C.monomial_ne_zero_iff.2 n0, fun d u => ⟨sum_exponents_le_of_mem_support hP (Finset.mem_filter.1 u).1, ?_⟩,
    fun q w => is_admissible_matrix.C.exists_weighted_homogeneous_polynomial _ _ _ (fun S => ?_) f matrix_coordinate_polynomial_of_nondegenerate, z0⟩
  · obtain ⟨j, hj⟩ := hj _ (Finset.mem_image_of_mem _ u)
    refine ⟨∏ i, .X (j i), by
      simpa using IsHomogeneous.prod Finset.univ (fun i => .X (j i)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _, fun q _ => ?_⟩
    rw [mul_comm, ← is_admissible_matrix.C.monomial_eval_add, hj, is_admissible_matrix.C.local_character_sum, map_prod]
    simp only [eval_X]; rfl
  · have m := (ht q (s w)).1
    obtain ⟨q', w', e1, e2⟩ := st q w _ ((is_admissible_matrix.C.mem_product_bottom_iff l D.symm m).ge ⟨_, S.toAdd.2, rfl⟩)
    rw [← z q' w', eval_eq_sum_coeff_mul_monomial_1, e1, e2]
    exact Finset.sum_congr rfl fun d _ => by
      rw [product_monomial_factor, product_monomial_factor, is_admissible_matrix.C.local_congruence_twist_eq_phase_mul l evr_100 m (is_admissible_matrix.C.symmetric_of_mem_extended_subspace D.symm S.toAdd.2), mul_assoc, mul_assoc (SiegelGeometry.ex _), mul_comm (_ * _)]; rfl

theorem product_theta_of_lie_height (x : LieHeightHypotheses) {D D' E : IsHypersurfacePresentation} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : analytic_polynomial_principle e) {M : ℕ} (ad_cube_apply_eq_ad_apply : 3 ∣ M) {κ₂ : Type} [Fintype κ]
    [Fintype κ'] [Fintype κ₂] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {θ' : complex_coordinate_condition D'.n ℝ → κ' → ℂ} {Θ : complex_coordinate_condition E.n ℝ → κ₂ → ℂ} {𝒯 h_arg_14064 𝒮} (B : D.Base M θ 𝒯)
    (B' : D'.Base M θ' h_arg_14064) (B₂ : E.Base M Θ 𝒮) (y : A → complex_coordinate_condition D.n ℝ) (y' : A → complex_coordinate_condition D'.n ℝ) {ψ : A → ι → ℂ}
    (hy : ∀ p ∈ X, y p ∈ D.X ∧ y' p ∈ D'.X ∧ ψ p ≠ 0) (c : Closed_1 X (exists_valuation_comparison_family fun p => sum_vanishes_iff_on_uniqueness_sets (Θ (bound_succ_of_transfer e (y p) (y' p))) (ψ p)) W) :
    Closed_1 X (exists_valuation_comparison_family fun p => sum_vanishes_iff_on_uniqueness_sets (sum_vanishes_iff_on_uniqueness_sets (θ (y p)) (θ' (y' p))) (ψ p)) W := by
  obtain ⟨s, c⟩ := saturation_of_divisor_data.1 c
  obtain ⟨k, com_109, transform_polynomial_pair⟩ := B.full
  obtain ⟨k', h_loc_20332, h_loc_5169⟩ := B'.full
  obtain ⟨l, -, even_coordinate_form⟩ := B₂.full
  refine fg_adjoin_and_is_transcendence_basis (fun p => Θ (bound_succ_of_transfer e (y p) (y' p))) s fun p a b => ?_
  have u := B.model.ne _ (hy p a).1
  have u' := B'.model.ne _ (hy p a).2.1
  obtain ⟨j, P, hP, z, z0⟩ := c p a b
  obtain ⟨i, v⟩ := Function.ne_iff.1 u
  obtain ⟨i', v'⟩ := Function.ne_iff.1 u'
  refine ⟨coordinate_product_ne_zero u u', (hy p a).2.2, (P ^ (k * k')).support, fun d => (P ^ (k * k')).coeff d, j * (k * k'), l * j * k' + l * j * k,
    fun q => θ' (y' q) i' ^ (l * j * k') * θ (y q) i ^ (l * j * k), mul_ne_zero (pow_ne_zero _ v') (pow_ne_zero _ v),
    fun d w => ⟨sum_exponents_le_of_mem_support (hP.pow _) w, ?_⟩, fun q w => by rw [← eval_eq_sum_coeff_mul_monomial_1, map_pow, z q w, zero_pow (mul_pos com_109 h_loc_20332).ne'],
    by rw [← eval_eq_sum_coeff_mul_monomial_1, map_pow]; exact pow_ne_zero _ z0⟩
  have f1 : E.OrthogonalTripotentDecomposition M (l * (j * (k * k'))) fun u => local_congruence_of_intertwining (Θ u) (mapDomain Prod.fst d) := (even_coordinate_form _ _).2 ⟨_, isHomogeneous_monomial 1
    ((total_degree_map_le_2 _ d).trans (sum_exponents_le_of_mem_support (hP.pow _) w)), fun _ _ => by rw [eval_monomial_eq_coeff_mul, one_mul]⟩
  have f2 := f1
  rw [show l * (j * (k * k')) = k * (l * j * k') by ring] at f1
  rw [show l * (j * (k * k')) = k' * (l * j * k) by ring] at f2
  obtain ⟨N, Q, R, ho, q⟩ := BoundedIntegralSolution.separately_polynomial_bound D.X D'.X θ θ' (fun p q => local_congruence_of_intertwining (Θ (bound_succ_of_transfer e p q)) (mapDomain Prod.fst d)) _ _
    (fun q hq => (transform_polynomial_pair _ _).1 (section_pullback_right h x.ch x.lv ad_cube_apply_eq_ad_apply f1 x.cone hq)) fun p hp => (h_loc_5169 _ _).1 (section_pullback_left h x.ch x.lv ad_cube_apply_eq_ad_apply f2 x.cone hp)
  obtain ⟨G, hG, h_loc_16674⟩ := generic_point_degree_comparison Finset.univ Q R (fun t _ => ho t) i i'
  exact ⟨G, hG, fun t w => (h_loc_16674 _ _).trans (congrArg _ (q _ (hy t w).1 _ (hy t w).2.1).symm)⟩
end ArithmeticMatrix.T
