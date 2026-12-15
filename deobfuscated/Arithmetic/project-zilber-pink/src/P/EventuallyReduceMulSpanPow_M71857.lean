import P.ModularCoordinateMem_M73197
import P.ExistsRingMapsWithNilpotentImages_M78705

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.J
open Matrix Complex Filter Topology finite_scale_index finite_scale_index.N finite_scale_index.N.AnalyticDerivatives finite_scale_index.fib_100.BoundedMatrixComparison PeriodDomainRepresentation ArithmeticMatrix.N Metric MvPolynomial
open SiegelGeometry (WittCoordinateLift HomogeneousEliminationData complex_family_growth)
open is_admissible_matrix (polynomial_sum_bound cone_add_add_swap)
open finite_scale_index.N.AnalyticPolynomialMaps (field_range_le_of_ratios_generate integral_generator_mod_prime)
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {α α' β : Type}

def evr_100 (T : WittCoordinateLift (g + g + (r + r))) : WittCoordinateLift (g + r) := T.submatrix (cone_add_add_swap g r g r ∘ .inl) (cone_add_add_swap g r g r ∘ .inl)
def blm_100 (T : WittCoordinateLift (g + g + (r + r))) : WittCoordinateLift (g + r) := T.submatrix (cone_add_add_swap g r g r ∘ .inr) (cone_add_add_swap g r g r ∘ .inr)
theorem recover_witt_coordinate (s T : WittCoordinateLift (g + r)) : evr_100 (polynomial_sum_bound s T) = s := by ext i j; simp [polynomial_sum_bound, evr_100]
theorem block_projection_glue (s T : WittCoordinateLift (g + r)) : blm_100 (polynomial_sum_bound s T) = T := by ext i j; simp [polynomial_sum_bound, blm_100]
def paired_witt_linear_map : (WittCoordinateLift (g + r) × WittCoordinateLift (g + r)) →ₗ[ℂ] WittCoordinateLift (g + g + (r + r)) where
  toFun p := polynomial_sum_bound p.1 p.2
  map_add' p q := by
    ext i j
    obtain ⟨i | i, rfl⟩ := (cone_add_add_swap g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (cone_add_add_swap g r g r).surjective j <;> simp [polynomial_sum_bound]
  map_smul' c p := by
    ext i j
    obtain ⟨i | i, rfl⟩ := (cone_add_add_swap g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (cone_add_add_swap g r g r).surjective j <;> simp [polynomial_sum_bound]
open Classical in
def paired_theta_value (θ : WittCoordinateLift (g + r) → α → ℂ) (T : WittCoordinateLift (g + g + (r + r))) (o : Option (α × α)) : ℂ :=
  o.elim (if T = polynomial_sum_bound (evr_100 T) (blm_100 T) then 0 else 1) fun i => θ (evr_100 T) i.1 * θ (blm_100 T) i.2
theorem paired_theta_intertwining_bound {θ : WittCoordinateLift (g + r) → α → ℂ} {𝔊 h_arg_13473} (h : valuation_intertwining_error_le θ 𝔊) (h' : valuation_intertwining_error_le θ h_arg_13473) : valuation_intertwining_error_le (paired_theta_value θ) {T | ∃ s ∈ 𝔊, ∃ p ∈ h_arg_13473, T = polynomial_sum_bound s p} := by
  obtain ⟨K, κ, _, Λ, A, c₀, 𝔉, c, F, h, s⟩ := h
  obtain ⟨K', κ', _, Λ', A', h_loc_21981, h_arg_7054, c', F', h', s'⟩ := h'
  let f : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.castAdd K')
  let f' : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.natAdd K)
  refine ⟨K + K', κ ⊕ κ', inferInstance, paired_witt_linear_map ∘ₗ (Λ ∘ₗ f).prod (Λ' ∘ₗ f'), trace_bound_sum_left (A ∘ₗ f) (A' ∘ₗ f'), Sum.elim c₀ h_loc_21981,
    {ζ | f ζ ∈ 𝔉 ∧ f' ζ ∈ h_arg_7054}, max c c', fun q o => o.elim 0 fun i => F (q ∘ Fin.castAdd K') i.1 * F' (q ∘ Fin.natAdd K) i.2,
    ⟨⟨fun ζ z i j => ?_, fun ζ z => Sum.rec (h.int.2 _ fun _ => z _) (h'.int.2 _ fun _ => z _)⟩,
      fun ζ => (IsSymm.fromBlocks (h.auxiliary_polynomial_substitution_1 _) transpose_zero (h'.auxiliary_polynomial_substitution_1 _)).submatrix _, fun ζ u ζ' v e => ?_, fun ζ m => ?_, fun ζ => ?_,
      fun q m o => o.rec (zero_mem _) fun i => mul_mem (coordinate_restriction_on_closure _ h.ana_103 (fun _ m => m.1) q m i.1) (coordinate_restriction_on_closure _ h'.ana_103 (fun _ m => m.2) q m i.2)⟩,
    ?_⟩
  · have u := h.int.1 (f ζ) fun _ => z _
    have v := h'.int.1 (f' ζ) fun _ => z _
    change polynomial_sum_bound (Λ (f ζ)) (Λ' (f' ζ)) i j ∈ _
    obtain ⟨i | i, rfl⟩ := (cone_add_add_swap g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (cone_add_add_swap g r g r).surjective j <;>
      simp only [polynomial_sum_bound, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    exacts [u i j, zero_mem _, zero_mem _, v i j]
  · obtain ⟨e1, e2⟩ := polynomial_sum_injective e
    exact funext (Fin.addCases (congrFun (h.inj (funext fun k => congrFun u (.inl k)) (funext fun k => congrFun v (.inl k)) e1))
      (congrFun (h'.inj (funext fun k => congrFun u (.inr k)) (funext fun k => congrFun v (.inr k)) e2)))
  · obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := h.box _ m.1
    obtain ⟨v1, v2⟩ := h'.box _ m.2
    exact ⟨funext (Sum.rec (congrFun u1) (congrFun v1)), Fin.addCases (fun j => ⟨(mem_subfield_of_algebraic_sequence j).1, (mem_subfield_of_algebraic_sequence j).2.trans (le_max_left _ _)⟩)
      fun j => ⟨(v2 j).1, (v2 j).2.trans (le_max_right _ _)⟩⟩
  · obtain ⟨u, u0, u1⟩ := h.par (f ζ)
    obtain ⟨v, v0, v1⟩ := h'.par (f' ζ)
    refine ⟨u * v, mul_ne_zero u0 v0, funext fun o => ?_⟩
    change paired_theta_value θ (polynomial_sum_bound (Λ (f ζ)) (Λ' (f' ζ))) o = _
    rw [paired_theta_value, recover_witt_coordinate, block_projection_glue, if_pos rfl, u1, v1]
    exact o.rec (mul_zero _).symm fun i => mul_mul_mul_comm _ _ _ _
  · rintro _ ⟨p, m, p', m', rfl⟩
    obtain ⟨ζ, z, rfl⟩ := s m
    obtain ⟨ζ', z', rfl⟩ := s' m'
    have e1 : f (Fin.addCases ζ ζ') = ζ := funext fun j => by simp [f]
    have e2 : f' (Fin.addCases ζ ζ') = ζ' := funext fun j => by simp [f']
    exact ⟨Fin.addCases ζ ζ', ⟨e1.symm ▸ z, e2.symm ▸ z'⟩, congrArg₂ polynomial_sum_bound (congrArg Λ e1) (congrArg Λ' e2)⟩
section
variable {D D' E : IsHypersurfacePresentation} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (q : fib_100.analytic_polynomial_principle e)
include q
theorem pair_transform_components {a b x y x' y'} (u : real_pair_transform_condition E (bilinear_operation_bound ℂ e (a, b)) (bound_succ_of_transfer e x x') (bound_succ_of_transfer e y y')) : real_pair_transform_condition D a x y ∧ real_pair_transform_condition D' b x' y' := by
  have v := u.2
  rw [product_coordinate_map_pair q, block_map_preserves_pairing, block_map_preserves_pairing, block_mul_vec_pair, transfer_sub, block_mul_vec_pair, pair_eq_pair_iff_1] at v
  exact ⟨⟨((mem_product_domain_iff q _ _).1 u.1).1, v.1⟩, ((mem_product_domain_iff q _ _).1 u.1).2, v.2⟩
theorem coordinate_ratio_generator_bound (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) {θ : complex_coordinate_condition D.n ℝ → α → ℂ} {θ' : complex_coordinate_condition D'.n ℝ → α' → ℂ} {𝔊 h_arg_13473} (h : DirectSumDecomposition θ 𝔊) (h' : DirectSumDecomposition θ' h_arg_13473) :
    DirectSumDecomposition (fib_100.exists_generators_with_coordinate_ratios e θ θ') {y | ∃ a ∈ 𝔊, ∃ b ∈ h_arg_13473, y = bound_succ_of_transfer e a b} := by
  obtain ⟨K, κ, _, x₀, G, Z, A, 𝔉, c, F, h, s⟩ := h
  obtain ⟨K', κ', _, x₁, G', Z', A', h_arg_7054, c', F', h', s'⟩ := h'
  let f : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.castAdd K')
  let f' : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.natAdd K)
  obtain ⟨b, exi_122, evr_100, blm_100⟩ : ∃ b : ℝ, 0 ≤ b ∧ c ≤ b ∧ c' ≤ b := ⟨max 0 (max c c'), by simp, by simp, by simp⟩
  have m0 := (mem_product_domain_iff q _ _).2 ⟨h.mem, h'.mem⟩
  have t := fun ζ m ζ' m' => block_diagonal_pairing q (h.box ζ m).2.2.2 (h'.box ζ' m').2.2.2
  have valuation_bound_polynomial_eval := fun ζ m ζ' m' => integral_generator_mod_prime weighted_projectors_mul_inverse m0 (product_field_automorphism_pair q (h.aut _) (h'.aut _)) (t ζ m ζ' m')
  refine ⟨K + K', κ ⊕ κ', inferInstance, bound_succ_of_transfer e x₀ x₁, fun ζ => bilinear_operation_bound ℂ e (G (f ζ), G' (f' ζ)), append_linear_map ℂ e ∘ₗ (Z ∘ₗ f).prod (Z' ∘ₗ f'),
    trace_bound_sum_left (A ∘ₗ f) (A' ∘ₗ f'), {ζ | f ζ ∈ 𝔉 ∧ f' ζ ∈ h_arg_7054}, b, fun q i => F (q ∘ Fin.castAdd K') i.1 * F' (q ∘ Fin.natAdd K) i.2,
    ⟨m0, ⟨fun ζ z => forall_combined_family_iff (P := (· ∈ (⊥ : Subring ℂ))) (h.int.1 _ fun _ => z _) (h'.int.1 _ fun _ => z _),
      fun ζ z => Sum.rec (h.int.2 _ fun _ => z _) (h'.int.2 _ fun _ => z _)⟩,
      fun _ _ ζ p => relation_bilinear (h.pm _ _ _ fun _ => p _) (h'.pm _ _ _ fun _ => p _), fun ζ => product_field_automorphism_pair q (h.aut _) (h'.aut _),
      fun ζ t e => ?_, fun ζ m => ?_, fun p m => ?_, fun q m i => mul_mem (coordinate_restriction_on_closure _ h.ana_103 (fun _ m => m.1) q m i.1)
        (coordinate_restriction_on_closure _ h'.ana_103 (fun _ m => m.2) q m i.2)⟩, ?_⟩
  · change _ = E.e2 (bound_succ_of_transfer _ (Z (f t)) (Z' (f' t))) * _
    rw [paired_embedding_apply q, ← map_mul, Prod.mk_mul_mk, ← h.add _ _ (funext fun k => congrFun e (.inl k)),
      ← h'.add _ _ (funext fun k => congrFun e (.inr k)), map_add, map_add]
  · obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, -⟩ := h.box _ m.1
    obtain ⟨v1, v2, v3, -⟩ := h'.box _ m.2
    rw [valuation_bound_polynomial_eval _ m.1 _ m.2]
    refine ⟨Fin.addCases (fun j => ⟨(u1 j).1, (u1 j).2.trans evr_100⟩) fun j => ⟨(v1 j).1, (v1 j).2.trans blm_100⟩,
      Sum.rec (fun k => (mem_subfield_of_algebraic_sequence k).trans evr_100) fun k => (v2 k).trans blm_100, ?_, t _ m.1 _ m.2⟩
    change ‖bound_succ_of_transfer e (Z (f ζ)) (Z' (f' ζ)) + (2 * I) • block_mem_lie_algebra_iff (bound_succ_of_transfer e _ _)‖ ≤ b
    rw [block_map_preserves_pairing, smul_paired_vector, paired_vector_add]
    exact (pi_norm_le_iff_of_nonneg exi_122).2 (forall_combined_family_iff (P := (‖·‖ ≤ b)) (fun i => (norm_le_pi_norm _ i).trans (triple_sub_one_mul_eq_zero.trans evr_100))
      fun i => (norm_le_pi_norm _ i).trans (v3.trans blm_100))
  · rw [valuation_bound_polynomial_eval _ m.1 _ m.2]
    filter_upwards [f.continuous_of_finiteDimensional.continuousAt.eventually (h.loc _ m.1),
      f'.continuous_of_finiteDimensional.continuousAt.eventually (h'.loc _ m.2)] with ζ u v
    refine ⟨fun w => funext (Fin.addCases (congrFun (u.1 (pair_transform_components q w).1)) (congrFun (v.1 (pair_transform_components q w).2))), fun y w => ?_⟩
    obtain ⟨y, y', rfl⟩ := exists_split_fin_vector e y
    obtain ⟨u, u0, u1⟩ := u.2 _ (pair_transform_components q w).1
    obtain ⟨v, v0, v1⟩ := v.2 _ (pair_transform_components q w).2
    refine ⟨u * v, mul_ne_zero u0 v0, funext fun i => ?_⟩
    rw [fib_100.exists_generators_with_coordinate_ratios, transfer_inl, transfer_inr, u1, v1]
    exact mul_mul_mul_comm _ _ _ _
  · rintro _ ⟨p, m, p', m', rfl⟩
    obtain ⟨ζ, z, rfl⟩ := s m
    obtain ⟨ζ', z', rfl⟩ := s' m'
    have e1 : f (Fin.addCases ζ ζ') = ζ := funext fun j => by simp [f]
    have e2 : f' (Fin.addCases ζ ζ') = ζ' := funext fun j => by simp [f']
    exact ⟨Fin.addCases ζ ζ', ⟨e1.symm ▸ z, e2.symm ▸ z'⟩, by simp only [e1, e2]; exact valuation_bound_polynomial_eval _ z _ z'⟩
end

def OrthogonalParitySystem (Θ : B.P r → α → ℂ) (β : Type) (δ : ℕ) (ε : ℝ) (𝔊 : Set (B.P r)) : Prop := ∃ C : ℝ, ∀ (N : ℕ) (F : Finset (B.P r))
  (l : B.P r → B.L r) (f : β → MvPolynomial α ℂ), 1 ≤ N → (∀ k, ∃ e ≤ δ, (f k).IsHomogeneous e) →
    (∀ p ∈ F, p ∈ 𝔊 ∧ SmallRangeSequence (l p) p ∧ PolynomialExpressionBound (l p) N ∧ ∀ k, eval (Θ p) (f k) = 0) → C * (N : ℝ) ^ ε < F.card →
    ∃ p ∈ F, ∃ p' ∈ F, p ∈ analytic_sequence_of_auxiliary_hypotheses (l p') p' ∧ ∃ x : ℂ → B.P r, PowerSeriesIntegralModel x ∧ x 0 = p ∧ (∀ t ∈ ball (0 : ℂ) 1, ∀ k, eval (Θ (x t)) (f k) = 0) ∧
      ∀ k, lie_subspace_compatible k p → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ analytic_sequence_of_auxiliary_hypotheses k p) → complex_family_growth (1 + dyadic_quadratic_valuation_bound (k ⊓ l p') p) fun t => smooth_transition_chain_rule (x t)
variable {Θ : B.P r → α → ℂ} {δ : ℕ} {ε c : ℝ}
theorem OrthogonalParitySystem.exists_ring_model_of_galois_rat_func {n : Type} [Finite n] {𝔊 : n → Set (B.P r)} (h : ∀ i, OrthogonalParitySystem Θ β δ ε (𝔊 i)) {h_arg_13473 : Set (B.P r)}
    (hc : ∀ p ∈ h_arg_13473, ∃ i, p ∈ 𝔊 i) : OrthogonalParitySystem Θ β δ ε h_arg_13473 := by
  have := Fintype.ofFinite n
  choose C hC using h
  refine ⟨∑ i, C i, fun N F l f n1 hf hF hc' => ?_⟩
  obtain ⟨i, F', u, v, w⟩ := is_admissible_matrix.N.exists_fiber_sum_ge_div C (fun i p => p ∈ 𝔊 i) (fun p m => hc p (hF p m).1) hc'
  obtain ⟨p, m, p', m', k⟩ := hC i N F' l f n1 hf (fun p m => ⟨v p m, (hF p (u m)).2⟩) w
  exact ⟨p, u m, p', u m', k⟩
def ReductionCompatible (PP : Finset (matrix_transformation_group B.D.n)) (c : ℝ) (p : B.P r) : Prop := is_admissible_matrix.period_matrix_bound_3 c p.1 ∧ ∃ P ∈ PP, B.D.CompatibleValuationFamily P c p.2
variable {B₂ : PeriodDomainRepresentation (g + g)} (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n)
def sec_103 (s p : B.P r) : B₂.P (r + r) := (polynomial_sum_bound s.1 p.1, fib_100.thi_100 e s.2 p.2)
variable {e} [Fintype α] [Fintype β] (a : EmbeddingWeightHypotheses) (b : LieHeightHypotheses) (l1 : analytic_regularity_hypothesis_3) (exists_square_decomposition_of_quartic : analytic_hypothesis_2) (hc : 0 < c) (hε : 0 < ε)
include hc hε
theorem orthogonal_parity_of_theta_base (matrix_condition_of_fiber_hypotheses : finite_cover_by_compatible_pairs) (cn : analytic_coordinate_hypothesis) {θ : complex_coordinate_condition B.D.n ℝ → α → ℂ} {𝒯} (hM : 0 < M) (h3 : 3 ∣ M) (hθ : B.D.Base M θ 𝒯) (PP) :
    OrthogonalParitySystem (r := r) (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) β δ ε {p | ReductionCompatible PP c p} := by
  choose c' F u v w using fun P => matrix_condition_of_fiber_hypotheses g r B P c hc
  have := fun P => (v P).to_subtype
  exact OrthogonalParitySystem.exists_ring_model_of_galois_rat_func (fun i : Σ P : PP, F P => show OrthogonalParitySystem _ _ _ _ {p | CompatibleValuationFamily i.2.1.1 i.2.1.2 (c' i.1) p} from
    cn g r B M δ α β θ 𝒯 _ _ _ ε hM h3 hθ (u _) hε) fun p ⟨m, P, k, m'⟩ => let ⟨q, s, t⟩ := w P p m m'; ⟨⟨⟨P, k⟩, q, s⟩, t⟩
include a b l1 exists_square_decomposition_of_quartic
theorem exists_compatible_valuation_family_1 {𝔊} (h : local_section_transform Θ 𝔊) (P : matrix_transformation_group B.E.n) : OrthogonalParitySystem Θ β δ ε {p ∈ 𝔊 | is_admissible_matrix.period_matrix_bound_3 c p.1 ∧ B.E.CompatibleValuationFamily P c (B.image_kernel_factorizations p)} := by
  obtain ⟨C₁, e, c1, hd⟩ := exists_vector_of_small_range (r := r) a b P hc
  obtain ⟨m, hm⟩ : ∃ m, ∀ U (T : SiegelGeometry.WittCoordinateLift (g + r)), is_admissible_matrix.finite_evaluation_comparison U T < m ∧ is_admissible_matrix.matrix_comparison_of_valuative_condition U T < m := ⟨_ + _ + 1, fun U T =>
    ⟨Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_self_add), Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_add_self)⟩⟩
  obtain ⟨C, hC⟩ := prime_transform_condition.exists_ring_model_of_galois_rat_func (fun i : Fin m × Fin m => lie_102 (β := β) (δ := δ) a b h
    hc (show 0 < ε / (e + 2 : ℕ) by positivity) (i.1, i.2)) (h_arg_13473 := {q | q.1 ∈ 𝔊}) fun q h => ⟨(⟨_, (hm _ _).1⟩, ⟨_, (hm _ _).2⟩), h, rfl⟩
  refine ⟨C * C₁ ^ (ε / (e + 2 : ℕ)), fun N F l f n1 hf hF hcard => ?_⟩
  obtain ⟨_, hp, p', hp', Y, v, q, x, d, r1, r2, add_le_mul_add_div, rfl, mul_pow_add_sq_le, polynomial_comparison, diff_integral_of_matrix_bounds, differential_comparison⟩ := hC ⟨f, hf⟩ (C₁ * N ^ (e + 2)) F l
    (one_le_mul_of_one_le_of_one_le c1 (one_le_pow₀ (Nat.one_le_cast.2 n1))) (fun p m =>
      let ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := hF p m
      ⟨u1.1, u4, u1.2.1, mem_subfield_of_algebraic_sequence, hd N _ p n1 u1.2.1 u1.2.2 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero⟩) (by
      rwa [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg,
        mul_div_cancel₀ _ (by positivity), ← mul_assoc])
  obtain ⟨t1, t2⟩ := analytic_germ_growth_estimate a b l1 exists_square_decomposition_of_quartic r1 r2 add_le_mul_add_div mul_pow_add_sq_le polynomial_comparison diff_integral_of_matrix_bounds fun t m => (differential_comparison t m).2
  exact ⟨_, hp, p', hp', ((((l1 g r B).2 _ _).1 (hF p' hp').2.1).2 _).2 (((((l1 g r B).2 _ _).1 r2).2 _).1 t1), x, add_le_mul_add_div, rfl,
    fun t m => (differential_comparison t m).1, t2⟩
theorem fiber_coordinate_result (matrix_condition_of_fiber_hypotheses : finite_cover_by_compatible_pairs) (matrix_condition_of_embedding_and_fiber : valuation_extension_finite_matrix_condition) (q : fib_100.analytic_polynomial_principle e) {θ : complex_coordinate_condition B.D.n ℝ → α → ℂ} {𝒯} (hM : 0 < M) (h3 : 3 ∣ M) (hθ : B.D.Base M θ 𝒯) (PP) :
    OrthogonalParitySystem (exists_generators_with_coordinate_ratios (paired_theta_value (is_admissible_matrix.co M)) (fib_100.exists_generators_with_coordinate_ratios e θ θ)) β δ ε {z | ∃ s p : B.P r, ReductionCompatible PP c s ∧ ReductionCompatible PP c p ∧ z = sec_103 e s p} := by
  obtain ⟨n, _, 𝔊, g1, g2⟩ := valuation_cover_of_finite_family (g := g) (r := r) a.G.exists_chart_for_parameter_fiber a.G.analytic_comp_along_curve hM hc
  choose n' i' h_arg_13473 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial using exists_cover_by_direct_decompositions b.aut b.mem_of_iterate_smul_relation hM b.slice b.norm_sq_mul_pow_le_sum_of_squares b.analytic_exp_bound h3 hθ
  choose 𝒞 s1 s2 using fun P => b.exists_polynomial_relation_of_periodic B.D P c hc
  choose Q c' bracket_quadratic_form_le definable_formula_exists_arrays using fun P P' => matrix_condition_of_embedding_and_fiber _ _ _ e q P P' c hc
  choose c₂ F u v w using fun P P' => matrix_condition_of_fiber_hypotheses _ (r + r) B₂ (Q P P') _ (lt_min hc (bracket_quadratic_form_le P P'))
  have := fun P => (s1 P).to_subtype
  have := fun P P' => (v P P').to_subtype
  refine OrthogonalParitySystem.exists_ring_model_of_galois_rat_func (fun i : (n × n) × Σ P : PP × PP, ((Σ a : 𝒞 P.1, n' a) × Σ a : 𝒞 P.2, n' a) × F P.1 P.2 =>
    exists_compatible_valuation_family_1 a b l1 exists_square_decomposition_of_quartic (u i.2.1.1 i.2.1.2) hε (polynomial_matrix_induction_step b.aut b.mem_of_iterate_smul_relation (paired_theta_intertwining_bound (g1 i.1.1) (g1 i.1.2))
      (coordinate_ratio_generator_bound q b.aut (lift_compatibility_of_intertwining _ i.2.2.1.1.2) (lift_compatibility_of_intertwining _ i.2.2.1.2.2)) hc) i.2.2.2.1.1) ?_
  rintro _ ⟨s, p, ⟨m, P, k, t⟩, ⟨m', P', k', t'⟩, rfl⟩
  obtain ⟨⟨i, u1⟩, i₂, mem_subfield_of_algebraic_sequence⟩ := And.intro (g2 _ m) (g2 _ m')
  obtain ⟨⟨d, triple_sub_one_mul_eq_zero, u4⟩, d', h_loc_20248, h_loc_7277⟩ := And.intro (s2 P _ t) (s2 P' _ t')
  obtain ⟨⟨j, h_le_7867⟩, j', h_loc_9025⟩ := And.intro (level_subgroup_of_matrix_and_polynomial d _ u4) (level_subgroup_of_matrix_and_polynomial d' _ h_loc_7277)
  have m₂ := ((a.l.analytic_continuity_1 g r g r).1 _ _).2.1 c m m'
  obtain ⟨y, χ, y'⟩ := definable_formula_exists_arrays P P' _ _ t t'
  have c0 := lt_min hc (bracket_quadratic_form_le P P')
  obtain ⟨o, def_101, ist_100⟩ := w P P' (sec_103 e s p) ⟨m₂.1, (a.G.f.siegel_integral_data _).2.1 _ _ _ c0 (min_le_left _ _) m₂.2.1, m₂.2.2⟩
    ⟨y, χ, (a.G.f.type_a_root_relations _ Unit _ _ χ (bracket_quadratic_form_le P P') y').1 _ c0 (min_le_right _ _)⟩
  exact ⟨((i, i₂), ⟨(⟨P, k⟩, ⟨P', k'⟩), (⟨⟨d, triple_sub_one_mul_eq_zero⟩, j⟩, ⟨⟨d', h_loc_20248⟩, j'⟩), ⟨o, def_101⟩⟩), ⟨⟨_, u1, _, mem_subfield_of_algebraic_sequence, rfl⟩, ⟨_, h_le_7867, _, h_loc_9025, rfl⟩, m₂⟩, ist_100.1, ist_100.2.2⟩
end ArithmeticMatrix.J
