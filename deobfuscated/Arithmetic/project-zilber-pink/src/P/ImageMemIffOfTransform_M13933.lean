import P.EmbeddingWeightHypotheses_M35156
import P.ExistsFixedTripotentOfIdempotent_M36311
import P.EventuallyAndOfFieldExtensions_M68073
import P.ExistsUniformTraceBound_M21989

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.N
open Matrix Complex Filter Topology finite_scale_index finite_scale_index.N finite_scale_index.N.AnalyticDerivatives finite_scale_index.fib_100.BoundedMatrixComparison PeriodDomainRepresentation
open SiegelGeometry (WittCoordinateLift HomogeneousEliminationData exi_130)
open SiegelGeometry.Count_1 (matrix_intertwines_complexification)
open finite_scale_index.N.AnalyticPolynomialMaps (polynomial_function_subalgebra field_range_le_of_ratios_generate)

section
variable {D D' E : IsHypersurfacePresentation} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : fib_100.analytic_polynomial_principle e) {a : transform_compatible D.n ℂ} {b : transform_compatible D'.n ℂ}
theorem relation_bilinear {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {a : X → transform_compatible D.n ℂ} {b : X → transform_compatible D'.n ℂ} (u : theta_conjugation_relation 𝓡 a) (v : theta_conjugation_relation 𝓡 b) :
    theta_conjugation_relation 𝓡 fun x => bilinear_operation_bound ℂ e (a x, b x) := fun i j => by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j <;> simp only [block_diagonal_apply]
  exacts [u i j, zero_mem _, zero_mem _, v i j]
theorem forall_combined_family_iff {α : Type} {x : complex_coordinate_condition D.n α} {x' : complex_coordinate_condition D'.n α} {P : α → Prop} (u : ∀ i, P (x i)) (v : ∀ i, P (x' i)) (i : Fin E.n) :
    P (bound_succ_of_transfer e x x' i) := by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> rw [transfer_eval_product_index]
  exacts [u i, v i]
include h
theorem product_field_automorphism_pair (u : ProductFieldAutomorphism D a) (v : ProductFieldAutomorphism D' b) : ProductFieldAutomorphism E (bilinear_operation_bound ℂ e (a, b)) := ⟨by rw [det_block_diagonal]; exact u.1.mul v.1, fun z => by
  obtain ⟨x, x', rfl⟩ := exists_split_fin_vector e z
  rw [block_mul_vec_pair, ad_paired_coordinates h, ad_paired_coordinates h, ← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, u.2, v.2]⟩
theorem block_diagonal_pairing {x y x' y'} (u : real_pair_transform_condition D a x y) (v : real_pair_transform_condition D' b x' y') : real_pair_transform_condition E (bilinear_operation_bound ℂ e (a, b)) (bound_succ_of_transfer e x x') (bound_succ_of_transfer e y y') :=
  ⟨(mem_product_domain_iff h _ _).2 ⟨u.1, v.1⟩, by rw [product_coordinate_map_pair h, block_map_preserves_pairing, block_map_preserves_pairing, block_mul_vec_pair, transfer_sub, block_mul_vec_pair, u.2, v.2]⟩
end

variable {g r K : ℕ} {B : PeriodDomainRepresentation g} {α α' κ κ' : Type}
def restrict_witt_coordinates : WittCoordinateLift (g + r) →ₗ[ℂ] WittCoordinateLift g := ⟨⟨is_admissible_matrix.local_component_lifting, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def optional_label_branch {G : ℕ} : WittCoordinateLift G →ₗ[ℂ] is_admissible_matrix.double_block_equiv G → ℂ := ⟨⟨is_admissible_matrix.zpow_mul_mem_padic_int_iff, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def trace_bound_sum_left {V : Type} [AddCommGroup V] [Module ℂ V] (A : V →ₗ[ℂ] κ → ℂ) (A' : V →ₗ[ℂ] κ' → ℂ) : V →ₗ[ℂ] κ ⊕ κ' → ℂ :=
  ⟨⟨fun x => Sum.elim (A x) (A' x), fun x y => funext (Sum.rec (congrFun (A.map_add x y)) (congrFun (A'.map_add x y)))⟩,
    fun c x => funext (Sum.rec (congrFun (A.map_smul c x)) (congrFun (A'.map_smul c x)))⟩
theorem image_mem_iff_of_transform {x : B.P r} (h : x ∈ B.X r) : B.image_kernel_factorizations x ∈ B.E.X := (B.prod_map_permuted_ratio.2.1 _ _).2 ⟨B.real_bound_of_theta_relations.2.2.2.2.1.1 h.1.2, h.2⟩

structure ThetaCoordinateChart (Θ : B.P r → α → ℂ) (X : (Fin K → ℂ) → B.P r) (Λ : (Fin K → ℂ) →ₗ[ℂ] WittCoordinateLift (g + r)) (z₀ : complex_coordinate_condition B.E.n ℝ)
    (G : (Fin K → ℂ) → transform_compatible B.E.n ℂ) (Z : (Fin K → ℂ) →ₗ[ℂ] complex_coordinate_condition B.E.n ℂ) (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) (PeriodGrowthBounds : (Fin K → ℂ) → Prop)
    (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (F : (Fin K → ℂ) → α → ℂ) : Prop where
  mem : z₀ ∈ B.E.X
  fst : ∀ ζ, (X ζ).1 = Λ ζ
  int : (∀ ζ, complex_coordinate_admissibility ζ → ∀ a b, Λ ζ a b ∈ (⊥ : Subring ℂ)) ∧ linear_map_analytic_condition Z ∧ linear_map_analytic_condition A
  pm : ∀ (σ : Type) ζ, local_section_family_1 (polynomial_function_subalgebra σ) ζ → theta_conjugation_relation (polynomial_function_subalgebra σ) (fun x => G (ζ x)) ∧ matrix_function_bound (polynomial_function_subalgebra σ) fun x => PeriodGrowthBounds (ζ x)
  aut : ∀ ζ, ProductFieldAutomorphism B.E (G ζ)
  add : ∀ ζ s, A s = 0 → G (ζ + s) = B.E.e2 (Z s) * G ζ ∧ (PeriodGrowthBounds ζ → PeriodGrowthBounds (ζ + s))
  box : ∀ ζ ∈ 𝔉, Box c ζ ∧ (∀ k, ‖A ζ k‖ ≤ c) ∧ ‖Z ζ + (2 * I) • block_mem_lie_algebra_iff (B.image_kernel_factorizations (X ζ))‖ ≤ c ∧ PeriodGrowthBounds ζ
  analytic_at_orbit_coordinates : ∀ ζ : ℂ → Fin K → ℂ, AnalyticAt ℂ ζ 0 → ζ 0 ∈ 𝔉 → AnalyticAt ℂ (fun s => smooth_transition_chain_rule (X (ζ s))) 0 ∧ ∀ᶠ s in 𝓝 0,
    X (ζ s) ∈ B.X r ∧ real_pair_transform_condition B.E (G (ζ s)) z₀ (B.image_kernel_factorizations (X (ζ s))) ∧ HomogeneousEliminationData (F (matrix_intertwines_complexification (ζ s))) (Θ (X (ζ s))) ∧
      (PeriodGrowthBounds (ζ s) → X (ζ s) = X (ζ 0) → ζ s = ζ 0)
  ana_103 : ∀ q ∈ closure (matrix_intertwines_complexification '' 𝔉), local_section_family_1 (analytic_at_subalgebra q) F
def local_section_transform (Θ : B.P r → α → ℂ) (𝔊 : Set (B.P r)) : Prop := ∃ (K : ℕ) (κ : Type) (_ : Fintype κ), ∃ X Λ z₀ G Z A PeriodGrowthBounds 𝔉 c F,
  ThetaCoordinateChart (K := K) (κ := κ) Θ X Λ z₀ G Z A PeriodGrowthBounds 𝔉 c F ∧ 𝔊 ⊆ X '' 𝔉

theorem coordinate_restriction_on_closure {K' : ℕ} (e : Fin K' → Fin K) {𝔉 : Set (Fin K → ℂ)} {h_arg_7054 : Set (Fin K' → ℂ)} {F : (Fin K' → ℂ) → α → ℂ}
    (h : ∀ q ∈ closure (matrix_intertwines_complexification '' h_arg_7054), local_section_family_1 (analytic_at_subalgebra q) F) (s : ∀ ζ ∈ 𝔉, ζ ∘ e ∈ h_arg_7054) : ∀ q ∈ closure (matrix_intertwines_complexification '' 𝔉),
      local_section_family_1 (analytic_at_subalgebra q) fun q => F (q ∘ e) := fun q hq i => by
  have a : ∀ q, AnalyticAt ℂ (fun q : Fin K → ℂ => q ∘ e) q := fun q => analytic_germ_iff_analytic_at.1 fun j => analytic_germ_iff_analytic_at.2 analyticAt_id (e j)
  exact AnalyticAt.comp (g := fun q => F q i) (h _ (map_mem_closure (continuous_iff_continuousAt.2 fun q => (a q).continuousAt) hq
    (Set.forall_mem_image.2 fun ζ m => ⟨_, s ζ m, rfl⟩)) i) (a q)

theorem polynomial_matrix_induction_step (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (mem_of_iterate_smul_relation : N.theta_locus_cardinality_criterion) {θ : WittCoordinateLift (g + r) → α → ℂ} {θ' : complex_coordinate_condition B.D.n ℝ → α' → ℂ} {𝔊 h_arg_13473} (h : valuation_intertwining_error_le θ 𝔊) (h' : DirectSumDecomposition θ' h_arg_13473)
    {c₁ : ℝ} (hc : 0 < c₁) : local_section_transform (exists_generators_with_coordinate_ratios θ θ') {x : B.P r | x.1 ∈ 𝔊 ∧ x.2 ∈ h_arg_13473 ∧ is_admissible_matrix.period_matrix_bound_3 c₁ x.1} := by
  obtain ⟨K, κ, _, Λ, A, c₀, 𝔉, c, F, h, s⟩ := h
  obtain ⟨K', κ', _, x₀, G, Z, A', h_arg_7054, c', F', h', s'⟩ := h'
  obtain ⟨n, ν⟩ := exists_fixed_tripotent_of_idempotent B.real_bound_of_theta_relations
  obtain ⟨C, hC⟩ := ν.norm_sq_mul_pow_le_sum_of_squares c₁ hc
  obtain ⟨τ₀, t₀, -⟩ := B.real_bound_of_theta_relations.2.2.2.2.1.2.2 (AnalyticPolynomialMaps.frame_residual (D := B.LieDirectSumDecomposition))
  obtain ⟨b, exi_122, evr_100, blm_100, def_100, par_102⟩ : ∃ b : ℝ, 0 ≤ b ∧ c ≤ b ∧ c' ≤ b ∧ C ≤ b ∧ ‖c₀‖ ≤ b :=
    ⟨max (max 0 c) (max (max c' C) ‖c₀‖), by simp, by simp, by simp, by simp, by simp⟩
  let f : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.castAdd K')
  let f' : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.natAdd K)
  refine ⟨K + K', κ ⊕ κ', inferInstance, fun ζ => (Λ (f ζ), field_range_le_of_ratios_generate (G (f' ζ)) x₀), Λ ∘ₗ f, bound_succ_of_transfer B.e (B.π τ₀) x₀,
    fun ζ => bilinear_operation_bound ℂ B.e (B.LieDirectSumDecomposition.e2 (n (restrict_witt_coordinates (Λ (f ζ)) - τ₀)), G (f' ζ)), append_linear_map ℂ B.e ∘ₗ (n ∘ₗ restrict_witt_coordinates ∘ₗ Λ ∘ₗ f).prod (Z ∘ₗ f'),
    trace_bound_sum_left (A ∘ₗ f) (A' ∘ₗ f'), fun ζ => A (f ζ) = c₀, {ζ | f ζ ∈ 𝔉 ∧ f' ζ ∈ h_arg_7054 ∧ is_admissible_matrix.period_matrix_bound_3 c₁ (Λ (f ζ))}, b,
    fun q i => F (q ∘ Fin.castAdd K') i.1 * F' (q ∘ Fin.natAdd K) i.2, ⟨(mem_product_domain_iff B.prod_map_permuted_ratio _ _).2 ⟨ν.mem _ t₀, h'.mem⟩, fun _ => rfl,
      ⟨fun ζ z => h.int.1 _ fun _ => z _, fun ζ z => forall_combined_family_iff (P := (· ∈ (⊥ : Subring ℂ))) (ν.int _ ((h.auxiliary_polynomial_substitution_1 _).submatrix _)
        fun _ _ => h.int.1 _ (fun _ => z _) _ _) (h'.int.1 _ fun _ => z _), fun ζ z => Sum.rec (h.int.2 _ fun _ => z _)
          (h'.int.2 _ fun _ => z _)⟩, fun σ ζ p => ⟨relation_bilinear (local_section_family_1.e2 ?_) (h'.pm _ _ _ fun _ => p _), κ, inferInstance,
      fun x k => A (f (ζ x)) k - c₀ k, fun k => sub_mem (local_section_family_linear_map p (A ∘ₗ f) k) (local_section_family_1.const c₀ k), fun x => by
        simp only [sub_eq_zero, funext_iff]⟩, fun ζ => product_field_automorphism_pair B.prod_map_permuted_ratio ((weighted_projectors_mul_inverse _).1 _ (ν.nil _)) (h'.aut _), fun ζ t e => ?_,
      fun ζ m => ?_, fun ζ a m => ?_, fun q m i => mul_mem (coordinate_restriction_on_closure _ h.ana_103 (fun _ m => m.1) q m i.1)
        (coordinate_restriction_on_closure _ h'.ana_103 (fun _ m => m.2.1) q m i.2)⟩, fun x ⟨m, m', m''⟩ => ?_⟩
  · simp only [map_sub]
    exact fun k => sub_mem (local_section_family_linear_map p (n ∘ₗ restrict_witt_coordinates ∘ₗ Λ ∘ₗ f) k) (local_section_family_1.const (n τ₀) k)
  · have e1 : A (f t) = 0 := funext fun k => congrFun e (.inl k)
    refine ⟨?_, fun u => by simp only [map_add, e1, add_zero]; exact u⟩
    change _ = B.E.e2 (bound_succ_of_transfer B.e (n (restrict_witt_coordinates (Λ (f t)))) (Z (f' t))) * _
    rw [paired_embedding_apply B.prod_map_permuted_ratio, ← map_mul, Prod.mk_mul_mk, ← ν.add, ← h'.add _ _ (funext fun k => congrFun e (.inr k)), map_add, map_add,
      map_add, map_add, add_comm (restrict_witt_coordinates _), add_sub_assoc]
  · obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := h.box _ m.1
    obtain ⟨v1, v2, v3, -⟩ := h'.box _ m.2.1
    refine ⟨Fin.addCases (fun j => ⟨(mem_subfield_of_algebraic_sequence j).1, (mem_subfield_of_algebraic_sequence j).2.trans evr_100⟩) fun j => ⟨(v1 j).1, (v1 j).2.trans blm_100⟩, Sum.rec
      (fun k => ((congrArg norm (congrFun u1 k)).trans_le (norm_le_pi_norm c₀ k)).trans par_102) fun k => (v2 k).trans blm_100, ?_, u1⟩
    change ‖bound_succ_of_transfer B.e (n (restrict_witt_coordinates (Λ (f ζ)))) (Z (f' ζ)) + (2 * I) • block_mem_lie_algebra_iff (bound_succ_of_transfer B.e _ _)‖ ≤ b
    rw [block_map_preserves_pairing, smul_paired_vector, paired_vector_add]
    exact (pi_norm_le_iff_of_nonneg exi_122).2 (forall_combined_family_iff (P := (‖·‖ ≤ b)) (fun i => (norm_le_pi_norm _ i).trans ((hC _ m.2.2.2.1).trans def_100))
      fun i => (norm_le_pi_norm _ i).trans (v3.trans blm_100))
  · have p := analytic_germ_iff_analytic_at.2 a
    have p1 := local_section_family_linear_map p (optional_label_branch ∘ₗ Λ ∘ₗ f)
    obtain ⟨d1, d2⟩ := AnalyticPolynomialMaps.analytic_at_orbit_coordinates weighted_projectors_mul_inverse h'.mem mem_of_iterate_smul_relation (h'.pm _ _ _ (local_section_family_linear_map p f')) (fun _ => h'.aut _) (h'.box _ m.2.1).2.2.2
    refine ⟨analytic_germ_iff_analytic_at.1 (Sum.rec p1 (analytic_germ_iff_analytic_at.2 d1)), ?_⟩
    filter_upwards [d2, (analytic_germ_iff_analytic_at.1 (local_section_family_linear_map p f')).continuousAt.eventually (h'.loc _ m.2.1), eventually_all.2 fun i =>
      Metric.tendsto_nhds.1 (AnalyticAt.continuousAt (p1 i)) _ (show 0 < c₁ * c₁ / (g + 1) by positivity)] with t d3 analytic_complexity_bound valuation_bound_of_zero_free_polydisc
    have derivation_six_eq_zero : is_admissible_matrix.local_component_lifting (Λ (f (ζ t))) ∈ exi_130 g := ⟨(h.auxiliary_polynomial_substitution_1 _).submatrix _, SiegelGeometry.Count_1.positive_definite_imaginary_part_nearby (mul_pos hc hc) (directional_quadratic_estimate_1 hc m.2.2.2.1)
      ((h.auxiliary_polynomial_substitution_1 _).submatrix _) fun i j => (dist_eq_norm _ _).symm.trans_lt (valuation_bound_of_zero_free_polydisc (_, _))⟩
    obtain ⟨u, u0, u1⟩ := h.par (f (ζ t))
    obtain ⟨v, v0, v1⟩ := analytic_complexity_bound.2 _ d3
    refine ⟨⟨⟨h.auxiliary_polynomial_substitution_1 _, derivation_six_eq_zero⟩, d3.1⟩, block_diagonal_pairing B.prod_map_permuted_ratio (ν.tr _ t₀ _ derivation_six_eq_zero) d3, ⟨u * v, mul_ne_zero u0 v0, funext fun i => ?_⟩, fun k e =>
      funext (Fin.addCases (congrFun (h.inj k (h.box _ m.1).1 (congrArg Prod.fst e))) (congrFun (analytic_complexity_bound.1 ?_)))⟩
    · rw [exists_generators_with_coordinate_ratios, u1, v1]
      exact mul_mul_mul_comm _ _ _ _
    · rw [← show field_range_le_of_ratios_generate _ _ = field_range_le_of_ratios_generate _ _ from congrArg Prod.snd e]
      exact d3
  · obtain ⟨ζ, z, e⟩ := s m
    obtain ⟨ζ', z', e'⟩ := s' m'
    have e1 : f (Fin.addCases ζ ζ') = ζ := funext fun j => by simp [f]
    have e2 : f' (Fin.addCases ζ ζ') = ζ' := funext fun j => by simp [f']
    exact ⟨Fin.addCases ζ ζ', ⟨e1.symm ▸ z, e2.symm ▸ z', by rwa [e1, e]⟩, by simp only [e1, e2]; exact Prod.ext e e'⟩
end ArithmeticMatrix.N
