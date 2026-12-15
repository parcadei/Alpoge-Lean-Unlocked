import Mathlib
import P.MatrixTransformMul_M70692
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
variable {g r : ℕ}

section
variable {m n : Type} [Fintype m] [Fintype n]
theorem rational_projection_expansion (x : Matrix m n ℝ) : ∃ (ι : Type) (s : Finset ι) (b : ι → ℝ) (l : ι → ℝ →ₗ[ℚ] ℚ),
    x = ∑ k ∈ s, b k • exists_positive_trace_ratio (x.map (l k)) := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  refine ⟨_, Finset.univ.biUnion fun p : m × n => (b.repr (x p.1 p.2)).support, b, b.coord, ?_⟩
  ext i j
  conv_lhs => rw [← b.linearCombination_repr (x i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (b.repr (x i j))
    (Finset.subset_biUnion_of_mem (fun p : m × n => (b.repr (x p.1 p.2)).support) (Finset.mem_univ (i, j)))
    (fun k a => a • b k) fun _ _ => zero_smul _ _]
  simp only [Matrix.sum_apply, Matrix.smul_apply, exists_positive_trace_ratio, map_apply, Module.Basis.coord_apply, Rat.smul_def, smul_eq_mul,
    mul_comm]
theorem trace_transpose_product_symmetric {R : Type} [CommRing R] (a b : Matrix m n R) : (aᵀ * b).trace = (bᵀ * a).trace := by
  rw [← trace_transpose, transpose_mul, transpose_transpose]
theorem exists_trace_pairing_representation {R : Type} [Field R] (ν : Matrix m n R →ₗ[R] R) : ∃ μ : Matrix m n R, ∀ x, ν x = (μᵀ * x).trace := by
  classical
  refine ⟨of fun i j => ν (single i j 1), fun x => ?_⟩
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [map_sum, trace, diag, Matrix.mul_apply, transpose_apply, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
theorem trace_pairing_cast (μ x : Matrix m n ℚ) : ((exists_positive_trace_ratio μ)ᵀ * exists_positive_trace_ratio x).trace = ((μᵀ * x).trace : ℚ) := by
  simp [trace, exists_positive_trace_ratio, Matrix.mul_apply]
omit [Fintype m] [Fintype n] in
theorem exists_rational_linear_retraction_1 : ∃ l : ℝ →ₗ[ℚ] ℚ, ∀ A : Matrix m n ℚ, (exists_positive_trace_ratio A).map l = A := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ →ₗ[ℚ] ℚ, l 1 = 1 := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  refine ⟨l, fun A => ?_⟩
  ext i j
  have := map_rat_mul l (A i j) 1
  rwa [mul_one, hl, mul_one] at this
def matrix_pairing_linear_map {R : Type} [CommRing R] (μ : Matrix m n R) : Matrix m n R →ₗ[R] R :=
  traceLinearMap _ R R ∘ₗ mulLeftLinearMap _ R μᵀ
omit [Fintype m] [Fintype n] in
theorem directional_derivative_sub_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : E → Matrix m n ℝ} {u : E}
    (h : matrix_analytic_on ℝ f {u}) (h' : matrix_analytic_on ℝ f' {u}) :
    matrix_analytic_on ℝ (fun z => f z - f' z) {u} ∧ ∀ w, matrix_directional_derivative ℝ (fun z => f z - f' z) u w = matrix_directional_derivative ℝ f u w - matrix_directional_derivative ℝ f' u w := by
  refine ⟨fun i j => (h i j).sub (h' i j), fun w => ?_⟩
  ext i j
  simp only [matrix_directional_derivative, of_apply, Matrix.sub_apply]
  rw [fderiv_fun_sub (h i j u rfl).differentiableAt (h' i j u rfl).differentiableAt]
  rfl
end

theorem valuation_bound_on_pairs : valuation_bound_apply_pair := by
  intro m n _ _
  have h1 : ∀ (K : Submodule ℚ (Matrix m n ℚ)) (x : Matrix m n ℝ), (∀ l : ℝ →ₗ[ℚ] ℚ, x.map l ∈ K) → x ∈ extend_matrix_subspace ℝ K :=
    fun K x h => by
      obtain ⟨ι, s, b, l, e⟩ := rational_projection_expansion x
      rw [e]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (real_matrix_mem_base_change (h _))
  refine ⟨fun K x => ⟨fun hx => ?_, h1 K x⟩, fun N hN => ⟨(N.restrictScalars ℚ).comap (rational_matrix_to_real m n), le_antisymm
    (extend_subspace_map_eq_span N LinearMap.id fun _ h => h) fun x hx => h1 _ x fun l => mem_submodule_of_annihilator_vanishes N (exists_positive_trace_ratio (x.map l)) fun φ hφ => ?_⟩⟩
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      refine fun l => Set.mem_of_eq_of_mem ?_ (K.smul_mem (l 1) hA)
      ext i j
      exact (congrArg l (mul_one _).symm).trans ((map_rat_mul l (A i j) 1).trans (mul_comm _ _))
    | zero => exact fun l => Matrix.map_zero l (map_zero l) ▸ K.zero_mem
    | add x y _ _ hx hy => exact fun l => Matrix.map_add l (map_add l) x y ▸ K.add_mem (hx l) (hy l)
    | smul c x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ c)
  · obtain ⟨μ, hμ⟩ := exists_trace_pairing_representation φ
    obtain ⟨ι, s, b, l', e⟩ := rational_projection_expansion μ
    rw [hμ, trace_transpose_product_symmetric, e, Matrix.mul_sum, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_smul, trace_smul, trace_pairing_linear_map, trace_transpose_product_symmetric, hN μ (fun y hy => (hμ y).symm.trans (hφ y hy)) _ x hx, map_zero,
      Rat.cast_zero, smul_zero]

theorem projective_polynomial_criterion_3 : tensor_representation_condition := by
  intro derivation_coordinate_eq_sum ad_mul_vec_eq_inclusion_mul_ad_mul_projection G g r d e _ _ h S Γ hc hconn X v₀
  have z : ∀ {R : Type} [Field R] (u : is_projective_tensor_power g r R), tensor_power_pairing R u u = 0 := fun u => sub_self _
  have wed_100 := fun p hp => directional_derivative_sub_2 (f' := fun _ => exists_positive_trace_ratio v₀) (X.ran p hp).1 fun _ _ => analyticOnNhd_const
  have hb := fun p hp => directional_deriv_linear_comp ((2 : ℝ)⁻¹ • tensor_power_pairing ℝ (exists_positive_trace_ratio v₀)) (X.ran p hp).1
  have hs := fun p hp => directional_derivative_sub_2 (X.ran p hp).2.1 (hb p hp).1
  refine ⟨⟨X.toEquivariantAnalyticProjection, fun x => X.v x - exists_positive_trace_ratio v₀, fun x => X.s₁ x - (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio v₀) (X.v x), X.s₂,
    fun γ => X.b γ + integral_matrix_over_ring ℚ (X.π γ) * v₀ - v₀, fun γ => X.c γ + (2 : ℚ)⁻¹ • bilinear_operation_bound (X.b γ) (integral_matrix_over_ring ℚ (X.π γ) * v₀) -
      (2 : ℚ)⁻¹ • bilinear_operation_bound v₀ (X.b γ + integral_matrix_over_ring ℚ (X.π γ) * v₀), ⟨fun γ => ?_, fun γ δ => ?_, fun γ δ => ?_⟩,
    fun p hp => ⟨(wed_100 p hp).1, (hs p hp).1, (X.ran p hp).2.2.1,
      (X.ran p hp).2.2.2.1.sub (IsSymm.smul (transpose_bilinear_operation _ _) _), (X.ran p hp).2.2.2.2⟩, fun γ p hp => ?_,
    fun p hp w => ?_, fun β hβ => ?_⟩, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  · exact ((X.automorphy_factor_action.auxiliary_polynomial_substitution_1 γ).add (IsSymm.smul (transpose_bilinear_operation _ _) _)).sub (IsSymm.smul (transpose_bilinear_operation _ _) _)
  · simp only [X.automorphy_factor_action.matrix_bound_mul_1, map_mul, integral_matrix_mul_1, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  · rw [← block_pair_inv (X.π γ) (X.b δ), ← block_pair_inv (X.π γ) v₀ (X.b δ + _)]
    simp only [X.automorphy_factor_action.matrix_bound_mul_1, X.automorphy_factor_action.coeff_mul_sub_extremes_mem, map_mul, integral_matrix_mul_1, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc, block_sum_eq_reindex_1,
      map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, z]
    module
  · obtain ⟨h1, h2, h3⟩ := X.law γ p hp
    refine ⟨?_, h2, ?_⟩
    · rw [h1, trace_ratio_sub, matrix_transfer_add, real_lift_mul, Matrix.mul_sub]
      abel
    · rw [h1, h3, ← block_pair_inv (X.π γ) (exists_positive_trace_ratio v₀) (X.v p.2.1)]
      simp only [trace_ratio_sub, matrix_transfer_add, real_matrix_map_smul, bilinear_operation_map, real_lift_mul, Rat.cast_inv, Rat.cast_ofNat]
      simp only [Matrix.mul_sub, block_sum_eq_reindex_1, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, z]
      module
  · have h0 : ∀ w, matrix_directional_derivative ℝ (fun x => X.v x - exists_positive_trace_ratio v₀) p.2.1 w = matrix_directional_derivative ℝ X.v p.2.1 w := fun w => by
      rw [(wed_100 p hp).2]
      ext i j
      simp [matrix_directional_derivative]
    rw [h0, h0]
    refine ⟨(X.cr p hp w).1, ?_⟩
    rw [(X.cr p hp w).2, show matrix_directional_derivative ℝ (fun x => X.s₁ x - (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio v₀) (X.v x)) p.2.1 w = _ from (hs p hp).2 w,
      (hb p hp).2 _ rfl]
    simp only [block_sum_eq_reindex_1, map_sub, LinearMap.sub_apply, LinearMap.smul_apply]
    module
  · obtain ⟨C, hC⟩ := X.scaled_span_pow_mul_mem β hβ
    obtain ⟨C', hC'⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection g (fun u => X.pr (β u).2.1)
      (fun u hu => AnalyticAt.comp (f := β) (analytic_at_projection X.toEquivariantAnalyticProjection (hβ.mem u hu)) (hβ.ana_103 u hu))
      fun u hu => (X.ana_103 _ (hβ.mem u hu)).2
    let l : upper_half_plane_relation g ℝ →ₗ[ℝ] ℝ := matrix_pairing_linear_map (exists_positive_trace_ratio v₀) ∘ₗ mulRightLinearMap _ ℝ (exists_positive_trace_ratio v₀) ∘ₗ
      (-mulLeftLinearMap _ ℝ (Matrix.J (Fin g) ℝ))
    refine ⟨max C (2 * C + 2 * (C' * ∑ i, ∑ j, |l (single i j 1)|)), fun u hu => ⟨le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (one_le_integral_lift_1 hu))), fun i j => ((hC u hu).2 i j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg zero_le_one (le_of_lt hu)))⟩⟩
    have h1 : ((exists_positive_trace_ratio v₀)ᵀ * (invariant_form_coordinates (X.pr (β u).2.1) * exists_positive_trace_ratio v₀)).trace ≤ (C' * ∑ i, ∑ j, |l (single i j 1)|) * exists_integral_lift_of_integer u := by
      refine (linear_functional_matrix_eq_sum l (lift_paired_indices (X.pr (β u).2.1))).trans_le ?_
      rw [mul_right_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hC' u hu).2 i j) (abs_nonneg _)
    have h2 := (trace_quadratic_nonneg_and_eq_zero (M := invariant_form_coordinates (X.pr (β u).2.1)) (derivation_coordinate_eq_sum g _ (X.ana_103 _ (hβ.mem u hu)).2).2.1.2.2
      (X.v (β u).2.1 + exists_positive_trace_ratio v₀)).1
    have h3 := (hC u hu).1
    simp only [tensor_pairing_eq_trace, transpose_add, transpose_sub, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, trace_add, trace_sub] at h2 h3 ⊢
    linarith

theorem projective_polynomial_bound_3 : tensor_orbit_condition := by
  intro co mean triangle_defect average_endomorphism matrix_commutator_sum_identity G g r d e _ _ h S Γ hc hconn X
  refine ⟨fun μ hμ p hp q hq => ?_, fun μ hμ l => ?_⟩
  · let L : Γ → is_projective_tensor_power g r ℚ →ₗ[ℚ] ℚ := fun γ => matrix_pairing_linear_map μ ∘ₗ mulLeftLinearMap _ ℚ (integral_matrix_over_ring ℚ (X.π γ))
    have hK : ∀ x, x ∈ ⨅ γ, LinearMap.ker (L γ) ↔ ∀ γ, matrix_pairing_linear_map μ (integral_matrix_over_ring ℚ (X.π γ) * x) = 0 := fun x => Submodule.mem_iInf _
    obtain ⟨v₀, h0⟩ := triangle_defect g r Γ X.π X.b (⨅ γ, LinearMap.ker (L γ)) (mean G d e h S Γ hc hconn g X.toEquivariantAnalyticProjection) X.automorphy_factor_action.matrix_bound_mul_1
      fun ν hν => by
        have h1 := FiniteDimensional.mem_span_of_iInf_ker_le_ker (K := ν) hν
        clear hν
        induction h1 using Submodule.span_induction with
        | mem ν hν =>
          obtain ⟨γ, rfl⟩ := hν
          refine Set.mem_of_eq_of_mem (funext fun δ => ?_)
            ((exists_nonzero_coeff_expansion X.π).sub_mem ((co g Γ X.π _ hμ).2.1 γ 1) ((exists_nonzero_coeff_expansion X.π).algebraMap_mem (matrix_pairing_linear_map μ (X.b γ))))
          show matrix_pairing_linear_map μ _ = matrix_pairing_linear_map μ _ - matrix_pairing_linear_map μ _
          rw [mul_one, X.automorphy_factor_action.matrix_bound_mul_1, map_add, add_sub_cancel_left]
          rfl
        | zero => exact (exists_nonzero_coeff_expansion X.π).zero_mem
        | add x y _ _ hx hy => exact (exists_nonzero_coeff_expansion X.π).add_mem hx hy
        | smul c x _ hx => exact (exists_nonzero_coeff_expansion X.π).smul_mem hx c
    obtain ⟨Y, t1, t2, matrix_submodule_bound_combined⟩ := average_endomorphism G g r d e h S Γ hc hconn X v₀
    obtain ⟨y, -, hy⟩ := matrix_commutator_sum_identity G g r d e h S Γ hc hconn Y (⨅ γ, LinearMap.ker (L γ)) (fun δ x hx => (hK _).2 fun γ => by
      rw [show Y.π = X.π from congrArg EquivariantAnalyticProjection.π t1, ← Matrix.mul_assoc, ← integral_matrix_mul_1, ← map_mul]
      exact (hK _).1 hx _) fun γ => (matrix_submodule_bound_combined γ).1 ▸ h0 γ
    have h1 := Submodule.sub_mem _ (hy p hp) (hy q hq)
    rw [(t2 _).1, (t2 _).1, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h1
    refine extend_subspace_map_eq_span ⊥ (matrix_pairing_linear_map (exists_positive_trace_ratio μ)) (fun x hx => (trace_pairing_cast μ x).trans (Rat.cast_eq_zero.2 ?_)) _ h1
    have := (hK _).1 hx 1
    rwa [map_one, integral_matrix_one_1, Matrix.one_mul] at this
  · obtain ⟨p, hp⟩ := hconn.nonempty
    refine Set.mem_of_eq_of_mem (funext fun γ => ?_) ((exists_nonzero_coeff_expansion X.π).sub_mem ((exists_nonzero_coeff_expansion X.π).algebraMap_mem
      (l (matrix_pairing_linear_map μ (X.v p.2.1)))) (coeff_linear_form X.π (l ∘ₗ (matrix_pairing_linear_map μ ∘ₗ mulRightLinearMap _ ℝ (X.v p.2.1)).restrictScalars ℚ ∘ₗ rational_matrix_to_real _ _)))
    have h1 : matrix_pairing_linear_map μ (X.v (act_on_analytic_coordinates γ.1 p.2.1) - _) = 0 := hμ _ (hc.der_100 γ.1 γ.2 p hp) p hp
    have h2 : exists_positive_trace_ratio (integral_matrix_over_ring ℚ (X.π γ)) = integral_matrix_over_ring ℝ (X.π γ) := by
      ext i j
      simp [exists_positive_trace_ratio, integral_matrix_over_ring]
    have h3 := (trace_pairing_cast _ _).symm.trans (trace_pairing_linear_map l μ (X.b γ))
    rw [(X.law γ p hp).1, map_sub, map_add] at h1
    refine (Rat.cast_injective h3).trans ?_
    show l (matrix_pairing_linear_map μ _) = l _ - l (matrix_pairing_linear_map μ (exists_positive_trace_ratio (integral_matrix_over_ring ℚ (X.π γ)) * X.v p.2.1))
    rw [← map_sub, h2]
    exact congrArg l (by linarith)

theorem projective_polynomial_relation_1 : tensor_span_condition := by
  intro derivation_eq_on_transcendence_basis span_mul_mono G g r d e _ _ h S Γ hc hconn X
  set N := Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1} with hN
  have n1 : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ N := fun p hp q hq => Submodule.subset_span ⟨p, hp, q, hq, rfl⟩
  have power_growth_estimate_of_le_pow : ∀ A : upper_half_plane_relation g ℝ, (∀ p ∈ S, ∀ q ∈ S, A * (X.v p.2.1 - X.v q.2.1) ∈ N) → ∀ x ∈ N, A * x ∈ N := fun A hA x hx =>
    Submodule.span_le (p := N.comap (mulLeftLinearMap _ ℝ A)) |>.2 (by
      rintro _ ⟨p, hp, q, hq, rfl⟩
      exact hA p hp q hq) hx
  have polynomial_bound_by_sixth_power := fun γ : Γ => power_growth_estimate_of_le_pow (integral_matrix_over_ring ℝ (X.π γ)) fun p hp q hq => by
    have : X.v (act_on_analytic_coordinates γ.1 p.2.1) - X.v (act_on_analytic_coordinates γ.1 q.2.1) ∈ N := n1 _ (hc.der_100 γ.1 γ.2 p hp) _ (hc.der_100 γ.1 γ.2 q hq)
    rwa [(X.law γ p hp).1, (X.law γ q hq).1, add_sub_add_right_eq_sub, ← Matrix.mul_sub] at this
  have measure_estimate_of_continuous_graph := (analytic_on_second_projection X).1
  refine fun x hx => ⟨fun γ => polynomial_bound_by_sixth_power γ x hx, fun p0 hp0 => power_growth_estimate_of_le_pow _ (fun p hp q hq => mem_submodule_of_annihilator_vanishes N _ fun l hl => ?_) x hx⟩
  rw [Matrix.mul_sub, map_sub, sub_eq_zero]
  refine derivation_eq_on_transcendence_basis G d e h S Γ hc hconn.isPreconnected (fun p => (l ∘ₗ mulLeftLinearMap _ ℝ (lift_paired_indices (X.pr p0.2.1))) (X.v p.2.1))
    (fun p hp => analytic_linear_map_matrix _ fun i j => measure_estimate_of_continuous_graph i j p hp) (fun β hβ hS => ?_) p hp q hq
  have hu := hS.self_of_nhds
  have hd := fun i j => (matrix_analytic_comp_singleton measure_estimate_of_continuous_graph hβ hu i j 0 rfl).differentiableAt
  have hz := directional_derivative_mem_subspace N hd _ (hS.mono fun t ht => n1 _ ht _ hu)
  have h1 := invariant_character_mul_eq_zero ((span_mul_mono G d e h S Γ hc hconn g X.toEquivariantAnalyticProjection).1 p0 hp0 _ hu) l fun γ =>
    (hl _ (polynomial_bound_by_sixth_power γ _ (hz 1))).trans (hl _ (hz 1)).symm
  have h2 := hl _ (hz (I * 1))
  rw [(directional_derivative_curve_components X hβ hu 1).1, map_neg, neg_eq_zero] at h2
  rw [Matrix.sub_mul, map_sub, h2, sub_zero] at h1
  exact (fderiv_matrix_linear_form _ hd 1).trans h1

theorem projective_polynomial_condition_8 : multivariate_elimination_hypothesis := by
  intro mean aeval_eq_zero_iff_of_prime_relation triangle_defect average_endomorphism matrix_commutator_sum_identity d0 h_arg_2952 G g r d e _ _ h S Γ hc hconn X
  have hj := h_arg_2952 G g r d e h S Γ hc hconn X
  obtain ⟨d1, d2⟩ := d0 G g r d e h S Γ hc hconn X
  set N := Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1} with hN
  have n1 : ∀ μ : is_projective_tensor_power g r ℝ, (∀ x ∈ N, (μᵀ * x).trace = 0) ↔
      ∀ p ∈ S, ∀ q ∈ S, (μᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0 := fun μ =>
    ⟨fun h p hp q hq => h _ (Submodule.subset_span ⟨p, hp, q, hq, rfl⟩), fun h x hx =>
      Submodule.span_le (p := LinearMap.ker (matrix_pairing_linear_map μ)) |>.2 (by
        rintro _ ⟨p, hp, q, hq, rfl⟩
        exact h p hp q hq) hx⟩
  obtain ⟨B, hB⟩ := (aeval_eq_zero_iff_of_prime_relation _ _).2 N fun μ hμ l => (n1 _).2 (d1 _ (d2 μ ((n1 μ).1 hμ) l))
  obtain ⟨analytic_at_of_local_condition, hlo_200⟩ := exists_rational_linear_retraction_1 (m := power_series_order_ideal g) (n := Fin r)
  have hst : Stab X.π B := fun γ x hx => by
    have := ((aeval_eq_zero_iff_of_prime_relation _ _).1 B _).1 (hB.ge ((hj _ (hB.le (real_matrix_mem_base_change hx))).1 γ)) analytic_at_of_local_condition
    rwa [← real_lift_mul, hlo_200] at this
  obtain ⟨v₀, h0⟩ := triangle_defect g r Γ X.π X.b B (mean G d e h S Γ hc hconn g X.toEquivariantAnalyticProjection) X.automorphy_factor_action.matrix_bound_mul_1 fun ν hν => by
    obtain ⟨μ, hμ⟩ := exists_trace_pairing_representation ν
    have := d2 (exists_positive_trace_ratio μ) ((n1 _).1 (hB ▸ extend_subspace_map_eq_span ⊥ (matrix_pairing_linear_map (exists_positive_trace_ratio μ)) fun x hx =>
      (trace_pairing_cast μ x).trans (Rat.cast_eq_zero.2 ((hμ x).symm.trans (hν x hx))))) analytic_at_of_local_condition
    simpa only [hlo_200, hμ] using this
  obtain ⟨Y, t1, t2, matrix_submodule_bound_combined⟩ := average_endomorphism G g r d e h S Γ hc hconn X v₀
  have h_loc_1502 : Y.π = X.π := congrArg EquivariantAnalyticProjection.π t1
  have f670928 : Y.pr = X.pr := congrArg EquivariantAnalyticProjection.pr t1
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := matrix_commutator_sum_identity G g r d e h S Γ hc hconn Y B (h_loc_1502 ▸ hst) fun γ => (matrix_submodule_bound_combined γ).1 ▸ h0 γ
  refine ⟨v₀, Y, B, y, ⟨t1, t2, matrix_submodule_bound_combined⟩, h_loc_1502 ▸ hst, fun γ => (matrix_submodule_bound_combined γ).1 ▸ h0 γ, fun ν hν x hx => ?_, mixed_anticommutator_eq_scaled_delta,
    fun p hp => ⟨y2 p hp, fun x hx => ?_⟩⟩
  · obtain ⟨μ, hμ⟩ := exists_trace_pairing_representation ν
    have h1 := (d0 G g r d e h S Γ hc hconn Y).1 μ (by simpa only [hμ] using hν)
    simp only [fun x => (t2 x).1, sub_sub_sub_cancel_right] at h1
    have h2 := (n1 _).2 h1 _ (hB ▸ real_matrix_mem_base_change hx)
    rwa [trace_pairing_cast, Rat.cast_eq_zero, ← hμ] at h2
  · rw [hB] at hx ⊢
    exact f670928 ▸ (hj x hx).2 p hp

end is_admissible_matrix.holds_for_admissible_forms
