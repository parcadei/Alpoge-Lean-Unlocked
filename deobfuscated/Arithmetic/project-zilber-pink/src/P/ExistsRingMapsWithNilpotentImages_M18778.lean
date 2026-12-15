import P.EvalEqZeroOfAevalEqZeroOfIndep_M81660
import P.AlgebraicIndependentOfAdjoinEqTop_M38827
import P.ExistsUniformResidueBound_M58449

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.weight_submonoid.P
open Matrix Complex MvPolynomial Sym_100.B finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P finite_scale_index.fib_100.Ab finite_scale_index.H finite_scale_index.N.IntermediateFieldIntegrality_2 SiegelGeometry.scalar_extension_condition_1
open finite_scale_index.fib_100 (exists_auxiliary_polynomial_degree_bound SL analytic_condition_on_polynomials analytic_mv_polynomial_condition)
open finite_scale_index.fib_100.ContinuousAnalyticMaps_1 (eval_mem_weight_filtration)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.holds_after_finite_extension.AnalyticContinuation_1 (eval_sum_elim_eq_algebra_map_mul coordinate_delta_identity)
open SiegelGeometry.F (Alg_100 exists_intermediate_field_with_indep_generators)

theorem dependent_eval {σ : Type} {P : MvPolynomial σ ℂ} {v : σ → ℂ} (h : ∀ ν, is_dependent_over_set (P.coeff ν)) (h' : ∀ i, is_dependent_over_set (v i)) : is_dependent_over_set (aeval v P) := by
  rw [aeval_def, eval₂_eq]
  exact mem_algebraic_numbers_iff_1.1 (sum_mem fun ν _ => mul_mem (mem_algebraic_numbers_iff_1.2 (h ν)) (prod_mem fun i _ => _root_.pow_mem (mem_algebraic_numbers_iff_1.2 (h' i)) _))
theorem dependent_det_and_entries {n : ℕ} {J W T : transform_compatible n ℂ} (j : ∀ a b, is_dependent_over_set (J a b)) (w : ∀ a b, is_dependent_over_set (W a b)) (d : W.det ≠ 0) (e : J * W = W * T) :
    is_dependent_over_set W.det ∧ ∀ a b, is_dependent_over_set (T a b) := by
  obtain ⟨J, rfl⟩ : ∃ J₀, Alg_100.subtype.mapMatrix J₀ = J := ⟨of fun a b => ⟨_, mem_algebraic_numbers_iff_1.2 (j a b)⟩, rfl⟩
  obtain ⟨W, rfl⟩ : ∃ W₀, Alg_100.subtype.mapMatrix W₀ = W := ⟨of fun a b => ⟨_, mem_algebraic_numbers_iff_1.2 (w a b)⟩, rfl⟩
  have := congrArg (adjugate (Alg_100.subtype.mapMatrix W) * ·) e
  simp only [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul] at this
  rw [← RingHom.map_adjugate, ← map_mul, ← map_mul] at this
  rw [← RingHom.map_det] at this d ⊢
  exact ⟨mem_algebraic_numbers_iff_1.1 W.det.2, fun a b => mem_algebraic_numbers_iff_1.1 ((eq_div_of_mul_eq d ((mul_comm _ _).trans (congrFun₂ this a b).symm)).symm ▸
    div_mem (Subtype.prop _) W.det.2)⟩
theorem exists_add_hom_ne_zero_on_family : ∃ l : ℂ →+ ℂ, l 1 = 1 ∧ ∀ x, is_dependent_over_set (l x) ∧ ∀ a, is_dependent_over_set a → l (a * x) = a * l x := by
  obtain ⟨l, hl⟩ := (LinearMap.toSpanSingleton Alg_100 ℂ 1).exists_leftInverse_of_injective (LinearMap.ker_toSpanSingleton Alg_100 one_ne_zero)
  exact ⟨Alg_100.subtype.toAddMonoidHom.comp l.toAddMonoidHom, congrArg Subtype.val (by simpa using LinearMap.congr_fun hl 1 : l 1 = 1),
    fun x => ⟨mem_algebraic_numbers_iff_1.1 (l x).2, fun a h => congrArg Subtype.val (l.map_smul ⟨a, mem_algebraic_numbers_iff_1.2 h⟩ x)⟩⟩
theorem block_diagonal_cons {N : ℕ} (Λ : Fin N → ℂ) : eval_sum_elim_eq_algebra_map_mul 1 0 (diagonal Λ) = diagonal (Fin.cons 1 Λ) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [eval_sum_elim_eq_algebra_map_mul, diagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} (c : HomogeneousConePresentation D) {k : ℕ} {α : transform_compatible D.n ℚ} {y : complex_coordinate_condition D.n ℝ} {ζ z : ℂ}
theorem trace_span_of_paired_scalars (hy : y ∈ D.X) : ∃ m : ℕ, 0 < m ∧ ∀ (K : Equ_100) q g, 0 < q → BoundedPolynomialData D q g → aeval_preserves_congruence D g y = y → ∀ i j, HeightGrowthBounds K (q * m) (g i j) := by
  obtain ⟨s, s0, hs⟩ := holds_after_finite_extension.AnalyticMap_3.involution_compression (local_approximation_bound.matrix_pos_def_of_mem hy)
  obtain ⟨m, hm⟩ := Finite.exists_le fun j => ⌈Pi.single j 1 ⬝ᵥ D.exists_exponential_summability y *ᵥ Pi.single j 1 / s⌉₊
  refine ⟨m + 1, m.succ_pos, fun K q g p a e i j => ⟨SubfieldClass.ratCast_mem K _, ?_, fun τ => ?_⟩⟩
  · obtain ⟨r, rfl⟩ := a.2 i j
    convert (is_integral_nat_cast_complex_1 (r * (m + 1))).mul (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (g i j).num)) using 1
    rw [eq_intCast, ← Rat.cast_intCast, ← Rat.mul_den_eq_num]
    push_cast; ring
  have b := (bounded_relation_complexity_of_section_coordinate a.1).1
  have h1 := hs (exists_positive_trace_ratio g *ᵥ Pi.single j 1)
  have h2 := form_matrix_transform b y
  rw [show exists_positive_trace_ratio g *ᵥ y = y from e] at h2
  rw [h2, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, mulVec_mulVec _ _ (exists_positive_trace_ratio g), nonsing_inv_mul _ b.1,
    one_mulVec, ← le_div_iff₀' s0] at h1
  have h3 := norm_le_pi_norm (exists_positive_trace_ratio g *ᵥ Pi.single j 1) i
  have h4 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 p
  rw [show (exists_positive_trace_ratio g *ᵥ Pi.single j 1) i = g i j from congrFun (mulVec_single_one _ j) i] at h3
  rw [map_ratCast, ← ofReal_ratCast, norm_real]
  push_cast
  nlinarith [Nat.ceil_le.1 (hm j), sq_nonneg (‖exists_positive_trace_ratio g *ᵥ Pi.single j 1‖ - 1), norm_nonneg (exists_positive_trace_ratio g *ᵥ Pi.single j 1), m.cast_nonneg (α := ℝ)]

variable {A : Type} [CommRing A] [Algebra ℂ A]
structure determinant_product_equations (y : complex_coordinate_condition D.n ℝ) (R : PointedDifferentialAlgebra A c.N) (τ : intertwining_condition D →ₐ[ℂ] A) (e : A) (B : Matrix (Fin D.n) (Fin c.N) ℂ)
    (G : Matrix (Fin c.N) (Fin D.n) ℂ) (ν : ℂ) : Prop where
  dom : IsDomain A
  loc : R.Loc
  gb : G * B = 1 ∧ B * G = D.pm y
  ne : R.ev e ≠ 0 ∧ ν ≠ 0
  ev : ∀ f, R.ev (τ f) = f.1 y ∧ (τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0)
  wr : ∀ k (f : Fin (c.N + 1) → intertwining_condition D) (w : intertwining_condition D), w.1 = exists_auxiliary_polynomial_degree_bound c (fun i => (f i).1) →
    ν • (e ^ ((c.N + 1) * k + 1) * τ w) = (R.wei_130 fun i => e ^ k * τ (f i)).det
  sub : ∀ g, D.OrderedFamilyIso D g → aeval_preserves_congruence D g y = y → ∃ ψ, R.Sub ψ (G * intermediate_field_of_polynomial_hypotheses g * B) ∧
    ∀ k (f f' : intertwining_condition D), f'.1 = sq_le_sum_norm_pow_sq g k f.1 → e ^ k * τ f' = (G * intermediate_field_of_polynomial_hypotheses g * B).det ^ k • ψ (e ^ k * τ f)
variable {c} {R : PointedDifferentialAlgebra A c.N} {τ : intertwining_condition D →ₐ[ℂ] A} {e e' : A} {B : Matrix (Fin D.n) (Fin c.N) ℂ} {G : Matrix (Fin c.N) (Fin D.n) ℂ} {ν : ℂ}
  (X : determinant_product_equations c y R τ e B G ν)
include X
theorem determinant_product_equations.eval_eq_zero_of_aeval_eq_zero_of_indep {P : transform_compatible c.N ℂ} (p : P.det ≠ 0) : determinant_product_equations c y (eval_eq_zero_of_aeval_eq_zero_of_indep R P) τ e (B * P) (P⁻¹ * G) (P.det * ν) :=
  ⟨X.dom, X.loc, ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc G, X.gb.1, one_mul, nonsing_inv_mul _ p.isUnit],
    by rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ p.isUnit, X.gb.2]⟩, ⟨X.ne.1, mul_ne_zero p X.ne.2⟩, X.ev,
    fun k f w h => by rw [det_change_of_basis, ← X.wr k f w h, mul_smul], fun g a b => by
      obtain ⟨ψ, s, t⟩ := X.sub g a b
      rw [show P⁻¹ * G * intermediate_field_of_polynomial_hypotheses g * (B * P) = P⁻¹ * (G * intermediate_field_of_polynomial_hypotheses g * B * P) by simp only [Matrix.mul_assoc], det_mul, det_mul,
        det_nonsing_inv, Ring.inverse_eq_inv, mul_comm _ P.det, inv_mul_cancel_left₀ p]
      exact ⟨ψ, subrepresentation_of_intertwining s (mul_nonsing_inv_cancel_left _ _ p.isUnit).symm, t⟩⟩
theorem determinant_product_equations.exists_ring_maps_with_nilpotent_images (a : D.OrderedFamilyIso D α) (b : aeval_preserves_congruence D α y = y) : D.pm y * B = B ∧ intermediate_field_of_polynomial_hypotheses α * B = B * (G * intermediate_field_of_polynomial_hypotheses α * B) ∧ G * intermediate_field_of_polynomial_hypotheses α * B * G = G * intermediate_field_of_polynomial_hypotheses α := by
  have := automorphism_intertwines_projection (bounded_relation_complexity_of_section_coordinate a).1 y
  rw [show exists_positive_trace_ratio α *ᵥ y = y from b, map_real_matrix_eq_complex_matrix] at this
  have e : D.pm y * B = B := by rw [← X.gb.2, Matrix.mul_assoc, X.gb.1, Matrix.mul_one]
  exact ⟨e, by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, X.gb.2, ← this, Matrix.mul_assoc, e], by
    rw [Matrix.mul_assoc, X.gb.2, Matrix.mul_assoc, this, ← Matrix.mul_assoc, ← X.gb.2, ← Matrix.mul_assoc, X.gb.1, Matrix.one_mul]⟩
theorem determinant_product_equations.det_scaled_evaluations_eq_smul {n : ℂ} (he : e' = n • e ^ k) (f : Fin (c.N + 1) → intertwining_condition D) (w : intertwining_condition D) (h : w.1 = fib_100.exists_auxiliary_polynomial_degree_bound c fun i => (f i).1) :
    (R.wei_130 fun i => e' * τ (f i)).det = (n ^ (c.N + 1) * ν) • (e ^ ((c.N + 1) * k + 1) * τ w) := by
  simp only [he, smul_mul_assoc]
  rw [evaluation_matrix_smul, det_smul_of_tower, ← X.wr k f w h, Fintype.card_fin, mul_smul]

variable (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (cn : smooth_continuity_condition_2) (lv : finite_scale_index.F.CanonicalHeights_1) (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (polynomial_continuity_condition_holds_1 : finite_scale_index.F.polynomial_continuity_condition_4) (polynomial_elimination_of_local_criteria : finite_scale_index.F.polynomial_elimination_condition_11)
  (wo : holds_after_finite_extension.analytic_regularity_3) (wz : analytic_mv_polynomial_condition) (analytic_comparison_of_trace : analytic_condition_on_polynomials) (sl : SL) (pc : fib_100.joint_weight_filtration) (hk : fib_100.siegel_uniformization_of_galois_compatibility) (w : RationalBoxApproximation.DifferentialHeightData D 3 (C.θ 3) k) (g : chart_arithmetic_condition C c k ζ z) (h : D.complex_matrix_function_condition y)
  {i₀ : Fin (C.r 3)} {I : Fin (c.N + 1) → Fin (C.r 3)} (h0 : exists_rational_intertwiner_of_weight_vanishing C i₀ y ≠ 0) (hI : exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C 3 ∘ I) y ≠ 0)
  (he : e' = (R.ev e ^ k * exists_rational_intertwiner_of_weight_vanishing C i₀ y)⁻¹ • e ^ k)
include a2 hc ce cn lv count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wo wz analytic_comparison_of_trace sl pc hk w g h h0 hI he
theorem exists_dependent_polynomial_coefficients (a : D.OrderedFamilyIso D α) : ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u : Fin (C.r 3) ⊕ Fin (C.r 3) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (∀ ν, is_dependent_over_set (P.coeff ν) ∧ ∀ t r, is_dependent_over_set ((Q t r).coeff ν)) ∧ (∀ t, is_dependent_over_set (R.ev (Γ t))) ∧
    R.ev (aeval Γ P) = 1 ∧ (∀ j (f : intertwining_condition D), f.1 = transfer_derivation_bounds C k α j → Γ (u j) = e' * τ f) ∧
    ∀ t, aeval Γ P * Γ t = ∑ r, aeval Γ (Q t r) * Γ (u (.inl (I r))) ∧
      ∀ a, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (.inl (I r)))) := by
  haveI := X.dom
  obtain ⟨M, p, d, f₁, -⟩ := exists_orthogonal_decomposition c lv wo sl w a
  have exi_122 := (C.base M p d).1
  obtain ⟨k', w'⟩ : ∃ k', RationalBoxApproximation.DifferentialHeightData D M (C.θ M) k' := exi_122.full
  obtain ⟨t₀, n0⟩ : ∃ t, coordinate_field_condition_matrix C M t y ≠ 0 := Function.ne_iff.1 (exi_122.model.ne y h.1)
  have exists_support_pairing : ∀ j, D.OrthogonalTripotentDecomposition M k (transfer_derivation_bounds C k α j) := Sum.rec (fun i => tripotent_decomposition_transfer lv d (coordinate_decomposition w i)) f₁
  have witt_linear_map := fun J => tripotent_decomposition_auxiliary c wo (F := normalized_coordinate_ratio C k M α ∘ J) fun _ => tripotent_decomposition_mul (coordinate_decomposition w' _) (exists_support_pairing _)
  have eventually_zero_of_wronskian_eq_zero := (coordinate_matrix_power_identity c (α := α) hc ce cn w w' t₀ I h.1).trans_ne (mul_ne_zero (pow_ne_zero _ n0) hI)
  have al := fun x m => differential_height_minor_bound c (x := x) a2 hc ce cn lv polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wo wz analytic_comparison_of_trace sl pc hk w p d w' g m a t₀ I
  have ar := fun x m => dependent_frame_coordinate (C := C) (x := x) a2 polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria pc hk p d m a t₀
  let m : _ → intertwining_condition D := fun t => ⟨coordinate_field_condition_matrix C M t, exi_122.integral_of_derivation_valuation_bounds t⟩
  let η : _ → intertwining_condition D := fun j => ⟨transfer_derivation_bounds C k α j, (exists_support_pairing j).1⟩
  let H : _ × _ → A := fun q => e ^ (k' + k) * τ (m q.1 * η q.2)
  have hD : ∀ J, (R.wei_130 (H ∘ J)).det = ν • (e ^ ((c.N + 1) * (k' + k) + 1) * τ ⟨_, (witt_linear_map J).1⟩) := fun J =>
    (X.wr (k' + k) (fun i => m (J i).1 * η (J i).2) _ rfl).symm
  generalize hb : (fun r => (t₀, Sum.inl (I r))) = b at eventually_zero_of_wronskian_eq_zero al
  generalize (c.N + 1) * (k' + k) + 1 = j at witt_linear_map hD
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays using fun J => (w'.2 j fun x => exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M α ∘ J) x * exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M α ∘ b) x ^ (k' - 1)).1
    (by rw [integral_matrix_hypotheses_transfer w'.1]; exact tripotent_decomposition_mul (witt_linear_map J) (tripotent_decomposition_pow (witt_linear_map b) _))
  have hs : ∀ x, coordinate_field_condition_matrix C M t₀ x ≠ 0 → ∀ Q : MvPolynomial _ ℂ, Q.IsHomogeneous j →
      eval (C.θ M x) Q = coordinate_field_condition_matrix C M t₀ x ^ j * eval (exists_intermediate_field_with_indep_generators (C.θ M) t₀ x) Q := fun x n Q q =>
    (congrArg (eval · Q) (funext fun j => (mul_div_cancel₀ _ n).symm)).trans (BoundedIntegralSolution.homogeneous_ideal_vanishes_smul q _ _)
  obtain ⟨l, Λ, l1, exists_square_decomposition_of_quartic, exi_119⟩ := proj (Fin (C.r M)) (right_ne_zero_of_mul ((hs y n0 _ (bracket_quadratic_form_le b)).symm.trans_ne
    ((definable_formula_exists_arrays b y h.1).symm.trans_ne (mul_ne_zero eventually_zero_of_wronskian_eq_zero (pow_ne_zero _ eventually_zero_of_wronskian_eq_zero)))))
  have eva_104 := fun J => (exi_119 _).1 _ (bracket_quadratic_form_le J)
  have homogeneous_eval_ne_zero_and_place : ∀ Q x, (aeval m Q).1 x = eval (C.θ M x) Q := fun Q x => map_aeval_int_1 ((Pi.evalAlgHom ℂ _ x).comp (intertwining_condition D).val) m Q
  have rel : ∀ J, τ (aeval m (map Alg_100.subtype (Λ (Q b))) * ⟨_, (witt_linear_map J).1⟩ - aeval m (map Alg_100.subtype (Λ (Q J))) * ⟨_, (witt_linear_map b).1⟩) = 0 :=
    fun J => (X.ev _).2.2 (den c count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 (Subtype.prop _) (mul_mem (m t₀).2 (witt_linear_map b).1) h.1 (mul_ne_zero n0 eventually_zero_of_wronskian_eq_zero) fun x o n => by
      obtain ⟨n1, power_growth_estimate_of_le_pow⟩ : coordinate_field_condition_matrix C M t₀ x ≠ 0 ∧ exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M α ∘ b) x ≠ 0 := mul_ne_zero_iff.1 n
      have e : eval (exists_intermediate_field_with_indep_generators (C.θ M) t₀ x) (Q J) = eval (exists_intermediate_field_with_indep_generators (C.θ M) t₀ x) (Q b) *
          (exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M α ∘ J) x / exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M α ∘ b) x) := mul_left_cancel₀ (pow_ne_zero j n1) (by
        rw [← mul_assoc, ← hs x n1 _ (bracket_quadratic_form_le J), ← hs x n1 _ (bracket_quadratic_form_le b), ← definable_formula_exists_arrays J x o.1, ← definable_formula_exists_arrays b x o.1]
        field_simp)
      change (aeval m _).1 x * exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M α ∘ J) x - (aeval m _).1 x * exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M α ∘ b) x = 0
      rw [homogeneous_eval_ne_zero_and_place, homogeneous_eval_ne_zero_and_place, hs x n1 _ (eva_104 b), hs x n1 _ (eva_104 J), (exi_119 _).2 _ (ar x o), (exi_119 _).2 _ (ar x o), e, exists_square_decomposition_of_quartic _ _ (al x o J)]
      field_simp
      ring)
  have e0 := X.ne.1
  obtain ⟨h_loc_16306, hω⟩ := (X.loc (e ^ k' * τ (m t₀)) (by
    rw [map_mul, map_pow, (X.ev _).1]; exact mul_ne_zero (pow_ne_zero _ e0) n0)).exists_left_inv
  obtain ⟨ω, h_loc_10146⟩ : ∃ ω, ω = (R.ev e ^ k * exists_rational_intertwiner_of_weight_vanishing C i₀ y)⁻¹ • h_loc_16306 := ⟨_, rfl⟩
  have h_loc_15660 : ∀ q, R.ev (ω * H q) = exists_intermediate_field_with_indep_generators (C.θ M) t₀ y q.1 * (transfer_derivation_bounds C k α q.2 y / exists_rational_intertwiner_of_weight_vanishing C i₀ y) := fun q => by
    have := congrArg R.ev hω
    rw [map_mul, map_one] at this
    simp only [h_loc_10146, H, map_mul, map_pow, map_smul, eq_inv_of_mul_eq_one_left this, (X.ev _).1, smul_eq_mul]
    change _ * (_ * coordinate_field_condition_matrix C M t₀ y)⁻¹ * (_ * (coordinate_field_condition_matrix C M q.1 y * transfer_derivation_bounds C k α q.2 y)) = coordinate_field_condition_matrix C M q.1 y / coordinate_field_condition_matrix C M t₀ y * _
    field_simp
    ring
  let Q' := fun J => rename (fun t => (t, Sum.inl (β := Fin (C.r 3)) i₀)) (map Alg_100.subtype (Λ (Q J)))
  have measure_estimate_of_continuous_graph : ∀ J, aeval (fun q => ω * H q) (Q' J) =
      τ (aeval m (map Alg_100.subtype (Λ (Q J)))) * (ω * e ^ (k' + k) * τ (η (.inl i₀))) ^ j := fun J => by
    rw [aeval_rename, map_aeval_int_1, ← analytic_on_complex_ball.complex_intermediate_field_bound.aeval_smul_of_homogeneous _ _ (eva_104 J)]
    exact congrArg (aeval · _) (funext fun t => by simp only [Function.comp, H, map_mul]; ring)
  have padic_field_derivation : (R.wei_130 (H ∘ b)).det ≠ 0 := fun q => by
    have := congrArg R.ev q
    rw [hD, map_smul, map_mul, map_pow, (X.ev _).1, map_zero] at this
    exact mul_ne_zero X.ne.2 (mul_ne_zero (pow_ne_zero _ e0) eventually_zero_of_wronskian_eq_zero) this
  have key : ∀ t (x : A) (y : _ → A), (R.wei_130 (H ∘ b)).det * x = ∑ r, (R.wei_130 (Function.update (H ∘ b) r (H t))).det * y r →
      aeval (fun q => ω * H q) (Q' b) * x = ∑ r, aeval (fun q => ω * H q) (Q' (Function.update b r t)) * y r :=
    fun t x y q => mul_left_cancel₀ padic_field_derivation (by
      rw [mul_left_comm, q, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have := rel (Function.update b r t)
      rw [map_sub, map_mul, map_mul] at this
      rw [← Function.comp_update, hD, hD, measure_estimate_of_continuous_graph, measure_estimate_of_continuous_graph, Algebra.smul_def, Algebra.smul_def]
      linear_combination (ω * e ^ (k' + k) * τ (η (.inl i₀))) ^ j * algebraMap ℂ A ν * e ^ j * y r * this)
  have ac : ∀ J ν, is_dependent_over_set ((Q' J).coeff ν) := fun J ν => by
    simp only [Q', ← map_rename, coeff_map]; exact mem_algebraic_numbers_iff_1.1 (Subtype.prop _)
  refine ⟨_, inferInstance, fun q => ω * H q, fun j => (t₀, j), Q' b, fun t r => Q' (Function.update b r t),
    fun ν => ⟨ac _ _, fun _ _ => ac _ _⟩, fun q => ?_, ?_, fun j f q => ?_, fun t => ?_⟩
  · exact (h_loc_15660 q).symm ▸ (ar y h _).mul ((derivative_denominator_bound c a2 polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria pc hk g h a i₀).1 _)
  · rw [map_aeval_int_1, aeval_rename, ← l1, ← (exi_119 _).2 _ (ar y h)]
    exact congrArg (eval · _) (funext fun t => (h_loc_15660 _).trans ((congrArg _ (div_self h0)).trans (mul_one _)))
  · obtain rfl : f = η j := Subtype.ext q
    simp only [H, he, h_loc_10146, map_mul, smul_mul_assoc]
    exact congrArg _ (by linear_combination e ^ k * τ (η j) * hω)
  obtain ⟨c1, c2⟩ := idempotent_lift_bound R (H ∘ b) (H t)
  subst hb
  refine ⟨key t _ _ ?_, fun a => key t _ _ ?_⟩
  · rw [mul_left_comm, c1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _
  · simp only [Derivation.leibniz, smul_eq_mul]
    rw [mul_add, mul_left_comm, ← mul_assoc _ (H t), c1, c2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by simp only [Function.comp]; ring

variable {t : Fin (C.r 3) → intertwining_condition D} (ht : ∀ i, (t i).1 = exists_rational_intertwiner_of_weight_vanishing C i) (a : D.OrderedFamilyIso D α) (b : aeval_preserves_congruence D α y = y)
include ht
omit a2 hc ce cn lv count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wz analytic_comparison_of_trace sl pc hk g h hI h0 in
theorem det_scaled_evaluation_matrix : (e721402 R ((fun i => e' * τ (t i)) ∘ I)).det = (R.ev e ^ k * exists_rational_intertwiner_of_weight_vanishing C i₀ y)⁻¹ ^ (c.N + 1) * ν *
    (R.ev e ^ ((c.N + 1) * k + 1) * exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C 3 ∘ I) y) := by
  rw [← eval_det_eq_det_eval_1, show (R.wei_130 ((fun i => e' * τ (t i)) ∘ I)).det = _ from X.det_scaled_evaluations_eq_smul he (t ∘ I) ⟨_, (tripotent_decomposition_auxiliary c wo (F := coordinate_field_condition_matrix C 3 ∘ I)
    fun _ => coordinate_decomposition w _).1⟩ (congrArg (exists_auxiliary_polynomial_degree_bound c) (funext fun i => (ht (I i)).symm)), map_smul, map_mul, map_pow, (X.ev _).1]
  rfl
omit a2 hc ce cn lv count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wz analytic_comparison_of_trace sl pc hk g h in
theorem det_reindexed_matrix_ne_zero : (e721402 R ((fun i => e' * τ (t i)) ∘ I)).det ≠ 0 := (det_scaled_evaluation_matrix X wo w he ht).trans_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero _
  (inv_ne_zero (mul_ne_zero (pow_ne_zero _ X.ne.1) h0))) X.ne.2) (mul_ne_zero (pow_ne_zero _ X.ne.1) hI))
include a b
theorem exists_nonzero_bounded_relation : ∃ ψ, R.Sub ψ (G * intermediate_field_of_polynomial_hypotheses α * B) ∧ ∃ l, l = (G * intermediate_field_of_polynomial_hypotheses α * B).det ^ k ∧ (∀ i (f : intertwining_condition D), f.1 = sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C i) →
    e' * τ f = l • ψ (e' * τ (t i))) ∧ is_dependent_over_set l ∧ l ≠ 0 ∧ ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u u' : Fin (C.r 3) → ι)
    (P : MvPolynomial ι ℂ) (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (∀ ν, is_dependent_over_set (P.coeff ν) ∧ ∀ t r, is_dependent_over_set ((Q t r).coeff ν)) ∧
    (∀ t, is_dependent_over_set (R.ev (Γ t))) ∧ R.ev (aeval Γ P) = 1 ∧ (∀ i, Γ (u i) = e' * τ (t i) ∧ Γ (u' i) = l • ψ (e' * τ (t i))) ∧
    (∀ a t, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (I r)))) ∧
    ∃ J, (∀ r s, is_dependent_over_set (J r s)) ∧ (of fun r s => R.ev (aeval Γ (Q (u' (I r)) s))) = l • J ∧
      J * e721402 R ((fun i => e' * τ (t i)) ∘ I) = e721402 R ((fun i => e' * τ (t i)) ∘ I) * eval_sum_elim_eq_algebra_map_mul 1 0 (G * intermediate_field_of_polynomial_hypotheses α * B) := by
  obtain ⟨ψ, s1, s2⟩ := X.sub α a b
  obtain ⟨M, -, -, f₁, -⟩ := exists_orthogonal_decomposition c lv wo sl w a
  obtain ⟨ι, _, Γ, u, P, Q, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := exists_dependent_polynomial_coefficients X a2 hc ce cn lv count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wo wz analytic_comparison_of_trace sl pc hk w g h h0 hI he a
  generalize G * intermediate_field_of_polynomial_hypotheses α * B = T at s1 s2 ⊢
  have e1 : ∀ i (f : intertwining_condition D), f.1 = sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C i) → e' * τ f = T.det ^ k • ψ (e' * τ (t i)) := fun i f q => by
    rw [he, smul_mul_assoc, smul_mul_assoc, s2 k (t i) f (by rw [q, ht]), map_smul, smul_comm]
  have e2 := fun i => transpose_mul_form_eq_form_mul (.inl i) _ (ht i)
  have spe_100 := fun i => transpose_mul_form_eq_form_mul (.inr i) ⟨_, (f₁ i).1⟩ rfl
  have finite_prime_condition_of_max_valuation_diff := fun i => (spe_100 i).trans (e1 i _ rfl)
  have integral_polynomial_hypothesis_of_aux_conditions : R.ev e' * exists_rational_intertwiner_of_weight_vanishing C i₀ y = 1 := by
    rw [he, map_smul, map_pow, smul_eq_mul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ X.ne.1) h0)]
  have eval_zero_combination_eq_sq : R.ev (Γ (u (.inr i₀))) = T.det ^ k := by rw [finite_prime_condition_of_max_valuation_diff, map_smul, (s1 _).1, map_mul, (X.ev _).1, ht, integral_polynomial_hypothesis_of_aux_conditions, smul_eq_mul, mul_one]
  have analytic_at_of_local_condition : T.det ^ k ≠ 0 := by
    rw [← eval_zero_combination_eq_sq, spe_100, map_mul, (X.ev _).1]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one integral_polynomial_hypothesis_of_aux_conditions) (div_ne_zero (b.symm ▸ h0) (pow_ne_zero _ (automorphy_factor_ne_zero_of_iso cn a h.1)))
  refine ⟨ψ, s1, _, rfl, e1, eval_zero_combination_eq_sq ▸ p2 _, analytic_at_of_local_condition, ι, inferInstance, Γ, u ∘ .inl, u ∘ .inr, P, Q, p1, p2, projection_eq_of_bracket_eq_zero, fun i => ⟨e2 i, finite_prime_condition_of_max_valuation_diff i⟩,
    fun a t => (closed_pair_orbit_bound t).2 a, _, fun r s => ?_, (smul_inv_smul₀ analytic_at_of_local_condition _).symm, ?_⟩
  · exact (eval_zero_combination_eq_sq ▸ p2 _ : is_dependent_over_set _).inv.mul (by rw [of_apply, map_aeval_int_1]; exact dependent_eval (fun ν => (p1 ν).2 _ _) p2)
  rw [smul_mul_assoc, inv_smul_eq_iff₀ analytic_at_of_local_condition, ← frame_change_matrix s1]
  ext r j
  refine Fin.cases ?_ (fun j => ?_) j
  · have := congrArg R.ev (closed_pair_orbit_bound (u (.inr (I r)))).1
    simp only [map_mul R.ev (aeval _ _), projection_eq_of_bracket_eq_zero, one_mul, map_sum, e2, finite_prime_condition_of_max_valuation_diff, map_smul] at this
    exact this.symm
  · have := congrArg R.ev ((closed_pair_orbit_bound (u (.inr (I r)))).2 j)
    simp only [map_mul R.ev (aeval _ _), projection_eq_of_bracket_eq_zero, one_mul, map_sum, e2, finite_prime_condition_of_max_valuation_diff, Derivation.map_smul, map_smul] at this
    exact this.symm

variable {O : ValuationSubring ℂ} {γ : O.ValueGroup} (h_mem_1711 : 1 < γ)
  (hγ : ∀ v μ, v ≠ 0 → D.pm y *ᵥ v = v → intermediate_field_of_polynomial_hypotheses α *ᵥ v = μ • v → O.valuation μ = γ)
include hγ
omit a2 hc ce cn lv count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wo wz analytic_comparison_of_trace sl pc hk w g h h0 hI he ht in
theorem valuation_eigenvalue_eq {ξ : Fin c.N → ℂ} {μ : ℂ} (n : ξ ≠ 0) (q : (G * intermediate_field_of_polynomial_hypotheses α * B) *ᵥ ξ = μ • ξ) : O.valuation μ = γ :=
  hγ (B *ᵥ ξ) μ (fun z => n (by rw [← one_mulVec ξ, ← X.gb.1, ← mulVec_mulVec, z, mulVec_zero]))
    (by rw [mulVec_mulVec, (X.exists_ring_maps_with_nilpotent_images a b).1]) (by rw [mulVec_mulVec, (X.exists_ring_maps_with_nilpotent_images a b).2.1, ← mulVec_mulVec, q, mulVec_smul])
include h_mem_1711
theorem coordinate_dependence (embed_doubled_index : prime_ideal_condition_9) (sp : ⨆ μ, Module.End.eigenspace (intermediate_field_of_polynomial_hypotheses α).mulVecLin μ = ⊤) : ∃ (P : transform_compatible c.N ℂ) (Λ : Fin c.N → ℂ), P.det ≠ 0 ∧
    P⁻¹ * G * intermediate_field_of_polynomial_hypotheses α * (B * P) = diagonal Λ ∧ (∀ a, is_dependent_over_set (Λ a)) ∧ ∀ i j, is_dependent_over_set (e721402 (eval_eq_zero_of_aeval_eq_zero_of_indep R P) ((fun i => e' * τ (t i)) ∘ I) i j) := by
  obtain ⟨ψ, -, l, -, -, -, -, ι, _, Γ, u, u', P, Q, -, p2, -, transpose_mul_form_eq_form_mul, -, J, derivation_coordinate_eq_sum, -, deriv_eq_sub_base_value⟩ :=
    exists_nonzero_bounded_relation X a2 hc ce cn lv count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wo wz analytic_comparison_of_trace sl pc hk w g h h0 hI he ht a b
  obtain ⟨P, Λ, p, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := embed_doubled_index _ J _ _ derivation_coordinate_eq_sum (fun i => by have := p2 (u (I i)); rwa [(transpose_mul_form_eq_form_mul _).1] at this) (det_reindexed_matrix_ne_zero X wo w h0 hI he ht) deriv_eq_sub_base_value
    (eq_top_iff.2 fun ξ _ => by
      rw [← one_mulVec ξ, ← X.gb.1, ← mulVec_mulVec]
      refine (sp.ge.trans (iSup_le fun μ v q => ?_ : _ ≤ Submodule.comap G.mulVecLin
        (⨆ μ, Module.End.eigenspace (G * intermediate_field_of_polynomial_hypotheses α * B).mulVecLin μ))) (Submodule.mem_top (x := B *ᵥ ξ))
      refine Submodule.mem_iSup_of_mem μ (Module.End.mem_eigenspace_iff.2 ?_)
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, (X.exists_ring_maps_with_nilpotent_images a b).2.2, ← mulVec_mulVec,
        show intermediate_field_of_polynomial_hypotheses α *ᵥ v = μ • v from Module.End.mem_eigenspace_iff.1 q, mulVec_smul]) fun q => by
      obtain ⟨ξ, n, q⟩ := exists_mulVec_eq_zero_iff.2 q
      rw [sub_mulVec, sub_eq_zero, one_mulVec] at q
      exact h_mem_1711.ne ((map_one _).symm.trans (valuation_eigenvalue_eq X a b hγ n (q.trans (one_smul _ _).symm)))
  exact ⟨P, Λ, p, by rw [← nonsing_inv_mul_cancel_left _ (diagonal Λ) p.isUnit, ← bracket_quadratic_form_le]; simp only [Matrix.mul_assoc], definable_formula_exists_arrays,
    (centralizer_vanishing_criterion R P _).symm ▸ eva_104⟩
theorem finite_dimensional_coordinate_algebra (li : polynomial_valuation_condition_23) {Λ : Fin c.N → ℂ} (d : G * intermediate_field_of_polynomial_hypotheses α * B = diagonal Λ) (definable_formula_exists_arrays : ∀ a, is_dependent_over_set (Λ a))
    (eva_104 : ∀ i j, is_dependent_over_set (e721402 R ((fun i => e' * τ (t i)) ∘ I) i j)) :
    ∃ (K : Equ_100) (c : ℕ), FiniteDimensional ℚ K ∧ ∀ M, N.PolynomialExpressionBound K (R.exists_nonsingular_derivative_matrix (fun i => e' * τ (t i)) M) (2 ^ (M + 2) ^ c) := by
  obtain ⟨ψ, s, l, -, -, l1, analytic_at_of_local_condition, ι, _, Γ, u, u', P, Q, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, J, -, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ :=
    exists_nonzero_bounded_relation X a2 hc ce cn lv count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wo wz analytic_comparison_of_trace sl pc hk w g h h0 hI he ht a b
  have v : ∀ i, O.valuation (Λ i) = γ := fun i => valuation_eigenvalue_eq X a b hγ (ξ := Pi.single i 1) (by simp) (by
    rw [d, diagonal_mulVec_single, ← Pi.single_smul]; rfl)
  rw [d] at s deriv_eq_sub_base_value
  obtain ⟨K, m, f, H⟩ := li A _ R ι _ Γ (u ∘ I) (u' ∘ I) P Q l Λ p1 l1 (fun i => ⟨definable_formula_exists_arrays i, fun r => by
    rw [Function.comp_apply, (transpose_mul_form_eq_form_mul _).1]; exact eva_104 r i.succ⟩) p2 projection_eq_of_bracket_eq_zero closed_pair_orbit_bound (fun w r => by
      rw [Function.comp_apply, Function.comp_apply, (transpose_mul_form_eq_form_mul _).1, (transpose_mul_form_eq_form_mul _).2, iterated_action_smul, diagonal_action_weight s, mul_assoc]) fun w' n => by
    have valuation_le_pow_of_mem_pow : O.valuation (w'.map Λ).prod = γ ^ w'.length := by
      clear n
      induction w' with
      | nil => simp
      | cons i w ih => rw [List.map_cons, List.prod_cons, map_mul, ih, v, List.length_cons, pow_succ']
    refine left_ne_zero_of_mul (b := (e721402 R ((fun i => e' * τ (t i)) ∘ I)).det) ?_
    rw [← det_mul, show (of fun r s => R.ev (aeval Γ (Q ((u' ∘ I) r) s))) = l • J from derivation_coordinate_eq_sum, mul_smul, ← smul_sub, smul_mul_assoc,
      sub_mul, deriv_eq_sub_base_value, smul_mul_assoc, one_mul, ← mul_one (_ • e721402 R _), smul_mul_assoc, ← mul_smul_comm, ← mul_sub, block_diagonal_cons,
      smul_one_eq_diagonal, diagonal_sub, det_smul, det_mul, det_diagonal]
    refine mul_ne_zero (pow_ne_zero _ analytic_at_of_local_condition) (mul_ne_zero (det_reindexed_matrix_ne_zero X wo w h0 hI he ht) (Finset.prod_ne_zero_iff.2 fun i _ q => ?_))
    have q := valuation_le_pow_of_mem_pow.symm.trans (congrArg O.valuation (sub_eq_zero.1 q))
    have := pow_lt_pow_right₀ h_mem_1711 (show 1 < w'.length from n)
    rw [pow_one, q] at this
    revert this
    exact Fin.cases (fun q => h_mem_1711.not_gt (q.trans_eq (map_one _))) (fun i q => q.ne (v i).symm) i
  exact ⟨K, m, f, fun M => (H M).imp fun _ q => ⟨q.1, q.2.1, fun x ⟨i, w, n, e⟩ => q.2.2 x ⟨u i, w, n, (transpose_mul_form_eq_form_mul i).1.symm ▸ e⟩⟩⟩

omit X w g h h0 hI he ht a b h_mem_1711 hγ in
theorem automorphy_factor_norm_bounds (ex : evaluation_valuation_condition) (galois_valuation_estimate : valued_polynomial_hypothesis) (embed_doubled_index : prime_ideal_condition_9) (li : polynomial_valuation_condition_23) (sz : coefficient_valuation_condition) : mv_polynomial_valuation_condition := fun D C c k w ζ z y g h => by
  classical
  obtain ⟨A, _, _, R₀, τ, e, B₀, G₀, x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two, differential_criterion_of_chordal_bounds, index_le_threshold, scaled_height_le_dyadic_bound, scaled_sq_le_base_constant⟩ := ex D c y h.1
  have X₀ : determinant_product_equations c y R₀ τ e B₀ G₀ 1 :=
    ⟨x1, deformed_anticommutator, ⟨cubic_parameter_bound, delta_le_initial_mul_pow_two⟩, ⟨differential_criterion_of_chordal_bounds, one_ne_zero⟩, index_le_threshold, fun k f w q => (one_smul _ _).trans (scaled_height_le_dyadic_bound k f w q), scaled_sq_le_base_constant⟩
  have exi_122 := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨i₀, h0⟩ : ∃ i, exists_rational_intertwiner_of_weight_vanishing C i y ≠ 0 := Function.ne_iff.1 (exi_122.model.ne y h.1)
  obtain ⟨I, hI⟩ : ∃ I, exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C 3 ∘ I) y ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl exi_122 c y h.1).2
  obtain ⟨t, ht⟩ : ∃ t : _ → intertwining_condition D, ∀ i, (t i).1 = exists_rational_intertwiner_of_weight_vanishing C i := ⟨fun i => ⟨exists_rational_intertwiner_of_weight_vanishing C i, exi_122.integral_of_derivation_valuation_bounds i⟩, fun _ => rfl⟩
  obtain ⟨e', he⟩ : ∃ e', e' = (R₀.ev e ^ k * exists_rational_intertwiner_of_weight_vanishing C i₀ y)⁻¹ • e ^ k := ⟨_, rfl⟩
  obtain ⟨g₀, a₀, b₀, sp, O, γ, h_mem_1711, hγ⟩ := galois_valuation_estimate D y h
  obtain ⟨P, Λ, p, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := coordinate_dependence X₀ a2 hc ce cn lv count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wo wz analytic_comparison_of_trace sl pc hk w g h h0 hI he ht a₀ b₀ h_mem_1711 hγ embed_doubled_index sp
  have X := X₀.eval_eq_zero_of_aeval_eq_zero_of_indep p
  replace he : e' = ((eval_eq_zero_of_aeval_eq_zero_of_indep R₀ P).ev e ^ k * exists_rational_intertwiner_of_weight_vanishing C i₀ y)⁻¹ • e ^ k := he
  generalize eval_eq_zero_of_aeval_eq_zero_of_indep R₀ P = R, B₀ * P = B, P⁻¹ * G₀ = G, P.det * 1 = ν at X he bracket_quadratic_form_le eva_104
  obtain ⟨K₁, c₁, f₁, H₁⟩ := finite_dimensional_coordinate_algebra X a2 hc ce cn lv count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wo wz analytic_comparison_of_trace sl pc hk w g h h0 hI he ht a₀ b₀ h_mem_1711 hγ li bracket_quadratic_form_le definable_formula_exists_arrays eva_104
  have eventually_zero_of_wronskian_eq_zero := det_reindexed_matrix_ne_zero X wo w h0 hI he ht
  have e0 := X.ne.1
  have h_loc_2383 := X.ne.2
  have PD : ∀ α, D.OrderedFamilyIso D α → aeval_preserves_congruence D α y = y → ∃ ψ, R.Sub ψ (G * intermediate_field_of_polynomial_hypotheses α * B) ∧ (∀ i (f : intertwining_condition D), f.1 = sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C i) →
      e' * τ f = (G * intermediate_field_of_polynomial_hypotheses α * B).det ^ k • ψ (e' * τ (t i))) ∧ ∀ r s, is_dependent_over_set ((G * intermediate_field_of_polynomial_hypotheses α * B) r s) := fun α a b => by
    obtain ⟨ψ, s, l, rfl, q, -, -, ι, _, Γ, u, u', P, Q, -, -, -, -, -, J, derivation_coordinate_eq_sum, -, deriv_eq_sub_base_value⟩ :=
      exists_nonzero_bounded_relation X a2 hc ce cn lv count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wo wz analytic_comparison_of_trace sl pc hk w g h h0 hI he ht a b
    exact ⟨ψ, s, q, fun r s => (dependent_det_and_entries derivation_coordinate_eq_sum eva_104 eventually_zero_of_wronskian_eq_zero deriv_eq_sub_base_value).2 r.succ s.succ⟩
  choose ψ s1 s2 mul_vec_eq_zero_of_det_ne_zero using PD
  obtain ⟨n, hn⟩ : ∃ n, n = (R.ev e ^ k * exists_rational_intertwiner_of_weight_vanishing C i₀ y)⁻¹ := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ inv_ne_zero (mul_ne_zero (pow_ne_zero _ e0) h0)
  obtain ⟨z', hz⟩ : ∃ z', z' = z * n ^ ((c.N + 1) * k + 1) / (n ^ (c.N + 1) * ν) ^ k := ⟨_, rfl⟩
  have az : is_dependent_over_set z' := by
    have o := (D.norm_kronecker_eq_mul 3).one_mem
    have := ((derivative_denominator_bound c a2 polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria pc hk g h ((lv D 3).2 1 (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level o)) i₀).2 (I, 0, I 0)).mul
      ((dependent_det_and_entries eva_104 eva_104 eventually_zero_of_wronskian_eq_zero rfl).1.pow k).inv
    rw [map_polynomial_family_comp, auxiliary_degree_bound_congr c (F' := exists_rational_intertwiner_of_weight_vanishing C ∘ I) (fun j x m => by
      rcases eq_or_ne j 0 with rfl | n
      · rw [Function.update_self, quartic_height_invariant]; exact automorphic_evaluation_eq cn (coordinate_decomposition w _) o m
      · rw [Function.update_of_ne n]) h.1, ← pow_succ', Nat.sub_add_cancel w.1, det_scaled_evaluation_matrix X wo w he ht, ← hn] at this
    convert this using 1
    replace hI : exists_auxiliary_polynomial_degree_bound c (exists_rational_intertwiner_of_weight_vanishing C ∘ I) y ≠ 0 := hI
    change _ = _ * ((_ * (_ * exists_auxiliary_polynomial_degree_bound c (exists_rational_intertwiner_of_weight_vanishing C ∘ I) y)) ^ k)⁻¹
    have mu_ne_zero := mul_ne_zero (pow_ne_zero (c.N + 1) n0) h_loc_2383
    generalize n ^ (c.N + 1) * ν = μ, (c.N + 1) * k + 1 = j at hz mu_ne_zero ⊢
    rw [hz, hn, inv_pow]
    simp only [mul_pow, ← pow_mul, mul_comm j k]
    field_simp
  rw [← hn] at he
  obtain ⟨l, l1, exists_square_decomposition_of_quartic⟩ := exists_add_hom_ne_zero_on_family
  let E : Option (Fin c.N × Fin c.N × Fin D.n × Fin D.n) → ℂ := fun o => o.elim z' fun q => l (G q.1 q.2.2.1 * B q.2.2.2 q.2.1)
  haveI := IntermediateField.finiteDimensional_adjoin (S := Set.range E) (K := ℚ) (Set.forall_mem_range.2 fun o =>
    IsAlgebraic.isIntegral (Option.rec az (fun _ => (exists_square_decomposition_of_quartic _).1) o))
  let K := K₁ ⊔ IntermediateField.adjoin ℚ (Set.range E)
  obtain ⟨d₀, d1, d2⟩ := exists_uniform_height_bound (k := K) (Finset.univ.image E) fun a m => (le_sup_right : _ ≤ K)
    (IntermediateField.subset_adjoin _ _ (by simpa using m))
  replace d2 := fun o => d2 _ (Finset.mem_image_of_mem E (Finset.mem_univ o))
  obtain ⟨m, m0, hm⟩ := trace_span_of_paired_scalars h.1
  obtain ⟨c₂, H₂⟩ := sz K c.N k
  obtain ⟨c₀, H₀⟩ : Int_100 fun W => (W + (2 * W ^ c₁ + m * d₀ * (D.n * D.n + 1))) ^ c₂ := by pb
  refine ⟨A, inferInstance, inferInstance, R, τ, e', K, c₀, t, X.dom, X.loc, fun q => ?_, inferInstance, fun f => (X.ev f).2, ht,
    ⟨I, (eval_det_eq_det_eval_1 R _).trans_ne eventually_zero_of_wronskian_eq_zero⟩, fun q M p => ?_⟩
  · have := congrArg R.ev (he.symm.trans q)
    rw [map_smul, map_pow, map_zero] at this
    exact mul_ne_zero n0 (pow_ne_zero _ e0) this
  obtain ⟨d₁, p₁, b₁, j₁⟩ := exists_common_height_bound (H₁ (M + 1))
  have pp : 0 < d₁ * (q * (m * d₀ * (D.n * D.n + 1))) := by positivity
  obtain ⟨d, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := H₂ A R _ {α // BoundedPolynomialData D q α ∧ aeval_preserves_congruence D α y = y} (fun i => e' * τ (t i)) (fun α => ψ α α.2.1.1 α.2.2)
    (fun α => G * intermediate_field_of_polynomial_hypotheses α.1 * B) z' M (2 * (M + q + 2) ^ c₁ + (q + m * d₀ * (D.n * D.n + 1))) (fun α => s1 _ _ _) (expression_bound_of_height pp (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (b₁.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
        (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)) (by
      rintro x (o | rfl | ⟨α, r, s, rfl⟩)
      · exact HeightGrowthBounds.up ⟨(le_sup_left : _ ≤ K) (j₁ x o).1, (j₁ x o).2⟩ (dvd_mul_right _ _) pp
      · exact (d2 none).up ⟨d₁ * q * m * (D.n * D.n + 1), by ring⟩ pp
      have := (exists_square_decomposition_of_quartic 1).2 _ (mul_vec_eq_zero_of_det_ne_zero _ α.2.1.1 α.2.2 r s)
      rw [l1, mul_one] at this
      rw [← this, show (G * intermediate_field_of_polynomial_hypotheses α.1 * B) r s = ∑ o : Fin D.n × Fin D.n, α.1 o.2 o.1 * (G r o.2 * B o.1 s) by
        simp only [mul_apply, Fintype.sum_prod_type, Finset.sum_mul, map_apply, mul_comm (G _ _), mul_assoc], map_sum]
      refine (height_growth_bounds_sum (D := q * m * d₀) (m := D.n * D.n + 1) (fun o _ => ?_) (by simp)).up ⟨d₁, by ring⟩ pp
      rw [(exists_square_decomposition_of_quartic _).2 _ (isAlgebraic_rat ℚ _)]
      exact (hm K q _ p α.2.1 α.2.2 _ _).mul (d2 (some (r, s, o.2, o.1)))))
  have le : (2 : ℝ) ^ (M + (2 * (M + q + 2) ^ c₁ + (q + m * d₀ * (D.n * D.n + 1))) + 2) ^ c₂ ≤ 2 ^ (M + q + 2) ^ c₀ :=
    pow_le_pow_right₀ one_le_two (le_of_eq_of_le (congrArg (· ^ c₂) (by ring)) (H₀ _ (by omega)))
  refine ⟨d, u1, mem_subfield_of_algebraic_sequence.trans le, fun x o => (triple_sub_one_mul_eq_zero x (o.imp_right ?_)).imp_right (And.imp_right fun q τ => (q τ).trans le)⟩
  rintro ⟨⟨f, α, a, def_101, ist_100, matrix_criterion_of_valuation_reduction⟩, w', n', rfl⟩
  refine ⟨(⟨α, def_101, ist_100⟩, a), w', n', congrArg _ ?_⟩
  obtain ⟨M', -, d', f₂, -⟩ := exists_orthogonal_decomposition c lv wo sl w def_101.1
  have f₀ : ∀ i, D.OrthogonalTripotentDecomposition M' k ((exists_rational_intertwiner_of_weight_vanishing C ∘ a.1) i) := fun i => tripotent_decomposition_transfer lv d' (coordinate_decomposition w (a.1 i))
  have tt : Subtype.val ∘ t = exists_rational_intertwiner_of_weight_vanishing C := funext ht
  let w₁ : intertwining_condition D := ⟨_, (tripotent_decomposition_auxiliary c wo (valuation_of_transcendence_basis _ f₀ (f₂ a.2.2) a.2.1)).1⟩
  let w₂ : intertwining_condition D := ⟨_, (tripotent_decomposition_auxiliary c wo f₀).1⟩
  have e1 := X.det_scaled_evaluations_eq_smul he (Function.update (t ∘ a.1) a.2.1 ⟨_, (f₂ a.2.2).1⟩) w₁ (congrArg (exists_auxiliary_polynomial_degree_bound c)
    ((Function.comp_update Subtype.val _ _ _).trans (by rw [← Function.comp_assoc, tt])).symm)
  have e2 := X.det_scaled_evaluations_eq_smul he (t ∘ a.1) w₂ (congrArg (exists_auxiliary_polynomial_degree_bound c) (congrArg (· ∘ a.1) tt).symm)
  obtain rfl : f = z • (w₁ * w₂ ^ (k - 1)) := Subtype.ext matrix_criterion_of_valuation_reduction
  refine Eq.trans ?_ (congrArg₂ (fun u v => z' • (u * v ^ (k - 1))) ((congrArg (fun F => (R.wei_130 F).det)
    ((congrArg (Function.update _ _) (s2 α def_101.1 ist_100 a.2.2 ⟨_, (f₂ a.2.2).1⟩ rfl).symm).trans
      (Function.comp_update (fun f => e' * τ f) (t ∘ a.1) _ _).symm)).trans e1) e2).symm
  change e' ^ ((c.N + 1) * k + 1) * τ (z • (w₁ * w₂ ^ (k - 1))) = _
  generalize (c.N + 1) * k + 1 = j at hz ⊢
  rw [he, smul_pow, ← pow_mul, integral_matrix_hypotheses_transfer w.1, smul_pow, smul_mul_smul_comm, ← pow_succ', Nat.sub_add_cancel w.1, smul_smul, hz,
    div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ n0) h_loc_2383)), map_smul, smul_mul_smul_comm, mul_comm z, map_mul, map_pow]
  exact congrArg _ (by ring)

end finite_scale_index.weight_submonoid.P
