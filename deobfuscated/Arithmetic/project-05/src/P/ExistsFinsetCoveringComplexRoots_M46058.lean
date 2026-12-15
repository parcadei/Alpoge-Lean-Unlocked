import P.ExistsCommonNumberField_M89450
import P.ExistsAuxiliaryOfOrbitApproximation_M01556
import P.ApproximateTranslationWeightBound_M74813

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem mem_period_subgroup_iff {z : Fin g → ℂ} :
    z ∈ period_subgroup_locus Ω ↔ ∃ l, period_vector Ω (period_lattice_vector l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i =>
    (v i : ℂ)) =
      period_vector Ω (period_lattice_vector (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [period_vector, period_lattice_vector, complexify_vector_1, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, wed_100⟩ => ⟨_, (e v).symm.trans wed_100⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

private theorem differentiable_theta_term (h : is_period_matrix Ω) :
    Differentiable ℂ (theta_term 2 Ω) :=
  differentiableOn_univ.1 (differentiable_on_theta_family (E := Fin g →
    ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn

theorem theta_projective_embedding (h : is_period_matrix Ω) :
    Pro_100 (theta_term 2 Ω) (period_subgroup_locus Ω) := by
  obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
  have e : ∀ a,
    theta_term 2 Ω (P a) = complex_phase
    (-((2 : ℕ) ^ 2 * (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a))) • theta_period_value 2 Ω a := fun a => by
    rw [h.theta_eq_phase_smul, smul_smul, ← complex_phase_add, neg_add_cancel,
      complex_phase_zero, one_smul, hP]
  refine ⟨differentiable_theta_term h, fun z => ?_, fun _ _ _ =>
    h.eq_zero_of_theta_derivative_proportional, fun z w => ?_,
    P '' Metric.closedBall 0 1, (isCompact_closedBall 0 1).image P.continuous, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (complex_phase_ne_zero _) (h.theta_period_value_ne_zero even_two two_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [mem_period_subgroup_iff, e, e]
    constructor
    · rintro ⟨c, hc⟩
      rw [← eq_inv_smul_iff₀ (complex_phase_ne_zero _), smul_smul, smul_smul] at hc
      obtain ⟨l, rfl⟩ := h.exists_period_of_theta_proportional hc
      exact ⟨l, by rw [map_add, add_sub_cancel_left, hP]⟩
    · rintro ⟨l, hl⟩
      rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
      rw [← hl, h.theta_period_value_translate even_two, smul_smul]
      exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (complex_phase_ne_zero _)]⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    refine ⟨P (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ⟨_, ?_, rfl⟩,
      mem_period_subgroup_iff.2 ⟨(fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), ?_⟩⟩
    · have hx : ∀ x : Fin g → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      exact mem_closedBall_zero_iff.2 (max_le (hx _) (hx _))
    · rw [← hP, ← map_sub]
      congr 1
      ext i <;> simp [period_lattice_vector]

theorem exists_theta_scaling (h : is_period_matrix Ω) (a : period_coordinate_space (Fin g)) :
    ∃ c : ℂ, c ≠ 0 ∧ exi_109 2 Ω ((2 : ℝ) • a) = c • theta_term 2 Ω (period_vector Ω a) := by
  refine ⟨_, complex_phase_ne_zero _, Eq.trans (funext fun b =>
    ?_) (h.theta_eq_phase_smul 2 a)⟩
  rw [period_coordinate_eval_eq h, theta_period_value, Nat.cast_ofNat]

private theorem exists_kernel_of_minors_zero {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {A : Matrix α β ℂ}
    (h : ∀ I : β → α, (A.submatrix I id).det = 0) : ∃ v ≠ 0, A *ᵥ v = 0 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨L, hL⟩ := A.toLin'.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v wed_100 => by_contra fun v0 => hn v v0 wed_100)
  have e : LinearMap.toMatrix' L * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have e' : (LinearMap.toMatrix' L * A).det =
      detRowAlternating.toMultilinearMap fun k => ∑ b, LinearMap.toMatrix' L k b • A b := by
    refine congrArg det ?_
    ext k j
    simp [mul_apply]
  rw [e, det_one, MultilinearMap.map_sum] at e'
  refine one_ne_zero (e'.trans (Finset.sum_eq_zero fun I _ => ?_))
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (h I)

private theorem weierstrass_derivative_formula (h : is_period_matrix Ω) (a : period_coordinate_space (Fin g))
    (b : paired_residue_indices (Fin g) 2) (i : Fin g) :
    2 * Real.pi * Complex.I * valuation_comparison_of_linear_forms 2 Ω a b (some i) = complex_phase (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a)
      *
      (2 * Real.pi * Complex.I * a.1 i * theta_term 2 Ω ((2 : ℂ)⁻¹ • period_vector Ω a) b +
        fderiv ℂ (theta_term 2 Ω) ((2 : ℂ)⁻¹ • period_vector Ω a)
          (Pi.single i 2⁻¹) b) := by
  have d₁ := (adjoint_orbit_dot_product_identity h (a + residue_period_coordinates b) i).const_mul
    (complex_phase (real_pairing (residue_period_coordinates b) a))
  have d₂ := (has_deriv_at_complex_phase
    ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * (a.1 i : ℂ))).const_add
    (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a)))).fun_mul
      (hasDerivAt_pi.1 (has_deriv_at_translated_line (differentiable_theta_term h)
        ((2 : ℂ)⁻¹ • period_vector Ω a) 0 (Pi.single i 2⁻¹)) b)
  have e := HasDerivAt.unique (d₁.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)) d₂
  · simp only [id, mul_zero, add_zero, zero_smul, mul_one] at e
    simp only [valuation_comparison_of_linear_forms, of_apply]
    linear_combination e
  · have e₁ : ((2 : ℕ) : ℂ) • ((2 : ℂ)⁻¹ • period_vector Ω a + s • (Pi.single i 2⁻¹ : Fin g →
      ℂ) + 0) =
        period_vector Ω a + Pi.single i s := by
      funext j
      simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    have e₂ := period_vector_pairing_identity h.1 a (residue_period_coordinates b)
    simp only [theta_term, riemann_theta, id, mul_smul, e₁, ← tsum_mul_left, ← complex_phase_add]
    refine tsum_congr fun l => congrArg complex_phase ?_
    rw [period_quadratic_expansion h.1 (a + residue_period_coordinates b) fun i => l i,
      real_pairing_skew a (residue_period_coordinates b)]
    simp only [period_vector_add, Prod.fst_add, complexify_add_1, two_smul, dotProduct_add,
      add_dotProduct, dotProduct_single,
      Pi.add_apply, e₂, complexify_vector_1]
    push_cast
    ring

theorem matrix_condition_at_two (g : ℕ) : level_dimension_condition g 2 := by
  intro Ω h a h0
  obtain ⟨v, v0, wed_100⟩ := exists_kernel_of_minors_zero (A := valuation_comparison_of_linear_forms 2 Ω a) (congrFun h0)
  set z : Fin g → ℂ := (2 : ℂ)⁻¹ • period_vector Ω a with hz
  set E : ℂ := complex_phase (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a) with hE
  have inverse_matrix_relations : E ≠ 0 := complex_phase_ne_zero _
  have hn : ∀ b, valuation_comparison_of_linear_forms 2 Ω a b none = E * theta_term 2 Ω z b := fun b => by
    have e := congrFun (h.theta_eq_phase_smul 2 ((2 : ℝ)⁻¹ • a)) b
    rw [theta_period_value, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero, ← period_coordinate_eval_eq h,
      period_map_real_smul, Prod.smul_fst,
      complexify_smul] at e
    rw [hz, hE]
    refine e.trans ?_
    push_cast
    rw [Pi.smul_apply, smul_eq_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    congr 2
    ring
  have hb : ∀ b, v none * (E * theta_term 2 Ω z b) + ∑ i,
    valuation_comparison_of_linear_forms 2 Ω a b (some i) * v (some i) = 0 := fun b => by
    have e := congrFun wed_100 b
    rwa [mulVec, dotProduct, Fintype.sum_option, hn, mul_comm] at e
  have ht : (fun i => v (some i) * 2⁻¹) = ∑ i, v (some i) • (Pi.single i 2⁻¹ : Fin g → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : (fun i => v (some i) * 2⁻¹) = 0 := by
    refine h.eq_zero_of_theta_derivative_proportional (z := z)
      (c := -(2 * Real.pi * Complex.I * (v none + ∑ i, v (some i) * a.1 i))) ?_
    funext b
    refine mul_left_cancel₀ inverse_matrix_relations ?_
    have e : E * ∑ i, v (some i) * fderiv ℂ (theta_term 2 Ω) z (Pi.single i 2⁻¹) b =
        2 * Real.pi * Complex.I * ∑ i, valuation_comparison_of_linear_forms 2 Ω a b (some i) * v (some i) -
          2 * Real.pi * Complex.I * (E * theta_term 2 Ω z b) * ∑ i,
            v (some i) * a.1 i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination -v (some i) * weierstrass_derivative_formula h a b i
    rw [ht, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination e + 2 * Real.pi * Complex.I * hb b
  have h2 : ∀ i, v (some i) = 0 := fun i => by simpa using congrFun h1 i
  obtain ⟨b, exi_122⟩ := Function.ne_iff.1 ((theta_projective_embedding h).ne_zero z)
  refine v0 (funext fun j => ?_)
  obtain _ | i := j
  · simpa [h2, inverse_matrix_relations, show theta_term 2 Ω z b ≠ 0 from exi_122] using hb b
  · exact h2 i

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem normalized_point_smul {N : ℕ} (h : is_period_matrix Ω) (h' : is_period_matrix Ω')
    (M₀ : M ≠ 0) (hN : N ∣ M) {κ : ℂ}
    (k : theta_coefficient M Ω = κ • theta_coefficient M Ω') (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    exi_109 N Ω (torsion_card_le_degree_pow M l) = κ • exi_109 N Ω' (torsion_card_le_degree_pow M l) := by
  have e (W : Matrix (Fin g) (Fin g) ℂ) : theta_period_value M W 0 = theta_coefficient M W :=
    funext fun b => by simp [theta_period_value, stable_of_integral_pairing, real_pairing, complex_phase_zero, theta_coefficient]
  have key := (h.theta_period_proportional_iff h' M₀ κ).1 (by rwa [e, e])
  obtain ⟨j, hj⟩ := hN
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  funext b
  obtain ⟨u, hu⟩ : ∃ u, residue_period_coordinates b = (M : ℝ)⁻¹ • period_lattice_vector u :=
    ⟨(j : ℤ) • integer_series_to_laurent b, by
    rw [residue_vector_eq_inv_smul_period, period_lattice_vector_zsmul, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  have sum : torsion_card_le_degree_pow M l + residue_period_coordinates b = (M : ℝ)⁻¹ • period_lattice_vector (l + u) := by
    rw [torsion_card_le_degree_pow, hu, ← smul_add, ← period_lattice_vector_add]
  rw [Pi.smul_apply, period_coordinate_eval_eq h, period_coordinate_eval_eq h', stable_of_integral_pairing,
    stable_of_integral_pairing, sum, key, smul_eq_mul, mul_left_comm]

omit [Fintype ι] in
private theorem adjoint_orbit_denominator_bound {N n : ℕ} (h : is_period_matrix Ω) (hN : Even N) (M₀ : M ≠ 0)
    (T : Finset ι)
    (hM : N * (T.card * n).factorial ∣ M) {P : ι → MvPolynomial (paired_residue_indices (Fin g) N) ℂ}
    (hP : ∀ b ∈ T, (P b).IsHomogeneous n ∧ ∃ a, eval (exi_109 N Ω a) (P b) ≠ 0) :
    ∃ l, ∀ b ∈ T, eval (exi_109 N Ω (torsion_card_le_degree_pow M l)) (P b) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ :=
    arithmetic_height_condition_holds g N M (T.card * n) 1 Ω (T.image fun b => rename (Prod.mk 0) (P b)) h hN M₀ hM
    ((Finset.sum_image_le_of_nonneg fun _ _ =>
      Nat.zero_le _).trans ((Finset.sum_le_card_nsmul _ _ n fun b hb =>
      (hP b hb).1.rename_isHomogeneous.totalDegree_le).trans_eq (smul_eq_mul ..)))
    fun H hH => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hH
      obtain ⟨hom, a, ha⟩ := hP b hb
      refine ⟨⟨fun _ => n, fun d hd => funext fun j => ?_⟩, fun _ => a, by rwa [eval_rename]⟩
      rw [← hom.rename_isHomogeneous hd]
      simp [Finsupp.weight_apply, Finsupp.sum, Pi.single_apply, eq_iff_true_of_subsingleton]
  refine ⟨l 0, fun b hb => ?_⟩
  have := hl _ (Finset.mem_image_of_mem _ hb)
  rwa [eval_rename] at this

private theorem homogeneous_relation_vanishes_on_theta (h : is_period_matrix Ω) {n : ℕ}
    {Q : MvPolynomial (paired_residue_indices (Fin g) 2) ℂ} (hQ : Q.IsHomogeneous n)
    (k : ∀ a, eval (exi_109 2 Ω a) Q = 0) (w : Fin g → ℂ) :
      eval (theta_term 2 Ω w) Q = 0 := by
  obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
  obtain ⟨a, rfl⟩ := hP ▸ P.surjective w
  obtain ⟨c, c₀, hc⟩ := exists_theta_scaling h a
  simpa [hc, eval_smul_of_homogeneous_ternary hQ, c₀] using k ((2 : ℝ) • a)

theorem exists_period_preserving_linear_equiv {L : Type} [Field L] [NumberField L] (z : AlgebraicPeriodData g M L) (M₀ : M ≠ 0)
    (hM : differential_dimension_bound g ∣ M)
    (h : is_period_matrix Ω') {κ : ℂ} (k : theta_coefficient M z.Ω = κ • theta_coefficient M Ω') :
    ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), (∀ v, T v ∈ period_subgroup_locus Ω' ↔ v ∈ period_subgroup_locus z.Ω) ∧
      ∀ w, ∃ a : ℂ, theta_term 2 z.Ω w = a • theta_term 2 Ω' (T w) := by
  have h_mem_2487 := z.exi_130
  have level {n : ℕ} (hn : n ≤ (4 ^ g + 1) * genus_level_degree_bound g 2) : 2 * n.factorial ∣ M :=
    (mul_dvd_mul_left 2 (Nat.factorial_dvd_factorial hn)).trans hM
  have sta_101 := normalized_point_smul h_mem_2487 h M₀ ((dvd_mul_right _ _).trans hM : 2 ∣ M) k
  have infinite_place_bounds_1 : κ ≠ 0 := fun q => normalized_point_ne_zero h_mem_2487 even_two two_ne_zero _ (by rw [sta_101 0, q, zero_smul])
  have mat_110 (l) :
    ∃ a, (2 : ℝ) • a = torsion_card_le_degree_pow M l ∧ ∃ c : ℂ,
    theta_term 2 z.Ω (period_vector z.Ω a) = c • theta_term 2 Ω'
    (period_vector Ω' a) ∧
      (l = 0 → a = 0) := by
    obtain ⟨c, c₀, hc⟩ := exists_theta_scaling h_mem_2487 ((2 : ℝ)⁻¹ • torsion_card_le_degree_pow M l)
    obtain ⟨c', -, hc'⟩ := exists_theta_scaling h ((2 : ℝ)⁻¹ • torsion_card_le_degree_pow M l)
    rw [smul_inv_smul₀ two_ne_zero] at hc hc'
    refine ⟨_, smul_inv_smul₀ two_ne_zero _, c⁻¹ * (κ * c'), ?_, fun q => by
      simp [q, torsion_card_le_degree_pow, period_lattice_vector_zero]⟩
    rw [mul_smul, mul_smul, ← hc', ← sta_101, hc, inv_smul_smul₀ c₀]
  obtain ⟨e, d, ρ, hd, free, -, hρ⟩ :=
    arithmetic_system_of_density mv_polynomial_property_holds polynomial_specialization_condition_holds_9 arithmetic_height_condition_holds g 2 M L z even_two
    (matrix_condition_at_two g) M₀ (level (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have he : Function.Injective e := fun s t q => X_injective (R := ℂ) (sub_eq_zero.1
    (free _ 1 ((isHomogeneous_X ℂ s).sub (isHomogeneous_X ℂ t)) fun a => by simp [q]))
  let Q (b : paired_residue_indices (Fin g) 2) : MvPolynomial (paired_residue_indices (Fin g) 2) ℂ :=
    ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b e)
  have hom (b) : (Q b).IsHomogeneous d := IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
      isHomogeneous_X ℂ ((m j).elim b e)) _
  classical
  obtain ⟨l, hl⟩ := adjoint_orbit_denominator_bound (n := d - 1) h_mem_2487 even_two M₀ {b | b ∉ Set.range e}
    (level (Nat.mul_le_mul ((Finset.card_le_univ _).trans (by
      simp [← mul_pow])) (d.sub_le 1 |>.trans hd)))
    (P := fun b => pderiv b (Q b)) fun b hb => ⟨(hom b).pderiv, (hρ b (Finset.mem_filter.1 hb).2).2⟩
  obtain ⟨a, ha, c, hc, -⟩ := mat_110 l
  obtain ⟨a₀, -, c₀, hc₀, zero⟩ := mat_110 0
  have mab_100 := (theta_projective_embedding h_mem_2487).projective_embedding_coordinate_comparison
    (theta_projective_embedding h) he (d := d) (Q := Q) hc fun b hb => by
    refine ⟨hom b, fun i hi => ?_, homogeneous_relation_vanishes_on_theta h_mem_2487 (hom b) (hρ b hb).1,
      homogeneous_relation_vanishes_on_theta h (hom b) fun a => ?_, ?_⟩
    · rw [show Q b = rename (·.elim b e) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) by simp [Q]] at hi
      obtain ⟨_ | o, -, rfl⟩ := mem_vars_rename _ _ hi
      exacts [Or.inl rfl, Or.inr ⟨o, rfl⟩]
    · have := plane_point_data.normalized_point_product_formula arithmetic_height_condition_holds h even_two M₀
        (level (hd.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))) (fun o =>
          o.elim b e) (fun m => z.i (ρ b m))
        (fun l => by
          have q : eval _ (Q b) = 0 := (hρ b hb).1 (torsion_card_le_degree_pow M l)
          rw [sta_101, eval_smul_of_homogeneous_ternary (hom b),
            mul_eq_zero_iff_left (pow_ne_zero _ infinite_place_bounds_1)] at q
          simpa [Q] using q) a
      simpa [Q] using this
    · obtain ⟨t, -, ht⟩ := exists_theta_scaling h_mem_2487 a
      have := hl b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
      rw [← ha, ht, eval_smul_of_homogeneous_ternary (hom b).pderiv] at this
      exact right_ne_zero_of_mul this
  exact (theta_projective_embedding h_mem_2487).bounded_numerator_lift (theta_projective_embedding h)
    ((theta_projective_embedding h_mem_2487).polynomial_relations_of_system_labels (theta_projective_embedding h) mab_100) ⟨c₀, by
      have origin (W : Matrix (Fin g) (Fin g) ℂ) : period_vector W 0 = 0 := by
        funext i
        simp [period_vector, complexify_vector_1, mulVec, dotProduct]
      rwa [zero rfl, origin, origin] at hc₀⟩

theorem exists_scalar_reduction {L : Type} [Field L] [NumberField L] (z : AlgebraicPeriodData g M L) (M₀ : M ≠ 0)
    (hM : differential_dimension_bound g ∣ M)
    (h : is_period_matrix Ω') {κ : ℂ} (k : theta_coefficient M z.Ω = κ • theta_coefficient M Ω') :
      lattice_relation (period_subgroup_locus z.Ω) (period_subgroup_locus Ω') :=
  (exists_period_preserving_linear_equiv z M₀ hM h k).imp fun _ hT => hT.1

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Module Height

variable {g M H k : ℕ} {Λ Λ' h_arg_6286 : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ}

open Polynomial in
theorem exists_finset_covering_complex_roots (R : List (List ℤ)) : ∃ Z : Finset ℂ, Z.card ≤ (R.map List.length).sum ∧
    ∀ x : ℂ, ∀ l ∈ R, (∃ a ∈ l, a ≠ 0) → l.foldr (fun (a : ℤ) s => a + x * s) 0 = 0 → x ∈ Z := by
  classical
  have one (l : List ℤ) : ∃ P : ℂ[X], P.natDegree ≤ l.length ∧ (P = 0 → ∀ a ∈ l, a = 0) ∧
      ∀ x, P.eval x = l.foldr (fun (a : ℤ) s => a + x * s) 0 := by
    induction l with
    | nil => exact ⟨0, le_rfl, by simp, by simp⟩
    | cons a l ih =>
      obtain ⟨P, d, z, e⟩ := ih
      refine ⟨C (a : ℂ) + X * P, ?_, fun o => ?_, fun x => by simp [e]⟩
      · rw [natDegree_C_add, List.length_cons, add_comm]
        exact natDegree_mul_le.trans (add_le_add natDegree_X_le d)
      · obtain rfl : a = 0 := by simpa using congrArg (eval 0) o
        exact List.forall_mem_cons.2 ⟨rfl, z (by simpa using o)⟩
  induction R with
  | nil => exact ⟨∅, le_rfl, by simp⟩
  | cons l R ih =>
    obtain ⟨Z, c, m⟩ := ih
    obtain ⟨P, d, z, e⟩ := one l
    refine ⟨P.roots.toFinset ∪ Z, (Finset.card_union_le _ _).trans (add_le_add
      ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans d)) c), fun x =>
        List.forall_mem_cons.2
        ⟨fun ⟨a, h, o⟩ r => ?_, fun l h o r => Finset.mem_union_right _ (m x l h o r)⟩⟩
    exact Finset.mem_union_left _ (Multiset.mem_toFinset.2 ((mem_roots fun q =>
      o (z q a h)).2 ((e x).trans r)))

theorem list_length_sum_bound (M₀ : M ≠ 0) (h_loc_9582 : 8 ∣ M) (level : differential_dimension_bound g ∣ M) (H : ℕ) :
    ∃ S : Finset (Matrix (Fin g) (Fin g) ℂ),
      S.card ≤ ((integer_tuple_list ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map
      List.length).sum ^ (M ^ g * M ^ g * (M ^ g * M ^ g)) ∧ ∀ (L : Type) [Field L] [NumberField L]
      (z : AlgebraicPeriodData g M L), finrank ℚ L ≤ H → mulHeight z.y ≤ H → ∃ Ω ∈ S,
        lattice_relation (period_subgroup_locus z.Ω) (period_subgroup_locus Ω) := by
  classical
  obtain ⟨Z, c, m⟩ := exists_finset_covering_complex_roots (integer_tuple_list ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  let code (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // is_period_matrix Ω})
    (b : paired_residue_indices (Fin g) M × paired_residue_indices (Fin g) M) :=
    theta_coefficient M Ω.1 b.1 / theta_coefficient M Ω.1 b.2
  refine ⟨(Fintype.piFinset fun _ => Z).image fun x => if h : ∃ Ω,
    code Ω = x then h.choose.1 else 0,
    Finset.card_image_le.trans ?_, fun L _ _ z hd hy => ?_⟩
  · simpa using Nat.pow_le_pow_left c _
  have h : ∃ Ω, code Ω = code ⟨_, z.exi_130⟩ := ⟨_, rfl⟩
  refine ⟨h.choose.1, Finset.mem_image.2 ⟨_, Fintype.mem_piFinset.2 fun b => ?_, dite_eq_left h⟩,
    ?_⟩
  · obtain ⟨κ, infinite_place_bounds_1, e⟩ := z.torsion_subgroup_reduction
    obtain ⟨l, a, o, r⟩ := exists_bounded_integer_relation_1 z.i hd ((mul_height_div_le z.y b.1 b.2).trans hy)
    refine m _ l a o ?_
    simpa only [code, e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ infinite_place_bounds_1,
      Function.comp_apply] using r
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (normalized_point_ne_zero z.exi_130 (even_iff_two_dvd.2 (.trans (by decide) h_loc_9582)) M₀ 0)
  replace hb : theta_coefficient M z.Ω b ≠ 0 := fun q => hb (by
    rw [period_coordinate_eval_eq z.exi_130, stable_of_integral_pairing, zero_add, show theta_value_1 _ _ = 0 from q,
      mul_zero, Pi.zero_apply])
  refine exists_scalar_reduction z M₀ level h.choose.2 (κ := theta_coefficient M z.Ω b / theta_coefficient M h.choose.1 b) (funext fun a =>
    ?_)
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun h.choose_spec (a,
    b),
    div_mul_cancel₀ _ hb]

end NumberFieldEmbeddings_1

end
