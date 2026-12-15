import P.ComputableIdentity_M73204
import P.HomogeneousEvalIffSumProducts_M65313
import P.AnalyticBoundOfCoeffVanishing_M01904
import P.QuadraticFormValueTransposeMulMul_M59502
import P.CastMatrixMulEqOne_M69415
import P.PeriodMatrixLocusNonempty_M84935

section
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem im_integer_congruence (Ω : Matrix (Fin g) (Fin g) ℂ) (U : Matrix (Fin g) (Fin g) ℤ) :
    ((U.map Int.cast)ᵀ * Ω * U.map Int.cast : Matrix _ _ ℂ).map Complex.im =
      (U.map Int.cast)ᵀ * Ω.map Complex.im * U.map Int.cast := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Complex.re_sum]

theorem exists_period_reduced_real_part (d : 2 ∣ r) (z : r ≠ 0) (s : is_period_matrix Ω) :
    ∃ Ω' M, is_period_matrix Ω' ∧ CyclotomicMonomialOperator M ∧ period_residue_value r Ω' = M (period_residue_value r Ω) ∧
    Ω'.map Complex.im = Ω.map Complex.im ∧ ∀ i j, |(Ω' i j).re| ≤ 1 / 2 := by
  have b : (Matrix.of fun i j => -round (Ω i j).re : Matrix (Fin g) (Fin g) ℤ).IsSymm := by
    ext i j
    simp [s.1.apply i j]
  obtain ⟨h, M, m, e⟩ := period_residue_add_int_matrix d z s b
  refine ⟨_, M, h, m, e, ?_, fun i j => ?_⟩
  · ext i j
    simp
  · have := abs_sub_round (Ω i j).re
    simpa [sub_eq_add_neg] using this

theorem period_residue_transform (d : 2 ∣ r) (z : r ≠ 0) (s : is_period_matrix Ω) :
    ∃ (Ω' : _) (c : ℂ) (M : _), is_period_matrix Ω' ∧ CyclotomicMonomialOperator M ∧ c ≠ 0 ∧
    period_residue_value r Ω' = c • M (period_residue_value r Ω) ∧ ∀ (Ω'' : _) (c' : ℂ) (M' : _), is_period_matrix Ω'' →
      CyclotomicMonomialOperator M' → c' ≠ 0 →
      period_residue_value r Ω'' = c' • M' (period_residue_value r Ω') → 10 ≤ 11 * ‖c'‖ := by
  set N : Set ℝ :=
    {t | ∃ (Ω' : _) (c : ℂ) (M : _), is_period_matrix Ω' ∧ CyclotomicMonomialOperator M ∧ c ≠ 0 ∧
    period_residue_value r Ω' = c • M (period_residue_value r Ω) ∧ t = ‖period_residue_value r Ω'‖} with hN
  have ne : N.Nonempty := ⟨_, Ω, 1, 1, s, CyclotomicMonomialOperator.tendsto_of_flat_valuation_transfer, one_ne_zero, by simp, rfl⟩
  have p : (0 : ℝ) < 2 ^ g := by positivity
  have lb : ∀ t ∈ N, (2 ^ g : ℝ)⁻¹ ≤ t := by
    rintro _ ⟨Ω', c, M, s', -, -, -, rfl⟩
    rw [inv_le_iff_one_le_mul₀' p]
    exact one_le_scaled_period_norm d z s'
  have norm_sq_mul_pow_le_sum_of_squares : BddBelow N := ⟨_, lb⟩
  have pos : 0 < sInf N := lt_of_lt_of_le (inv_pos.2 p) (le_csInf ne lb)
  obtain ⟨t, ⟨Ω', c, M, s', m, c0, e, rfl⟩, lt⟩ :=
    exists_lt_of_csInf_lt ne (show sInf N < 11 / 10 * sInf N by linarith)
  refine ⟨Ω', c, M, s', m, c0, e, fun Ω'' c' M' s'' m' h_loc_2249 e' => ?_⟩
  have h : sInf N ≤ ‖period_residue_value r Ω''‖ :=
    csInf_le norm_sq_mul_pow_le_sum_of_squares ⟨Ω'', c' * c, M' * M, s'', m'.mul m, mul_ne_zero h_loc_2249 c0, by
    rw [e', e]; simp [smul_smul], rfl⟩
  rw [e', norm_smul, m'.norm_cyclotomic_monomial z] at h
  have := norm_nonneg c'
  by_contra k
  push Not at k
  nlinarith [mul_le_mul_of_nonneg_left lt.le this]

theorem period_values_eq_scaled_operator (d : 2 ∣ r) (z : r ≠ 0) (s : is_period_matrix Ω) :
    ∃ (Ω' : _) (c : ℂ) (M : _), quadratic_atlas_bound Ω' ∧ CyclotomicMonomialOperator M ∧ c ≠ 0 ∧
      period_residue_value r Ω = c • M (period_residue_value r Ω') := by
  obtain ⟨Ω₁, c, M, s₁, m, c0, e, h⟩ := period_residue_transform d z s
  have hs : (Ω₁.map Complex.im).IsSymm := s₁.1.map _
  obtain ⟨U, u, k⟩ := exists_reduced_integral_basis g (Ω₁.map Complex.im) hs (1 / 2) (by
    norm_num) (fun U u i => by
    obtain ⟨s₂, M₂, m₂, e₂⟩ := period_values_congruence_transform d z s₁ u
    obtain ⟨h_arg_3901, M₃, s₃, m₃, e₃, i₃, r₃⟩ := exists_period_reduced_real_part d z s₂
    obtain ⟨h_arg_4361, c₄, M₄, s₄, m₄, n₄, h_arg_8838, e₄⟩ := period_residue_partial_inversion d z s₃ i
    have := h h_arg_4361 c₄ (M₄ * M₃ * M₂) s₄ ((m₄.mul m₃).mul m₂) h_arg_8838 (by rw [e₄, e₃, e₂]; rfl)
    rw [← im_integer_congruence, ← i₃, Matrix.map_apply]
    have p : 0 < (h_arg_3901 i i).im := s₃.2.diag_pos (i := i)
    have q : ‖h_arg_3901 i i‖ ^ 2 = (h_arg_3901 i i).re ^ 2 + (h_arg_3901 i i).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have a : 4 / 5 ≤ ‖h_arg_3901 i i‖ := by nlinarith
    have b := abs_le.1 (r₃ i i)
    by_contra k
    push Not at k
    nlinarith)
  obtain ⟨s₂, M₂, m₂, e₂⟩ := period_values_congruence_transform d z s₁ u
  obtain ⟨h_arg_3901, M₃, s₃, m₃, e₃, i₃, r₃⟩ := exists_period_reduced_real_part d z s₂
  obtain ⟨M', m', e'⟩ := ((m₃.mul m₂).mul m).transcendence_basis_comparison z
  refine ⟨h_arg_3901, c⁻¹, M', ⟨⟨s₃, fun x => ?_⟩, fun i j => (r₃ i j).trans (by norm_num)⟩, m',
    inv_ne_zero c0, ?_⟩
  · have := k x
    rw [i₃, im_integer_congruence]
    push_cast
    linarith
  · have : M' (M₃ (M₂ (M (period_residue_value r Ω)))) = period_residue_value r Ω :=
      congrArg (fun F : End ℂ _ => F (period_residue_value r Ω)) e'
    rw [e₃, e₂, e]
    simp [this, smul_smul, c0]

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

end

end

section
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem continuous_on_period_residue_value (g r : ℕ) :
    ContinuousOn (period_residue_value r) {Ω : Matrix (Fin g) (Fin g) ℂ | is_period_matrix Ω} := by
  let p : Matrix (Fin g) (Fin g) ℂ → has_bounded_algebraic_relation g :=
    fun Ω => (0, fun s => Ω (Quot.out s).1 (Quot.out s).2)
  have c : Continuous p := continuous_const.prodMk (continuous_pi fun s => by fun_prop)
  have e : ∀ Ω, is_period_matrix Ω → complex_parameter_matrix_1 (p Ω) = Ω := fun Ω h => by
    ext i j
    have : s((Quot.out s(i, j)).1, (Quot.out s(i, j)).2) = s(i, j) := Quot.out_eq _
    simp only [complex_parameter_matrix_1, p, of_apply]
    rcases Sym2.eq_iff.1 this with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]
    · rw [a, b]
      exact h.1.apply _ _
  refine ((period_matrix_locus_property (g := g) (r := r)).continuousOn.comp c.continuousOn fun Ω h =>
    ?_).congr fun Ω h => ?_
  · show is_period_matrix (complex_parameter_matrix_1 (p Ω))
    rwa [e Ω h]
  · simp only [Function.comp_apply, frame_rank_coordinates, e Ω h, p, Complex.exp_zero, one_smul]

theorem mem_residue_function_set_of_closure (d : 8 ∣ r) (z : r ≠ 0) {w : paired_residue_indices (Fin g) r → ℂ}
    (h : w ∈ closure {y | ∃ (Ω : _) (c : ℂ), quadratic_atlas_bound Ω ∧ y = c • period_residue_value r Ω})
      (k : paired_residue_criterion (w · ≠ 0)) : w ∈ residue_function_set g r := by
  have d₂ : 2 ∣ r := Dvd.dvd.trans (by norm_num) d
  obtain ⟨δ, δ₀, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ b, w b ≠ 0 → 2 * δ ≤ ‖w b‖ := by
    have : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ b, w b ≠ 0 → 2 * δ ≤ ‖w b‖ := by
      refine Filter.eventually_all.2 fun b => ?_
      by_cases q : w b = 0
      · simp [q]
      · have : ∀ᶠ δ : ℝ in nhds 0, δ ≤ ‖w b‖ / 2 := eventually_le_nhds (half_pos (norm_pos_iff.2 q))
        filter_upwards [nhdsWithin_le_nhds this] with δ a _
        linarith
    exact (eventually_mem_nhdsWithin.and this).exists
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 ^ g * (‖w‖ + δ) := ⟨_, rfl⟩
  have A₀ : 0 < A := by rw [hA]; positivity
  obtain ⟨C, tot_100, period_series_value, hC⟩ := exists_compact_of_residue_lower_bound g d z (div_pos δ₀ A₀)
  have K : IsCompact ((fun q : ℂ × Matrix (Fin g) (Fin g) ℂ =>
    q.1 • period_residue_value r q.2) '' Metric.closedBall 0 A ×ˢ C) :=
    ((isCompact_closedBall 0 A).prod tot_100).image_of_continuousOn (continuous_fst.continuousOn.smul
      ((continuous_on_period_residue_value g r).comp continuous_snd.continuousOn fun q a => period_series_value _ a.2))
  have m := closure_minimal (s := Metric.ball w δ ∩ {y | ∃ (Ω : _) (c : ℂ), quadratic_atlas_bound Ω ∧
    y = c • period_residue_value r Ω}) ?_ K.isClosed
    (Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self δ₀, h⟩)
  · obtain ⟨⟨c, Ω⟩, a, rfl⟩ := m
    refine ⟨Ω, c, period_series_value _ a.2, ?_, rfl⟩
    rintro rfl
    obtain ⟨b, -, n⟩ := k (fun _ => ⟨0, Nat.pos_of_ne_zero z⟩, fun _ => ⟨0, Nat.pos_of_ne_zero z⟩)
    simp at n
  rintro _ ⟨n, Ω, c, a, rfl⟩
  rw [mem_ball_iff_norm] at n
  have u : ‖c‖ * ‖period_residue_value r Ω‖ ≤ ‖w‖ + δ := by
    rw [← norm_smul]
    linarith [norm_sub_norm_le (c • period_residue_value r Ω) w]
  have v : ‖c‖ ≤ A := by
    have := mul_le_mul_of_nonneg_left (one_le_scaled_period_norm d₂ z a.1.1) (norm_nonneg c)
    have := mul_le_mul_of_nonneg_left u (by positivity : (0 : ℝ) ≤ 2 ^ g)
    nlinarith
  refine ⟨(c, Ω), ⟨mem_closedBall_zero_iff.2 v, hC Ω a fun b => ?_⟩, rfl⟩
  obtain ⟨b', x, y⟩ := k b
  refine ⟨b', x, ?_⟩
  have a₁ := hδ b' y
  have a₂ := norm_le_pi_norm (c • period_residue_value r Ω - w) b'
  have a₃ := norm_sub_norm_le (w b') ((c • period_residue_value r Ω) b')
  rw [norm_sub_rev] at a₃
  rw [Pi.sub_apply] at a₂
  have a₄ : ‖(c • period_residue_value r Ω) b'‖ ≤ A * ‖period_residue_value r Ω b'‖ := by
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_right v (norm_nonneg _)
  exact (div_le_iff₀' A₀).2 (by linarith)

theorem mem_cone_of_closure_nonvanishing (d : 8 ∣ r) (z : r ≠ 0) {v} (h : v ∈ closure (residue_function_set g r))
    (k : paired_residue_criterion (v · ≠ 0)) : v ∈ residue_function_set g r := by
  have d₂ : 2 ∣ r := Dvd.dvd.trans (by norm_num) d
  have s : residue_function_set g r ⊆ ⋃ M ∈ {M : End ℂ (paired_residue_indices (Fin g) r → ℂ) | CyclotomicMonomialOperator M},
      M '' {y | ∃ (Ω : _) (c : ℂ), quadratic_atlas_bound Ω ∧ y = c • period_residue_value r Ω} := by
    rintro _ ⟨Ω, c, a, -, rfl⟩
    obtain ⟨Ω', c', M, b, m, -, e⟩ := period_values_eq_scaled_operator d₂ z a
    exact Set.mem_biUnion m ⟨_, ⟨Ω', c * c', b, rfl⟩, by rw [e, map_smul, mul_smul]⟩
  have t := closure_mono s h
  rw [(ncard_cyclotomic_operators_le z).1.closure_biUnion] at t
  obtain ⟨M, m, t⟩ := Set.mem_iUnion₂.1 t
  obtain ⟨M', -, e⟩ := CyclotomicMonomialOperator.transcendence_basis_comparison z m
  have e' : M (M' v) = v := by
    rw [← End.mul_apply, mul_eq_one_comm.1 e, End.one_apply]
  have q := image_closure_subset_closure_image M'.continuous_of_finiteDimensional ⟨v, t, rfl⟩
  rw [Set.image_image] at q
  simp only [← End.mul_apply, e, End.one_apply, Set.image_id'] at q
  exact e' ▸ CyclotomicMonomialOperator.map m _ (mem_residue_function_set_of_closure d z q
    (CyclotomicMonomialOperator.support_condition_of_monomial_operator m (by rwa [e'])))

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

end

end

section
open ExplicitBounds_1.ArithmeticBounds
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem homogeneous_period_growth (d : 2 ∣ r) (z : r ≠ 0) {l N K : ℕ} (k : K = 2 * (g + 1) ^ g)
    (n : K * (r * r) * (32 * K + 16) ^ g * (l + 1) ≤ N) {P : (paired_residue_indices (Fin g) r → ℂ) → ℂ}
    (p : ∀ (c : ℂ) y, P (c • y) = c ^ l * P y) (o : ∀ M, CyclotomicMonomialOperator M →
      complex_square_matrix_function_condition r N fun Ω => P (M (period_residue_value r Ω))) {S : ℝ}
    (S₀ : 0 ≤ S) (h : ∀ y ∈ residue_function_set g r, ‖P y‖ ≤ S * ‖y‖ ^ l) :
      ∀ y ∈ residue_function_set g r, ‖P y‖ ≤ S / 2 * ‖y‖ ^ l := by
  rintro _ ⟨Ω, c, s, -, rfl⟩
  obtain ⟨W, c', M, w, m, -, e⟩ := period_values_eq_scaled_operator d z s
  have K₀ : K ≠ 0 := by rw [k]; positivity
  have a := (o M m).analytic_bound_of_coeff_vanishing z K₀ (B := S * ((16 * K + 8) ^ g) ^ l) (fun Ω b => by
    refine (h _ (m.map _ ⟨Ω, 1, b.1, one_ne_zero, (one_smul ..).symm⟩)).trans ?_
    rw [m.norm_cyclotomic_monomial z]
    have := norm_period_residue_value_le (r := r) b
    rw [show 8 * ((2 * K : ℕ) : ℝ) + 8 = 16 * K + 8 by push_cast; ring] at this
    gcongr) (k ▸ w.1)
  rw [e, smul_smul, p, norm_mul, norm_pow, norm_smul, mul_pow, m.norm_cyclotomic_monomial z, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (a.trans ?_) (by positivity)
  have b := one_le_pow₀ (one_le_scaled_period_norm d z w.1.1) (n := l)
  obtain ⟨T, t⟩ : ∃ T : ℝ, T = (32 * K + 16) ^ g := ⟨_, rfl⟩
  have T₁ : 1 ≤ T := t ▸ one_le_pow₀ (by have := K.cast_nonneg (α := ℝ); linarith)
  have u : 2 * T ^ l ≤ Real.exp (N / (K * r ^ 2)) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show ((l + 1 : ℕ) : ℝ) * T ≤ _ from ?_))
    · have := Real.add_one_le_exp T
      rw [Real.exp_nat_mul, pow_succ']
      gcongr <;> linarith
    · rw [le_div_iff₀ (by positivity), t]
      have : ((K * (r * r) * (32 * K + 16) ^ g * (l + 1) : ℕ) : ℝ) ≤ N := Nat.cast_le.2 n
      push_cast at this ⊢
      refine le_trans (le_of_eq ?_) this
      ring
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right u (by positivity))
  refine (le_mul_of_one_le_right (by positivity) b).trans (le_of_eq ?_)
  rw [t, show (32 * K + 16 : ℝ) = 2 * (16 * K + 8) by ring, mul_pow, mul_pow, mul_pow]
  generalize (((16 * K + 8) ^ g) ^ l : ℝ) = x
  ring

open Filter Topology in
theorem exists_computable_period_growth : ∃ A : ℕ → ℕ, Computable A ∧ Monotone A ∧ ∀ (g r l : ℕ), 2 ∣ r →
    r ≠ 0 →
    ∀ P : (paired_residue_indices (Fin g) r → ℂ) → ℂ, Continuous P → (∀ (c : ℂ) y, P (c • y) = c ^ l * P y) →
      (∀ M, CyclotomicMonomialOperator M → complex_square_matrix_function_condition r (A (g + r) * (l + 1)) fun Ω =>
        P (M (period_residue_value r Ω))) → ∀ Ω, is_period_matrix Ω → P (period_residue_value r Ω) = 0 := by
  have k := (derivation_scalar_integrality.computable_const_nat_1 2).mul
    (derivation_scalar_integrality.computable_identity.pow derivation_scalar_integrality.computable_identity)
  have k' := (((derivation_scalar_integrality.computable_const_nat_1 32).mul k).add
    (derivation_scalar_integrality.computable_const_nat_1 15)).pow derivation_scalar_integrality.computable_identity
  have a := (k.mul (derivation_scalar_integrality.computable_identity.mul derivation_scalar_integrality.computable_identity)).mul k'
  refine ⟨_, a.1, a.2, fun g r l d z P c p o Ω s => ?_⟩
  obtain ⟨S, hS⟩ :=
    (isCompact_closedBall (0 : paired_residue_indices (Fin g) r → ℂ) 1).exists_bound_of_continuousOn
    c.continuousOn
  have S₀ : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by simp))
  have h : ∀ n : ℕ, ∀ y ∈ residue_function_set g r, ‖P y‖ ≤ S * (1 / 2) ^ n * ‖y‖ ^ l := fun n => by
    induction n with
    | zero =>
      intro y _
      obtain ⟨w, w₁, e⟩ : ∃ w, ‖w‖ ≤ 1 ∧ y = (‖y‖ : ℂ) • w := by
        by_cases e : y = 0
        · exact ⟨0, by simp, by simp [e]⟩
        · exact ⟨(‖y‖ : ℂ)⁻¹ • y, by simp [norm_smul, e], by rw [smul_inv_smul₀ (by simpa using e)]⟩
      have := hS w (mem_closedBall_zero_iff.2 w₁)
      generalize hy : ‖y‖ = t at e
      have t₀ : 0 ≤ t := hy ▸ norm_nonneg _
      rw [e, p, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg t₀, pow_zero, mul_one,
        mul_comm]
      gcongr
    | succ n ih =>
      have := homogeneous_period_growth d z rfl (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul (k.2 (g.le_add_right r))
        (Nat.mul_le_mul (r.le_add_left g) (r.le_add_left g))) (k'.2 (g.le_add_right r)))) p o (by
          positivity) ih
      rwa [pow_succ, ← mul_assoc, mul_one_div]
  refine norm_le_zero_iff.1 (ge_of_tendsto' (f := fun n : ℕ =>
    S * (1 / 2) ^ n * ‖period_residue_value r Ω‖ ^ l) (x := atTop) ?_
    fun n => h n _ ⟨Ω, 1, s, one_ne_zero, (one_smul ..).symm⟩)
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by
    norm_num)).const_mul
    S).mul_const (‖period_residue_value r Ω‖ ^ l)

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

end

end

section
open ExplicitBounds_1.ArithmeticBounds
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem period_condition_prod {ι : Type} (S : Finset ι) {h : ι → Matrix (Fin g) (Fin g) ℂ →
    ℂ} (a : ∀ i ∈ S, complex_square_matrix_function_condition r 0 (h i)) :
    complex_square_matrix_function_condition r 0 fun Ω => ∏ i ∈ S, h i Ω := by
  rw [← Finset.prod_fn]
  exact Finset.prod_induction _ _ (fun _ _ => complex_square_matrix_function_condition.mul)
    (fun _ _ => ⟨fun _ => 1, diffContOnCl_const, fun _ _ => by simp⟩) a

theorem period_condition_sum_monomials (z : r ≠ 0) {l : ℕ} (x : (Fin l → paired_residue_indices (Fin g) r) →
    ℂ) {M : End ℂ (paired_residue_indices (Fin g) r → ℂ)}
    (m : CyclotomicMonomialOperator M) :
      complex_square_matrix_function_condition r 0 fun Ω => ∑ m, x m * ∏ j, M (period_residue_value r Ω) (m j) := by
  obtain ⟨p, ε, -, -, e⟩ := m.mon
  convert period_linear_combination_bound z (N := 0) (x := fun m => x (fun j => p.symm (m j)) * ∏ j,
    ε (p.symm (m j)))
    (fun _ k => absurd k (Nat.not_lt_zero _)) using 2 with W
  exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => p) _ _ fun m => by
    simp [e, Finset.prod_mul_distrib, mul_assoc]

theorem exists_factor_vanishing_identically {ι : Type} (S : Finset ι) {F : ι → has_bounded_algebraic_relation g → ℂ}
    (a : ∀ i, AnalyticOnNhd ℂ (F i) {u | is_period_matrix (complex_parameter_matrix_1 u)}) (h : ∀ u,
      is_period_matrix (complex_parameter_matrix_1 u) → ∏ i ∈ S, F i u = 0) :
    ∃ i ∈ S, ∀ u, is_period_matrix (complex_parameter_matrix_1 u) → F i u = 0 := by
  obtain ⟨o, c, u, m⟩ := period_matrix_locus_nonempty (g := g)
  by_contra! n
  have : ∀ i ∈ S, ∃ V, IsOpen V ∧ {u | is_period_matrix (complex_parameter_matrix_1 u)} ⊆ closure V ∧ ∀ u ∈ V,
    F i u ≠ 0 := fun i k => by
    refine ⟨_, (a i).continuousOn.isOpen_inter_preimage o (isOpen_compl_singleton (x := 0)),
      fun w p => by_contra fun q => ?_, fun _ p => p.2⟩
    obtain ⟨v, v₁, v₂⟩ := n i k
    refine v₂ ((a i).eqOn_zero_of_preconnected_of_eventuallyEq_zero c p ?_ v₁)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds q, o.mem_nhds p] with y y₁ y₂
    exact by_contra fun y₃ => y₁ (subset_closure ⟨y₂, y₃⟩)
  suffices ∃ V, IsOpen V ∧ V.Nonempty ∧ V ⊆ {u | is_period_matrix (complex_parameter_matrix_1 u)} ∧ ∀ u ∈ V, ∏ i ∈ S,
    F i u ≠ 0 by
    obtain ⟨V, -, ⟨w, p⟩, q, q'⟩ := this
    exact q' w p (h w (q p))
  clear n h
  induction S using Finset.cons_induction with
  | empty => exact ⟨_, o, ⟨u, m⟩, le_rfl, by simp⟩
  | cons i S k ih =>
    obtain ⟨V, v₁, ⟨w, p⟩, v₂, v₃⟩ := ih fun j q => this j (Finset.mem_cons_of_mem q)
    obtain ⟨V', w₁, w₂, w₃⟩ := this i (Finset.mem_cons_self _ _)
    exact ⟨V ∩ V', v₁.inter w₁, mem_closure_iff.1 (w₂ (v₂ p)) V v₁ p, fun _ q => v₂ q.1,
      fun y q => by
      rw [Finset.prod_cons]
      exact mul_ne_zero (w₃ y q.2) (v₃ y q.1)⟩

theorem finite_phase_sum_estimate : ∃ A : ℕ → ℕ, Computable A ∧ Monotone A ∧ ∀ (g r l : ℕ), 2 ∣ r →
    r ≠ 0 →
    ∀ x : (Fin l → paired_residue_indices (Fin g) r) → ℂ, (∀ M : Fin g → Fin g → ℤ,
      (∑ i, M i i).toNat < A (g + r) * (l + 1) →
      ∑ m, x m * root_of_unity_matrix_sum m (complex_phase (1 / r ^ 2)) M = 0) → ∀ Ω, is_period_matrix Ω → ∑ m,
        x m * ∏ j, period_residue_value r Ω (m j) = 0 := by
  obtain ⟨A, a₁, a₂, h⟩ := exists_computable_period_growth
  have e : derivation_scalar_integrality.nat_function_growth_condition_5 fun n => (n + 1) ^ n * (n + 1) ^ n :=
    (derivation_scalar_integrality.computable_identity.pow derivation_scalar_integrality.computable_identity).mul
    (derivation_scalar_integrality.computable_identity.pow derivation_scalar_integrality.computable_identity)
  have c := derivation_scalar_integrality.nat_function_growth_condition_5.mul ⟨a₁,
    a₂⟩ ((e.mul ((derivation_scalar_integrality.computable_const_nat_1 2).mul (derivation_scalar_integrality.computable_identity.pow
    (derivation_scalar_integrality.computable_const_nat_1 2)))).pow e)
  refine ⟨_, c.1, c.2, fun g r l d z x hx Ω s => ?_⟩
  classical
  obtain ⟨f, c⟩ := ncard_cyclotomic_operators_le (g := g) z
  rw [Set.ncard_eq_toFinset_card _ f] at c
  let F : (paired_residue_indices (Fin g) r → ℂ) → ℂ := fun y => ∑ m, x m * ∏ j, y (m j)
  have v := h g r (l * f.toFinset.card) d z (fun y => ∏ M ∈ f.toFinset, F (M y))
    (continuous_finsetProd _ fun M _ => (by
      fun_prop : Continuous F).comp M.continuous_of_finiteDimensional)
    (fun c y => by
      simp only [F, map_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
        mul_left_comm _ (c ^ l),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, pow_mul])
    fun M m => by
      obtain ⟨M', m', i⟩ := m.transcendence_basis_comparison z
      have := (period_linear_combination_bound z (N := A (g + r) * (l * f.toFinset.card + 1)) fun M k =>
        hx M (k.trans_le ?_)).mul
        (period_condition_prod (f.toFinset.erase M') fun L o =>
          period_condition_sum_monomials z x ((f.mem_toFinset.1 (Finset.mem_of_mem_erase o)).mul m))
      · convert this using 1
        funext W
        rw [← Finset.mul_prod_erase _ _ (f.mem_toFinset.2 m'), ← End.mul_apply, i]
        rfl
      rw [mul_assoc]
      refine Nat.mul_le_mul_left _ ?_
      rw [mul_add, mul_one, mul_comm]
      have : r ^ g ≤ (g + r + 1) ^ (g + r) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      refine add_le_add (Nat.mul_le_mul_right _
        (c.trans ((Nat.pow_le_pow_left (Nat.le_succ_of_le ?_) _).trans
        (Nat.pow_le_pow_right (by omega) (by gcongr))))) (Nat.one_le_pow _ _ (by omega))
      gcongr
      omega
  obtain ⟨M, m, k⟩ :=
    exists_factor_vanishing_identically f.toFinset (F := fun M u => F (M (frame_rank_coordinates r u))) (fun M u o =>
    (Finset.analyticAt_fun_sum _ fun m _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ =>
      (((LinearMap.proj (m j) ∘ₗ M).toContinuousLinearMap).analyticAt _).comp
        (period_matrix_locus_property u o))))
    fun u o => by
      simp only [frame_rank_coordinates, F, map_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
        mul_left_comm _ (_ ^ l), Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (v _ o)
  obtain ⟨M', m', i⟩ := (f.mem_toFinset.1 m).transcendence_basis_comparison z
  obtain ⟨u, o, e⟩ :=
    period_locus_eq_residue_set.ge (m'.map _ ⟨Ω, 1, s, one_ne_zero, (one_smul _ _).symm⟩)
  have := k u o
  rwa [e, ← End.mul_apply, mul_eq_one_comm.1 i] at this

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

end

end

section
open ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.sequence_relation_property
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem abs_entry_le_trace {l : ℕ} (m : Fin l → paired_residue_indices (Fin g) r) (f : Fin l → Fin g →
    ℤ) (i j : Fin g) :
    |integer_matrix_entry_1 m f i j| ≤ ∑ t, integer_matrix_entry_1 m f t t := by
  have a : ∀ i, integer_matrix_entry_1 m f i i ≤ ∑ t, integer_matrix_entry_1 m f t t := fun i =>
    Finset.single_le_sum (f := fun t => integer_matrix_entry_1 m f t t)
      (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  have b : 2 * integer_matrix_entry_1 m f i j ≤ integer_matrix_entry_1 m f i i + integer_matrix_entry_1 m f j j := by
    simp only [integer_matrix_entry_1, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ => by
      nlinarith [sq_nonneg ((r * f t i + (m t).1 i) - (r * f t j + (m t).1 j) : ℤ)]
  have c : -(2 * integer_matrix_entry_1 m f i j) ≤ integer_matrix_entry_1 m f i i + integer_matrix_entry_1 m f j j := by
    simp only [integer_matrix_entry_1, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun t _ => by
      nlinarith [sq_nonneg ((r * f t i + (m t).1 i) + (r * f t j + (m t).1 j) : ℤ)]
  have := a i
  have := a j
  rw [abs_le]
  omega

theorem residue_coefficient_vanishing_dichotomy {l N : ℕ} (ζ : ℂ) {M : Fin g → Fin g →
    ℤ} (h : (∑ i, M i i).toNat ≤ N) :
    (∃ μ : Sym2 (Fin g) → Fin (2 * N + 1), M = fun i j => (μ s(i, j) : ℤ) - N) ∨
      ∀ m : Fin l → paired_residue_indices (Fin g) r, root_of_unity_matrix_sum m ζ M = 0 := by
  refine or_iff_not_imp_left.2 fun n m => Finset.sum_eq_zero fun f k => absurd ?_ n
  obtain rfl := (Finset.mem_filter.1 k).2
  have b : ∀ i j, |integer_matrix_entry_1 m f i j| ≤ N := fun i j => (abs_entry_le_trace m f i j).trans (by omega)
  have s : ∀ i j, integer_matrix_entry_1 m f i j = integer_matrix_entry_1 m f j i :=
    fun i j => Finset.sum_congr rfl fun _ _ => mul_comm ..
  refine ⟨Sym2.lift ⟨fun i j => ⟨(integer_matrix_entry_1 m f i j + N).toNat, by have := abs_le.1 (b i j); omega⟩,
    fun i j => Fin.ext (by simp only [s i j])⟩, funext₂ fun i j => ?_⟩
  have := abs_le.1 (b i j)
  simp only [Sym2.lift_mk]
  omega

open MvPolynomial in
theorem exists_computable_independence_bound :
    ∃ A : ℕ → ℕ, Computable A ∧ ∀ (g r : ℕ), 2 ∣ r → r ≠ 0 → ∀ (k m : ℕ)
    (P : Fin m → MvPolynomial (paired_residue_indices (Fin g) r) ℂ), (∀ a, (P a).totalDegree ≤ k) →
      LinearIndependent ℂ (fun a (u : residue_function_set g r) => MvPolynomial.eval u.1 (P a)) →
        m ≤ (A (g + r) * (k + 1)) ^ finrank ℂ (has_bounded_algebraic_relation g) := by
  obtain ⟨A, a₁, a₂, h⟩ := finite_phase_sum_estimate
  refine ⟨_, (((derivation_scalar_integrality.computable_const_nat_1 2).mul ⟨a₁, a₂⟩).add
    (derivation_scalar_integrality.computable_const_nat_1 1)).1, fun g r d z k m P deg li => ?_⟩
  choose x hx using fun a l => (homogeneous_eval_iff_sum_products id (fun v =>
    eval v (homogeneousComponent l (P a))) l).1
    ⟨_, homogeneousComponent_isHomogeneous l (P a), fun _ => rfl⟩
  have w : LinearIndependent ℂ fun a (p : Fin (k + 1) × (Sym2 (Fin g) →
    Fin (2 * (A (g + r) * (k + 1)) + 1))) =>
      ∑ t, x a p.1 t * root_of_unity_matrix_sum t (complex_phase (1 / r ^ 2)) fun i j =>
        (p.2 s(i, j) : ℤ) - (A (g + r) * (k + 1) : ℕ) := by
    rw [Fintype.linearIndependent_iff] at li ⊢
    refine fun c e => li c (_root_.funext ?_)
    rintro ⟨_, W, t, s, -, rfl⟩
    have v : ∀ l ∈ Finset.range (k + 1), ∑ a,
      c a * eval (t • period_residue_value r W) (homogeneousComponent l (P a)) = 0 :=
      fun l o => by
        have o := Finset.mem_range.1 o
        have := h g r l d z (fun t => ∑ a, c a * x a l t) (fun M y => by
          rcases residue_coefficient_vanishing_dichotomy (r := r) (l := l)
            (complex_phase (1 / r ^ 2)) (y.le.trans (Nat.mul_le_mul_left _ o)) with ⟨μ, rfl⟩ | y
          · have := congrFun e (⟨l, o⟩, μ)
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
              Pi.zero_apply] at this
            simp only [Finset.sum_mul, mul_assoc]
            rwa [Finset.sum_comm]
          · simp only [y, mul_zero, Finset.sum_const_zero]) W s
        simp only [Finset.sum_mul, mul_assoc] at this
        rw [Finset.sum_comm] at this
        simp only [hx, id, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ,
          Fintype.card_fin, mul_left_comm _ (t ^ l), ← Finset.mul_sum] at this ⊢
        rw [this, mul_zero]
    have u : ∀ a, P a = ∑ l ∈ Finset.range (k + 1), homogeneousComponent l (P a) := fun a =>
      (sum_homogeneousComponent (P a)).symm.trans (Finset.sum_subset
        (Finset.range_mono (Nat.succ_le_succ (deg a))) fun l _ o =>
          homogeneousComponent_eq_zero _ _ (by simpa using o))
    have := Finset.sum_eq_zero v
    rw [Finset.sum_comm] at this
    simp only [← Finset.mul_sum, ← map_sum, ← u] at this
    exact (Finset.sum_apply ..).trans this
  have := w.fintype_card_le_finrank
  simp only [finrank_prod, finrank_self, finrank_pi, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun] at this ⊢
  rw [pow_add, pow_one]
  exact this.trans (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    (Nat.pow_le_pow_left (by nlinarith) _))

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

end

end
