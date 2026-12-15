import P.EtaleSolutionProductRatio_M03217
import P.SummableLatticeProd_M97486
import P.NormDotProductLe_M62152

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.P.M
open SiegelGeometry Matrix Complex Filter Topology SiegelGeometry.holds_for_admissible_forms.PositiveDefiniteContinuity SiegelGeometry.holds_for_admissible_forms.MatrixMinors
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison weight_submonoid lifted_complex_coordinate lattice_theta_summand analytic_independence_condition)
variable {g : ℕ}

abbrev commuting_span_involution_bound (u : Fin g → ℝ) : ConjugatePeriodLattice g := fun i => u i
theorem norm_commutator_le (u : Fin g → ℝ) : ‖commuting_span_involution_bound u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by simpa using norm_le_pi_norm u i
theorem bounded_correction_of_exponential_growth {F : ConjugatePeriodLattice g → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ u, ‖F (commuting_span_involution_bound u)‖ ≤ A * Real.exp (B * ‖u‖)) : bounded_correction_condition F :=
  ⟨A + B, fun u => (h u).trans (by gcongr <;> linarith)⟩
theorem exists_exponential_norm_bound {F : ConjugatePeriodLattice g → ℂ} (h : bounded_correction_condition F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖F (commuting_span_involution_bound u)‖ ≤ C * Real.exp (C * ‖u‖) :=
  let ⟨C, h⟩ := h; ⟨C, by simpa using (norm_nonneg _).trans (h 0), h⟩
theorem abs_dot_product_le_1 (w : ConjugatePeriodLattice g) (u : Fin g → ℝ) : ‖commuting_span_involution_bound u ⬝ᵥ w‖ ≤ g * ‖w‖ * ‖u‖ :=
  (norm_dot_product_le_1 _ _).trans (by rw [mul_assoc, mul_comm ‖w‖]; gcongr; exact norm_commutator_le u)
theorem exp_condition_const (z : ℂ) : bounded_correction_condition fun _ : ConjugatePeriodLattice g => z := bounded_correction_of_exponential_growth (norm_nonneg z) le_rfl fun u => by simp
theorem bounded_correction_dot (w : ConjugatePeriodLattice g) : bounded_correction_condition fun u => u ⬝ᵥ w := bounded_correction_of_exponential_growth (B := g * ‖w‖) zero_le_one (by positivity) fun u =>
  (abs_dot_product_le_1 w u).trans (by linarith [Real.add_one_le_exp (g * ‖w‖ * ‖u‖)])
theorem bounded_correction_exp {f : ConjugatePeriodLattice g → ℂ} (w : ConjugatePeriodLattice g) (h : ∀ u, ‖f u‖ ≤ ‖u ⬝ᵥ w‖) : bounded_correction_condition fun u => exp (f u) :=
  bounded_correction_of_exponential_growth (B := g * ‖w‖) zero_le_one (by positivity) fun u => by
    rw [one_mul]; exact (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((h _).trans (abs_dot_product_le_1 w u)))
theorem period_condition_add {F F' : ConjugatePeriodLattice g → ℂ} (h : bounded_correction_condition F) (h' : bounded_correction_condition F') : bounded_correction_condition (F + F') := by
  obtain ⟨C, c, h⟩ := exists_exponential_norm_bound h
  obtain ⟨C', c', h'⟩ := exists_exponential_norm_bound h'
  refine bounded_correction_of_exponential_growth (A := C + C') (B := C + C') (by positivity) (by positivity) fun u => (norm_add_le _ _).trans ?_
  rw [add_mul C]
  exact add_le_add ((h u).trans (by gcongr; linarith)) ((h' u).trans (by gcongr; linarith))
theorem hasse_deriv_mul {F F' : ConjugatePeriodLattice g → ℂ} (h : bounded_correction_condition F) (h' : bounded_correction_condition F') : bounded_correction_condition (F * F') := by
  obtain ⟨C, c, h⟩ := exists_exponential_norm_bound h
  obtain ⟨C', c', h'⟩ := exists_exponential_norm_bound h'
  refine bounded_correction_of_exponential_growth (A := C * C') (B := C + C') (by positivity) (by positivity) fun u => ?_
  rw [Pi.mul_apply, norm_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (h u) (h' u) (norm_nonneg _) (by positivity)
theorem bounded_correction_pow {F : ConjugatePeriodLattice g → ℂ} (h : bounded_correction_condition F) (k : ℕ) : bounded_correction_condition fun u => F u ^ k := by
  induction k with
  | zero => simpa using exp_condition_const 1
  | succ k ih => simp only [pow_succ]; exact hasse_deriv_mul ih h

theorem integral_and_residue_independent {Λ : ℕ} (hΛ : 0 < Λ) (a : Fin g → ℝ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : Summable fun n : Fin g → ℤ =>
    Real.exp (C * ‖fun j => a j + Λ * n j‖ - ε * ‖fun j => a j + Λ * n j‖ ^ 2) := by
  have h1 : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
    ((summable_lattice_prod_1 (fun _ => (Real.exp_pos _).le) (summable_exp_neg_abs one_pos) g).mul_left
      (Real.exp ((C + g) ^ 2 / (4 * ε) + g * ‖a‖)))
  rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp]
  set u : Fin g → ℝ := fun j => a j + Λ * n j
  have k : ∀ j, -(‖u‖ + ‖a‖) ≤ -(1 * |(n j : ℝ)|) := fun j => by
    have e : |(Λ : ℝ) * n j| ≤ |u j| + |a j| := by simpa [u] using abs_sub (u j) (a j)
    have := norm_le_pi_norm u j
    have := norm_le_pi_norm a j
    rw [abs_mul, Nat.abs_cast] at e
    simp only [Real.norm_eq_abs] at *
    nlinarith [abs_nonneg (n j : ℝ)]
  have s := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => k j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  have q : (C + g) * ‖u‖ - ε * ‖u‖ ^ 2 ≤ (C + g) ^ 2 / (4 * ε) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (C + g - 2 * ε * ‖u‖)]
  nlinarith

def complex_linear_map_of_rational (u : ConjugatePeriodLattice g) : invariant_forms_submodule g →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun v => Real.pi * I * (u ⬝ᵥ sym v *ᵥ u)
    map_add' := fun e e' => by simp only [sym_add_smul_2, add_mulVec, dotProduct_add, mul_add]
    map_smul' := fun c e => by simp only [sym_smul_1, smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
theorem rational_linear_map_apply (u : ConjugatePeriodLattice g) (v : invariant_forms_submodule g) : complex_linear_map_of_rational u v = Real.pi * I * (u ⬝ᵥ sym v *ᵥ u) := rfl
theorem norm_rational_linear_map_bound (u : Fin g → ℝ) : ‖complex_linear_map_of_rational (commuting_span_involution_bound u)‖ ≤ Real.pi * (g ^ 2 * ‖u‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [rational_linear_map_apply, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
  gcongr
  calc _ ≤ g * ‖sym e *ᵥ commuting_span_involution_bound u‖ * ‖u‖ := abs_dot_product_le_1 _ u
    _ ≤ g * (g * (‖e‖ * ‖u‖)) * ‖u‖ := by gcongr; exact (norm_sym_mul_vec_le _ _).trans (by gcongr; exact norm_commutator_le u)
    _ = _ := by ring

section
variable (Λ : ℕ) (a b : Fin g → ℝ)
abbrev eva_110 (n : Fin g → ℤ) : Fin g → ℝ := fun j => a j + Λ * n j
theorem rational_linear_map_bound (F : ConjugatePeriodLattice g → ℂ) (v : invariant_forms_submodule g) : cont_diff_at_smul_fderiv_apply Λ a b F v =
    ∑' n, F (commuting_span_involution_bound (eva_110 Λ a n)) * ex (commuting_span_involution_bound (eva_110 Λ a n) ⬝ᵥ commuting_span_involution_bound b) * exp (complex_linear_map_of_rational (commuting_span_involution_bound (eva_110 Λ a n)) v) := by
  refine tsum_congr fun n => ?_
  have : (fun j => (a j : ℂ) + Λ * n j) = commuting_span_involution_bound (eva_110 Λ a n) := by funext j; simp [commuting_span_involution_bound, eva_110]
  simp only [this, ex, rational_linear_map_apply, mul_assoc (F _), ← exp_add]
  congr 2; ring
variable {Λ} (hΛ : 0 < Λ)
include hΛ
theorem exists_exponential_summability {F : ConjugatePeriodLattice g → ℂ} (hF : bounded_correction_condition F) {v : invariant_forms_submodule g} (wed_100 : v ∈ weight_submonoid g) : ∃ r > 0, Summable fun n =>
    ‖F (commuting_span_involution_bound (eva_110 Λ a n)) * ex (commuting_span_involution_bound (eva_110 Λ a n) ⬝ᵥ commuting_span_involution_bound b)‖ * Real.exp ((complex_linear_map_of_rational (commuting_span_involution_bound (eva_110 Λ a n)) v).re + r * ‖complex_linear_map_of_rational (commuting_span_involution_bound (eva_110 Λ a n))‖) := by
  obtain ⟨m, hm, hY⟩ := exists_pos_mul_norm_sq_le wed_100.2
  obtain ⟨C, c, hF⟩ := exists_exponential_norm_bound hF
  have p := Real.pi_pos
  refine ⟨m / (2 * (g ^ 2 + 1)), by positivity, Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((integral_and_residue_independent hΛ a C (ε := Real.pi * m / 2) (by positivity)).mul_left C)⟩
  generalize hu : eva_110 Λ a n = u
  rw [show (fun j => a j + Λ * n j) = u from hu]
  have e1 : ‖ex (commuting_span_involution_bound u ⬝ᵥ commuting_span_involution_bound b)‖ = 1 := by rw [ex, norm_exp]; simp [dotProduct]
  have e2 : (complex_linear_map_of_rational (commuting_span_involution_bound u) v).re = -(Real.pi * (u ⬝ᵥ (sym v).map im *ᵥ u)) := by
    rw [rational_linear_map_apply]; simp [dotProduct, mulVec]
  have spe_100 : m / (2 * (g ^ 2 + 1)) * ‖complex_linear_map_of_rational (commuting_span_involution_bound u)‖ ≤ Real.pi * m / 2 * ‖u‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (norm_rational_linear_map_bound u) hm.le, mul_nonneg (mul_pos p hm).le (sq_nonneg ‖u‖)]
  rw [norm_mul, e1, mul_one, e2, sub_eq_add_neg, Real.exp_add (C * _), ← mul_assoc]
  refine mul_le_mul (hF u) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (hY u) p.le]
theorem norm_complex_linear_map_bound {F : ConjugatePeriodLattice g → ℂ} (hF : bounded_correction_condition F) {v : invariant_forms_submodule g} (wed_100 : v ∈ weight_submonoid g) : Summable fun n =>
    ‖F (commuting_span_involution_bound (eva_110 Λ a n)) * ex (commuting_span_involution_bound (eva_110 Λ a n) ⬝ᵥ commuting_span_involution_bound b) * exp (complex_linear_map_of_rational (commuting_span_involution_bound (eva_110 Λ a n)) v)‖ := by
  obtain ⟨r, hr, h⟩ := exists_exponential_summability a b hΛ hF wed_100
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h
  rw [norm_mul, norm_exp]; gcongr; exact le_add_of_nonneg_right (by positivity)
theorem exists_monomial_expansion_2 (h0 : analytic_independence_condition) : AnalyticLinearTransform (cont_diff_at_smul_fderiv_apply Λ a b) where
  add F F' h h' v wed_100 := by
    simp only [rational_linear_map_bound, Pi.add_apply, add_mul]
    exact (norm_complex_linear_map_bound a b hΛ h wed_100).of_norm.tsum_add (norm_complex_linear_map_bound a b hΛ h' wed_100).of_norm
  smul z F v := by simp only [rational_linear_map_bound, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
  ana_103 F h v wed_100 := by
    obtain ⟨r, hr, s⟩ := exists_exponential_summability a b hΛ h wed_100
    rw [funext (rational_linear_map_bound Λ a b F)]; exact (h0 _ _ _ _ v r hr s).1
  fderiv_eq_quadratic_integral F h v wed_100 Δ := by
    obtain ⟨r, hr, s⟩ := exists_exponential_summability a b hΛ h wed_100
    rw [funext (rational_linear_map_bound Λ a b F), ← ((h0 _ _ _ _ v r hr s).2 Δ).tsum_eq, rational_linear_map_bound, ← tsum_mul_left]
    exact tsum_congr fun n => by rw [rational_linear_map_apply _ Δ]; ring
  gen w k v wed_100 x := by
    let c := fun n => (commuting_span_involution_bound (eva_110 Λ a n) ⬝ᵥ w) ^ k * ex (commuting_span_involution_bound (eva_110 Λ a n) ⬝ᵥ commuting_span_involution_bound b) * exp (complex_linear_map_of_rational (commuting_span_involution_bound (eva_110 Λ a n)) v)
    let ℓ := fun n => ContinuousLinearMap.mul ℂ ℂ (commuting_span_involution_bound (eva_110 Λ a n) ⬝ᵥ w)
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := h0 ℂ _ c ℓ x 1 one_pos ((norm_complex_linear_map_bound a b hΛ (hasse_deriv_mul (hasse_deriv_mul (bounded_correction_pow (bounded_correction_dot w) k) (bounded_correction_exp (x • w) fun _ => le_rfl))
      (bounded_correction_exp (f := fun u => (‖u ⬝ᵥ w‖ : ℝ)) w fun _ => by simp)) wed_100).congr fun n => by
        simp only [c, ℓ, Pi.mul_apply, norm_mul, norm_exp, Real.exp_add, ContinuousLinearMap.opNorm_mul_apply, one_mul,
          ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, ofReal_re, mul_comm x]
        ring)
    have e : (fun x : ℂ => cont_diff_at_smul_fderiv_apply Λ a b (fun u => (u ⬝ᵥ w) ^ k * exp (u ⬝ᵥ x • w)) v) = fun y => ∑' n, c n * exp (ℓ n y) := by
      funext y; rw [rational_linear_map_bound]
      exact tsum_congr fun n => by
        simp only [c, ℓ, ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, mul_comm y]; ring
    rw [e]
    refine shifted_commutator_sandwich_eq_zero.differentiableAt.hasDerivAt.congr_deriv ?_
    rw [rational_linear_map_bound, deriv, ← (mul_106 1).tsum_eq]
    exact tsum_congr fun n => by
      simp only [c, ℓ, ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, mul_comm x]; ring
end

theorem analytic_linear_transform_smul {μ : (ConjugatePeriodLattice g → ℂ) → invariant_forms_submodule g → ℂ} (f : AnalyticLinearTransform μ) (z : ℂ) : AnalyticLinearTransform fun F v => z * μ F v where
  add F F' h h' v wed_100 := by rw [f.add F F' h h' v wed_100, mul_add]
  smul y F v := by rw [f.smul]; ring
  ana_103 F h v wed_100 := analyticAt_const.fun_mul (f.ana_103 F h v wed_100)
  fderiv_eq_quadratic_integral F h v wed_100 Δ := by
    rw [fderiv_const_mul (f.ana_103 F h v wed_100).differentiableAt, ContinuousLinearMap.smul_apply, f.fderiv_eq_quadratic_integral F h v wed_100, smul_eq_mul]; ring
  gen w k v wed_100 x := (f.gen w k v wed_100 x).const_mul z

theorem theta_series_factorization (M : ℕ) (c : FiniteRelationWitnesses g M) (F : ConjugatePeriodLattice g → ℂ) (v : invariant_forms_submodule g) : relation_witness_compatible M c F v = ∑' n : Fin g → ℤ,
    F (fun j => n j - ((c (.inr j) : ℕ) : ℂ) / M) * lattice_theta_summand (sym v) (fun i => ((c i : ℕ) : ℂ) / M) n := by
  rw [relation_witness_compatible, cont_diff_at_smul_fderiv_apply, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have : (fun j => ((-((c (.inr j) : ℕ) : ℝ) / M : ℝ) : ℂ) + (1 : ℕ) * n j) = fun j => (n j : ℂ) - ((c (.inr j) : ℕ) : ℂ) / M := by
    funext j; push_cast; ring
  simp only [this, lattice_theta_summand, ex]
  rw [mul_left_comm, ← exp_add]
  congr 2
  have : (fun j => ((c (.inr j) : ℕ) : ℂ) / M) ⬝ᵥ (fun j => ((c (.inl j) : ℕ) : ℂ) / M) =
      (∑ j, ((c (.inr j) : ℕ) : ℂ) * (c (.inl j) : ℕ)) / M ^ 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]; push_cast; ring

theorem continuous_analytic_jet_coordinate (i j : Fin g) : Continuous fun v : invariant_forms_submodule g => analytic_jet_coordinates v i j := by
  simp only [analytic_jet_coordinates, sym, of_apply]; split_ifs <;> fun_prop
theorem analytic_jet_linear (i j : Fin g) (a b : ℝ) (x y : invariant_forms_submodule g) : analytic_jet_coordinates (a • x + b • y) i j = a * analytic_jet_coordinates x i j + b * analytic_jet_coordinates y i j := by
  simp only [analytic_jet_coordinates, sym, of_apply]; split_ifs <;> simp
theorem coordinate_matrix_block_factorization (v : invariant_forms_submodule g) (m : Fin g → ℝ) : m ⬝ᵥ (sym v).map im *ᵥ m = ∑ i, ∑ j, m i * m j * analytic_jet_coordinates v i j := by
  simp only [dotProduct, mulVec, map_apply, analytic_jet_coordinates, Finset.mul_sum, mul_assoc, mul_comm (m _) (im _)]

theorem analytic_polynomial_bound_of_norm_estimate (h0 : analytic_independence_condition) : analytic_polynomial_data_condition := by
  intro g
  have n0 : (0 : ℝ) < o153732 g := by unfold o153732; positivity
  refine ⟨exp_condition_const, fun w => ⟨bounded_correction_dot w, bounded_correction_exp w fun _ => le_rfl⟩, fun F F' h h' => ⟨period_condition_add h h', hasse_deriv_mul h h'⟩, ?_, ?_, ?_,
    fun Λ a b h => exists_monomial_expansion_2 a b h h0, fun M c v => ⟨analytic_linear_transform_smul (exists_monomial_expansion_2 _ _ one_pos h0) _, ?_, fun j => theta_series_factorization M c _ v⟩⟩
  · rintro v ⟨h1, -, h3, -⟩
    refine ⟨sym_is_symmetric_1 v, PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
    · exact isHermitian_iff_isSymm.2 ((sym_is_symmetric_1 v).map _)
    · refine (mul_pos_iff_of_pos_left n0).1 ?_
      exact lt_of_le_of_lt (Finset.sum_nonneg fun i _ =>
        mul_nonneg ((mul_pos_iff_of_pos_left n0).1 (zero_lt_one.trans (h1 i))).le (sq_nonneg _)) (h3 m hm)
  · have c := continuous_analytic_jet_coordinate (g := g)
    refine isOpen_iff_mem_nhds.2 fun v ⟨h1, h2, h3, h4⟩ => ?_
    have k : ∀ᶠ u in 𝓝 v, ∀ m ∈ Metric.sphere (0 : Fin g → ℝ) 1,
        ∑ i, analytic_jet_coordinates u i i * m i ^ 2 < o153732 g * ∑ i, ∑ j, m i * m j * analytic_jet_coordinates u i j :=
      (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun m hm =>
        ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by
          rw [← coordinate_matrix_block_factorization]; exact h3 m (ne_zero_of_mem_unit_sphere ⟨m, hm⟩))
    filter_upwards [k, eventually_all.2 fun i => ContinuousAt.eventually_lt (f := fun _ => (1 : ℝ))
        (g := fun u => o153732 g * analytic_jet_coordinates u i i) (by fun_prop) (by fun_prop) (h1 i),
      eventually_all.2 fun i => eventually_all.2 fun j => ContinuousAt.eventually_lt (f := fun u => |analytic_jet_coordinates u i j|)
        (g := fun u => o153732 g * analytic_jet_coordinates u i i) (by fun_prop) (by fun_prop) (h2 i j),
      eventually_all.2 fun p => ContinuousAt.eventually_lt (f := fun u : invariant_forms_submodule g => |(u p).re|) (g := fun _ => (2 : ℝ))
        (Continuous.continuousAt (by fun_prop)) (by fun_prop) (h4 p)] with u k shifted_commutator_sandwich_eq_zero mul_106 scaled_product_le_scaled_sq
    refine ⟨shifted_commutator_sandwich_eq_zero, mul_106, fun m hm => ?_, scaled_product_le_scaled_sq⟩
    have p := norm_pos_iff.2 hm
    have := k (‖m‖⁻¹ • m) (by simp [norm_smul, p.ne'])
    rw [← coordinate_matrix_block_factorization, mulVec_smul, smul_dotProduct, dotProduct_smul] at this
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_left_comm (analytic_jet_coordinates u _ _), ← Finset.mul_sum] at this
    exact lt_of_mul_lt_mul_left (a := ‖m‖⁻¹ ^ 2) (this.trans_eq (by ring)) (by positivity)
  · rintro x ⟨x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two⟩ y ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2⟩ a b ha hb hab
    have k : ∀ {p q p' q' : ℝ}, p < q → p' < q' → a * p + b * p' < a * q + b * q' := fun h h' => by
      rcases ha.eq_or_lt with rfl | h1
      · simp only [zero_add] at hab; subst hab; linarith
      · nlinarith
    have t : ∀ p p' : ℝ, |a * p + b * p'| ≤ a * |p| + b * |p'| := fun p p' => (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    refine ⟨fun i => ?_, fun i j => ?_, fun m hm => ?_, fun p => ?_⟩
    · have := k (x1 i) (mixed_anticommutator_eq_scaled_delta i); rw [analytic_jet_linear]; linarith
    · have := k (deformed_anticommutator i j) (y2 i j); rw [analytic_jet_linear, analytic_jet_linear]; linarith [t (analytic_jet_coordinates x i j) (analytic_jet_coordinates y i j)]
    · have := k (cubic_parameter_bound m hm) (h_le_4472 m hm)
      simp only [coordinate_matrix_block_factorization, analytic_jet_linear, mul_add, add_mul, Finset.sum_add_distrib, mul_assoc, mul_left_comm _ a, mul_left_comm _ b,
        ← Finset.mul_sum] at this ⊢
      exact this
    · have := k (delta_le_initial_mul_pow_two p) (distinguished_value_2 p)
      simp only [Pi.add_apply, Pi.smul_apply, add_re, smul_re, smul_eq_mul]
      linarith [t (x p).re (y p).re]
  · rw [theta_series_factorization, number_field_evaluation_estimate, exists_rational_intertwiner_of_weight_vanishing]
    refine tsum_congr fun n => ?_
    simp only [lattice_theta_summand, Pi.one_apply, one_mul, sub_eq_add_neg]
    congr 1
    push_cast
    simp only [dotProduct, neg_mul, Finset.sum_neg_distrib, neg_div, neg_neg]

end PolynomialMatrix_4.P.M
