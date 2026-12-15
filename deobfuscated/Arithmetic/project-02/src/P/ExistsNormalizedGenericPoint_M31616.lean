import P.AnalyticOnNhdOfDifferentiableOn_M09129
import P.ComplexPhaseAdd_M71555
import P.Core_M82499

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open MvPolynomial NumberField Height Module Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def theta_coefficient (M : ℕ) (Ω : Matrix ν ν ℂ) (b : paired_residue_indices ν M) : ℂ :=
  theta_value_1 Ω (residue_period_coordinates b)

noncomputable def period_coordinate_2 (Ω : Matrix ν ν ℂ) (a : period_coordinate_space ν) (j : Option ν) : ℂ :=
  ∑' l : ν → ℤ, j.elim 1 (fun i => (l i : ℂ) + a.1 i) *
    complex_phase ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) + (fun i =>
      2 * (l i : ℂ) + a.1 i) ⬝ᵥ complexify_vector_1 a.2)

noncomputable def valuation_comparison_of_linear_forms (N : ℕ) (Ω : Matrix ν ν ℂ) (a : period_coordinate_space ν) :
    Matrix (paired_residue_indices ν N) (Option ν) ℂ :=
  of fun b j => complex_phase (real_pairing (residue_period_coordinates b) a) * period_coordinate_2 Ω
    (a + residue_period_coordinates b) j

noncomputable def exi_109 (N : ℕ) (Ω : Matrix ν ν ℂ) (a : period_coordinate_space ν) (b : paired_residue_indices ν N) : ℂ :=
  valuation_comparison_of_linear_forms N Ω a b none

noncomputable def tangent_1 (N : ℕ) (Ω : Matrix ν ν ℂ) (a : period_coordinate_space ν) (I : Option ν →
    paired_residue_indices ν N) : ℂ :=
  ((valuation_comparison_of_linear_forms N Ω a).submatrix I id).det

noncomputable def torsion_card_le_degree_pow (M : ℕ) (l : (ν → ℤ) × (ν → ℤ)) : period_coordinate_space ν :=
  (M : ℝ)⁻¹ • period_lattice_vector l

end

def is_etale_polynomial_presentation {L ι : Type} [Field L] (i : L →+* ℂ) (y : ι → L) (v : ι → ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ v = κ • (i ∘ y)

structure AlgebraicPeriodData (g M : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  i : L →+* ℂ
  y : paired_residue_indices (Fin g) M → L
  exi_130 : is_period_matrix Ω
  root : ∃ ζ, i ζ = complex_phase (1 / M ^ 2)
  torsion_subgroup_reduction : is_etale_polynomial_presentation i y (theta_coefficient M Ω)

def period_log_height_discriminant_bound (g M : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (z : AlgebraicPeriodData g M L),
  logHeight z.y ≤ C (finrank ℚ L) * (1 + Real.log |(discr L : ℝ)|)

def polynomial_growth_bounds_compatible (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop := ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ period_log_height_discriminant_bound g (M g) (C g)

def level_dimension_condition (g N : ℕ) : Prop :=
  ∀ Ω : Matrix (Fin g) (Fin g) ℂ, is_period_matrix Ω → ∀ a, tangent_1 N Ω a ≠ 0

def uniform_dimension_bound_2 (g N M c : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (z : AlgebraicPeriodData g M L) l w,
  is_etale_polynomial_presentation z.i w (tangent_1 N z.Ω (torsion_card_le_degree_pow M l)) →
    (g + 2) * logHeight z.y ≤ logHeight w + c * finrank ℚ L

def generic_point_arithmetic_polynomial_condition : Prop := ∃ (N : ℕ → ℕ) (c : ℕ → ℕ → ℕ), Computable N ∧ Computable₂ c ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ level_dimension_condition g (N g) ∧ ∀ M ≠ 0, N g ∣ M → uniform_dimension_bound_2 g (N g) M (c g M)

def arithmetic_polynomial_condition_8 : Prop :=
  ∀ (g N k : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (Q : MvPolynomial (paired_residue_indices (Fin g) N) ℂ),
  is_period_matrix Ω →
  Q.IsHomogeneous k → (∀ a, eval (exi_109 N Ω a) Q = 0) →
    ∀ a j, ∑ b, eval (exi_109 N Ω a) (pderiv b Q) * valuation_comparison_of_linear_forms N Ω a b j = 0

def etale_presentation_with_log_height_bound : Prop :=
  ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : AlgebraicPeriodData g M L), M ≠ 0 → N ∣ M →
  ∀ l, ∃ x, is_etale_polynomial_presentation z.i x (exi_109 N z.Ω (torsion_card_le_degree_pow M l)) ∧ logHeight x ≤ logHeight z.y

def simultaneous_nonvanishing_at_generic_points : Prop := ∀ (g N M k r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (S : Finset (MvPolynomial (Fin r × paired_residue_indices (Fin g) N) ℂ)), is_period_matrix Ω → Even N → M ≠ 0 →
    N * k.factorial ∣ M →
  ∑ H ∈ S, H.totalDegree ≤ k →
  (∀ H ∈ S, (∃ d : Fin r → ℕ, H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) ∧
    ∃ a : Fin r → period_coordinate_space (Fin g), eval (fun v => exi_109 N Ω (a v.1) v.2) H ≠ 0) →
  ∃ l : Fin r → _, ∀ H ∈ S, eval (fun v => exi_109 N Ω (torsion_card_le_degree_pow M (l v.1)) v.2) H ≠ 0

def arithmetic_system_condition (k : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : AlgebraicPeriodData g M L),
  Even N → level_dimension_condition g N → M ≠ 0 → N * (k g N).factorial ∣ M →
  ∃ (f : Option (Fin g) → paired_residue_indices (Fin g) N) (d : ℕ) (ρ : paired_residue_indices (Fin g) N →
    (Fin d → Option (Option (Fin g))) → L), d ≤ k g N ∧
    (∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ a, eval (exi_109 N z.Ω a ∘ f) Q = 0) → Q = 0) ∧
    logHeight (fun s : _ × _ => ρ s.1 s.2) ≤ k g N * (logHeight z.y + finrank ℚ L) ∧
    ∀ b ∉ Set.range f, let Q : MvPolynomial _ ℂ := ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b f)
      (∀ a, eval (exi_109 N z.Ω a) Q = 0) ∧ ∃ a, eval (exi_109 N z.Ω a) (pderiv b Q) ≠ 0

def polynomial_relation_condition_1 : Prop := ∀ (e : ℕ → ℕ) (k : ℕ → ℕ → ℕ), ∃ m r : ℕ → ℕ → ℕ,
  (Computable e → Computable₂ k → Computable₂ m ∧ Computable₂ r) ∧ ∀ C, NumberFieldPolynomials_2.degree_coefficient_bounds e C →
    arithmetic_polynomial_condition_8 →
    etale_presentation_with_log_height_bound → simultaneous_nonvanishing_at_generic_points → arithmetic_system_condition k → ∀ g N c, N ≠ 0 → Even N → level_dimension_condition g N →
      uniform_dimension_bound_2 g N (N * (m g N + 1)) c →
        period_log_height_discriminant_bound g (N * (m g N + 1)) fun d => r g N * (c + 1) * d + ∑ n ∈ Finset.range (r g N), C n d

def integer_ring_condition : Prop := ∀ e C, NumberFieldPolynomials_2.degree_coefficient_bounds e C →
  (∃ M C', polynomial_growth_bounds_compatible M C' ∧ (Computable₂ C → ∀ g, Computable (C' g))) ∧
    (Computable e → Computable₂ C → ∃ M C', Computable M ∧ Computable₂ C' ∧ polynomial_growth_bounds_compatible M C')

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex Topology

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

def exists_uniform_model_threshold (a : period_coordinate_space ν) (l : ν → ℤ) (i : ν) : ℂ := (l i : ℂ) + a.1 i

noncomputable def term (Ω : Matrix ν ν ℂ) (a : period_coordinate_space ν) (l : ν → ℤ) : ℂ :=
  complex_phase (exists_uniform_model_threshold a l ⬝ᵥ Ω *ᵥ exists_uniform_model_threshold a l + (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ complexify_vector_1 a.2)

omit [DecidableEq ν] in
theorem period_coordinate_eq_tsum (a : period_coordinate_space ν) (j : Option ν) :
    period_coordinate_2 Ω a j = ∑' l, j.elim 1 (exists_uniform_model_threshold a l) * term Ω a l := rfl

omit [DecidableEq ν] in
theorem norm_theta_term_2 (a : period_coordinate_space ν) (l : ν → ℤ) : ‖term Ω a l‖ =
    Real.exp (-(Real.pi * ((fun i => (l i : ℝ) + a.1 i) ⬝ᵥ Ω.map im *ᵥ fun i =>
      (l i : ℝ) + a.1 i))) := by
  have e : exists_uniform_model_threshold a l = complexify_vector_1 fun i => (l i : ℝ) + a.1 i := by
    funext i; simp [exists_uniform_model_threshold, complexify_vector_1]
  have e' : (fun i => 2 * (l i : ℂ) + a.1 i) = complexify_vector_1 fun i => 2 * (l i : ℝ) + a.1 i := by
    funext i; simp [complexify_vector_1]
  rw [term, norm_complex_phase_eq_exp, e, e', complexify_dot_product_2, add_im, ofReal_im, add_zero,
    complexify_dot_im, im_mul_vec_complexify]

omit [DecidableEq ν] in
theorem exists_exponential_term_bound (h : (Ω.map im).PosDef) (a : period_coordinate_space ν) (R : ℝ) :
    ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix ν ν ℂ,
    (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ l : ν → ℤ,
      Real.exp (R * ∑ i, |(l i : ℝ)|) * ‖term W a l‖ ≤ K * Real.exp (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨c, c0, hc⟩ := pos_def_lower_bound h
  refine ⟨c / 2, by
    positivity, Real.exp ((|R| + 1) * ∑ i, |a.1 i| + (|R| + 1) ^ 2 / (4 * c)), fun W hW l => ?_⟩
  rw [norm_theta_term_2, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  set x : ν → ℝ := fun i => (l i : ℝ) + a.1 i with hx
  have h1 := hc x
  have h2 : |x ⬝ᵥ (W.map im - Ω.map im) *ᵥ x| ≤ c / 2 * (∑ i, |x i|) * ∑ i, |x i| := by
    refine abs_dot_product_le_sum _ _ fun i => ?_
    change |(W.map im - Ω.map im) i ⬝ᵥ x| ≤ _
    rw [dotProduct_comm]
    exact abs_dot_product_le_sum _ _ fun j => (abs_im_le_norm (W i j - Ω i j)).trans (hW i j)
  have h3 : ∑ i, |(l i : ℝ)| ≤ ∑ i, |x i| + ∑ i, |a.1 i| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by simpa [hx] using abs_sub (x i) (a.1 i)
  have t0 : 0 ≤ ∑ i, |(l i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [sub_mulVec, dotProduct_sub] at h2
  generalize ∑ i, |x i| = s at h1 h2 h3
  have h4 : (|R| + 1) * s - (|R| + 1) ^ 2 / (4 * c) ≤ c * s ^ 2 := by
    have : 0 ≤ (2 * c * s - (|R| + 1)) ^ 2 / (4 * c) := by positivity
    have e : (2 * c * s - (|R| + 1)) ^ 2 / (4 * c) =
      c * s ^ 2 - (|R| + 1) * s + (|R| + 1) ^ 2 / (4 * c) := by field_simp; ring
    linarith
  have h5 : c / 2 * s ^ 2 ≤ x ⬝ᵥ W.map im *ᵥ x := by nlinarith [(abs_le.1 h2).1]
  have abv_100 := mul_le_mul Real.two_le_pi h5 (by positivity) Real.pi_pos.le
  have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ |R| + 1 by positivity)
  have h_loc_9582 := mul_le_mul_of_nonneg_right (le_abs_self R) t0
  linarith

omit [DecidableEq ν] in
theorem norm_theta_summand_le (a : period_coordinate_space ν) (m : List ν) : ∃ K : ℝ, ∀ l : ν → ℤ,
    ‖(m.map (exists_uniform_model_threshold a l)).prod‖ ≤ K * Real.exp (m.length * ∑ i, |(l i : ℝ)|) := by
  induction m with
  | nil => exact ⟨1, by simp⟩
  | cons i m ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨(1 + |a.1 i|) * K, fun l => ?_⟩
    have t0 : 0 ≤ ∑ i, |(l i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : |(l i : ℝ)| ≤ ∑ i, |(l i : ℝ)| :=
      Finset.single_le_sum (f := fun i => |(l i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := Real.add_one_le_exp (∑ i, |(l i : ℝ)|)
    have h3 : ‖exists_uniform_model_threshold a l i‖ ≤ (1 + |a.1 i|) * Real.exp (∑ i, |(l i : ℝ)|) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_intCast, norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg (a.1 i)]
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, Nat.cast_succ,
      add_mul (m.length : ℝ), one_mul,
      Real.exp_add]
    exact (mul_le_mul h3 (hK l) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem summable_norm_weighted_term (h : (Ω.map im).PosDef) (a : period_coordinate_space ν) (m : List ν) :
    Summable fun l => ‖(m.map (exists_uniform_model_threshold a l)).prod * term Ω a l‖ := by
  obtain ⟨K, hK⟩ := norm_theta_summand_le a m
  obtain ⟨ε, ε0, K', hK'⟩ := exists_exponential_term_bound h a m.length
  refine (summable_exp_neg_sum_abs_1.mul_left (|K| * K')).of_nonneg_of_le (fun _ =>
    norm_nonneg _) fun l => ?_
  rw [norm_mul, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK' Ω (fun i j => by
    simpa using ε0.le) l) (abs_nonneg K))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hK l).trans
    (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)) (norm_nonneg _)

theorem summable_norm_weighted_theta_term (h : (Ω.map im).PosDef) (a : period_coordinate_space ν) (j : Option ν) :
    Summable fun l => ‖j.elim 1 (exists_uniform_model_threshold a l) * term Ω a l‖ := by
  simpa using summable_norm_weighted_term h a j.toList |>.congr fun l => by cases j <;> simp

omit [DecidableEq ν] in
theorem period_coordinate_none_1 (h : Ω.IsSymm) (a : period_coordinate_space ν) : period_coordinate_2 Ω a none = theta_value_1 Ω a := by
  rw [period_coordinate_eq_tsum, theta_value_1, riemann_theta, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : exists_uniform_model_threshold a l = (fun i => (l i : ℂ)) + complexify_vector_1 a.1 := rfl
  have e' : (fun i => 2 * (l i : ℂ) + a.1 i) = (fun i => (l i : ℂ)) + (fun i =>
    (l i : ℂ)) + complexify_vector_1 a.1 := by
    funext i; simp [complexify_vector_1, two_mul]
  rw [Option.elim_none, one_mul, term, ← complex_phase_add, e, e']
  simp only [period_vector, two_smul, mulVec_add, dotProduct_add, add_dotProduct]
  rw [dot_mul_vec_comm_of_symm h (complexify_vector_1 a.1) (fun i => (l i : ℂ))]
  congr 1
  ring

omit [DecidableEq ν] in
theorem period_coordinate_lattice_shift (a : period_coordinate_space ν) (l : (ν → ℤ) × (ν → ℤ)) (j : Option ν) :
    period_coordinate_2 Ω (a + period_lattice_vector l) j = complex_phase ((l.1 ⬝ᵥ l.2 : ℤ) + real_pairing a
      (period_lattice_vector l)) * period_coordinate_2 Ω a j := by
  rw [period_coordinate_eq_tsum, period_coordinate_eq_tsum, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    j.elim 1 (exists_uniform_model_threshold a n) * term Ω a n), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : exists_uniform_model_threshold (a + period_lattice_vector l) n = exists_uniform_model_threshold a (n + l.1) := by
    funext i; simp [exists_uniform_model_threshold, period_lattice_vector]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + period_lattice_vector l).1 i) ⬝ᵥ complexify_vector_1
    (a + period_lattice_vector l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + real_pairing a (period_lattice_vector l)) + (fun i =>
        2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ complexify_vector_1 a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, real_pairing, complexify_vector_1, period_lattice_vector, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← complex_phase_add, ← add_assoc,
    complex_phase_add _ (2 * _),
    complex_phase_even, mul_one, add_left_comm]

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.AnalyticDifferentials_1 ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex Topology

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem theta_variation_of_positive_imaginary_part {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E}
    (hU : IsOpen U) {W : E → Matrix ν ν ℂ} (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U)
    (h : ∀ u ∈ U, ((W u).map im).PosDef) (a : period_coordinate_space ν) (j : Option ν) :
      AnalyticOnNhd ℂ (fun u => period_coordinate_2 (W u) a j) U := by
  simp only [period_coordinate_eq_tsum]
  refine analytic_on_tsum_locally_dominated hU (fun l =>
    DifferentiableOn.const_mul (differentiable_complex_phase.comp_differentiableOn ?_) _) fun u hu => ?_
  · simp only [dotProduct, mulVec]
    exact (DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul
      (DifferentiableOn.fun_sum fun j _ => (hW i j).mul_const _) _).add_const _
  · obtain ⟨ε, hε, K, hK⟩ := exists_exponential_term_bound (h u hu) a j.toList.length
    obtain ⟨K', hK'⟩ := norm_theta_summand_le a j.toList
    have h1 : ∀ᶠ x in 𝓝 u, ∀ i j, ‖W x i j - W u i j‖ ≤ ε := by
      simp only [Filter.eventually_all]
      intro i j
      filter_upwards [Metric.tendsto_nhds.1 ((hW i j).continuousOn.continuousAt
        (hU.mem_nhds hu)).tendsto ε hε]
        with x hx using ((dist_eq_norm _ _).symm.trans_lt hx).le
    refine ⟨fun l => |K'| * (K * Real.exp (-∑ i, |(l i : ℝ)|)),
      (summable_exp_neg_sum_abs_1.mul_left _).mul_left _, ?_⟩
    filter_upwards [h1] with x hx l
    have h2 : ‖j.elim 1 (exists_uniform_model_threshold a l)‖ ≤ |K'| * Real.exp (j.toList.length * ∑ i, |(l i : ℝ)|) :=
      (le_of_eq (by cases j <;> simp)).trans ((hK' l).trans (by gcongr; exact le_abs_self _))
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (hK _ hx l) (abs_nonneg _)))

theorem has_deriv_at_phase_sum {ι : Type} {c t : ι → ℂ} {u : ι →
    ℝ} {r : ℝ} (hr : 0 < r) (hu : Summable u)
    (hb : ∀ l, ∀ s ∈ Metric.ball (0 : ℂ) r, ‖complex_phase (s * c l) * t l‖ ≤ u l) :
    HasDerivAt (fun s => ∑' l, complex_phase (s * c l) * t l) (Real.pi * I * ∑' l, c l * t l) 0 := by
  have hd : ∀ l, DifferentiableOn ℂ (fun s => complex_phase (s * c l) * t l) (Metric.ball 0 r) := fun l =>
    ((differentiable_complex_phase.comp (by fun_prop)).mul_const _).differentiableOn
  have h1 := (differentiableOn_tsum_of_summable_norm hu hd Metric.isOpen_ball hb).differentiableAt
    (Metric.ball_mem_nhds 0 hr)
  have h2 := hasSum_deriv_of_summable_norm hu hd Metric.isOpen_ball hb (Metric.mem_ball_self hr)
  have h3 : ∀ l, deriv (fun s => complex_phase (s * c l) * t l) 0 = Real.pi * I * (c l * t l) :=
    fun l => by
    have := ((((hasDerivAt_id (0 : ℂ)).mul_const (c l)).const_mul (Real.pi * I)).cexp.mul_const
      (t l)).deriv
    simpa [complex_phase, mul_assoc] using this
  simp only [h3] at h2
  rw [← tsum_mul_left, h2.tsum_eq]
  exact h1.hasDerivAt

theorem theta_quadratic_sum_zero (h : (Ω.map im).PosDef) (D : Matrix ν ν ℂ) (a : period_coordinate_space ν) :
    HasDerivAt (fun s : ℂ => period_coordinate_2 (Ω + s • D) a none)
      (Real.pi * I * ∑' l, (exists_uniform_model_threshold a l ⬝ᵥ D *ᵥ exists_uniform_model_threshold a l) * term Ω a l) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := exists_exponential_term_bound h a 0
  have e : ∀ (s : ℂ) l, term (Ω + s • D) a l = complex_phase (s * (exists_uniform_model_threshold a l ⬝ᵥ D *ᵥ exists_uniform_model_threshold a l)) * term
    Ω a l := fun s l => by
    rw [term, term, ← complex_phase_add, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : ν × ν, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [period_coordinate_eq_tsum, Option.elim, one_mul, e]
  refine has_deriv_at_phase_sum (div_pos hε h0) (summable_exp_neg_sum_abs_1.mul_left K) fun l s hs =>
    ?_
  rw [mem_ball_zero_iff, lt_div_iff₀ h0] at hs
  simpa [e] using hK (Ω + s • D) (fun i j => by
    have := Finset.single_le_sum (f := fun p : ν × ν => ‖D p.1 p.2‖) (fun _ _ =>
      norm_nonneg _) (Finset.mem_univ (i, j))
    rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)).trans hs.le) l

theorem theta_period_translation_formula (h : Ω.IsSymm) (c a : period_coordinate_space ν) :
    stable_of_integral_pairing 1 c (theta_value_1 Ω) a =
    complex_phase (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a) * ∑' l,
      complex_phase (2 * (exists_uniform_model_threshold c l ⬝ᵥ period_vector Ω a)) * term Ω c l := by
  rw [stable_of_integral_pairing, ← period_coordinate_none_1 h, period_coordinate_eq_tsum, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e₁ : exists_uniform_model_threshold (a + c) l = complexify_vector_1 a.1 + exists_uniform_model_threshold c l :=
    funext fun i => by simp [exists_uniform_model_threshold, complexify_vector_1]; ring
  have e₂ : ∀ b : period_coordinate_space ν,
    (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • exists_uniform_model_threshold b l - complexify_vector_1 b.1 := fun b =>
    funext fun i => by simp [exists_uniform_model_threshold, complexify_vector_1]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [Option.elim, one_mul, ← complex_phase_add, real_pairing, period_vector, ofReal_sub,
    ← complexify_dot_product_2, ofReal_one,
    Prod.fst_add, Prod.snd_add, complexify_add_1, mulVec_add, add_dotProduct, dotProduct_add,
      two_smul, sub_dotProduct,
    dot_mul_vec_comm_of_symm h (complexify_vector_1 a.1) (exists_uniform_model_threshold c l),
      dotProduct_comm (complexify_vector_1 c.2)]
  congr 1
  ring

theorem has_deriv_at_affine_line (h : (Ω.map im).PosDef) (c : period_coordinate_space ν) (z : ν → ℂ) :
    HasDerivAt (fun s : ℂ => ∑' l, complex_phase (s * (2 * (exists_uniform_model_threshold c l ⬝ᵥ z))) * term Ω c l)
      (2 * Real.pi * I * ((fun i => period_coordinate_2 Ω c (some i)) ⬝ᵥ z)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := exists_exponential_term_bound h c (Real.pi * (2 * ‖z‖))
  have h1 := has_deriv_at_phase_sum (c := fun l => 2 * (exists_uniform_model_threshold c l ⬝ᵥ z)) (t := term Ω c) one_pos
    ((summable_exp_neg_sum_abs_1.mul_left K).mul_left (Real.exp (Real.pi * (2 * ‖z‖) * ∑ i,
      |c.1 i|))) fun l s hs => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by
        simpa using hε.le) l) (Real.exp_pos _).le)
      rw [norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, norm_complex_phase_eq_exp, ← mul_add,
        ← Finset.sum_add_distrib,
        mul_assoc, ← mul_neg]
      gcongr
      have h2 : ‖exists_uniform_model_threshold c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, mul_comm, add_comm]
        exact mul_le_mul (norm_le_pi_norm z i) ((norm_add_le _ _).trans (by
          simp)) (norm_nonneg _) (norm_nonneg _)
      refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
      rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
      exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  convert h1 using 1
  have h3 : HasSum (fun l => ∑ i, exists_uniform_model_threshold c l i * term Ω c l * z i) ((fun i =>
    period_coordinate_2 Ω c (some i)) ⬝ᵥ z) :=
    hasSum_sum fun i _ => (summable_norm_weighted_theta_term h c (some i)).of_norm.hasSum.mul_right _
  rw [← h3.tsum_eq, mul_comm 2, mul_right_comm _ 2, mul_assoc _ 2, ← tsum_mul_left (a := 2)]
  congr 2
  funext l
  rw [dotProduct, mul_assoc, Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

theorem period_coordinate_derivative (h : is_period_matrix Ω) (c a : period_coordinate_space ν) :
    HasDerivAt (fun t : ℝ => stable_of_integral_pairing 1 c (theta_value_1 Ω) (t • a))
    (2 * Real.pi * I * ((fun i => period_coordinate_2 Ω c (some i)) ⬝ᵥ period_vector Ω a)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => complex_phase (s * s * (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a))) 0
    0 := by
    simpa [complex_phase] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const
      (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := HasDerivAt.comp_ofReal (z := 0) (h1.mul (has_deriv_at_affine_line h.2 c (period_vector Ω a)))
  convert h2 using 1
  · funext t
    simp only [theta_period_translation_formula h.1, period_map_real_smul, Prod.smul_fst, complexify_smul,
      smul_dotProduct, dotProduct_smul,
      smul_eq_mul, Pi.mul_apply, mul_assoc, mul_left_comm (t : ℂ) 2]
  · simp [complex_phase]

end NumberFieldEmbeddings_1

end
