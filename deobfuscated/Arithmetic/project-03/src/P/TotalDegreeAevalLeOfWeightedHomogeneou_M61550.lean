import P.FourParameterPolynomialComplexityBound_M16838
import P.SemilinearDegreeTransfer_M82480
import P.PrimeIdealExtensionStep_M87631
import P.OneAddPowLeLinear_M37925
import P.RelationCountingBound_M57774
import P.ExistsPlanarDistanceRepresentation_M90715
import P.GramFormEqDivergencePow_M65050
import P.Jump_M35996

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open MvPolynomial Complex
open scoped Nat

def period_degree_bound (g n : ℕ) : ℕ :=
  4 * (arithmetic_polynomial_degree_bound.recursive_elimination_bound g ((g + g) * n) + arithmetic_polynomial_degree_bound.four_parameter_polynomial_complexity_bound (g + g) n + n + 1)

open w_arith.V.EffectiveForm_1 in
theorem arithmetic_degree_le_iterate {G : ℕ → ℕ} (h : Num_100 G) (g n : ℕ) : period_degree_bound g n ≤ G^[50] (g + n) := by
  set b := g + n
  have hg : ∀ i, g ≤ G^[i] b := fun i => (Nat.le_add_right g n).trans (h.le_iterate_of_growth i b)
  have hn : ∀ i, n ≤ G^[i] b := fun i => (Nat.le_add_left n g).trans (h.le_iterate_of_growth i b)
  have hc : ∀ i c, c ≤ 1000 → c ≤ G^[i + 2] b := fun i c hc =>
    hc.trans ((h.thousand_le_majorant b).trans (h.iterate_le_size_add_mul (by omega) le_rfl))
  have h1 : g + g ≤ G^[3] b := h.lev_100 (hg 2) (hg 2)
  have h2 : (g + g) * n ≤ G^[4] b := h.mat_101 (h.up h1 le_rfl) (hn 3)
  have h3 : g + (g + g) * n ≤ G^[5] b := h.lev_100 (hg 4) h2
  have h4 : g + (g + g) * n + 4 ≤ G^[6] b := h.lev_100 h3 (hc 3 4 (by norm_num))
  have h5 : 4 * (g + (g + g) * n + 4) ≤ G^[7] b := h.mat_101 (hc 4 4 (by norm_num)) h4
  have abv_100 : 2 ^ (4 * (g + (g + g) * n + 4)) ≤ G^[8] b := h.two_pow_succ_le_of_scale_separation h5
  have h7 : (g + 1)! ≤ G^[4] b := h.factorial_mul_exp_pow_le (h.lev_100 (hg 2) (hc 0 1 (by norm_num)))
  have h_loc_9582 : arithmetic_polynomial_degree_bound.recursive_elimination_bound g ((g + g) * n) ≤ G^[9] b := by
    unfold arithmetic_polynomial_degree_bound.recursive_elimination_bound
    exact h.mat_101 abv_100 (h.up h7 (by omega))
  have h_loc_102 : n + 1 ≤ G^[3] b := h.lev_100 (hn 2) (hc 0 1 (by norm_num))
  have hlo_156 : (n + 1) * (g + g) ≤ G^[4] b := h.mat_101 h_loc_102 h1
  have h_loc_5274 : arithmetic_polynomial_degree_bound.four_parameter_polynomial_complexity_bound (g + g) n ≤ G^[5] b := by
    unfold arithmetic_polynomial_degree_bound.four_parameter_polynomial_complexity_bound
    exact h.pow_le_span_bounded_monomials (h.up h_loc_102 (by omega)) hlo_156
  have h12 := h.lev_100 h_loc_9582 (h.up h_loc_5274 (by omega))
  have h13 := h.lev_100 h12 (hn 10)
  have h_le_3817 := h.lev_100 h13 (hc 9 1 (by norm_num))
  have h_lt_190 := h.mat_101 (hc 10 4 (by norm_num)) h_le_3817
  unfold period_degree_bound
  exact h.up h_lt_190 (by norm_num)

namespace arithmetic_polynomial_degree_bound

variable {g : ℕ}

def valuation_subrings_agree_at (n M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := ∀ P : MvPolynomial (Fin g) ℂ, P ≠ 0 →
  P.totalDegree ≤ n → ∃ c : Der_100 g M × Der_100 g M, theta_polynomial_value τ c P ≠ 0

theorem total_degree_aeval_le_of_weighted_homogeneous {σ ι : Type} (f : σ → MvPolynomial ι ℂ) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (P : MvPolynomial σ ℂ) : (aeval f P).totalDegree ≤ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hd)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (d i) (hf i)

theorem aeval_ternary_specialization {σ ι : Type} (f : σ → MvPolynomial ι ℂ) (x : ι → ℂ) (P : MvPolynomial σ ℂ) :
    eval x (aeval f P) = eval (fun i => eval x (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_eq, eval_C, eval_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

theorem aeval_aeval_int {σ ι κ : Type} (f : σ → MvPolynomial ι ℂ) (h : ι → MvPolynomial κ ℂ) (P : MvPolynomial σ ℂ) :
    aeval h (aeval f P) = aeval (fun i => aeval h (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, AlgHom.commutes, aeval_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

def matrix_substitution (A : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) : MvPolynomial (Fin g) ℂ :=
  aeval (fun j => ∑ i, X i * C (A i j)) P

theorem matrix_substitution_comp_1 (A B : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) :
    matrix_substitution B (matrix_substitution A P) = matrix_substitution (B * A) P := by
  rw [matrix_substitution, matrix_substitution, matrix_substitution, aeval_aeval_int]
  refine congrArg (fun f => aeval f P) (funext fun j => ?_)
  simp only [map_sum, map_mul, aeval_X, aeval_C, algebraMap_eq, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_comm]

theorem matrix_substitution_one_2 (P : MvPolynomial (Fin g) ℂ) : matrix_substitution 1 P = P := by
  rw [matrix_substitution]
  convert aeval_X_left_apply P
  simp [Matrix.one_apply]

theorem total_degree_matrix_substitution_le (A : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) :
    (matrix_substitution A P).totalDegree ≤ P.totalDegree := by
  refine total_degree_aeval_le_of_weighted_homogeneous _ (fun j => ?_) P
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp

theorem agreement_of_siegel_step (hL : theta_transformation_of_symplectic_affine_map) {n M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M)
    {Ω W : Matrix (Fin g) (Fin g) ℂ} (h_mem_2487 : Siegel_1 Ω) (st : NumberFieldEmbeddings_1.SiegelGeneratorStep Ω W) (hW : valuation_subrings_agree_at n M W) :
    valuation_subrings_agree_at n M Ω := by
  obtain ⟨T, f, rfl, hf⟩ := st.exists_orbit_approximation_and_period
  obtain ⟨h_loc_4076, -, κ, hκ⟩ := hf Ω h_mem_2487
  obtain ⟨s, -, -, hs⟩ := hL g M hM h4 T
  obtain ⟨A, hA⟩ := hs Ω (f Ω) κ h_mem_2487 h_loc_4076 hκ
  have h_loc_8506 : κ ≠ 0 := hκ.1
  have h_ne_zero_861 : A.det ≠ 0 := by
    intro h
    have h' := hA.det
    rw [h, zero_pow (by norm_num)] at h'
    exact h_loc_8506 (pow_eq_zero_iff (by norm_num) |>.mp h'.symm)
  intro P hP exists_weighted_homogeneous_monic_relation
  have hP' : matrix_substitution A P ≠ 0 := by
    intro h0
    apply hP
    have := congrArg (matrix_substitution A⁻¹) h0
    rwa [matrix_substitution_comp_1, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h_ne_zero_861), matrix_substitution_one_2,
      matrix_substitution, map_zero] at this
  obtain ⟨c', hc'⟩ := hW _ hP' ((total_degree_matrix_substitution_le A P).trans exists_weighted_homogeneous_monic_relation)
  obtain ⟨c₁, e₁⟩ := s.surjective c'.1
  obtain ⟨c₂, e₂⟩ := s.surjective c'.2
  have hph : ∀ b, s.phase b ≠ 0 := fun b h0 => by
    have := s.phase_pow_eq_one b
    rw [h0, zero_pow (Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne'))] at this
    exact zero_ne_one this
  refine ⟨(c₁, c₂), ?_⟩
  rw [hA.harmonic]
  show κ ^ 2 * s.phase c₁ * s.phase c₂ * theta_polynomial_value (f Ω) (s.map c₁, s.map c₂) (matrix_substitution A P) ≠ 0
  have hc : (s.map c₁, s.map c₂) = c' := by rw [e₁, e₂]
  rw [hc]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_loc_8506) (hph _)) (hph _)) hc'

theorem agreement_of_reduced_period (hI : theta_vanishing_at_rational_grid) (hG : theta_frame_condition_3) (hT : substitution_identity) {n M : ℕ} (hM : 0 < M)
    (h_loc_9611 : period_degree_bound g n ≤ M) {W : Matrix (Fin g) (Fin g) ℂ} (hWs : Siegel_1 W) (hW : NumberFieldEmbeddings_1.Med_100 W) :
    valuation_subrings_agree_at n M W := by
  intro P hP exists_weighted_homogeneous_monic_relation
  by_contra szp_100
  push_neg at szp_100
  have first_period_eq : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_loc_10337 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_le_6124 : arithmetic_polynomial_degree_bound.recursive_elimination_bound g ((g + g) * n) + arithmetic_polynomial_degree_bound.four_parameter_polynomial_complexity_bound (g + g) n + n + 1 ≤ M := by
    unfold period_degree_bound at h_loc_9611
    omega
  set Q : MvPolynomial (Fin g ⊕ Fin g) ℂ :=
    aeval (fun j : Fin g => C ((M : ℂ)⁻¹) * (X (Sum.inl j) + C I * X (Sum.inr j))) P with hQ
  have h_loc_17352 : ∀ y : Fin g ⊕ Fin g → ℝ, eval (fun i => (y i : ℂ)) Q =
      complex_polynomial_pair_eval P (fun j => y (Sum.inl j) / M) (fun j => y (Sum.inr j) / M) := fun y => by
    rw [hQ, aeval_ternary_specialization, complex_polynomial_pair_eval]
    refine congrArg (fun x => eval x P) (funext fun j => ?_)
    simp only [map_mul, map_add, eval_C, eval_X, ofReal_div, ofReal_natCast]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have h_le_3407 : Q.totalDegree ≤ n := by
    refine (total_degree_aeval_le_of_weighted_homogeneous _ (fun j => ?_) P).trans exists_weighted_homogeneous_monic_relation
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp
    · exact (totalDegree_mul _ _).trans (by simp)
  obtain ⟨j, hj⟩ := Finite.exists_max fun j : Fin g ⊕ Fin g → Fin (n + 1) =>
    ‖eval (fun i => ((j i : ℕ) : ℂ)) Q‖
  set m := ‖eval (fun i => ((j i : ℕ) : ℂ)) Q‖ with hm
  set gb : ℝ := (arithmetic_polynomial_degree_bound.four_parameter_polynomial_complexity_bound (g + g) n : ℝ) with h_arg_5525
  have hbound := hG (Fin g ⊕ Fin g) n Q m h_le_3407 hj
  simp only [Fintype.card_sum, Fintype.card_fin] at hbound
  have hF : ∀ x x' : Fin g → ℝ, ‖complex_polynomial_pair_eval P x x'‖ ≤ m * gb * (1 + M * (∑ i, |x i| + ∑ i, |x' i|)) ^ ((g + g) * n) :=
    fun x x' => by
      have h := hbound (Sum.elim (fun i => M * x i) fun i => M * x' i)
      rw [h_loc_17352] at h
      simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type, abs_mul, Nat.abs_cast] at h
      have e1 : (fun i => (M : ℝ) * x i / M) = x := funext fun i => by field_simp
      have e2 : (fun i => (M : ℝ) * x' i / M) = x' := funext fun i => by field_simp
      rw [e1, e2, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add] at h
      exact h
  have h_loc_12511 : ∀ i, (j i : ℕ) < M := fun i => by have := (j i).isLt; omega
  set a : Fin g → Fin M := fun i => ⟨j (Sum.inl i), h_loc_12511 _⟩
  set a' : Fin g → Fin M := fun i => ⟨j (Sum.inr i), h_loc_12511 _⟩
  set v : Fin g → ℝ := fun i => ((a i : ℕ) : ℝ) / M
  set v' : Fin g → ℝ := fun i => ((a' i : ℕ) : ℝ) / M
  have h_loc_18716 : ∀ b : Fin g → Fin M, (∀ i, (b i : ℕ) ≤ n) → ∀ i, |((b i : ℕ) : ℝ) / M| ≤ 1 := fun b hb i => by
    rw [abs_of_nonneg (by positivity), div_le_one (by exact_mod_cast hM)]
    have := hb i
    exact_mod_cast (by omega : (b i : ℕ) ≤ M)
  have wed_100 := h_loc_18716 a fun i => Nat.lt_succ_iff.mp (j (Sum.inl i)).isLt
  have hv' := h_loc_18716 a' fun i => Nat.lt_succ_iff.mp (j (Sum.inr i)).isLt
  obtain ⟨hsum, htail⟩ := hT g ((g + g) * n) M W (complex_polynomial_pair_eval P) (m * gb) v v' hW (by omega) wed_100 hv' hF
  have h0 : extend_coordinate_data M W (complex_polynomial_pair_eval P) v v' = 0 := hI g M W P hM hWs szp_100 a a'
  rw [extend_coordinate_data, hsum.tsum_eq_add_tsum_ite 0] at h0
  have hlead : lattice_fourier_term M W (complex_polynomial_pair_eval P) v v' 0 =
      eval (fun i => ((j i : ℕ) : ℂ)) Q * (theta_series_lattice_term W 0 v * theta_series_lattice_term W 0 v') := by
    have := h_loc_17352 fun i => ((j i : ℕ) : ℝ)
    simp only [ofReal_natCast] at this
    simp [lattice_fourier_term, v, v', a, a', this, mul_assoc]
  rw [hlead, add_eq_zero_iff_eq_neg] at h0
  have hθ : 0 < ‖theta_series_lattice_term W 0 v * theta_series_lattice_term W 0 v'‖ := by
    rw [norm_pos_iff, theta_series_lattice_term, theta_series_lattice_term]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hle : m * ‖theta_series_lattice_term W 0 v * theta_series_lattice_term W 0 v'‖ ≤ m * gb * Real.exp (-M) * ‖theta_series_lattice_term W 0 v * theta_series_lattice_term W 0 v'‖ := by
    have := congrArg norm h0
    rw [norm_mul, norm_neg] at this
    rw [hm, this]
    exact htail
  have hgb : gb * Real.exp (-M) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    have h1 : (gb : ℝ) + 1 ≤ M := by
      have : arithmetic_polynomial_degree_bound.four_parameter_polynomial_complexity_bound (g + g) n + 1 ≤ M := by omega
      rw [h_arg_5525]
      exact_mod_cast this
    linarith [Real.add_one_le_exp (M : ℝ)]
  have hm0 : m = 0 := by
    have hmn : 0 ≤ m := norm_nonneg _
    by_contra eva_108
    have h_lt_203 : 0 < m := lt_of_le_of_ne hmn (Ne.symm eva_108)
    have h2 : m ≤ m * gb * Real.exp (-M) := le_of_mul_le_mul_right hle hθ
    have h3 := mul_lt_mul_of_pos_left hgb h_lt_203
    linarith
  apply hP
  refine MvPolynomial.funext fun z => ?_
  have h := hbound (Sum.elim (fun i => M * (z i).re) fun i => M * (z i).im)
  rw [hm0, zero_mul, zero_mul, norm_le_zero_iff, h_loc_17352] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  rw [map_zero, ← h, complex_polynomial_pair_eval]
  refine congrArg (fun x => eval x P) (funext fun i => ?_)
  have e1 : (M : ℝ) * (z i).re / M = (z i).re := by field_simp
  have e2 : (M : ℝ) * (z i).im / M = (z i).im := by field_simp
  rw [e1, e2, mul_comm I, Complex.re_add_im]

theorem arithmetic_degree_of_substitution (hL : theta_transformation_of_symplectic_affine_map) (hI : theta_vanishing_at_rational_grid) (hG : theta_frame_condition_3) (hT : substitution_identity) :
    arithmetic_polynomial_degree_bound period_degree_bound := by
  intro g n _
  refine ⟨by unfold period_degree_bound; positivity, fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
  have hle : period_degree_bound g n ≤ M := Nat.le_of_dvd hM hdvd
  have h4 : 4 ∣ M := (dvd_mul_right 4 _).trans hdvd
  obtain ⟨W, hWr, hchain⟩ := NumberFieldEmbeddings_1.integral_scaling_avoid_primes hτ
  clear hy
  revert hτ
  induction hchain using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hWs => agreement_of_reduced_period hI hG hT hM hle hWs hWr
  | head st _ ih => exact fun h_mem_2487 => agreement_of_siegel_step hL hM h4 h_mem_2487 st (ih (st.exi_130 h_mem_2487))

end arithmetic_polynomial_degree_bound

open arithmetic_polynomial_degree_bound in
theorem arithmetic_degree_of_height_bound (hL : theta_transformation_of_symplectic_affine_map) : arithmetic_polynomial_degree_bound period_degree_bound :=
  arithmetic_degree_of_substitution hL polynomial_degree_estimate_13 polynomial_substitution_estimate coordinate_substitution_identity

end w_arith.AbelianHeights_1.GradedOperatorExpansion
