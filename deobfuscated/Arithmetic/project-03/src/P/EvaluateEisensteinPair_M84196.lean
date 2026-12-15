module
public import P.FrameDivPowMem_M55081
public import P.ExistsUniformLocalFactorBound_M18494
public import P.ResidueCharacterPowPeriod_M78028
public import P.FiniteThetaWeightSublevel_M32868
import P.ExistsUniformThetaBound_M07486
import P.ExistsNonzeroThetaLevelValue_M24340
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

open Filter Topology

private theorem evaluate_eisenstein_pair {σ : Type} (v : σ → polynomial_index_space_1 g) (P : MvPolynomial σ ℂ) (x : complex_coordinate_domain g) :
    (MvPolynomial.aeval v P).1 x = MvPolynomial.eval (fun i => (v i).1 x) P := by
  change holomorphic_subalgebra.value_1 x (MvPolynomial.aeval v P) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

private theorem finset_product_apply {ι : Type} (s : Finset ι) (F : ι → polynomial_index_space_1 g) (x : complex_coordinate_domain g) :
    (∏ i ∈ s, F i).1 x = ∏ i ∈ s, (F i).1 x :=
  map_prod (holomorphic_subalgebra.value_1 x) F s

private theorem defined_over_top_of_bounded_period {M : ℕ} (hM : 0 < M) {F : polynomial_index_space_1 g}
    (hF : F ∈ bounded_period_subalgebra g M) : defined_over_with_bound ⊤ M F := by
  unfold bounded_period_subalgebra at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF => exact (defined_over_of_mem_alg_fin hM (rational_polynomial_subalgebra_le g M hF)).mono le_top
  | algebraMap r => exact defined_over_algebra_map M (Subfield.mem_top r)
  | add F G _ _ hF hG => exact hF.add hG
  | mul F G _ _ hF hG => exact hF.mul hG

private theorem defined_over_with_bound.periodic_of_coordinate_shift {L : Subfield ℂ} {M : ℕ} (hM : M ≠ 0) {F : polynomial_index_space_1 g}
    (hF : defined_over_with_bound L M F) {x y : complex_coordinate_domain g} (h0 : y.1 none = x.1 none)
    (hs : ∀ p, ∃ n : ℤ, y.1 (some p) = x.1 (some p) + n * (M : ℂ) ^ 2) : F.1 y = F.1 x := by
  obtain ⟨ι, d, m, a, -, -, -, hF⟩ := hF
  choose n hn using hs
  have hM2 : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have ht : ∀ i, theta_exponential_summand M (d i) (m i) y.1 = theta_exponential_summand M (d i) (m i) x.1 := by
    intro i
    have hsum : ∑ p, (m i p : ℂ) * y.1 (some p) / (M : ℂ) ^ 2 =
        ∑ p, (m i p : ℂ) * x.1 (some p) / (M : ℂ) ^ 2 + ((∑ p, m i p * n p : ℤ) : ℂ) := by
      push_cast
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hn p]
      field_simp
    rw [theta_exponential_summand, theta_exponential_summand, h0, hsum, mul_add, exp_add,
      mul_comm (2 * (Real.pi : ℂ) * I) ((∑ p, m i p * n p : ℤ) : ℂ), exp_int_mul_two_pi_mul_I, mul_one]
  have h1 := (hF y).1
  simp only [ht] at h1
  exact h1.unique (hF x).1

private theorem SmoothDomainSurjection.exists_bounded_period_preimage {M : ℕ} (Γ : SmoothDomainSurjection g M) {F : polynomial_index_space_1 g}
    (hF : F ∈ bounded_period_subalgebra g M) : ∃ G ∈ bounded_period_subalgebra g M, Γ.torus_approximation_of_linear_maps G = F := by
  unfold bounded_period_subalgebra at hF ⊢
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨S, hS, h_mem_130⟩ := exists_common_torus_approximation hF
    obtain ⟨G, hG, h_loc_23403⟩ := h_mem_130 Γ
    exact ⟨G, Algebra.subset_adjoin (hS G hG), h_loc_23403⟩
  | algebraMap r => exact ⟨algebraMap ℂ (polynomial_index_space_1 g) r, Subalgebra.algebraMap_mem _ r, Γ.torus_approximation_of_linear_maps.commutes r⟩
  | add F G _ _ hF hG =>
    obtain ⟨F', hF', rfl⟩ := hF
    obtain ⟨G', hG', rfl⟩ := hG
    exact ⟨F' + G', add_mem hF' hG', map_add _ _ _⟩
  | mul F G _ _ hF hG =>
    obtain ⟨F', hF', rfl⟩ := hF
    obtain ⟨G', hG', rfl⟩ := hG
    exact ⟨F' * G', mul_mem hF' hG', map_mul _ _ _⟩

private theorem SmoothDomainSurjection.torus_action_eq_on_bounded_period {M : ℕ} (hM : 0 < M) {Γ Γ' : SmoothDomainSurjection g M}
    (h : Γ.modular_permutation_data = Γ'.modular_permutation_data) {F : polynomial_index_space_1 g} (hF : F ∈ bounded_period_subalgebra g M) :
    Γ.torus_approximation_of_linear_maps F = Γ'.torus_approximation_of_linear_maps F := by
  have hle : bounded_period_subalgebra g M ≤ Γ.torus_approximation_of_linear_maps.equalizer Γ'.torus_approximation_of_linear_maps :=
    Algebra.adjoin_le fun G hG => (AlgHom.mem_equalizer _ _ _).2 (Γ.torus_approximation_eq hM h hG)
  exact (AlgHom.mem_equalizer _ _ _).1 (hle hF)

private theorem norm_residue_character (M : ℕ) : ‖residue_character_component M‖ = 1 := by
  have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [residue_character_component, h, norm_exp_ofReal_mul_I]

private theorem norm_theta_transform {M : ℕ} (Γ : SmoothDomainSurjection g M) (x : complex_coordinate_domain g) (a : Der_100 g M) :
    ‖(theta_constant M a).1 x‖ = ‖Γ.map x.1 none‖ * ‖theta_value_at_level M (Γ.act (matrix_of_coordinates x.1)) (Γ.perm a)‖ := by
  have h := congrArg (fun H : polynomial_index_space_1 g => H.1 x) (Γ.theta_constant_transformation a)
  change (theta_constant M a).1 x = residue_character_component M ^ Γ.exponent a * (theta_constant M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
    at h
  rw [h, theta_coordinate_apply, norm_mul, norm_mul, norm_pow, norm_residue_character, one_pow, one_mul]
  change ‖Γ.map x.1 none‖ * ‖theta_value_at_level M (matrix_of_coordinates (Γ.map x.1)) (Γ.perm a)‖ = _
  rw [Γ.matrix_symmetry x]

private theorem imaginary_matrix_eq_of_coordinates {x y : polynomial_grid g → ℂ} (h : ∀ p, (y (some p)).im = (x (some p)).im) :
    (matrix_of_coordinates y).map Complex.im = (matrix_of_coordinates x).map Complex.im := by
  ext i j
  simp only [Matrix.map_apply, matrix_of_coordinates, symmetric_matrix_of_upper_apply]
  split_ifs <;> simp [h]

private theorem abs_im_coordinate_le_entry (v : polynomial_grid g → ℂ) (p : upper_triangular_indices g) :
    |(v (some p)).im| ≤ |(matrix_of_coordinates v p.1.1 p.1.2).im| := by
  rw [matrix_of_coordinates, symmetric_matrix_of_upper_apply, dite_eq_left p.2]
  split_ifs with h
  · have hp : (⟨(p.1.2, p.1.1), h⟩ : upper_triangular_indices g) = p :=
      Subtype.ext (Prod.ext (le_antisymm h p.2) (le_antisymm h p.2).symm)
    rw [hp, Complex.add_im, ← two_mul, abs_mul, abs_two]
    linarith [abs_nonneg (v (some p)).im]
  · simp

private theorem abs_im_coordinate_le_period_bound {c : ℝ} (hc : 0 < c) {v : polynomial_grid g → ℂ} (wed_100 : period_matrix_bound_1 c (matrix_of_coordinates v))
    (p : upper_triangular_indices g) : |(v (some p)).im| ≤ period_matrix_bound (matrix_of_coordinates v) / c := by
  rw [le_div_iff₀ hc]
  calc |(v (some p)).im| * c ≤ |(matrix_of_coordinates v p.1.1 p.1.2).im| * c :=
        mul_le_mul_of_nonneg_right (abs_im_coordinate_le_entry v p) hc.le
    _ = c * |(matrix_of_coordinates v p.1.1 p.1.2).im| := mul_comm _ _
    _ ≤ (matrix_of_coordinates v p.1.1 p.1.1).im := wed_100.2.2.2 _ _
    _ ≤ period_matrix_bound (matrix_of_coordinates v) := Finset.single_le_sum (f := fun j => (matrix_of_coordinates v j j).im)
        (fun j _ => hc.le.trans (wed_100.2.2.1 j)) (Finset.mem_univ _)

private def bounded_complex_grid_functions (c : ℝ) : Set (polynomial_grid g → ℂ) :=
  {y | (∀ v : Fin g → ℝ, c * ∑ j, (matrix_of_coordinates y).map Complex.im j j * v j ^ 2 ≤
      v ⬝ᵥ (matrix_of_coordinates y).map Complex.im *ᵥ v) ∧ ∀ j, c ≤ (matrix_of_coordinates y).map Complex.im j j}

private theorem continuous_matrix_entry (i j : Fin g) :
    Continuous fun y : polynomial_grid g → ℂ => matrix_of_coordinates y i j := by
  simp only [matrix_of_coordinates, symmetric_matrix_of_upper, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

private theorem is_closed_coordinate_region (c : ℝ) : IsClosed (bounded_complex_grid_functions (g := g) c) := by
  simp only [bounded_complex_grid_functions, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun v => isClosed_le ?_ ?_).inter
    (isClosed_iInter fun j => isClosed_le continuous_const ?_)
  · simp only [Matrix.map_apply]
    exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (Complex.continuous_im.comp (continuous_matrix_entry j j)).mul continuous_const)
  · have he : (fun y : polynomial_grid g → ℂ => v ⬝ᵥ (matrix_of_coordinates y).map Complex.im *ᵥ v) =
        fun y => ∑ p, (y (some p)).im * (2 * (v p.1.1 * v p.1.2)) :=
      funext fun y => imaginary_quadratic_form_eq_sum _ v
    rw [he]
    fun_prop
  · exact Complex.continuous_im.comp (continuous_matrix_entry j j)

private theorem siegel_of_mem_coordinate_region {c : ℝ} (hc : 0 < c) {y : polynomial_grid g → ℂ} (hy : y ∈ bounded_complex_grid_functions c) :
    Siegel_1 (matrix_of_coordinates y) := by
  refine (siegel_iff_positive_quadratic_form _).2 fun v wed_100 => ?_
  obtain ⟨j, hj⟩ := Function.ne_iff.1 wed_100
  have hpos : 0 < ∑ i, v i ^ 2 := lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj))) (Finset.single_le_sum
    (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  have h1 : c * ∑ i, v i ^ 2 ≤ ∑ i, (matrix_of_coordinates y).map Complex.im i i * v i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hy.2 i) (sq_nonneg _)
  have h2 : 0 < v ⬝ᵥ (matrix_of_coordinates y).map Complex.im *ᵥ v :=
    (mul_pos hc (mul_pos hc hpos)).trans_le ((mul_le_mul_of_nonneg_left h1 hc.le).trans (hy.1 v))
  exact h2.trans_eq (imaginary_quadratic_form_eq_sum _ v)

private def grid_transform (M : ℕ) (v : polynomial_grid g → ℂ) : polynomial_grid g → ℂ :=
  fun o => o.elim (v none) fun p => v (some p) - ((⌊(v (some p)).re / (M : ℝ) ^ 2⌋ * (M : ℝ) ^ 2 : ℝ) : ℂ)

private theorem imaginary_part_some_eq (M : ℕ) (v : polynomial_grid g → ℂ) (p : upper_triangular_indices g) :
    (grid_transform M v (some p)).im = (v (some p)).im := by
  simp only [grid_transform, Option.elim_some, Complex.sub_im, Complex.ofReal_im, sub_zero]

private theorem exists_integer_period_shift_1 (M : ℕ) (v : polynomial_grid g → ℂ) (p : upper_triangular_indices g) :
    ∃ n : ℤ, grid_transform M v (some p) = v (some p) + n * (M : ℂ) ^ 2 :=
  ⟨-⌊(v (some p)).re / (M : ℝ) ^ 2⌋, by simp only [grid_transform, Option.elim_some]; push_cast; ring⟩

private theorem abs_re_reduced_coordinate_le {M : ℕ} (hM : 0 < M) (v : polynomial_grid g → ℂ) (p : upper_triangular_indices g) :
    |(grid_transform M v (some p)).re| ≤ (M : ℝ) ^ 2 := by
  have hP : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((v (some p)).re / (M : ℝ) ^ 2)) hP.le
  have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((v (some p)).re / (M : ℝ) ^ 2)) hP
  have e : (v (some p)).re / (M : ℝ) ^ 2 * (M : ℝ) ^ 2 = (v (some p)).re := div_mul_cancel₀ _ hP.ne'
  have twisted_real_part_cosine_bound : (grid_transform M v (some p)).re =
      (v (some p)).re - ⌊(v (some p)).re / (M : ℝ) ^ 2⌋ * (M : ℝ) ^ 2 := by
    simp only [grid_transform, Option.elim_some, Complex.sub_re, Complex.ofReal_re]
  rw [twisted_real_part_cosine_bound, abs_le]
  constructor <;> nlinarith

private theorem reduce_mem_coordinate_domain (M : ℕ) {v : polynomial_grid g → ℂ} (wed_100 : v ∈ complex_coordinate_domain g) :
    grid_transform M v ∈ complex_coordinate_domain g := by
  have hv' : Siegel_1 (matrix_of_coordinates v) := wed_100
  change Siegel_1 (matrix_of_coordinates (grid_transform M v))
  exact ⟨symmetric_matrix_of_upper_is_symm _, by rw [imaginary_matrix_eq_of_coordinates (imaginary_part_some_eq M v)]; exact hv'.2⟩

private theorem root_bound_of_tendsto_coeff {e : ℕ → ℕ → ℂ} {u : ℕ → ℂ} {E : ℕ → ℂ} {d : ℕ}
    (hrel : ∀ n, ∑ j ∈ Finset.range (d + 1), e n j * u n ^ j = 0)
    (he : ∀ j, Tendsto (fun n => e n j) atTop (𝓝 (E j))) (hE : E 0 ≠ 0) {R : ℝ}
    (hu : ∀ᶠ n in atTop, ‖u n‖ ≤ R) : ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, L ≤ ‖u n‖ := by
  set R' := max R 0
  set K := ∑ j ∈ Finset.range d, (‖E (j + 1)‖ + 1) * R' ^ j + 1
  have hR' : 0 ≤ R' := le_max_right _ _
  have hK0 : 0 < K := by positivity
  have h_loc_1940 : 0 < ‖E 0‖ := norm_pos_iff.2 hE
  refine ⟨‖E 0‖ / 2 / K, by positivity, ?_⟩
  have hb : ∀ᶠ n in atTop, ∀ j ∈ Finset.range d, ‖e n (j + 1)‖ ≤ ‖E (j + 1)‖ + 1 :=
    (eventually_all_finset _).2 fun j _ =>
      ((he (j + 1)).norm.eventually_lt_const (lt_add_one _)).mono fun n h => h.le
  have h0 : ∀ᶠ n in atTop, ‖E 0‖ / 2 < ‖e n 0‖ := (he 0).norm.eventually_const_lt (by linarith)
  filter_upwards [hu, hb, h0] with n h_loc_23147 admissible_forms_criterion h_loc_18405
  have hsplit := hrel n
  rw [Finset.sum_range_succ', pow_zero, mul_one] at hsplit
  have heq : e n 0 = -(u n * ∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j) := by
    rw [Finset.mul_sum, eq_neg_iff_add_eq_zero, add_comm, ← hsplit]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum : ‖∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j‖ ≤ K := by
    calc _ ≤ ∑ j ∈ Finset.range d, ‖e n (j + 1)‖ * ‖u n‖ ^ j :=
          (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul, norm_pow]))
      _ ≤ ∑ j ∈ Finset.range d, (‖E (j + 1)‖ + 1) * R' ^ j :=
          Finset.sum_le_sum fun j hj => mul_le_mul (admissible_forms_criterion j hj)
            (pow_le_pow_left₀ (norm_nonneg _) (h_loc_23147.trans (le_max_left _ _)) j) (by positivity) (by positivity)
      _ ≤ K := le_add_of_nonneg_right zero_le_one
  rw [div_le_iff₀ hK0]
  calc ‖E 0‖ / 2 ≤ ‖e n 0‖ := h_loc_18405.le
    _ = ‖u n‖ * ‖∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j‖ := by rw [heq, norm_neg, norm_mul]
    _ ≤ ‖u n‖ * K := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)


theorem IndependentRationalCombinations.tendsto_period_coordinates {M : ℕ} {c : ℝ} (hL : finite_size_condition g c M) :
    ∀ N : IndependentRationalCombinations g M, ∃ δ₀ : MvPolynomial (polynomial_grid g) ℂ, δ₀ ≠ 0 ∧
      ∀ w₀ : polynomial_grid g → ℂ, MvPolynomial.eval w₀ δ₀ ≠ 0 → ∀ x : ℕ → complex_coordinate_domain g,
        Filter.Tendsto (fun k i => (N.gram_form_eq_quadratic_of_sum i).1 (x k)) Filter.atTop (nhds w₀) →
        ∃ (x₀ : complex_coordinate_domain g) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ F ∈ bounded_period_subalgebra g M,
          Filter.Tendsto (fun k => F.1 (x (φ k))) Filter.atTop (nhds (F.1 x₀)) := by
  have hc := hL.pos_of_finite_size
  have first_period_eq := hL.localized_indicator_weight_sub_eq
  have h4 := hL.four_divides_size
  have h_loc_10644 : complex_matrix_bound_2 g M c := hL.matrix_size_of_le le_rfl
  have hdom := exists_theta_value_norm_ge_half_1 first_period_eq hL.matrix_bound_of_finite_size
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 1 / 2 := ⟨_, rfl⟩
  have h_le_5846 : 0 < c₀ := by rw [hc₀]; norm_num
  have halg := IndependentRationalCombinations.mem_bounded_period_subalgebra hL
  obtain ⟨OrthogonalParitySystem, c', hc', trace_bound_of_entry_bounds⟩ := theta_level_exponential_decay g hc
  intro N
  obtain ⟨t₀, ht₀⟩ := siegel_coordinates_nonempty (g := g)
  obtain ⟨σ₀, h_ne_zero_819, h_arg_10737⟩ := exists_nonzero_theta_level_value first_period_eq h4 ht₀
  obtain ⟨χ, hχ⟩ : ∃ χ : polynomial_index_space_1 g, χ = ∏ s, theta_constant M (σ₀ s) := ⟨_, rfl⟩
  have h_le_4882 : χ ≠ 0 := by
    obtain ⟨x₁, hx₁, hκ⟩ := exists_siegel_lift_with_value ht₀ 1
    intro h0
    have h1 : χ.1 x₁ = theta_level_value M (symmetric_matrix_of_upper t₀) σ₀ := by
      rw [hχ, finset_product_apply, theta_level_value]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [theta_coordinate_apply, hκ, hx₁, one_mul]
    rw [h0] at h1
    exact h_arg_10737 h1.symm
  have h_loc_10935 : χ ∈ bounded_period_subalgebra g M :=
    hχ ▸ prod_mem fun s _ => Algebra.subset_adjoin (derivation_matrix_mem M (σ₀ s))
  obtain ⟨q, tan_101, hq⟩ := (halg N χ h_loc_10935).exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero h_le_4882)
  have hP : ∀ j, ∃ P : MvPolynomial (polynomial_grid g) ℂ, MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum P = (q.coeff j : polynomial_index_space_1 g) := by
    intro j
    exact (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval ℂ N.gram_form_eq_quadratic_of_sum).le (q.coeff j).2)
  choose P hP using hP
  refine ⟨P 0, fun h0 => tan_101 (Subtype.ext ?_), fun w₀ hw₀ x hx => ?_⟩
  · rw [← hP 0, h0, map_zero]
    rfl
  have hrel : ∀ n, ∑ j ∈ Finset.range (q.natDegree + 1),
      MvPolynomial.eval (fun i => (N.gram_form_eq_quadratic_of_sum i).1 (x n)) (P j) * χ.1 (x n) ^ j = 0 := by
    intro n
    have h1 : holomorphic_subalgebra.value_1 (x n) (Polynomial.aeval χ q) = 0 := by rw [hq, map_zero]
    rw [Polynomial.aeval_eq_sum_range, map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow, ← hP j]
    change _ = (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum (P j)).1 (x n) * χ.1 (x n) ^ j
    rw [evaluate_eisenstein_pair]
  have he : ∀ j, Tendsto (fun n => MvPolynomial.eval (fun i => (N.gram_form_eq_quadratic_of_sum i).1 (x n)) (P j)) atTop
      (𝓝 (MvPolynomial.eval w₀ (P j))) := fun j => ((MvPolynomial.continuous_eval (P j)).tendsto w₀).comp hx
  obtain ⟨h_arg_1317, h_arg_6204⟩ := N.theta_constant_norm_le
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max h_arg_1317 0 * (‖w₀‖ + 1) := ⟨_, rfl⟩
  have h_ne_zero_861 : 0 ≤ A := hA ▸ mul_nonneg (le_max_right _ _) (by positivity)
  have hθ : ∀ᶠ n in atTop, ‖fun a => (theta_constant M a).1 (x n)‖ ≤ A :=
    (hx.norm.eventually_lt_const (lt_add_one _)).mono fun n hn => hA ▸
      (h_arg_6204 (x n)).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hn.le (le_max_right _ _)))
  have h_loc_1615 : ∀ y : complex_coordinate_domain g,
      ‖χ.1 y‖ ≤ ‖fun a => (theta_constant M a).1 y‖ ^ Fintype.card (Der_100 g 2) := by
    intro y
    rw [hχ, finset_product_apply, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ =>
      norm_le_pi_norm (fun a => (theta_constant M a).1 y) (σ₀ s)
  obtain ⟨L, hL, h_le_4045⟩ := root_bound_of_tendsto_coeff (e := fun n j => MvPolynomial.eval (fun i => (N.gram_form_eq_quadratic_of_sum i).1 (x n)) (P j))
    (u := fun n => χ.1 (x n)) (E := fun j => MvPolynomial.eval w₀ (P j)) hrel he hw₀
    (hθ.mono fun n hn => (h_loc_1615 (x n)).trans (pow_le_pow_left₀ (norm_nonneg _) hn _))
  choose h_loc_8668 h_loc_22831 using fun n => h_loc_10644 _ (x n).2
  have hSn : ∀ n, period_matrix_bound_1 c (matrix_of_coordinates ((h_loc_8668 n).map (x n).1)) := fun n => by
    rw [(h_loc_8668 n).matrix_symmetry (x n)]
    exact h_loc_22831 n
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (A / c₀) ^ Fintype.card (Der_100 g 2) * OrthogonalParitySystem := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, T₀ = -Real.log (L / K) / c' := ⟨_, rfl⟩
  have hlo_168 : ∀ n, ‖fun a => (theta_constant M a).1 (x n)‖ ≤ A → L ≤ ‖χ.1 (x n)‖ →
      ‖(h_loc_8668 n).map (x n).1 none‖ ≤ A / c₀ ∧ period_matrix_bound (matrix_of_coordinates ((h_loc_8668 n).map (x n).1)) ≤ T₀ := by
    intro n hAn h_le_4045
    obtain ⟨a, ha⟩ := hdom _ (hSn n)
    rw [← hc₀] at ha
    have hκ : ‖(h_loc_8668 n).map (x n).1 none‖ ≤ A / c₀ := by
      rw [le_div_iff₀ h_le_5846]
      have h1 := norm_theta_transform (h_loc_8668 n) (x n) ((h_loc_8668 n).perm.symm a)
      rw [Equiv.apply_symm_apply, ← (h_loc_8668 n).matrix_symmetry (x n)] at h1
      calc ‖(h_loc_8668 n).map (x n).1 none‖ * c₀ ≤
            ‖(h_loc_8668 n).map (x n).1 none‖ * ‖theta_value_at_level M (matrix_of_coordinates ((h_loc_8668 n).map (x n).1)) a‖ :=
            mul_le_mul_of_nonneg_left ha (norm_nonneg _)
        _ = ‖(theta_constant M ((h_loc_8668 n).perm.symm a)).1 (x n)‖ := h1.symm
        _ ≤ ‖fun a => (theta_constant M a).1 (x n)‖ := norm_le_pi_norm (fun a => (theta_constant M a).1 (x n)) _
        _ ≤ A := hAn
    refine ⟨hκ, ?_⟩
    obtain ⟨σ', hσ'⟩ : ∃ σ' : Der_100 g 2 → Der_100 g M,
        σ' = fun s => (h_loc_8668 n).perm (σ₀ ((h_loc_8668 n).prod_equiv_1.symm s)) := ⟨_, rfl⟩
    have h_loc_21198 : rank_transform_condition σ' := fun s => by
      have h1 := (h_loc_8668 n).indexed_residue_compatibility _ _ (h_ne_zero_819 ((h_loc_8668 n).prod_equiv_1.symm s))
      rw [Equiv.apply_symm_apply] at h1
      rw [hσ']
      exact h1
    have h_loc_19576 : ‖χ.1 (x n)‖ = ‖(h_loc_8668 n).map (x n).1 none‖ ^ Fintype.card (Der_100 g 2) *
        ‖theta_level_value M (matrix_of_coordinates ((h_loc_8668 n).map (x n).1)) σ'‖ := by
      rw [hχ, finset_product_apply, norm_prod, theta_level_value, norm_prod, (h_loc_8668 n).matrix_symmetry (x n), hσ']
      simp only [norm_theta_transform (h_loc_8668 n) (x n)]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      congr 1
      exact (Equiv.prod_comp (h_loc_8668 n).prod_equiv_1.symm fun s =>
        ‖theta_value_at_level M ((h_loc_8668 n).act (matrix_of_coordinates (x n).1)) ((h_loc_8668 n).perm (σ₀ s))‖).symm
    have hLK : L ≤ K * Real.exp (-c' * period_matrix_bound (matrix_of_coordinates ((h_loc_8668 n).map (x n).1))) := by
      calc L ≤ ‖χ.1 (x n)‖ := h_le_4045
        _ = _ := h_loc_19576
        _ ≤ (A / c₀) ^ Fintype.card (Der_100 g 2) *
              (OrthogonalParitySystem * Real.exp (-c' * period_matrix_bound (matrix_of_coordinates ((h_loc_8668 n).map (x n).1)))) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hκ _) (trace_bound_of_entry_bounds M first_period_eq h4 _ (hSn n) σ' h_loc_21198) (norm_nonneg _)
              (pow_nonneg (div_nonneg h_ne_zero_861 h_le_5846.le) _)
        _ = _ := by rw [hK, mul_assoc]
    have hK0 : 0 < K := by
      by_contra hK0
      replace hK0 := not_lt.1 hK0
      nlinarith [Real.exp_pos (-c' * period_matrix_bound (matrix_of_coordinates ((h_loc_8668 n).map (x n).1)))]
    have exh_100 : Real.log (L / K) ≤ -c' * period_matrix_bound (matrix_of_coordinates ((h_loc_8668 n).map (x n).1)) := by
      rw [Real.log_le_iff_le_exp (div_pos hL hK0), div_le_iff₀ hK0, mul_comm]
      exact hLK
    rw [hT₀, le_div_iff₀ hc']
    calc period_matrix_bound (matrix_of_coordinates ((h_loc_8668 n).map (x n).1)) * c' =
          -(-c' * period_matrix_bound (matrix_of_coordinates ((h_loc_8668 n).map (x n).1))) := by ring
      _ ≤ -Real.log (L / K) := neg_le_neg exh_100
  obtain ⟨y, hy⟩ : ∃ y : ℕ → polynomial_grid g → ℂ, ∀ n, y n = grid_transform M ((h_loc_8668 n).map (x n).1) :=
    ⟨_, fun _ => rfl⟩
  have h_mem_1144 : ∀ n, y n ∈ complex_coordinate_domain g := fun n => by
    rw [hy n]
    exact reduce_mem_coordinate_domain M ((h_loc_8668 n).mapsTo (x n).2)
  obtain ⟨measure_regular_on, h_loc_12389⟩ : ∃ measure_regular_on : ℝ, measure_regular_on = A / c₀ + (M : ℝ) ^ 2 + |T₀| / c := ⟨_, rfl⟩
  have h_loc_13737 : 0 ≤ A / c₀ := div_nonneg h_ne_zero_861 h_le_5846.le
  have hme_102 : 0 ≤ |T₀| / c := div_nonneg (abs_nonneg _) hc.le
  have hyb : ∀ n, ‖fun a => (theta_constant M a).1 (x n)‖ ≤ A → L ≤ ‖χ.1 (x n)‖ →
      y n ∈ Metric.closedBall 0 measure_regular_on := by
    intro n hAn h_le_4045
    obtain ⟨hκ, hT⟩ := hlo_168 n hAn h_le_4045
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by rw [h_loc_12389]; positivity)]
    intro o
    cases o with
    | none =>
      rw [hy n]
      calc ‖grid_transform M ((h_loc_8668 n).map (x n).1) none‖ = ‖(h_loc_8668 n).map (x n).1 none‖ := rfl
        _ ≤ A / c₀ := hκ
        _ ≤ measure_regular_on := by
          rw [h_loc_12389, add_assoc]
          exact le_add_of_nonneg_right (by positivity)
    | some p =>
      rw [hy n]
      calc ‖grid_transform M ((h_loc_8668 n).map (x n).1) (some p)‖ ≤
            |(grid_transform M ((h_loc_8668 n).map (x n).1) (some p)).re| +
              |(grid_transform M ((h_loc_8668 n).map (x n).1) (some p)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ (M : ℝ) ^ 2 + |T₀| / c := by
          refine add_le_add (abs_re_reduced_coordinate_le first_period_eq _ p) ?_
          rw [imaginary_part_some_eq]
          exact (abs_im_coordinate_le_period_bound hc (hSn n) p).trans
            (div_le_div_of_nonneg_right (hT.trans (le_abs_self _)) hc.le)
        _ ≤ measure_regular_on := by
          rw [h_loc_12389, add_assoc]
          exact le_add_of_nonneg_left h_loc_13737
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨key, hlo_102⟩ := Finite.exists_infinite_fiber fun n => (h_loc_8668 n).modular_permutation_data
  have hinf : {n | (h_loc_8668 n).modular_permutation_data = key}.Infinite := Set.infinite_coe_iff.1 hlo_102
  obtain ⟨φ₁, hφ₁, h_arg_9217⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.2 hinf)
  have h_loc_19963 : ∀ k, (h_loc_8668 (φ₁ k)).modular_permutation_data = (h_loc_8668 (φ₁ 0)).modular_permutation_data := fun k => (h_arg_9217 k).trans (h_arg_9217 0).symm
  have exi_115 : ∀ᶠ n in atTop, y n ∈ Metric.closedBall 0 measure_regular_on := (hθ.and h_le_4045).mono fun n hn => hyb n hn.1 hn.2
  obtain ⟨y₀, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_frequently_bounded (x := fun k => y (φ₁ k))
    Metric.isBounded_closedBall (hφ₁.tendsto_atTop.eventually exi_115).frequently
  have hyS : ∀ n, y n ∈ bounded_complex_grid_functions c := by
    intro n
    have hS := hSn n
    have has_fderiv_at_im_of_has_deriv_at : (matrix_of_coordinates (y n)).map Complex.im = (matrix_of_coordinates ((h_loc_8668 n).map (x n).1)).map Complex.im :=
      imaginary_matrix_eq_of_coordinates fun p => by rw [hy n, imaginary_part_some_eq]
    refine ⟨fun v => ?_, fun j => ?_⟩ <;> rw [has_fderiv_at_im_of_has_deriv_at]
    · exact hS.2.1 v
    · exact hS.2.2.1 j
  have hy₀ : y₀ ∈ complex_coordinate_domain g := siegel_of_mem_coordinate_region hc
    ((is_closed_coordinate_region c).mem_of_tendsto hlim (Eventually.of_forall fun k => hyS _))
  obtain ⟨x₀, hx₀, is_unit_of_matrix_base_change⟩ := (h_loc_8668 (φ₁ 0)).surjOn hy₀
  refine ⟨⟨x₀, hx₀⟩, φ₁ ∘ ψ, hφ₁.comp hψ, fun F hF => ?_⟩
  obtain ⟨F', h_arg_5095, hF'⟩ := (h_loc_8668 (φ₁ 0)).exists_bounded_period_preimage hF
  have h_loc_2597 := defined_over_top_of_bounded_period first_period_eq h_arg_5095
  have com_102 : ∀ k, F.1 (x ((φ₁ ∘ ψ) k)) = F'.1 ⟨y (φ₁ (ψ k)), h_mem_1144 _⟩ := by
    intro k
    rw [← hF', SmoothDomainSurjection.torus_action_eq_on_bounded_period first_period_eq (h_loc_19963 (ψ k)).symm h_arg_5095]
    change F'.1 ⟨(h_loc_8668 (φ₁ (ψ k))).map (x (φ₁ (ψ k))).1, (h_loc_8668 (φ₁ (ψ k))).mapsTo (x (φ₁ (ψ k))).2⟩ = _
    refine (h_loc_2597.periodic_of_coordinate_shift first_period_eq.ne' ?_ fun p => ?_).symm
    · change y (φ₁ (ψ k)) none = _
      rw [hy]
      rfl
    · change ∃ n : ℤ, y (φ₁ (ψ k)) (some p) = _
      rw [hy]
      exact exists_integer_period_shift_1 M _ p
  have h_loc_3038 : F.1 ⟨x₀, hx₀⟩ = F'.1 ⟨y₀, hy₀⟩ := by
    rw [← hF']
    change F'.1 ⟨(h_loc_8668 (φ₁ 0)).map x₀, (h_loc_8668 (φ₁ 0)).mapsTo hx₀⟩ = _
    exact congrArg F'.1 (Subtype.ext is_unit_of_matrix_base_change)
  rw [h_loc_3038]
  refine (tendsto_congr com_102).2 ?_
  exact ((holomorphic_subalgebra.continuous_of_power_perturbation_bound F').tendsto _).comp
    ((tendsto_subtype_rng (f := fun k => (⟨y (φ₁ (ψ k)), h_mem_1144 _⟩ : complex_coordinate_domain g)) (x := ⟨y₀, hy₀⟩)).2 hlim)


theorem IndependentRationalCombinations.exists_eventual_specialization_limit (h : complex_matrix_condition) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ N : IndependentRationalCombinations g M, ∃ δ₀ : MvPolynomial (polynomial_grid g) ℂ, δ₀ ≠ 0 ∧
      ∀ w₀ : polynomial_grid g → ℂ, MvPolynomial.eval w₀ δ₀ ≠ 0 → ∀ x : ℕ → complex_coordinate_domain g,
        Filter.Tendsto (fun k i => (N.gram_form_eq_quadratic_of_sum i).1 (x k)) Filter.atTop (nhds w₀) →
        ∃ (x₀ : complex_coordinate_domain g) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ F ∈ bounded_period_subalgebra g M,
          Filter.Tendsto (fun k => F.1 (x (φ k))) Filter.atTop (nhds (F.1 x₀)) := by
  obtain ⟨c, M₀, h_loc_3537⟩ := eventually_finite_size_of_matrix_condition h g
  exact ⟨M₀, fun M hM first_period_eq h4 =>
    IndependentRationalCombinations.tendsto_period_coordinates (h_loc_3537 M hM first_period_eq h4)⟩

end w_arith.AbelianHeights_1
