module
public import P.DistLeOfApproximatesLinear_M35967
public import P.NormThetaTermAtZero_M62836
public import P.TorusApproximationOfLinearMaps_M92482

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

def finite_size_condition (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  0 < c ∧ 0 < M ∧ 4 ∣ M ∧ (∀ g' ≤ g, complex_matrix_bound_2 g' M c) ∧ uniform_parameter_and_period_bounds g c M ∧ uniform_parameter_and_period_bounds g c (M / 2)

theorem finite_size_condition.pos_of_finite_size {g M : ℕ} {c : ℝ} (h : finite_size_condition g c M) : 0 < c := h.1

theorem finite_size_condition.localized_indicator_weight_sub_eq {g M : ℕ} {c : ℝ} (h : finite_size_condition g c M) : 0 < M := h.2.1

theorem finite_size_condition.four_divides_size {g M : ℕ} {c : ℝ} (h : finite_size_condition g c M) : 4 ∣ M := h.2.2.1

theorem finite_size_condition.matrix_size_of_le {g M : ℕ} {c : ℝ} (h : finite_size_condition g c M) {g' : ℕ} (hg : g' ≤ g) :
    complex_matrix_bound_2 g' M c := h.2.2.2.1 g' hg

theorem finite_size_condition.matrix_bound_of_finite_size {g M : ℕ} {c : ℝ} (h : finite_size_condition g c M) : uniform_parameter_and_period_bounds g c M := h.2.2.2.2.1

theorem finite_size_condition.half_size_condition {g M : ℕ} {c : ℝ} (h : finite_size_condition g c M) : uniform_parameter_and_period_bounds g c (M / 2) :=
  h.2.2.2.2.2

theorem complex_matrix_bound_2.dist_le_of_approximates_linear {g M : ℕ} {c c' : ℝ} (h : complex_matrix_bound_2 g M c) (hc : c' ≤ c) : complex_matrix_bound_2 g M c' :=
  fun τ hτ => (h τ hτ).imp fun _ hΓ => period_matrix_bound_1.dist_le_of_approximates_linear hc hΓ

theorem finite_size_condition.mono {g g' M : ℕ} {c : ℝ} (h : finite_size_condition g c M) (hg : g' ≤ g) : finite_size_condition g' c M := by
  obtain ⟨hc, hM, h4, hr, ha, polynomial_differentiation⟩ := h
  exact ⟨hc, hM, h4, fun g'' h_loc_24954 => hr g'' (h_loc_24954.trans hg), ha.mono hg le_rfl, polynomial_differentiation.mono hg le_rfl⟩

theorem matrix_bound_of_threshold_le {g D M : ℕ} (hD : 0 < D) (hM : matrix_degree_bound g D ≤ M) : uniform_parameter_and_period_bounds g (1 / D) M := by
  intro g' hg'
  have ten_101 : 3 ^ (g' + 16 * g' * D ^ 2) ≤ 3 ^ (g + 16 * g * D ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (by gcongr)
  have hle : matrix_degree_bound g' D ≤ M := le_trans (by unfold matrix_degree_bound; gcongr; exact matrix_size_bound_mono hg') hM
  have he : 0 < matrix_size_bound_5 g' := lt_of_lt_of_le (by norm_num) (two_le_matrix_size_bound g')
  refine ⟨matrix_estimate_of_degree_bound (g := g') hD he hle, matrix_bound_of_explicit_estimate (g := g') hD (le_trans ?_ hle)⟩
  unfold matrix_degree_bound
  have h1 : 4 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 2 ≤ 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 := by
    gcongr <;> norm_num
  have h2 : 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 ≤ 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 * matrix_size_bound_5 g' :=
    Nat.le_mul_of_pos_right _ he
  omega

theorem eventually_matrix_finset_condition (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → uniform_parameter_and_period_bounds g c M := by
  have hD : 0 < ⌈1 / c⌉₊ + 1 := Nat.succ_pos _
  have hlt : 1 / c < ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  have h_loc_1476 : 1 / ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) ≤ c := ((one_div_lt hc (by positivity)).mp hlt).le
  exact ⟨matrix_degree_bound g (⌈1 / c⌉₊ + 1), fun M hM => (matrix_bound_of_threshold_le hD hM).mono le_rfl h_loc_1476⟩

theorem eventually_finite_size_of_matrix_condition (h : complex_matrix_condition) (g : ℕ) :
    ∃ (c : ℝ) (M₀ : ℕ), ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → finite_size_condition g c M := by
  choose c hc h_loc_10644 using h
  have eva_108 : (Finset.range (g + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos g)⟩
  have hpos : 0 < (Finset.range (g + 1)).inf' eva_108 c :=
    (Finset.lt_inf'_iff eva_108).mpr fun b _ => hc b
  have hle : ∀ g' ≤ g, (Finset.range (g + 1)).inf' eva_108 c ≤ c g' := fun g' hg' =>
    Finset.inf'_le c (Finset.mem_range.mpr (Nat.lt_succ_of_le hg'))
  obtain ⟨M₀, h_loc_3537⟩ := eventually_matrix_finset_condition g hpos
  exact ⟨_, 2 * M₀, fun M hM first_period_eq h4 =>
    ⟨hpos, first_period_eq, h4, fun g' hg' => (h_loc_10644 g' M first_period_eq h4).dist_le_of_approximates_linear (hle g' hg'), h_loc_3537 M (by omega),
      h_loc_3537 (M / 2) (by omega)⟩⟩

end w_arith.AbelianHeights_1
