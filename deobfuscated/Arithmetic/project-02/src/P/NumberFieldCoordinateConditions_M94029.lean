import P.IndependentTriple_M26681
import P.FgAdjoinAndIsTranscendenceBasis_M44677
import P.ValuationLinearIndependenceCriterion_M22661

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.wit_100

open Module IntermediateFieldIndependence_2

namespace ApproximateInvariantBounds

theorem le_of_quadratic_bounds {s u c : ℝ} (h : ∀ n : ℕ, s * n ^ 2 ≤ u * n ^ 2 + c * (n + 1)) : s ≤ u := by
  by_contra hs
  have hd : 0 < s - u := sub_pos.mpr (not_le.mp hs)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * |c| / (s - u))
  rw [div_lt_iff₀ hd] at hn
  have h1 := h (n + 1)
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h2 : c * (n + 1 + 1) ≤ |c| * (2 * (n + 1)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c))
  have h3 := mul_lt_mul_of_pos_right (show 2 * |c| < (n + 1) * (s - u) by linarith) (show (0 : ℝ) < n + 1 by linarith)
  push_cast at h1
  linarith

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem mab_100 {ν : AbsoluteValueExtensionPoint L t → F → NNReal} {V : Submodule Ω F} (h0 : weighted_subspace_height ν (⊥ : Submodule Ω F) = 0)
    (hV : 0 < finrank Ω V) {η a₀ : ℝ} (hη : 0 < η) (h : subspace_norm_bound ν V a₀) : ∃ a ≤ a₀, subspace_norm_bound ν V a ∧ ¬subspace_norm_bound ν V (a - η) := by
  by_contra hc
  push Not at hc
  have all : ∀ n : ℕ, subspace_norm_bound ν V (a₀ - n * η) := fun n => by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have := hc _ (sub_le_self _ (by positivity)) ih
      convert this using 1
      push_cast
      ring
  have r : (0 : ℝ) < η * finrank Ω V := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((weighted_subspace_height ν V + a₀ * finrank Ω V) / (η * finrank Ω V))
  have := all n ⊥ bot_le
  rw [div_lt_iff₀ r] at hn
  rw [h0, finrank_bot] at this
  push_cast at this
  linarith

theorem subspace_norm_bound_mono {ν : AbsoluteValueExtensionPoint L t → F → NNReal} {V : Submodule Ω F} [FiniteDimensional Ω V] {a a' : ℝ} (h : subspace_norm_bound ν V a)
    (ha : a ≤ a') : subspace_norm_bound ν V a' := fun W hW => by
  have r : (finrank Ω W : ℝ) ≤ finrank Ω V := by exact_mod_cast Submodule.finrank_mono hW
  have := h W hW
  nlinarith

theorem subspace_norm_bound_of_height_difference {ν : AbsoluteValueExtensionPoint L t → F → NNReal} {U V : Submodule Ω F} [FiniteDimensional Ω V] {a η : ℝ} (hη : 0 ≤ η)
    (h : subspace_norm_bound ν V a) (hU : U ≤ V) (hd : weighted_subspace_height ν V - weighted_subspace_height ν U ≤ -((a - η) * (finrank Ω V - finrank Ω U))) :
    subspace_norm_bound ν U (a + η * finrank Ω V) := fun W hW => by
  have := Submodule.finiteDimensional_of_le hU
  rcases hW.eq_or_lt with rfl | hW'
  · simp
  have r : (finrank Ω W : ℝ) + 1 ≤ finrank Ω U := by exact_mod_cast Submodule.finrank_lt_finrank_of_lt hW'
  have h1 := h W (hW.trans hU)
  have h2 : 0 ≤ η * finrank Ω U := by positivity
  have h3 := mul_le_mul_of_nonneg_left r (show 0 ≤ η * finrank Ω V by positivity)
  linarith

variable (C : witt_homogeneous_certificate L F t)

structure BlockMatrixModel : Prop where
  cl : Bou_101
  two : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F
  dl : ValuedSubspaceLaws L t F F F
  ad : ∀ n ≥ (1 : ℤ), is_bounded_subspace (C.ν n) (galois_double_theta_translate Ω (n • C.X.K))
  bot : ∀ n ≥ (1 : ℤ), weighted_subspace_height (C.ν n) (⊥ : Submodule Ω F) = 0
  mul : ∀ b, ∀ n ≥ (0 : ℤ), ∀ q ∈ galois_double_theta_translate Ω C.X.K, ∀ q' ∈ galois_double_theta_translate Ω (n • C.X.K),
    C.ν (n + 1) b (q * q') ≤ C.ν 1 b q * C.ν n b q'
  deg : ∀ n ≥ (1 : ℤ), weighted_subspace_height (C.ν n) (galois_double_theta_translate Ω (n • C.X.K)) = C.la + n * (n - 1) / 2 * C.mem_level_three_of_related

structure Num_100 (m : ℤ) (B : CartierDivisor Ω F) (c : ℝ) : Prop where
  one : 1 ≤ m
  le : B ≤ m • C.X.K
  deg : 6 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) - 6 ≤ B.finrank_adjoin_le_card_of_galois_labels
  valued_matrix_criterion_1 : subspace_norm_bound (C.ν m) (galois_double_theta_translate Ω B) c

def divisor_degree_bound (D : CartierDivisor Ω F) (a : ℝ) : Prop := ∀ m B c, Num_100 C m B c → Num_100 C (m + 1) (B + D) (c + a)

def ContainsSpecialLinear_1 (D : CartierDivisor Ω F) (s : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, s * n ^ 2 ≤ 2 * weighted_subspace_height (C.ν (3 + n)) (galois_double_theta_translate Ω ((3 : ℤ) • C.X.K + (n : ℤ) • D)) + c * (n + 1)

variable {C}

theorem ContainsSpecialLinear_1.mono {D : CartierDivisor Ω F} {s s' : ℝ} (h : ContainsSpecialLinear_1 C D s) (hs : s' ≤ s) : ContainsSpecialLinear_1 C D s' :=
  h.imp fun _ hc n => (mul_le_mul_of_nonneg_right hs (by positivity)).trans (hc n)

theorem divisor_degree_bound.iterated_finite_family_bound {D B : CartierDivisor Ω F} {a c : ℝ} {m : ℤ} (h : divisor_degree_bound C D a) (hB : Num_100 C m B c) (n : ℕ) :
    Num_100 C (m + n) (B + (n : ℤ) • D) (c + n * a) := by
  induction n with
  | zero => simpa using hB
  | succ n ih =>
    convert h _ _ _ ih using 1
    · push_cast
      ring
    · push_cast
      module
    · push_cast
      ring

variable [IsCurveFunctionField Ω F] (h : BlockMatrixModel C)
include h

theorem BlockMatrixModel.product_condition_convolution {V : Submodule Ω F} {D : CartierDivisor Ω F} {a : ℝ} (hV : V ≠ ⊥) (hF : IndependentTriple V D) (hD : D ≤ C.X.K)
    (hN : subspace_norm_bound (C.ν 1) V a) : divisor_degree_bound C D a := fun m B c hB => by
  have d0 := degree_nonneg_of_effective h.cl (ne_bot_of_le_ne_bot hV hF.1)
  have d1 := adjoint_bound_mono hD
  have d2 := hB.deg
  have d3 := h.two
  have m1 := hB.one
  rw [h.cl.algebraic_extension_condition_2] at d1
  have le : B + D ≤ (m + 1) • C.X.K := by
    rw [add_smul, one_smul]
    exact add_le_add hB.le hD
  refine ⟨by omega, le, by rw [CartierDivisor.support_partial_degree_add]; omega, ?_⟩
  have e : Submodule.map₂ (LinearMap.mul Ω F) V (galois_double_theta_translate Ω B) = galois_double_theta_translate Ω (B + D) := by
    rw [← Submodule.mul_eq_map₂, hF.mul h.cl C.X (by omega), add_comm]
  have hK := hF.1.trans (theta_translate_mono h.cl.algebraic_extension_condition_1 hD)
  have hm := theta_translate_mono h.cl.algebraic_extension_condition_1 hB.le
  rw [← e, add_comm c]
  exact h.dl.tensor _ _ _ _ _ _ _ _ (h.dl.sub _ _ _ (h.ad 1 le_rfl) (by rwa [one_smul])) (h.dl.sub _ _ _ (h.ad m m1) hm)
    (h.dl.sub _ _ _ (h.ad (m + 1) (by omega)) (e ▸ theta_translate_mono h.cl.algebraic_extension_condition_1 le))
    (fun b v wed_100 v' hv' => h.mul b m (by omega) v (hK wed_100) v' (hm hv')) hN hB.valued_matrix_criterion_1

theorem BlockMatrixModel.prime_power_modulus_comparison : ∃ c, Num_100 C 3 ((3 : ℤ) • C.X.K) c :=
  (h.dl.bounded _ _ (h.ad 3 (by norm_num))).imp fun _ hc =>
    ⟨by norm_num, le_rfl, by rw [CartierDivisor.integral_relation_over_fraction_field, h.cl.algebraic_extension_condition_2]; omega, hc⟩

theorem BlockMatrixModel.finrank_add_one_of_cyclic_ker {B : CartierDivisor Ω F} (hB : 6 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) - 6 ≤ B.finrank_adjoin_le_card_of_galois_labels) :
    (finrank Ω (galois_double_theta_translate Ω B) : ℝ) = B.finrank_adjoin_le_card_of_galois_labels + 1 - prime_matrix_condition_of_siegel_geometry Ω F := by
  have := h.two
  exact_mod_cast h.cl.field_algebra_condition_16 Ω F B (by omega)

theorem BlockMatrixModel.exists_valuation_adapted_coordinates {D : CartierDivisor Ω F} {a : ℝ} (hD : divisor_degree_bound C D a) : ContainsSpecialLinear_1 C D (-(2 * D.finrank_adjoin_le_card_of_galois_labels * a)) := by
  obtain ⟨c, hc⟩ := h.prime_power_modulus_comparison
  refine ⟨2 * (|c * D.finrank_adjoin_le_card_of_galois_labels + a * (5 * prime_matrix_condition_of_siegel_geometry Ω F - 5)| + |c * (5 * prime_matrix_condition_of_siegel_geometry Ω F - 5)|), fun n => ?_⟩
  have g := hD.iterated_finite_family_bound hc n
  have k := g.valued_matrix_criterion_1 ⊥ bot_le
  rw [h.bot _ g.one, finrank_bot, h.finrank_add_one_of_cyclic_ker g.deg, CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, CartierDivisor.integral_relation_over_fraction_field, h.cl.algebraic_extension_condition_2] at k
  push_cast at k
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (c * D.finrank_adjoin_le_card_of_galois_labels + a * (5 * prime_matrix_condition_of_siegel_geometry Ω F - 5))) n0,
    le_abs_self (c * (5 * prime_matrix_condition_of_siegel_geometry Ω F - 5)), abs_nonneg (c * D.finrank_adjoin_le_card_of_galois_labels + a * (5 * prime_matrix_condition_of_siegel_geometry Ω F - 5)),
    mul_nonneg (abs_nonneg (c * (5 * prime_matrix_condition_of_siegel_geometry Ω F - 5))) n0]

theorem BlockMatrixModel.con_101 {D D' : CartierDivisor Ω F} {a a' s : ℝ} (hD : divisor_degree_bound C D a) (hD' : divisor_degree_bound C D' a') (le : D ≤ D')
    (hs : ContainsSpecialLinear_1 C D s) : ContainsSpecialLinear_1 C D' (s - (D'.finrank_adjoin_le_card_of_galois_labels - D.finrank_adjoin_le_card_of_galois_labels) * (a + a')) := by
  obtain ⟨c, hc⟩ := h.prime_power_modulus_comparison
  obtain ⟨c', hs⟩ := hs
  have key : ∀ (j i n : ℕ), n = i + j → weighted_subspace_height (C.ν (3 + n)) (galois_double_theta_translate Ω ((3 : ℤ) • C.X.K + (n : ℤ) • D)) -
      (D'.finrank_adjoin_le_card_of_galois_labels - D.finrank_adjoin_le_card_of_galois_labels) * (c * j + a * (i * j + j * (j - 1) / 2) + a' * (j * (j + 1) / 2)) ≤
      weighted_subspace_height (C.ν (3 + n)) (galois_double_theta_translate Ω ((3 : ℤ) • C.X.K + (i : ℤ) • D + (j : ℤ) • D')) := fun j => by
    induction j with
    | zero =>
      rintro i n rfl
      simp
    | succ j ih =>
      intro i n hn
      have k := ih (i + 1) n (by omega)
      have g := hD'.iterated_finite_family_bound (hD.iterated_finite_family_bound hc i) (j + 1)
      have g' := hD'.iterated_finite_family_bound (hD.iterated_finite_family_bound hc (i + 1)) j
      have k' := g.valued_matrix_criterion_1 _ (theta_translate_mono h.cl.algebraic_extension_condition_1 (D := (3 : ℤ) • C.X.K + ((i + 1 : ℕ) : ℤ) • D + (j : ℤ) • D') (by
        rw [← sub_nonneg]
        convert sub_nonneg.mpr le using 1
        push_cast
        module))
      rw [h.finrank_add_one_of_cyclic_ker g.deg, h.finrank_add_one_of_cyclic_ker g'.deg, show (3 : ℤ) + i + (j + 1 : ℕ) = 3 + n by omega] at k'
      simp only [CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field] at k'
      generalize weighted_subspace_height (C.ν (3 + n)) (galois_double_theta_translate Ω ((3 : ℤ) • C.X.K + ((i + 1 : ℕ) : ℤ) • D + (j : ℤ) • D')) = x at k k'
      generalize weighted_subspace_height (C.ν (3 + n)) (galois_double_theta_translate Ω ((3 : ℤ) • C.X.K + (i : ℤ) • D + ((j + 1 : ℕ) : ℤ) • D')) = y at k' ⊢
      push_cast at k k' ⊢
      linarith
  refine ⟨c' + |(D'.finrank_adjoin_le_card_of_galois_labels - D.finrank_adjoin_le_card_of_galois_labels) * (2 * c - a + a')|, fun n => ?_⟩
  have k := key n 0 n (by omega)
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [Nat.cast_zero, zero_smul, add_zero] at k
  linarith [hs n, mul_le_mul_of_nonneg_right (le_abs_self ((D'.finrank_adjoin_le_card_of_galois_labels - D.finrank_adjoin_le_card_of_galois_labels) * (2 * c - a + a'))) n0,
    abs_nonneg ((D'.finrank_adjoin_le_card_of_galois_labels - D.finrank_adjoin_le_card_of_galois_labels) * (2 * c - a + a'))]

omit [IsCurveFunctionField Ω F] in
theorem BlockMatrixModel.top {s : ℝ} (hs : ContainsSpecialLinear_1 C C.X.K s) : s ≤ C.mem_level_three_of_related := by
  obtain ⟨c, hs⟩ := hs
  refine le_of_quadratic_bounds (c := c + |5 * C.mem_level_three_of_related| + |2 * C.la + 6 * C.mem_level_three_of_related|) fun n => ?_
  have k := hs n
  rw [← add_smul, h.deg _ (by omega)] at k
  push_cast at k
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (5 * C.mem_level_three_of_related)) n0, le_abs_self (2 * C.la + 6 * C.mem_level_three_of_related),
    abs_nonneg (5 * C.mem_level_three_of_related), mul_nonneg (abs_nonneg (2 * C.la + 6 * C.mem_level_three_of_related)) n0]

theorem BlockMatrixModel.value_direct_sum_ge_log_card (r : ℕ) : ∀ (V : Submodule Ω F) (D : CartierDivisor Ω F), finrank Ω V = r → V ≠ ⊥ → IndependentTriple V D → D ≤ C.X.K →
    ∀ η > (0 : ℝ), ∀ a₀, subspace_norm_bound (C.ν 1) V a₀ → ∃ a ≤ a₀ + η, subspace_norm_bound (C.ν 1) V a ∧ ∃ D₁ ≤ D, ∃ a₁ ≤ a, 0 ≤ D₁.finrank_adjoin_le_card_of_galois_labels ∧
      divisor_degree_bound C D₁ a₁ ∧ ContainsSpecialLinear_1 C D (-(2 * D.finrank_adjoin_le_card_of_galois_labels * a) + 4 * (weighted_subspace_height (C.ν 1) V + r * a) - 2 * (a - a₁) - η) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro V D hr hV hF hD η hη a₀ h₀
  have := h.cl.field_algebra_condition_18 Ω F D
  have := Submodule.finiteDimensional_of_le hF.1
  have tendsto_inv_pow_at_top_zero : (0 : ℝ) ≤ r := r.cast_nonneg
  obtain ⟨e, e0, he⟩ : ∃ e > (0 : ℝ), η = e * (4 * r * (r + 2) + r + 1) :=
    ⟨η / (4 * r * (r + 2) + r + 1), by positivity, by field_simp⟩
  have e1 : 0 ≤ e * r := by positivity
  have e2 : 0 ≤ e * r ^ 2 := by positivity
  obtain ⟨a, a0, a1, a2⟩ := mab_100 (h.bot 1 le_rfl)
    (Nat.pos_of_ne_zero fun e => hV (Submodule.finrank_eq_zero.mp e)) e0 h₀
  unfold subspace_norm_bound at a2
  push Not at a2
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence⟩ := a2
  by_cases hU : U = ⊥
  · have m := h.product_condition_convolution hV hF hD a1
    refine ⟨a, by linarith, a1, D, le_rfl, a, le_rfl, degree_nonneg_of_effective h.cl (ne_bot_of_le_ne_bot hV hF.1), m,
      (h.exists_valuation_adapted_coordinates m).mono ?_⟩
    rw [hU, h.bot 1 le_rfl, finrank_bot, hr] at mem_subfield_of_algebraic_sequence
    push_cast at mem_subfield_of_algebraic_sequence
    linarith
  have lt : finrank Ω U < r :=
    hr ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne u1 (by rintro rfl; simp at mem_subfield_of_algebraic_sequence))
  obtain ⟨E, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := exists_independent_triple_le h.cl hU (u1.trans hF.1)
  obtain ⟨b, exi_122, evr_100, D₁, d1, a₁, d2, d3, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc⟩ :=
    ih _ lt U E rfl hU finite_prime_condition_of_max_valuation_diff (spe_100.trans hD) e e0 _ (subspace_norm_bound_of_height_difference e0.le a1 u1 mem_subfield_of_algebraic_sequence.le)
  rw [hr] at exi_122 mem_subfield_of_algebraic_sequence
  have n := subspace_norm_bound_mono a1 (show a ≤ a + e * r + e by linarith)
  refine ⟨a + e * r + e, by linarith, n, D₁, d1.trans spe_100, a₁, d2.trans exi_122, d3, analytic_complexity_bound,
    (h.con_101 (h.product_condition_convolution hU finite_prime_condition_of_max_valuation_diff (spe_100.trans hD) evr_100) (h.product_condition_convolution hV hF hD n) spe_100 valuation_bound_of_zero_free_polydisc).mono ?_⟩
  have c1 := clifford_inequality h.cl C.X hV hF.1 hD
  have c2 := clifford_inequality h.cl C.X hU finite_prime_condition_of_max_valuation_diff.1 (spe_100.trans hD)
  have curve_point_vanishing_of_fiber_hypotheses : (4 * finrank Ω U - 2 : ℝ) ≤ D.finrank_adjoin_le_card_of_galois_labels + E.finrank_adjoin_le_card_of_galois_labels := by
    have : 4 * (finrank Ω U : ℤ) - 2 ≤ D.finrank_adjoin_le_card_of_galois_labels + E.finrank_adjoin_le_card_of_galois_labels := by omega
    exact_mod_cast this
  have integer_ring_criterion_of_saturation := mul_le_mul_of_nonneg_right curve_point_vanishing_of_fiber_hypotheses (sub_nonneg.mpr exi_122)
  have curve_point_bound_of_auxiliary_bounds : 0 ≤ e * (r + 2) * finrank Ω U := by positivity
  linarith

theorem BlockMatrixModel.finsum_over_fiber_eq_base_add_ite : 4 * (prime_matrix_condition_of_siegel_geometry Ω F - 1) * C.la ≤ prime_matrix_condition_of_siegel_geometry Ω F * C.mem_level_three_of_related := by
  have g2 : (2 : ℝ) ≤ prime_matrix_condition_of_siegel_geometry Ω F := by exact_mod_cast h.two
  have hr := finrank_canonical_eq_genus h.cl C.X
  have hV : galois_double_theta_translate Ω C.X.K ≠ ⊥ := (section_space_ne_bot_iff_finrank_pos h.cl).mpr (by have := h.two; omega)
  obtain ⟨D, hD, hF⟩ := exists_independent_triple_le h.cl hV le_rfl
  obtain rfl : C.X.K = D := by
    by_contra hn
    obtain ⟨P, hP⟩ := not_forall.mp fun hp => hn (le_antisymm (Finsupp.le_def.mpr hp) hD)
    have c1 := clifford_inequality h.cl C.X hV hF.1 hD
    have c2 := adjoint_bound_mono (A := D) (B := C.X.K - Finsupp.single P 1) (Finsupp.le_def.mpr fun Q => by
      classical
      have := Finsupp.le_def.mp hD Q
      rw [Finsupp.sub_apply, Finsupp.single_apply]
      split_ifs with e
      · subst e
        omega
      · omega)
    rw [degree_sub_point, h.cl.algebraic_extension_condition_2] at c2
    omega
  have ad := h.ad 1 le_rfl
  have dg := h.deg 1 le_rfl
  rw [one_smul] at ad dg
  obtain ⟨a₀, h₀⟩ := h.dl.bounded _ _ ad
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨e, e0, he⟩ : ∃ e > (0 : ℝ), η = e * (prime_matrix_condition_of_siegel_geometry Ω F - 1) :=
    ⟨η / (prime_matrix_condition_of_siegel_geometry Ω F - 1), div_pos hη (by linarith), by rw [div_mul_cancel₀ _ (by linarith)]⟩
  obtain ⟨a, -, a1, D₁, d1, a₁, d2, d3, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc⟩ := h.value_direct_sum_ge_log_card _ _ _ hr hV hF le_rfl e e0 a₀ h₀
  have shifted_commutator_sandwich_eq_zero := h.top valuation_bound_of_zero_free_polydisc
  have mul_106 := h.top (h.con_101 analytic_complexity_bound (h.product_condition_convolution hV hF le_rfl a1) d1 (h.exists_valuation_adapted_coordinates analytic_complexity_bound))
  rw [h.cl.algebraic_extension_condition_2] at shifted_commutator_sandwich_eq_zero mul_106
  rw [dg] at shifted_commutator_sandwich_eq_zero
  push_cast at shifted_commutator_sandwich_eq_zero mul_106
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := mul_le_mul_of_nonneg_left shifted_commutator_sandwich_eq_zero (show (0 : ℝ) ≤ prime_matrix_condition_of_siegel_geometry Ω F - 1 by linarith)
  have scaled_product_le_scaled_sq := mul_nonneg (show (0 : ℝ) ≤ D₁.finrank_adjoin_le_card_of_galois_labels by exact_mod_cast d3) (sub_nonneg.mpr d2)
  linarith

end ApproximateInvariantBounds

theorem number_field_bound_of_normal_level (exists_map_of_projective_relations : NormalLevelSubgroup) (hN : finite_support_field_condition) : witt_minpoly_parameter_inequality := by
  intro L Ω F _ _ _ _ _ _ t hB hg C
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := hN L Ω F t hB hg C
  have R : ∀ n : ℤ, C.X.R n 0 = galois_double_theta_translate Ω (n • C.X.K) := fun n => by rw [Frame.R, add_zero]
  have ad : ∀ n ≥ (1 : ℤ), is_bounded_subspace (C.ν n) (galois_double_theta_translate Ω (n • C.X.K)) := fun n hn => by
    rw [← R]
    rcases hn.eq_or_lt with rfl | hn
    exacts [n1, (exists_map_of_projective_relations.reindex_witness_function L Ω F t hB hg C n hn).1]
  refine ApproximateInvariantBounds.BlockMatrixModel.finsum_over_fiber_eq_base_add_ite ⟨exists_map_of_projective_relations.has_100, hg, exists_map_of_projective_relations.valuation_group_data.degree L Ω t hB F F F, ad,
    fun n hn => (exists_map_of_projective_relations.height_subgroup_condition L Ω t hB F _ _ 0 (ad n hn)).1, fun b n hn q hq q' hq' => ?_, fun n hn => ?_⟩
  · rw [add_comm]
    exact ((SubmoduleSystem.valuation_linear_independence_criterion ⟨exists_map_of_projective_relations.has_100, exists_map_of_projective_relations.valuation_group_data, exists_map_of_projective_relations.pow_dvd_of_mem_sup_span⟩ exists_map_of_projective_relations.loc exists_map_of_projective_relations.nodal exists_map_of_projective_relations.form.frame_valuation L Ω F t hB hg C b 1
      zero_le_one).2 n hn q (by rwa [R, one_smul]) q' (by rwa [R])).2
  · rw [← R, polynomial_bound_by_sixth_power n hn, power_growth_estimate_of_le_pow, witt_homogeneous_certificate.mem_level_three_of_related]
    ring

end w_arith.ValuedFieldExtensions_5.wit_100
