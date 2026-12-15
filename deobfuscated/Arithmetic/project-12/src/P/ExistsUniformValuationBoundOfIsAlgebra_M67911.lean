import P.CoordinatePowMemOfHomogeneousSystem_M91299
import P.BaseCondition_M31026

noncomputable section
namespace w_arith.distance_configuration_condition.DiscreteValuation
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1 Equiv

macro "mon" : tactic => `(tactic| (apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; module))

theorem exists_uniform_valuation_bound_of_is_algebraic {a b : Γ} (h : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n := pow_le_pow_left₀ zero_le' h n

theorem drop {a b c : Γ} (e : c = a * b) (h : b ≤ 1) : c ≤ a := e ▸ mul_le_of_le_one_right' h

theorem le_of_seventh_pow_le_1 {a b : Γ} (h : a ^ 7 ≤ b ^ 7) : a ≤ b := (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 h

theorem presentation_support_restriction {a b c : Γ} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b := le_of_mul_le_mul_right h (zero_lt_iff.2 hc)

theorem low {a t τ Θ μ : Γ} (ha : a ≤ 1) (hτ : τ ≤ 1) (h1 : Θ ≤ 1) (h2 : Θ ≤ μ)
    (h : a * t ^ 7 ≤ max (τ ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7)) {n : ℕ} (hn : n ≤ 7) : a * t ^ n ≤ 1 := by
  rcases le_total t 1 with z | z
  · exact mul_le_one' ha (pow_le_one₀ zero_le' z)
  refine (mul_le_mul' le_rfl (pow_le_pow_right₀ z hn)).trans (h.trans (max_le (div_le_one_of_le₀ ?_ zero_le')
    (pow_le_one₀ zero_le' h1)))
  exact (drop (mul_comm _ _) (pow_le_one₀ zero_le' hτ)).trans ((drop (pow_succ Θ 3) h1).trans (exists_uniform_valuation_bound_of_is_algebraic h2 3))

theorem pow_ratio_bounds_of_mul_eq {τ Θ μ L y l : Γ} (h0 : Θ ≠ 0) (h1 : Θ ≤ 1) (h2 : Θ ≤ μ) (hl : l ≤ L)
    (h : μ ^ 2 * y ^ 7 ≤ τ ^ 7 * Θ ^ 4 * L ^ 7) : μ ^ 2 * (τ * l * y ^ 2) ^ 4 ≤ τ ^ 12 * Θ ^ 2 * L ^ 12 := by
  have q : Θ ^ 2 ≤ 1 := pow_le_one₀ zero_le' h1
  have hy : y ≤ τ * L := le_of_seventh_pow_le_1 (presentation_support_restriction (pow_ne_zero 2 h0) (((mul_le_mul' le_rfl (exists_uniform_valuation_bound_of_is_algebraic h2 2)).trans_eq
    (mul_comm _ _)).trans (h.trans (drop (by mon) q))))
  calc μ ^ 2 * (τ * l * y ^ 2) ^ 4 = τ ^ 4 * l ^ 4 * (μ ^ 2 * y ^ 7) * y := by mon
    _ ≤ τ ^ 4 * L ^ 4 * (τ ^ 7 * Θ ^ 4 * L ^ 7) * (τ * L) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (exists_uniform_valuation_bound_of_is_algebraic hl 4)) h) hy
    _ ≤ _ := drop (by mon) q

theorem prod_ratio_le_of_pointwise_le {a τ Θ L k z : Γ} (hk : k ≤ L) (h : a * z ^ 4 ≤ L ^ 4) :
    a * Θ ^ 2 * (τ * L * k * z) ^ 4 ≤ τ ^ 4 * Θ ^ 2 * L ^ 12 :=
  calc a * Θ ^ 2 * (τ * L * k * z) ^ 4 = τ ^ 4 * Θ ^ 2 * L ^ 4 * k ^ 4 * (a * z ^ 4) := by mon
    _ ≤ τ ^ 4 * Θ ^ 2 * L ^ 4 * L ^ 4 * L ^ 4 := mul_le_mul' (mul_le_mul' le_rfl (exists_uniform_valuation_bound_of_is_algebraic hk 4)) h
    _ = _ := by mon

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
  (b : Fin 4 → F) (κ : F)
def def_101 : F := exists_integral_adjoint_separator D (b 0 / b 1)
def hypersurface_coefficient_family (c : F) : F :=
  lam D b ^ 2 * def_101 D b + (lam D b * D (def_101 D b) - def_101 D b * D (lam D b)) + c * lam D b * def_101 D b ^ 2
def wt : F := b 0 / b 1 * ((b 1 / b 3) ^ 2 / (b 2 / b 3) ^ 3)
def eval_append_rename_right : F := 6 / 7 * lam D b * (def_101 D b + κ) ^ 2
def bilinear_indexed_matrix : F := wt b * hypersurface_coefficient_family D b 1 ^ 4
def ZeroFreePolydisc : F := wt b * (hypersurface_coefficient_family D b 1 - eval_append_rename_right D b κ) ^ 4
def first_variable_not_mem_ideal : F := lam D b * def_101 D b ^ 2 / 56
def homogeneous_triple_comparison : F := b 0 / b 3 * (b 1 / b 3) / (b 2 / b 3) * (def_101 D b + κ) ^ 7
def tendsto_coeff_sum_smul : List F :=
  [κ, lam D b, (def_101 D b + κ) ^ 7, homogeneous_triple_comparison D b κ, ZeroFreePolydisc D b κ, first_variable_not_mem_ideal D b / (hypersurface_coefficient_family D b 1 - eval_append_rename_right D b κ - first_variable_not_mem_ideal D b)]
def reindex_sigma_of_admissible (m : Fin 4) : Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 2, 3], ![2, 3, 0, 1], ![3, 2, 0, 1]] m
def exi_103 (m : Fin 4) : Fin 4 → F := fun j => b (reindex_sigma_of_admissible m j)
def exists_combined_theta_data (m : Fin 4) : F := ![κ, -κ, -κ, κ] m
def det_eq_vandermonde_sum (x y z : F) : F := x * (D y * D (D z) - D z * D (D y)) - y * (D x * D (D z) - D z * D (D x)) +
  z * (D x * D (D y) - D y * D (D x))
def PeriodGrowthBounds : Prop := w (b 0) < w (b 3) ∧ w (b 1) < w (b 3)
structure PolynomialExpressionBound (N : Γ) : Prop where
  le : ∀ i, w (b i) ≤ N
  t0 : w (b 0) = N ↔ w (b 1) = N
  t2 : w (b 2) = N ↔ w (b 3) = N
  ex : w (b 1) = N ∨ w (b 3) = N

theorem reindex_surjective : ∀ m i, ∃ j, reindex_sigma_of_admissible m j = i := by decide

theorem valuation_scaled_add_pow_le (a x y : F) (n : ℕ) : w (a * (x + y) ^ n) ≤ max (w (a * x ^ n)) (w (a * y ^ n)) := by
  simp only [map_mul, map_pow]
  exact (le_max_iff.1 (w.map_add x y)).elim (fun h => le_max_of_le_left (mul_le_mul' le_rfl (exists_uniform_valuation_bound_of_is_algebraic h n)))
    fun h => le_max_of_le_right (mul_le_mul' le_rfl (exists_uniform_valuation_bound_of_is_algebraic h n))

variable {D w b κ}
theorem integral_adjoint_separator_div_2 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  rw [exists_integral_adjoint_separator, exists_integral_adjoint_separator, exists_integral_adjoint_separator, D.leibniz_div]; simp only [smul_eq_mul]; field_simp

theorem prime_quotient_substitution_relations {x : F} (hx : x ≠ 0) : D (exists_integral_adjoint_separator D x) = D (D x) / x - exists_integral_adjoint_separator D x ^ 2 := by
  rw [exists_integral_adjoint_separator, D.leibniz_div]; simp only [smul_eq_mul]; field_simp

theorem aeval_preserves_congruence (hb : ∀ i, b i ≠ 0) (h : ∃ i j, D (b i / b j) ≠ 0) :
    D (b 2 / b 0) ≠ 0 ∨ D (b 3 / b 0) ≠ 0 ∨ D (b 3 / b 1) ≠ 0 := by
  by_contra z
  simp only [not_or, not_not] at z
  have e : ∀ i j, D (b i / b j) = 0 ↔ exists_integral_adjoint_separator D (b i) = exists_integral_adjoint_separator D (b j) := fun i j => by
    rw [← sub_eq_zero (a := exists_integral_adjoint_separator D (b i)), ← integral_adjoint_separator_div_2 (hb i) (hb j), exists_integral_adjoint_separator, div_eq_zero_iff,
      or_iff_left (div_ne_zero (hb i) (hb j))]
  obtain ⟨i, j, h⟩ := h
  rw [e, e, e] at z
  have a : ∀ i, exists_integral_adjoint_separator D (b i) = exists_integral_adjoint_separator D (b 0) := fun i => by
    fin_cases i
    exacts [rfl, z.2.2.symm.trans z.2.1, z.1, z.2.1]
  exact h ((e i j).2 ((a i).trans (a j).symm))

theorem valuation_lam_weight_identity (hb : ∀ i, b i ≠ 0) (analytic_at_of_local_condition : lam D b ≠ 0) : four_tuple_coordinates D w b * w (lam D b) ^ 12 =
    w (wt b * hypersurface_coefficient_family D b (if w (b 0) < w (b 1) then 1 / 7 else 1) ^ 4) := by
  have e : ∀ c, local_parameter D b c = hypersurface_coefficient_family D b c / lam D b ^ 3 := fun c => by
    rw [local_parameter, is_term_binary_apply, D.leibniz_div, hypersurface_coefficient_family, def_101]; simp only [smul_eq_mul]; field_simp
  have := hb 1
  have := hb 2
  have := hb 3
  rw [four_tuple_coordinates, e, ← map_pow, ← map_mul, wt]
  congr 1; field_simp

theorem invariant_eq_det_pow_div (hb : ∀ i, b i ≠ 0) : bilinear_indexed_matrix D b = det_eq_vandermonde_sum D (b 0) (b 1) (b 3) ^ 4 / (b 0 * b 1 * (b 2 * b 3)) ^ 3 := by
  have := hb 0
  have := hb 1
  have := hb 2
  have := hb 3
  have e : det_eq_vandermonde_sum D (b 0) (b 1) (b 3) = -(b 0 * b 1 * b 3 * hypersurface_coefficient_family D b 1) := by
    rw [hypersurface_coefficient_family, lam, def_101, integral_adjoint_separator_div_2 (hb 0) (hb 1), integral_adjoint_separator_div_2 (hb 1) (hb 3), map_sub, map_sub, prime_quotient_substitution_relations (hb 0), prime_quotient_substitution_relations (hb 1), prime_quotient_substitution_relations (hb 3), det_eq_vandermonde_sum]
    simp only [exists_integral_adjoint_separator]; field_simp; ring
  rw [e, bilinear_indexed_matrix, wt]; field_simp

theorem bilinear_matrix_invariant (s : LevelSeven_1.Com_101 D b) (m : Fin 4) : (∀ i, exi_103 b m i ≠ 0) ∧ exi_103 b m 0 + exi_103 b m 1 + exi_103 b m 2 + exi_103 b m 3 = 0 ∧
    bilinear_indexed_matrix D (exi_103 b m) = bilinear_indexed_matrix D b := by
  have e := s.eq
  rw [Fin.sum_univ_four] at e
  have e2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination e
  have n : ∀ i, exi_103 b m i ≠ 0 := fun _ => s.ne _
  refine ⟨n, ?_, ?_⟩
  · fin_cases m
    exacts [e, (by ring : b 1 + b 0 + b 2 + b 3 = _).trans e, (by ring : b 2 + b 3 + b 0 + b 1 = _).trans e,
      (by ring : b 3 + b 2 + b 0 + b 1 = _).trans e]
  rw [invariant_eq_det_pow_div n, invariant_eq_det_pow_div s.ne]
  have a1 : det_eq_vandermonde_sum D (b 1) (b 0) (b 3) = -det_eq_vandermonde_sum D (b 0) (b 1) (b 3) := by simp only [det_eq_vandermonde_sum]; ring
  have a2 : det_eq_vandermonde_sum D (b 2) (b 3) (b 1) = det_eq_vandermonde_sum D (b 0) (b 1) (b 3) := by simp only [det_eq_vandermonde_sum, e2, map_neg, map_add]; ring
  have a3 : det_eq_vandermonde_sum D (b 3) (b 2) (b 1) = -det_eq_vandermonde_sum D (b 0) (b 1) (b 3) := by simp only [det_eq_vandermonde_sum, e2, map_neg, map_add]; ring
  fin_cases m
  · rfl
  · show det_eq_vandermonde_sum D (b 1) (b 0) (b 3) ^ 4 / (b 1 * b 0 * (b 2 * b 3)) ^ 3 = _
    rw [a1]; ring
  · show det_eq_vandermonde_sum D (b 2) (b 3) (b 1) ^ 4 / (b 2 * b 3 * (b 0 * b 1)) ^ 3 = _
    rw [a2]; ring
  · show det_eq_vandermonde_sum D (b 3) (b 2) (b 1) ^ 4 / (b 3 * b 2 * (b 0 * b 1)) ^ 3 = _
    rw [a3]; ring

theorem exists_scalar_transform_of_homogeneous {x y : F} {N : Γ} (hy : w y ≤ N) (h : w (x + y) < N) (e : w x = N) : w y = N :=
  hy.eq_of_not_lt fun z => h.ne (by rw [Valuation.map_add_eq_of_lt_left _ (e ▸ z), e])

theorem exists_bounded_polynomial_lift_2 (s : LevelSeven_1.Com_101 D b) (h : w (b 0 + b 1) < n746359 w b) : PolynomialExpressionBound w b (n746359 w b) := by
  have le : ∀ i, w (b i) ≤ n746359 w b := fun i => Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h' : w (b 2 + b 3) < n746359 w b := by
    have e := s.eq
    rw [Fin.sum_univ_four] at e
    rwa [show b 2 + b 3 = -(b 0 + b 1) by linear_combination e, w.map_neg]
  refine ⟨le, ⟨exists_scalar_transform_of_homogeneous (le 1) h, exists_scalar_transform_of_homogeneous (le 0) (add_comm (b 0) _ ▸ h)⟩, ⟨exists_scalar_transform_of_homogeneous (le 3) h', exists_scalar_transform_of_homogeneous (le 2) (add_comm (b 2) _ ▸ h')⟩, ?_⟩
  obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (b i)
  fin_cases i
  exacts [.inl (exists_scalar_transform_of_homogeneous (le 1) h e.symm), .inl e.symm, .inr (exists_scalar_transform_of_homogeneous (le 3) h' e.symm), .inr e.symm]

variable {N : Γ} (h : PolynomialExpressionBound w b N)
include h
theorem PolynomialExpressionBound.exi_103 (m : Fin 4) : PolynomialExpressionBound w (exi_103 b m) N := by
  fin_cases m
  exacts [⟨fun _ => h.le _, h.t0, h.t2, h.ex⟩, ⟨fun _ => h.le _, h.t0.symm, h.t2, h.ex.imp_left h.t0.2⟩,
    ⟨fun _ => h.le _, h.t2, h.t0, h.ex.symm⟩, ⟨fun _ => h.le _, h.t2.symm, h.t0, h.ex.symm.imp_left h.t2.2⟩]

theorem PolynomialExpressionBound.nonarchimedean_sum_le_one_mul : n746359 w b = N := le_antisymm (Finset.sup_le fun i _ => h.le i) (h.ex.elim
  (fun e => e ▸ Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))
  fun e => e ▸ Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3))

theorem PolynomialExpressionBound.small (z : w (b 0) < N) : w (b 1) < N ∧ w (b 2) = N ∧ w (b 3) = N :=
  have a := fun e => z.ne (h.t0.2 e)
  ⟨(h.le 1).lt_of_ne a, h.t2.2 (h.ex.resolve_left a), h.ex.resolve_left a⟩

theorem PolynomialExpressionBound.exists_basis_with_residue_control (z : w (b 0) < w (b 1)) : w (b 1) < N ∧ w (b 2) = N ∧ w (b 3) = N := h.small (z.trans_le (h.le 1))

theorem PolynomialExpressionBound.all (z : ¬ PeriodGrowthBounds w b) (e : w (b 3) = N) (i : Fin 4) : w (b i) = N := by
  have a : w (b 0) = N := (h.le 0).eq_of_not_lt fun y => z ⟨e ▸ y, e ▸ (h.small y).1⟩
  fin_cases i
  exacts [a, h.t0.1 a, h.t2.2 e, e]

theorem PolynomialExpressionBound.lift_unique_of_jacobian {m m' : Fin 4} (s : w (DiscreteValuation.exi_103 b m 0) < w (DiscreteValuation.exi_103 b m 1)) (s' : w (DiscreteValuation.exi_103 b m' 0) < w (DiscreteValuation.exi_103 b m' 1)) :
    m = m' := by
  have a := (h.exi_103 m).exists_basis_with_residue_control s
  have a' := (h.exi_103 m').exists_basis_with_residue_control s'
  fin_cases m <;> fin_cases m' <;>
    first | rfl | exact (lt_asymm s s').elim | exact absurd a'.2.1 a.1.ne | exact absurd a'.2.2 a.1.ne

theorem PolynomialExpressionBound.ordered_tuple_of_valuation_lt {m : Fin 4} (s : w (DiscreteValuation.exi_103 b m 0) < w (DiscreteValuation.exi_103 b m 1)) :
    DiscreteValuation.exi_103 b m = if w (b 2) = w (b 3) then ordered_tuple_of_valuation_lt w b else exi_116 (ordered_tuple_of_valuation_lt w b) := by
  have a := (h.exi_103 m).exists_basis_with_residue_control s
  have e := a.2.1.trans a.2.2.symm
  unfold LevelSeven_1.ordered_tuple_of_valuation_lt
  fin_cases m
  · rw [if_pos (show w (b 2) = w (b 3) from e), if_neg (show ¬ w (b 1) < w (b 0) from s.not_gt),
      if_neg (show ¬ w (b 3) < w (b 2) from e.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_pos (show w (b 2) = w (b 3) from e), if_pos (show w (b 1) < w (b 0) from s),
      if_neg (show ¬ w (b 3) < w (b 2) from e.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_neg (show ¬ w (b 2) = w (b 3) from s.ne), if_neg (show ¬ w (b 1) < w (b 0) from e.not_gt),
      if_neg (show ¬ w (b 3) < w (b 2) from s.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_neg (show ¬ w (b 2) = w (b 3) from s.ne'), if_neg (show ¬ w (b 1) < w (b 0) from e.not_gt),
      if_pos (show w (b 3) < w (b 2) from s)]
    funext i; fin_cases i <;> rfl

omit h in
theorem ordered_quad_eq_of_balanced_pairs (z : ¬ ∃ m, w (exi_103 b m 0) < w (exi_103 b m 1)) : ordered_tuple_of_valuation_lt w b = b ∧ w (b 0) = w (b 1) ∧ w (b 2) = w (b 3) := by
  have a : ∀ m, w (exi_103 b m 1) ≤ w (exi_103 b m 0) := fun m => not_lt.1 fun y => z ⟨m, y⟩
  refine ⟨?_, le_antisymm (a 1) (a 0), le_antisymm (a 3) (a 2)⟩
  unfold ordered_tuple_of_valuation_lt
  rw [if_neg (show ¬ w (b 1) < w (b 0) from (a 1).not_gt), if_neg (show ¬ w (b 3) < w (b 2) from (a 3).not_gt)]
  rfl

theorem PolynomialExpressionBound.adjoin_generator_comparison {c : Fin 4 → F} (hc : c ∈ [LevelSeven_1.ordered_tuple_of_valuation_lt w b, exi_116 (LevelSeven_1.ordered_tuple_of_valuation_lt w b)]) (n : w (c 0) ≠ w (c 1)) :
    ∃ m, w (DiscreteValuation.exi_103 b m 0) < w (DiscreteValuation.exi_103 b m 1) ∧ c = DiscreteValuation.exi_103 b m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  by_cases z : ∃ m, w (DiscreteValuation.exi_103 b m 0) < w (DiscreteValuation.exi_103 b m 1)
  · obtain ⟨m, s⟩ := z
    have a := (h.exi_103 m).exists_basis_with_residue_control s
    have e := a.2.1.trans a.2.2.symm
    have r := h.ordered_tuple_of_valuation_lt s
    refine ⟨m, s, ?_⟩
    split_ifs at r <;> rw [r] at e ⊢ <;> rcases hc with rfl | rfl
    exacts [rfl, absurd e n, absurd e n, rfl]
  · obtain ⟨a, a1, a2⟩ := ordered_quad_eq_of_balanced_pairs z
    rw [a] at hc
    rcases hc with rfl | rfl
    exacts [absurd a1 n, absurd a2 n]
end

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ}
  {δ : F → F} {u b : Fin 4 → F} {κ : F} {L Θ : Γ}

theorem valuation_seven_and_six_sevenths (h : w 2 < 1) : w 7 = 1 ∧ w (6 / 7) = w 2 := by
  have a : w 3 = 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have c : w 6 = w 2 := by rw [show (6 : F) = 2 * 3 by norm_num, map_mul, a, mul_one]
  have e : w 7 = 1 := by
    rw [show (7 : F) = 1 + 6 by norm_num, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one, c]), map_one]
  exact ⟨e, by rw [map_div₀, e, c, div_one]⟩

omit [CharZero F] in
theorem period_jacobian_relation {x y : F} (hy : y ≠ 0) (e : w x = w y) : w (x / y) = 1 := by
  rw [map_div₀, e, div_self ((Valuation.ne_zero_iff w).2 hy)]

omit [CharZero F] in
theorem le_one_of_coordinate_signs {x y : F} (e : w x ≤ w y) : w (x / y) ≤ 1 := by
  rw [map_div₀]; exact div_le_one_of_le₀ e zero_le'

omit [CharZero F] in
theorem local_coordinate_estimates (s : LevelSeven_1.Com_101 D u) (h : One D w δ u L Θ) {m : Fin 4} (z : w (exi_103 u m 0) < w (exi_103 u m 1)) :
    exi_103 u m ∈ [ordered_tuple_of_valuation_lt w u, exi_116 (ordered_tuple_of_valuation_lt w u)] ∧ adjoint_conjugate_bracket_coordinates D w u = four_tuple_coordinates D w (exi_103 u m) ∧ w (lam D (exi_103 u m)) = L ∧
      GradedOperatorExpansion D w δ (exi_103 u m) Θ := by
  have r := (exists_bounded_polynomial_lift_2 s h.2.1).ordered_tuple_of_valuation_lt z
  have n : ∀ i, ordered_tuple_of_valuation_lt w u i ≠ 0 := fun _ => s.ne _
  unfold adjoint_conjugate_bracket_coordinates
  split_ifs at r ⊢ <;> rw [r]
  · exact ⟨by simp, rfl, h.1, h.2.2.1⟩
  · refine ⟨by simp, rfl, ?_, h.2.2.2⟩
    rw [← h.1, ← w.map_neg, lam, lam, integral_adjoint_separator_div_2 (n 1) (n 3)]
    show w (-exists_integral_adjoint_separator D (ordered_tuple_of_valuation_lt w u 3 / ordered_tuple_of_valuation_lt w u 1)) = _
    rw [integral_adjoint_separator_div_2 (n 3) (n 1), neg_sub]

theorem weighted_valuation_bound (hb : ∀ i, b i ≠ 0) (h2 : w 2 < 1) (e0 : w (b 0) = w (b 1)) (e2 : w (b 2) = w (b 3)) (h0 : Θ ≠ 0)
    (h1 : Θ ≤ 1) (hμ : Θ ≤ w (b 1 / b 3)) (hl : w (lam D b) ≤ L) (h : w (homogeneous_triple_comparison D b κ) ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 7) :
    w (wt b * eval_append_rename_right D b κ ^ 4) ≤ w 2 ^ 12 * Θ ^ 2 * L ^ 12 := by
  have e : w (b 0 / b 3) = w (b 1 / b 3) := by rw [map_div₀, map_div₀, e0]
  rw [homogeneous_triple_comparison, map_mul, map_div₀ w (_ * _), map_mul, map_pow, period_jacobian_relation (hb 3) e2, div_one, e, ← sq] at h
  rw [wt, eval_append_rename_right, map_mul, map_mul, map_div₀ w (_ ^ 2), map_pow, map_pow, map_pow, map_mul, map_mul, map_pow,
    period_jacobian_relation (hb 3) e2, period_jacobian_relation (hb 1) e0, (valuation_seven_and_six_sevenths h2).2, one_pow, div_one, one_mul]
  exact pow_ratio_bounds_of_mul_eq h0 h1 hμ hl h

omit [CharZero F] in
theorem valuation_bound_of_four_term_relation (hb : ∀ i, b i ≠ 0) (e : b 0 + b 1 + b 2 + b 3 = 0) (h2 : w 2 < 1) {N : Γ} (z : PolynomialExpressionBound w b N)
    (hei_103 : w (b 0) ≤ w (b 1)) (spe_100 : w (b 3) = N) (analytic_at_of_local_condition : lam D b ≠ 0) (h1 : Θ ≤ 1) (h : GradedOperatorExpansion D w δ b Θ) :
    w (exists_integral_adjoint_separator D (b 2 / b 3)) ≤ w (lam D b) := by
  obtain ⟨c1, -, curve_point_vanishing_of_fiber_hypotheses, -⟩ := h (spe_100.trans z.nonarchimedean_sum_le_one_mul.symm)
  have n0 := hb 0
  have n1 := hb 1
  have polynomial_bound_by_sixth_power := hb 3
  have has_deriv_at_linear_exp_action : D (b 1 / b 3) = b 1 / b 3 * lam D b := by rw [lam, exists_integral_adjoint_separator]; field_simp
  have dA : D (b 0 / b 1) = b 0 / b 1 * lam D b * is_term_binary_apply D b := by rw [is_term_binary_apply, exists_integral_adjoint_separator]; field_simp
  have d2 : D (b 2 / b 3) = -(lam D b * (b 1 / b 3 * (1 + b 0 / b 1 + b 0 / b 1 * is_term_binary_apply D b))) := by
    rw [show b 2 / b 3 = -(1 + b 1 / b 3 * (1 + b 0 / b 1)) by field_simp; linear_combination e, map_neg, map_add,
      D.map_one_eq_zero, D.leibniz, map_add, D.map_one_eq_zero, dA, has_deriv_at_linear_exp_action, smul_eq_mul, smul_eq_mul]
    ring
  rw [map_mul, map_pow] at curve_point_vanishing_of_fiber_hypotheses
  have a := low (le_one_of_coordinate_signs hei_103) h2.le h1 c1 curve_point_vanishing_of_fiber_hypotheses (n := 1) (by norm_num)
  rw [pow_one, ← map_mul] at a
  rw [exists_integral_adjoint_separator, map_div₀, period_jacobian_relation polynomial_bound_by_sixth_power ((z.t2.2 spe_100).trans spe_100.symm), div_one, d2, w.map_neg, map_mul, map_mul]
  exact drop rfl (mul_le_one' (le_one_of_coordinate_signs (spe_100 ▸ z.le 1)) (w.map_add_le (w.map_add_le w.map_one.le (le_one_of_coordinate_signs hei_103)) a))

theorem local_expansion_estimate (hb : ∀ i, b i ≠ 0) (h2 : w 2 < 1) {N : Γ} (z : PolynomialExpressionBound w b N) (s : w (b 0) < w (b 1)) (h_loc_19327 : L ≠ 0)
    (hl : w (lam D b) = L) (h1 : Θ ≤ 1) (h : GradedOperatorExpansion D w δ b Θ) (hk : w κ ≤ L)
    (hp : w (ZeroFreePolydisc D b κ) ≤ w 2 ^ 12 * Θ ^ 2 * L ^ 12) : four_tuple_coordinates D w b ≤ w 2 ^ 4 * Θ ^ 2 := by
  obtain ⟨-, e2, spe_100⟩ := z.exists_basis_with_residue_control s
  obtain ⟨c1, -, curve_point_vanishing_of_fiber_hypotheses, -, curve_point_bound_of_auxiliary_bounds⟩ := h (spe_100.trans z.nonarchimedean_sum_le_one_mul.symm)
  rw [if_neg (Valuation.map_add_eq_of_lt_right _ s).not_lt] at curve_point_bound_of_auxiliary_bounds
  have analytic_at_of_local_condition : lam D b ≠ 0 := fun e => h_loc_19327 (by rw [← hl, e, map_zero])
  refine presentation_support_restriction (pow_ne_zero 12 h_loc_19327) ?_
  have e := valuation_lam_weight_identity (w := w) hb analytic_at_of_local_condition
  rw [hl, if_pos s, show hypersurface_coefficient_family D b (1 / 7) = hypersurface_coefficient_family D b 1 - eval_append_rename_right D b κ + 6 / 7 * lam D b * κ * (2 * def_101 D b + κ) by
    simp only [hypersurface_coefficient_family, eval_append_rename_right]; ring] at e
  rw [map_mul, map_pow] at curve_point_vanishing_of_fiber_hypotheses
  refine e.trans_le ((valuation_scaled_add_pow_le w _ _ _ 4).trans (max_le (hp.trans (mul_le_mul' (mul_le_mul'
    (pow_le_pow_of_le_one zero_le' h2.le (by norm_num)) le_rfl) le_rfl)) ?_))
  rw [wt, map_mul, map_mul, map_div₀ w (_ ^ 2), map_pow, map_pow, map_pow, map_mul, map_mul, map_mul,
    period_jacobian_relation (hb 3) (e2.trans spe_100.symm), (valuation_seven_and_six_sevenths h2).2, one_pow, div_one, curve_point_bound_of_auxiliary_bounds, hl]
  refine prod_ratio_le_of_pointwise_le hk ?_
  rw [← map_pow, ← map_mul]
  refine (valuation_scaled_add_pow_le w _ _ _ 4).trans (max_le ?_ ?_)
  · rw [show b 0 / b 1 * (2 * def_101 D b) ^ 4 = lam D b ^ 4 * (2 ^ 4 * (b 0 / b 1 * is_term_binary_apply D b ^ 4)) by
      rw [is_term_binary_apply, def_101]; field_simp, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hl]
    exact drop rfl (mul_le_one' (pow_le_one₀ zero_le' h2.le) (low (le_one_of_coordinate_signs s.le) h2.le h1 c1 curve_point_vanishing_of_fiber_hypotheses (by norm_num)))
  · rw [map_mul, map_pow]
    exact (drop (mul_comm _ _) (le_one_of_coordinate_signs s.le)).trans (exists_uniform_valuation_bound_of_is_algebraic hk 4)

end w_arith.distance_configuration_condition.DiscreteValuation
