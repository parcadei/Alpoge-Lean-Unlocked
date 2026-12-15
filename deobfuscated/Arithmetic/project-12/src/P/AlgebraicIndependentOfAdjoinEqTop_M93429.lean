import P.FiniteSetWithZeroAndFinset_M57042

noncomputable section
namespace w_arith.BaseValGeom
open w_arith.PolyValuations Classical
namespace prime_valuation_condition_holds_2

theorem lex_value_reconstruction_1 (x : Γ) (hx : x ≠ 0) :
    x = ((Multiplicative.ofAdd (toLex (eta_100 x, -sum_109 x)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  unfold eta_100 sum_109
  rw [dif_neg hx, dif_neg hx, neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero hx]
  rfl

theorem real_coordinate_of_lex_pair (r : ℝ) (n : ℤ) :
    eta_100 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold eta_100
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem order_of_lex_pair (r : ℝ) (n : ℤ) :
    sum_109 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold sum_109
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem value_coordinates_mul_2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (x * y) = eta_100 x + eta_100 y ∧ sum_109 (x * y) = sum_109 x + sum_109 y := by
  rw [lex_value_reconstruction_1 x hx, lex_value_reconstruction_1 y hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, real_coordinate_of_lex_pair, order_of_lex_pair]
  exact ⟨trivial, by ring⟩

theorem lexicographic_weight_comparison {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ eta_100 x < eta_100 y ∨ (eta_100 x = eta_100 y ∧ sum_109 y ≤ sum_109 x) := by
  rw [lex_value_reconstruction_1 x hx, lex_value_reconstruction_1 y hy, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [real_coordinate_of_lex_pair, order_of_lex_pair, neg_le_neg_iff]

theorem unit_coordinates_zero : eta_100 1 = 0 ∧ sum_109 1 = 0 := by
  have h : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, real_coordinate_of_lex_pair, order_of_lex_pair]
  simp

theorem coordinates_zero : eta_100 0 = 0 ∧ sum_109 0 = 0 := by
  unfold eta_100 sum_109
  simp

theorem le_one_iff_order_nonneg_of_log_zero {x : Γ} (hx : x ≠ 0) (h0 : eta_100 x = 0) : x ≤ 1 ↔ 0 ≤ sum_109 x := by
  rw [lexicographic_weight_comparison hx one_ne_zero, unit_coordinates_zero.1, unit_coordinates_zero.2, h0]
  simp

theorem eq_one_of_both_coordinates_vanish_of_ne_zero {x : Γ} (hx : x ≠ 0) (h0 : eta_100 x = 0) (h1 : sum_109 x = 0) : x = 1 := by
  rw [lex_value_reconstruction_1 x hx, h0, h1, neg_zero]
  rfl

theorem valuation_eq_one_of_sub_lt_one {F : Type} [Field F] (v : Valuation F Γ) {x : F} (h : v (x - 1) < 1) :
    v x = 1 := by
  have e : x = (x - 1) + 1 := by ring
  rw [e, Valuation.map_add_eq_of_lt_right v (by rw [map_one]; exact h), map_one]


theorem aeval_eq_leading_coeff_mul_root_product {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (z : F)
    (P : Polynomial K) : Polynomial.aeval z P =
      algebraMap K F P.leadingCoeff * (P.roots.map fun α => z - algebraMap K F α).prod := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun α _ => ?_
  simp


theorem local_value_algebra_map_1 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : FermionicVacuumRelations D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : t ≠ 0) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 ∧
      eta_100 (H.v a ρ (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  refine ⟨?_, H.norm a ρ t⟩
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact ht

theorem valuation_constants_lt_of_norm_lt {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : FermionicVacuumRelations D z c) (a ρ : PadicAlgCl p) {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact lt_of_le_of_ne zero_le' (local_value_algebra_map_1 H a ρ ht).1.symm
  rw [← not_le]
  intro hle
  rw [lexicographic_weight_comparison (local_value_algebra_map_1 H a ρ ht).1 (local_value_algebra_map_1 H a ρ hs).1,
    (local_value_algebra_map_1 H a ρ ht).2, (local_value_algebra_map_1 H a ρ hs).2] at hle
  have := Real.log_lt_log (norm_pos_iff.2 hs) h
  rcases hle with hle | ⟨hle, -⟩ <;> linarith

theorem padic_norm_prime_1 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  simp

theorem pow_lt_prime_pow_iff_log_lt (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    t ^ q.den < (p : ℝ) ^ q.num ↔ Real.log t < q * Real.log p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (pow_pos ht _) (zpow_pos hp _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem prime_pow_lt_pow_iff_log_lt (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    (p : ℝ) ^ q.num < t ^ q.den ↔ q * Real.log p < Real.log t := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (zpow_pos hp _) (pow_pos ht _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, div_lt_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem exists_padic_norm_between_3 (p : ℕ) [Fact p.Prime] (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    ∃ ρ : PadicAlgCl p, x < ‖ρ‖ ∧ ‖ρ‖ < y := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have mul_map_div_of_fixed : 0 < Real.log p := Real.log_pos hp1
  have hy : 0 < y := hx.trans hxy
  obtain ⟨q, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right mul_map_div_of_fixed).2 (Real.log_lt_log hx hxy))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (((p : PadicAlgCl p)⁻¹) ^ q.num) q.den_pos
  have hnorm : ‖ρ‖ ^ q.den = (p : ℝ) ^ q.num := by
    rw [← norm_pow, hρ, norm_zpow, norm_inv, padic_norm_prime_1, inv_inv]
  refine ⟨ρ, lt_of_pow_lt_pow_left₀ q.den (norm_nonneg _) ?_,
    lt_of_pow_lt_pow_left₀ q.den hy.le ?_⟩
  · rw [hnorm, pow_lt_prime_pow_iff_log_lt p q x hx]
    exact (div_lt_iff₀ mul_map_div_of_fixed).1 tangent_size_one_of_height_axioms
  · rw [hnorm, prime_pow_lt_pow_iff_log_lt p q y hy]
    exact (lt_div_iff₀ mul_map_div_of_fixed).1 rat_norm_inv_two_le_one


section Germ
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
  (H : AnalyticLocalSection l D z c) {a ρ : PadicAlgCl p} (h : SmallRangeSequence c a ρ) (o : Bool)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem valuation_ne_zero_of_ne_zero (v : Valuation F Γ) {g : F} (hg : g ≠ 0) : v g ≠ 0 := by rwa [Ne, Valuation.zero_iff]

theorem valuation_ratio_multiplier_lt {g k : F} {σ : K} (hk : k ≠ 0) (hg : g ≠ 0) :
    H.v a σ k < H.v a σ g ↔ eta_100 (H.v a σ k) < eta_100 (H.v a σ g) := by
  rw [← not_le, lexicographic_weight_comparison (valuation_ne_zero_of_ne_zero _ hg) (valuation_ne_zero_of_ne_zero _ hk), H.real, H.real]
  constructor
  · intro h; by_contra h'; exact h ((not_lt.1 h').lt_or_eq.imp id fun e => ⟨e, le_rfl⟩)
  · rintro h (h' | h') <;> linarith [h'] <;> linarith [h'.1]

include h in
theorem polynomial_residue_estimate (α : K) : H.v a ρ (z - ι α) = H.v a ρ (ι (if ‖α - a‖ ≤ ‖ρ‖ then ρ else α - a)) := by
  have hρ : ι ρ ≠ 0 := by simpa using h.2.1
  have lo : ∀ β : K, H.v a ρ (ι ρ) ≤ H.v a ρ (z - ι β) := fun β => by
    have e := H.pow_dvd_of_mem_sup_span a ρ h (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β))
    have e' : Polynomial.aeval ((z - ι a) / ι ρ) (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)) =
        z - ι β := by simp; field_simp; ring
    have c1 : (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)).coeff 1 = ρ := by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
    rw [← e', e]
    refine le_trans (le_of_eq (by rw [c1])) (Finset.le_sup (f := fun n => H.v a ρ (ι
      ((Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)).coeff n))) (b := 1) ?_)
    rw [Polynomial.mem_support_iff, c1]; exact h.2.1
  have s : H.v a ρ (z - ι a) = H.v a ρ (ι ρ) := by
    have e := H.pow_dvd_of_mem_sup_span a ρ h Polynomial.X
    rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
      map_one, map_one, map_div₀] at e
    exact (div_eq_one_iff_eq (valuation_ne_zero_of_ne_zero _ hρ)).1 e
  have e : z - ι α = (z - ι a) - ι (α - a) := by rw [map_sub]; ring
  split_ifs with hα
  · refine le_antisymm ?_ (lo α)
    rw [e]
    refine (Valuation.map_sub _ _ _).trans (max_le s.le (not_lt.1 fun hlt => ?_))
    have h0 : α - a ≠ 0 := fun h0 => by simp [h0] at hlt
    rw [valuation_ratio_multiplier_lt H hρ ((map_ne_zero _).2 h0), H.norm, H.norm] at hlt
    exact absurd (Real.log_le_log (norm_pos_iff.2 h0) hα) (not_le.2 hlt)
  · rw [e, Valuation.map_sub_eq_of_lt_right _ (s ▸ valuation_constants_lt_of_norm_lt H.toFermionicVacuumRelations a ρ (not_le.1 hα))]

include H h in
theorem lattice_combination_ne_zero (α : K) : z - ι α ≠ 0 := fun e => by
  have := polynomial_residue_estimate H h α
  rw [e, map_zero, eq_comm, Valuation.zero_iff, map_eq_zero] at this
  split_ifs at this with hα
  · exact h.2.1 this
  · exact hα (by simp [this])

include h in
theorem algebraic_independent_of_adjoin_eq_top (M : F → Prop) (m1 : ∀ t : K, t ≠ 0 → M (ι t)) (dot_product_singleton_words : ∀ α : K, M (z - ι α))
    (ad_cube_apply_eq_ad_apply : ∀ x, (∀ b σ, SmallRangeSequence c b σ → H.v b σ (x - 1) < 1) → M x)
    (number_field_polynomial_data_2 : ∀ x y, x ≠ 0 → y ≠ 0 → M x → M y → M (x * y)) (core_condition_22 : ∀ x, x ≠ 0 → M x → M x⁻¹) (g : F) (hg : g ≠ 0) :
    M g := by
  have ms : ∀ s : Multiset K, (s.map fun α => z - ι α).prod ≠ 0 ∧ M (s.map fun α => z - ι α).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using m1 1 one_ne_zero
    | cons α s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact ⟨mul_ne_zero (lattice_combination_ne_zero H h α) ih.1, number_field_polynomial_data_2 _ _ (lattice_combination_ne_zero H h α) ih.1 (dot_product_singleton_words α) ih.2⟩
  have mp : ∀ P : Polynomial K, Polynomial.aeval z P ≠ 0 → M (Polynomial.aeval z P) := fun P hP => by
    have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 fun e => hP (by simp [e])
    rw [aeval_eq_leading_coeff_mul_root_product]
    exact number_field_polynomial_data_2 _ _ (by simpa using hl) (ms _).1 (m1 _ hl) (ms _).2
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  have hx : g * Polynomial.aeval z Q / Polynomial.aeval z P ≠ 0 := fun e => by
    have := h1 a ρ h
    simp [e] at this
  have hP : Polynomial.aeval z P ≠ 0 := fun e => hx (by simp [e])
  have hQ : Polynomial.aeval z Q ≠ 0 := fun e => hx (by simp [e])
  have := number_field_polynomial_data_2 _ _ (mul_ne_zero hx hP) (inv_ne_zero hQ) (number_field_polynomial_data_2 _ _ hx hP (ad_cube_apply_eq_ad_apply _ h1) (mp P hP)) (core_condition_22 _ hQ (mp Q hQ))
  rwa [div_mul_cancel₀ _ hP, mul_inv_cancel_right₀ hQ] at this

def IntegralMatrixHypotheses (c a ρ : K) (o : Bool) (P : K → Prop) : Prop := ∃ ε > (0 : ℝ), ∀ σ, SmallRangeSequence c a σ →
  (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) → |Real.log ‖σ‖ - Real.log ‖ρ‖| < ε → P σ

variable {o} in
theorem IntegralMatrixHypotheses.eve_100 {P P' : K → Prop} (h1 : IntegralMatrixHypotheses c a ρ o P) (h2 : IntegralMatrixHypotheses c a ρ o P') : IntegralMatrixHypotheses c a ρ o fun σ => P σ ∧ P' σ := by
  obtain ⟨ε, e, h1⟩ := h1
  obtain ⟨ε', e', h2⟩ := h2
  exact ⟨min ε ε', lt_min e e', fun σ x y t =>
    ⟨h1 σ x y (t.trans_le (min_le_left _ _)), h2 σ x y (t.trans_le (min_le_right _ _))⟩⟩

variable {o} in
include h in
theorem IntegralMatrixHypotheses.pullback_of_parameter_condition {P : K → Prop} (h1 : IntegralMatrixHypotheses c a ρ o P) :
    ∃ σ, SmallRangeSequence c a σ ∧ 0 < |Real.log ‖σ‖ - Real.log ‖ρ‖| ∧ P σ := by
  obtain ⟨ε, e, h1⟩ := h1
  have tendsto_inv_pow_at_top_zero : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have e1 : 1 < Real.exp ε := Real.one_lt_exp_iff.2 e
  cases o
  · have hc : (if ‖c‖ < ‖a‖ then 0 else ‖c‖) < ‖ρ‖ := by
      split_ifs with h'
      exacts [tendsto_inv_pow_at_top_zero, (lt_max_iff.1 h.2.2.2).resolve_left h']
    have q0 : 0 < ‖ρ‖ / Real.exp ε := by positivity
    obtain ⟨σ, s1, s2⟩ := exists_padic_norm_between_3 p _ _ (lt_max_of_lt_left q0) (max_lt (div_lt_self tendsto_inv_pow_at_top_zero e1) hc)
    rw [max_lt_iff] at s1
    have s0 := q0.trans s1.1
    have l1 := Real.log_lt_log s0 s2
    have exists_square_decomposition_of_quartic := Real.log_lt_log q0 s1.1
    rw [Real.log_div tendsto_inv_pow_at_top_zero.ne' (Real.exp_ne_zero _), Real.log_exp] at exists_square_decomposition_of_quartic
    have ad : SmallRangeSequence c a σ := ⟨h.1, norm_pos_iff.1 s0, s2.trans h.2.2.1, by
      have := s1.2
      split_ifs at this with h'
      exacts [lt_max_of_lt_left h', lt_max_of_lt_right this]⟩
    exact ⟨σ, ad, abs_pos.2 (by linarith), h1 σ ad (by simpa using s2) (abs_lt.2 ⟨by linarith, by linarith⟩)⟩
  · obtain ⟨σ, s1, s2⟩ := exists_padic_norm_between_3 p _ _ tendsto_inv_pow_at_top_zero (lt_min h.2.2.1 (lt_mul_of_one_lt_right tendsto_inv_pow_at_top_zero e1))
    rw [lt_min_iff] at s2
    have l1 := Real.log_lt_log tendsto_inv_pow_at_top_zero s1
    have exists_square_decomposition_of_quartic := Real.log_lt_log (tendsto_inv_pow_at_top_zero.trans s1) s2.2
    rw [Real.log_mul tendsto_inv_pow_at_top_zero.ne' (Real.exp_ne_zero _), Real.log_exp] at exists_square_decomposition_of_quartic
    have ad : SmallRangeSequence c a σ := ⟨h.1, norm_pos_iff.1 (tendsto_inv_pow_at_top_zero.trans s1), s2.1, h.2.2.2.trans_le (max_le_max le_rfl s1.le)⟩
    exact ⟨σ, ad, abs_pos.2 (by linarith), h1 σ ad (by simpa using s1) (abs_lt.2 ⟨by linarith, by linarith⟩)⟩

variable (a ρ) in
def EvenHeightInequalities (g : F) (n : ℤ) : Prop := IntegralMatrixHypotheses c a ρ o fun σ =>
  eta_100 (H.v a σ g) = eta_100 (H.v a ρ g) - n * |Real.log ‖σ‖ - Real.log ‖ρ‖|

theorem translate_arithmetic_action {x y : F} {m n : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : EvenHeightInequalities H a ρ o x m) (h2 : EvenHeightInequalities H a ρ o y n) :
    EvenHeightInequalities H a ρ o (x * y) (m + n) := by
  obtain ⟨ε, e, h3⟩ := h1.eve_100 h2
  refine ⟨ε, e, fun σ s1 s2 mul_vec_eq_zero_of_det_ne_zero => ?_⟩
  obtain ⟨e1, e2⟩ := h3 σ s1 s2 mul_vec_eq_zero_of_det_ne_zero
  rw [map_mul, map_mul, (value_coordinates_mul_2 (valuation_ne_zero_of_ne_zero _ hx) (valuation_ne_zero_of_ne_zero _ hy)).1, (value_coordinates_mul_2 (valuation_ne_zero_of_ne_zero _ hx) (valuation_ne_zero_of_ne_zero _ hy)).1, e1, e2]
  push_cast; ring

theorem order_inv_eq_neg_1 (v : Valuation F Γ) {x : F} (hx : x ≠ 0) : eta_100 (v x⁻¹) = -eta_100 (v x) ∧ sum_109 (v x⁻¹) = -sum_109 (v x) := by
  have := value_coordinates_mul_2 (valuation_ne_zero_of_ne_zero v hx) (valuation_ne_zero_of_ne_zero v (inv_ne_zero hx))
  rw [← map_mul, mul_inv_cancel₀ hx, map_one, unit_coordinates_zero.1, unit_coordinates_zero.2] at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem even_height_inequalities_zero (t : K) : EvenHeightInequalities H a ρ o (ι t) 0 := ⟨1, one_pos, fun σ _ _ _ => by simp [H.norm]⟩

include h in
theorem atlas_height_term_eq_zero {x : F} (hx : ∀ b σ, SmallRangeSequence c b σ → H.v b σ (x - 1) < 1) : EvenHeightInequalities H a ρ o x 0 :=
  ⟨1, one_pos, fun σ s _ _ => by simp [valuation_eq_one_of_sub_lt_one _ (hx a σ s), valuation_eq_one_of_sub_lt_one _ (hx a ρ h)]⟩

include h in
theorem linear_factor_directional_order (α : K) : EvenHeightInequalities H a ρ o (z - ι α)
    (if o then (if ‖α - a‖ ≤ ‖ρ‖ then -1 else 0) else if ‖α - a‖ < ‖ρ‖ then 1 else 0) := by
  have tendsto_inv_pow_at_top_zero : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  refine ⟨if α - a = 0 ∨ ‖α - a‖ = ‖ρ‖ then 1 else |Real.log ‖α - a‖ - Real.log ‖ρ‖|, ?_, fun σ s1 s2 mul_vec_eq_zero_of_det_ne_zero => ?_⟩
  · split_ifs with h'
    · exact one_pos
    · push_neg at h'
      exact abs_pos.2 (sub_ne_zero.2 fun e => h'.2 (Real.log_injOn_pos (norm_pos_iff.2 h'.1) tendsto_inv_pow_at_top_zero e))
  have s0 : 0 < ‖σ‖ := norm_pos_iff.2 s1.2.1
  beta_reduce
  rw [polynomial_residue_estimate H s1, polynomial_residue_estimate H h, H.norm, H.norm]
  cases o
  · have s2 : ‖σ‖ < ‖ρ‖ := by simpa using s2
    have l1 := Real.log_lt_log s0 s2
    rw [abs_of_neg (by linarith)] at mul_vec_eq_zero_of_det_ne_zero ⊢
    rcases lt_trichotomy ‖α - a‖ ‖ρ‖ with t | t | t
    · have : ‖α - a‖ ≤ ‖σ‖ := not_lt.1 fun t' => by
        have exists_square_decomposition_of_quartic := Real.log_lt_log s0 t'
        have exi_119 := Real.log_lt_log (s0.trans t') t
        rw [if_neg (not_or.2 ⟨norm_pos_iff.1 (s0.trans t'), t.ne⟩), abs_of_neg (by linarith)] at mul_vec_eq_zero_of_det_ne_zero
        linarith
      simp [this, t, t.le]
    · simp [t, s2.not_ge]
    · simp [t.not_ge, (s2.trans t).not_ge, t.not_gt]
  · have s2 : ‖ρ‖ < ‖σ‖ := by simpa using s2
    have l1 := Real.log_lt_log tendsto_inv_pow_at_top_zero s2
    rw [abs_of_pos (by linarith)] at mul_vec_eq_zero_of_det_ne_zero ⊢
    by_cases t : ‖α - a‖ ≤ ‖ρ‖
    · simp [t, t.trans s2.le]
    · have t' := not_le.1 t
      have : ¬ ‖α - a‖ ≤ ‖σ‖ := fun t'' => by
        have exists_square_decomposition_of_quartic := Real.log_le_log (tendsto_inv_pow_at_top_zero.trans t') t''
        have exi_119 := Real.log_lt_log tendsto_inv_pow_at_top_zero t'
        rw [if_neg (not_or.2 ⟨norm_pos_iff.1 (tendsto_inv_pow_at_top_zero.trans t'), t'.ne'⟩), abs_of_pos (by linarith)] at mul_vec_eq_zero_of_det_ne_zero
        linarith
      simp [t, this]

include h in
theorem exists_even_height_bound (g : F) (hg : g ≠ 0) : ∃ n, EvenHeightInequalities H a ρ o g n := by
  refine algebraic_independent_of_adjoin_eq_top H h (fun g => ∃ n, EvenHeightInequalities H a ρ o g n) (fun t _ => ⟨_, even_height_inequalities_zero H o t⟩) (fun α => ⟨_, linear_factor_directional_order H h o α⟩)
    (fun x hx => ⟨_, atlas_height_term_eq_zero H h o hx⟩) (fun x y hx hy ⟨_, h1⟩ ⟨_, h2⟩ => ⟨_, translate_arithmetic_action H o hx hy h1 h2⟩) ?_ g hg
  rintro x hx ⟨n, ε, e, h1⟩
  refine ⟨-n, ε, e, fun σ s1 s2 mul_vec_eq_zero_of_det_ne_zero => ?_⟩
  beta_reduce
  rw [(order_inv_eq_neg_1 _ hx).1, (order_inv_eq_neg_1 _ hx).1, h1 σ s1 s2 mul_vec_eq_zero_of_det_ne_zero]
  push_cast; ring

def invariant_eq_prod_one_sub_sq (g : F) : Γ := if hg : g = 0 then 0 else
  ((Multiplicative.ofAdd (toLex (eta_100 (H.v a ρ g), -(exists_even_height_bound H h o g hg).choose)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem invariant_order_eq {g : F} (hg : g ≠ 0) : invariant_eq_prod_one_sub_sq H h o g ≠ 0 ∧ eta_100 (invariant_eq_prod_one_sub_sq H h o g) = eta_100 (H.v a ρ g) ∧
    EvenHeightInequalities H a ρ o g (sum_109 (invariant_eq_prod_one_sub_sq H h o g)) ∧ ∀ n, EvenHeightInequalities H a ρ o g n → sum_109 (invariant_eq_prod_one_sub_sq H h o g) = n := by
  have s := (exists_even_height_bound H h o g hg).choose_spec
  rw [invariant_eq_prod_one_sub_sq, dif_neg hg, real_coordinate_of_lex_pair, order_of_lex_pair, neg_neg]
  refine ⟨WithZero.coe_ne_zero, rfl, s, fun n hn => ?_⟩
  obtain ⟨σ, -, t, e1, e2⟩ := (s.eve_100 hn).pullback_of_parameter_condition h
  exact_mod_cast mul_right_cancel₀ t.ne' (sub_right_injective (e1.symm.trans e2))

theorem log_radius_separation_bound {g k : F} (hlt : invariant_eq_prod_one_sub_sq H h o k < invariant_eq_prod_one_sub_sq H h o g) : IntegralMatrixHypotheses c a ρ o fun σ =>
    0 < |Real.log ‖σ‖ - Real.log ‖ρ‖| → H.v a σ k < H.v a σ g := by
  have hg : g ≠ 0 := fun e => by simp [e, invariant_eq_prod_one_sub_sq] at hlt
  by_cases hk : k = 0
  · exact ⟨1, one_pos, fun σ _ _ _ _ => by rw [hk, map_zero]; exact zero_lt_iff.2 (valuation_ne_zero_of_ne_zero _ hg)⟩
  obtain ⟨symmetric_shear_conjugation, g1, g2, -⟩ := invariant_order_eq H h o hg
  obtain ⟨com_109, shifted_commutator_sandwich_eq_zero, mul_106, -⟩ := invariant_order_eq H h o hk
  rw [← not_le, lexicographic_weight_comparison symmetric_shear_conjugation com_109, g1, shifted_commutator_sandwich_eq_zero, not_or, not_lt, not_and, not_le] at hlt
  obtain ⟨ε, e, h3⟩ := g2.eve_100 mul_106
  set N : ℝ := (sum_109 (invariant_eq_prod_one_sub_sq H h o g) : ℝ) - sum_109 (invariant_eq_prod_one_sub_sq H h o k) with hN
  rcases hlt.1.lt_or_eq with t | t
  · refine ⟨min ε ((eta_100 (H.v a ρ g) - eta_100 (H.v a ρ k)) / (|N| + 1)), lt_min e (by
      have := sub_pos.2 t; positivity), fun σ s1 s2 mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos => ?_⟩
    obtain ⟨e1, e2⟩ := h3 σ s1 s2 (mul_vec_eq_zero_of_det_ne_zero.trans_le (min_le_left _ _))
    have det_102 := (lt_div_iff₀ (by positivity)).1 (mul_vec_eq_zero_of_det_ne_zero.trans_le (min_le_right _ _))
    rw [valuation_ratio_multiplier_lt H hk hg, e1, e2]
    nlinarith [le_abs_self N]
  · refine ⟨ε, e, fun σ s1 s2 mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos => ?_⟩
    obtain ⟨e1, e2⟩ := h3 σ s1 s2 mul_vec_eq_zero_of_det_ne_zero
    have : (sum_109 (invariant_eq_prod_one_sub_sq H h o g) : ℝ) < sum_109 (invariant_eq_prod_one_sub_sq H h o k) := by exact_mod_cast hlt.2 t.symm
    rw [valuation_ratio_multiplier_lt H hk hg, e1, e2, t]
    nlinarith

theorem invariant_le_max_pair {x y k : F} (wed_100 : ∀ σ, SmallRangeSequence c a σ → H.v a σ k ≤ max (H.v a σ x) (H.v a σ y)) :
    invariant_eq_prod_one_sub_sq H h o k ≤ max (invariant_eq_prod_one_sub_sq H h o x) (invariant_eq_prod_one_sub_sq H h o y) := by
  by_contra hn
  rw [not_le, max_lt_iff] at hn
  obtain ⟨σ, s, t, e1, e2⟩ := ((log_radius_separation_bound H h o hn.1).eve_100 (log_radius_separation_bound H h o hn.2)).pullback_of_parameter_condition h
  exact absurd (wed_100 σ s) (not_le.2 (max_lt (e1 t) (e2 t)))

def exists_simultaneous_valuation_decomposition : Valuation F Γ where
  toFun := invariant_eq_prod_one_sub_sq H h o
  map_zero' := dif_pos rfl
  map_one' := eq_one_of_both_coordinates_vanish_of_ne_zero (invariant_order_eq H h o one_ne_zero).1 (by rw [(invariant_order_eq H h o one_ne_zero).2.1, map_one, unit_coordinates_zero.1])
    ((invariant_order_eq H h o one_ne_zero).2.2.2 0 (by simpa using even_height_inequalities_zero (a := a) (ρ := ρ) H o 1))
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx, invariant_eq_prod_one_sub_sq]
    by_cases hy : y = 0
    · simp [hy, invariant_eq_prod_one_sub_sq]
    obtain ⟨x0, x1, deformed_anticommutator, -⟩ := invariant_order_eq H h o hx
    obtain ⟨frame_residual, mixed_anticommutator_eq_scaled_delta, y2, -⟩ := invariant_order_eq H h o hy
    obtain ⟨com_109, shifted_commutator_sandwich_eq_zero, -, mul_106⟩ := invariant_order_eq H h o (mul_ne_zero hx hy)
    rw [lex_value_reconstruction_1 _ com_109, lex_value_reconstruction_1 _ (mul_ne_zero x0 frame_residual), (value_coordinates_mul_2 x0 frame_residual).1, (value_coordinates_mul_2 x0 frame_residual).2, shifted_commutator_sandwich_eq_zero,
      mul_106 _ (translate_arithmetic_action H o hx hy deformed_anticommutator y2), x1, mixed_anticommutator_eq_scaled_delta, map_mul, (value_coordinates_mul_2 (valuation_ne_zero_of_ne_zero _ hx) (valuation_ne_zero_of_ne_zero _ hy)).1]
  map_add_le_max' x y := invariant_le_max_pair H h o fun σ _ => Valuation.map_add _ _ _

theorem weighted_estimate_decomposition : WeightedFiberEstimate p (exists_simultaneous_valuation_decomposition H h o) (H.δ a) := by
  refine ⟨fun x y => ?_, fun x y => ?_, ?_⟩
  · rw [mul_max, ← map_mul, ← map_mul]
    exact invariant_le_max_pair H h o fun σ s => by rw [map_mul, map_mul, ← mul_max]; exact (H.ap a σ s).add x y
  · rw [← map_mul, ← map_mul, ← max_self (exists_simultaneous_valuation_decomposition H h o (_ * _))]
    exact invariant_le_max_pair H h o fun σ s => by rw [max_self, map_mul, map_mul]; exact (H.ap a σ s).mul x y
  · rw [← map_mul, ← max_self (exists_simultaneous_valuation_decomposition H h o (_ * _))]
    exact invariant_le_max_pair H h o fun σ s => by rw [max_self, map_mul]; exact (H.ap a σ s).prime
end Germ

end prime_valuation_condition_holds_2

end w_arith.BaseValGeom
