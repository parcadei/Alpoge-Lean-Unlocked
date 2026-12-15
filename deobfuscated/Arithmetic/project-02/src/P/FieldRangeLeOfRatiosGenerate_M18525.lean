import P.LocalCharacterExpansionCondition_M56556

noncomputable section
namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor.is_admissible_scale_sequence
open PolynomialLinearAlgebra_1 NumberField Height Module Finset HahnSeries
open scoped LaurentSeries

variable {F E : Type} [Field F] [Field E]

def polynomial_variable_condition_1 (k : ℕ) (f : F⸨X⸩) : Prop := f.order = -(k : ℤ) ∧ f.leadingCoeff = 1

section
variable {k l : ℕ} {f g : F⸨X⸩}
theorem polynomial_variable_condition_1.eval_ne_zero_iff_eventually (h : polynomial_variable_condition_1 k f) : f ≠ 0 := leadingCoeff_ne_zero.1 (h.2 ▸ one_ne_zero)
theorem polynomial_variable_condition_1.mul (h : polynomial_variable_condition_1 k f) (h' : polynomial_variable_condition_1 l g) : polynomial_variable_condition_1 (k + l) (f * g) :=
  ⟨by rw [order_mul h.eval_ne_zero_iff_eventually h'.eval_ne_zero_iff_eventually, h.1, h'.1]; omega, by rw [leadingCoeff_mul, h.2, h'.2, one_mul]⟩
theorem polynomial_variable_condition_1.pow (h : polynomial_variable_condition_1 k f) : ∀ n, polynomial_variable_condition_1 (k * n) (f ^ n)
  | 0 => ⟨by simp, by simp⟩
  | n + 1 => pow_succ f n ▸ (h.pow n).mul h
theorem leading_coordinate_iff_repr : polynomial_variable_condition_1 k f ↔ f.coeff (-k) = 1 ∧ ∀ m < -(k : ℤ), f.coeff m = 0 := by
  refine ⟨fun h => ⟨by rw [← h.1, ← leadingCoeff_eq, h.2], fun m a => coeff_eq_zero_of_lt_order (h.1 ▸ a)⟩, fun h => ?_⟩
  have n : f.coeff (-k) ≠ 0 := h.1 ▸ one_ne_zero
  have : f.order = -k := le_antisymm (order_le_of_coeff_ne_zero n) (not_lt.1 fun a =>
    ne_zero_of_coeff_ne_zero n (coeff_order_eq_zero.1 (h.2 _ a)))
  exact ⟨this, by rw [leadingCoeff_eq, this, h.1]⟩
theorem polynomial_variable_condition_1.add (h : polynomial_variable_condition_1 k f) (h' : polynomial_variable_condition_1 l g) (a : l < k) (c : F) : polynomial_variable_condition_1 k (f + c • g) := by
  rw [leading_coordinate_iff_repr] at h h' ⊢
  exact ⟨by simp [h.1, h'.2 (-k) (by omega)], fun m b => by simp [h.2 m b, h'.2 m (by omega)]⟩
end

def compare_compatible_matrix_images {R : Type} [CommRing R] (x y : R) (k : ℕ) : R := if k = 1 then 0 else x ^ (k / 2 - k % 2) * y ^ (k % 2)

variable {A : Subalgebra F F⸨X⸩} {x y : A}

theorem exists_integral_fraction_of_valuation_le_one (c : F) (a : A) : (c • a).1 = c • a.1 :=
  (Algebra.smul_def c a.1).trans ((congrArg (· * a.1) (ofPowerSeries_C c)).trans C_mul_eq_smul)

theorem polynomial_variable_of_compare (hx : polynomial_variable_condition_1 2 x.1) (hy : polynomial_variable_condition_1 3 y.1) {k : ℕ} (h : k ≠ 1) : polynomial_variable_condition_1 k (compare_compatible_matrix_images x y k).1 := by
  rw [compare_compatible_matrix_images, ite_eq_right h]
  convert (hx.pow (k / 2 - k % 2)).mul (hy.pow (k % 2)) using 1
  omega

theorem integral_solution_of_inverse_matrices (h : ∀ f ∈ A, f.order ≤ 0 ∧ f.order ≠ -1) (hx : polynomial_variable_condition_1 2 x.1) (hy : polynomial_variable_condition_1 3 y.1) : ∀ (N : ℕ) (a : A),
    (∀ m ≤ -(N : ℤ), a.1.coeff m = 0) → ∃ c : ℕ → F, a = ∑ k ∈ range N, c k • compare_compatible_matrix_images x y k
  | 0, a, z => ⟨0, Subtype.ext (coeff_order_eq_zero.1 (z _ (h _ a.2).1))⟩
  | N + 1, a, z => by
    obtain ⟨c, e⟩ := integral_solution_of_inverse_matrices h hx hy N (a - a.1.coeff (-N) • compare_compatible_matrix_images x y N) fun m b => by
      by_cases n : N = 1
      · rw [compare_compatible_matrix_images, ite_eq_left n, smul_zero, sub_zero]
        by_contra u
        have := order_le_of_coeff_ne_zero u
        have := (h _ a.2).2
        exact ne_zero_of_coeff_ne_zero u (coeff_order_eq_zero.1 (z _ (by omega)))
      obtain ⟨u, v⟩ := leading_coordinate_iff_repr.1 (polynomial_variable_of_compare hx hy n)
      rw [Subalgebra.coe_sub, exists_integral_fraction_of_valuation_le_one]
      rcases b.lt_or_eq with b | rfl
      · simp [v m b, z m (by omega)]
      · simp [u]
    refine ⟨Function.update c N (a.1.coeff (-N)), ?_⟩
    rw [sum_range_succ, Function.update_self, sum_congr rfl fun k m => by rw [Function.update_of_ne (mem_range.1 m).ne], ← e,
      sub_add_cancel]

theorem exists_auxiliary_of_orbit_approximation [CharZero F] (h : laurent_genus_condition 1 A) : (∀ f ∈ A, f.order ≤ 0 ∧ f.order ≠ -1) ∧ ∃ (x y : A) (a b : F),
    polynomial_variable_condition_1 2 x.1 ∧ polynomial_variable_condition_1 3 y.1 ∧ y ^ 2 = x ^ 3 + algebraMap F A a * x + algebraMap F A b := by
  obtain ⟨k, e⟩ := Set.encard_eq_one.1 h.2.2
  have g : ∀ f ∈ A, f.order ≤ 0 ∧ f.order ≠ -1 := fun f m => ⟨h.2.1 f m, fun z => e.ge rfl _ (pow_mem m k) (by simp [z])⟩
  obtain rfl : 1 = k := e.le fun f m => (g f m).2
  have ex : ∀ k > 1, ∃ x : A, polynomial_variable_condition_1 k x.1 := fun k b => by
    obtain ⟨f, m, z⟩ : ∃ f ∈ A, f.order = -(k : ℤ) := by_contra fun n => b.ne' (e.le fun f m z => n ⟨f, m, z⟩)
    have n : f.coeff (-k) ≠ 0 := fun u => by
      rw [← z, coeff_order_eq_zero] at u
      simp [u] at z
      omega
    exact ⟨(f.coeff (-k))⁻¹ • ⟨f, m⟩, exists_integral_fraction_of_valuation_le_one _ (⟨f, m⟩ : A) ▸ leading_coordinate_iff_repr.2 ⟨by simp [n], fun i u => by simp [coeff_eq_zero_of_lt_order (z ▸ u)]⟩⟩
  obtain ⟨x, hx⟩ := ex 2 (by omega)
  obtain ⟨y, hy⟩ := ex 3 (by omega)
  obtain ⟨c, e⟩ := integral_solution_of_inverse_matrices g hx hy 6 (y ^ 2 - x ^ 3) fun m b => by
    obtain ⟨u, v⟩ := leading_coordinate_iff_repr.1 (hx.pow 3)
    obtain ⟨u', v'⟩ := leading_coordinate_iff_repr.1 (hy.pow 2)
    exact sub_eq_zero.2 (b.lt_or_eq.elim (fun b => (v' m b).trans (v m b).symm) fun b => b ▸ u'.trans u.symm)
  obtain ⟨s, t, r, integral_polynomial_hypothesis_of_aux_conditions, spe_100, finite_prime_condition_of_max_valuation_diff⟩ : ∃ s t r, c 5 = -2 * s ∧ c 3 = -2 * t ∧ c 4 = 3 * r - s ^ 2 :=
    ⟨-c 5 / 2, -c 3 / 2, (c 4 + c 5 ^ 2 / 4) / 3, by ring, by ring, by ring⟩
  refine ⟨g, x + r • x ^ 0, y + s • x + t • x ^ 0, c 2 + 2 * s * t - 3 * r ^ 2, c 0 + t ^ 2 - r ^ 3 - (c 2 + 2 * s * t - 3 * r ^ 2) * r,
    ?_, ?_, ?_⟩
  · rw [Subalgebra.coe_add, exists_integral_fraction_of_valuation_le_one]
    exact hx.add (hx.pow 0) two_pos r
  · rw [Subalgebra.coe_add, Subalgebra.coe_add, exists_integral_fraction_of_valuation_le_one, exists_integral_fraction_of_valuation_le_one]
    exact (hy.add hx (by omega) s).add (hx.pow 0) three_pos t
  simp [sum_range_succ, compare_compatible_matrix_images, integral_polynomial_hypothesis_of_aux_conditions, spe_100, finite_prime_condition_of_max_valuation_diff, Algebra.smul_def, map_ofNat] at e ⊢
  linear_combination e

theorem mat_100 {U : ℕ → E⸨X⸩} {e : ℕ → E} {M : ℕ} (h : ∀ k : ℕ, (∀ m < -(k : ℤ), (U k).coeff m = 0) ∧ (M ≤ k → (U k).coeff (-k) ≠ 0)) :
    ∀ N, (∀ m ≤ -(M : ℤ), (∑ k ∈ range (M + N), e k • U k).coeff m = 0) → ∀ k < N, e (M + k) = 0
  | N + 1, z, k, b => by
    have := z (-(M + N : ℕ)) (by omega)
    rw [← add_assoc, sum_range_succ] at this z
    rw [coeff_add, coeff_sum, sum_eq_zero fun i m => by rw [coeff_smul, (h i).1 _ (neg_lt_neg (Int.ofNat_lt.2 (mem_range.1 m))), smul_zero],
      zero_add] at this
    replace this := (mul_eq_zero.1 this).resolve_right ((h _).2 (by omega))
    exact (Nat.lt_succ_iff_lt_or_eq.1 b).elim (mat_100 h N (by simpa [this] using z) k) (· ▸ this)

variable {v : AbsoluteValue E ℝ} {k l : ℕ} {z w : E}

variable (v k z) in
structure WeightedIrreducibilityBounds : Prop where
  le : v z ≤ 2 ^ k
  int : IsNonarchimedean v → v z ≤ 1
theorem WeightedIrreducibilityBounds.mono (h : WeightedIrreducibilityBounds v k z) (a : k ≤ l := by norm_num) : WeightedIrreducibilityBounds v l z := ⟨h.1.trans (pow_le_pow_right₀ one_le_two a), h.2⟩
theorem WeightedIrreducibilityBounds.add (h : WeightedIrreducibilityBounds v k z) (h' : WeightedIrreducibilityBounds v k w) : WeightedIrreducibilityBounds v (k + 1) (z + w) :=
  ⟨(v.add_le _ _).trans (by rw [pow_succ]; linarith [h.1, h'.1]), fun n => (n _ _).trans (max_le (h.2 n) (h'.2 n))⟩
theorem WeightedIrreducibilityBounds.mul (h : WeightedIrreducibilityBounds v k z) (h' : WeightedIrreducibilityBounds v l w) : WeightedIrreducibilityBounds v (k + l) (z * w) := by
  constructor <;> rw [map_mul]
  exacts [(mul_le_mul h.1 h'.1 (v.nonneg _) (by positivity)).trans_eq (_root_.pow_add _ _ _).symm,
    fun n => mul_le_one₀ (h.2 n) (v.nonneg _) (h'.2 n)]
theorem WeightedIrreducibilityBounds.exi_106 (h : WeightedIrreducibilityBounds v k z) : WeightedIrreducibilityBounds v k (-z) := ⟨v.map_neg z ▸ h.1, v.map_neg z ▸ h.2⟩
theorem WeightedIrreducibilityBounds.eq (h : WeightedIrreducibilityBounds v k z) (e : z = w) : WeightedIrreducibilityBounds v k w := e ▸ h
theorem WeightedIrreducibilityBounds.fg_adjoin_and_is_transcendence_basis (h : WeightedIrreducibilityBounds v k z) (h' : WeightedIrreducibilityBounds v k w) : WeightedIrreducibilityBounds v (k + 1) (z - w) := sub_eq_add_neg z w ▸ h.add h'.exi_106
theorem analytic_bound_of_valuation_estimates (h : v z ≤ 1) : WeightedIrreducibilityBounds v 0 z := ⟨h, fun _ => h⟩
theorem WeightedIrreducibilityBounds.pow (h : WeightedIrreducibilityBounds v k z) : ∀ n, WeightedIrreducibilityBounds v (k * n) (z ^ n)
  | 0 => analytic_bound_of_valuation_estimates (by simp)
  | n + 1 => pow_succ z n ▸ (h.pow n).mul h
theorem cont_diff_at_sum_smul {ι : Type} (s : Finset ι) {f : ι → E} (h : ∀ i ∈ s, WeightedIrreducibilityBounds v k (f i)) : WeightedIrreducibilityBounds v (k + #s) (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact (analytic_bound_of_valuation_estimates (by simp)).mono
  | cons i s n ih =>
    rw [sum_cons, card_cons]
    exact ((h i (mem_cons_self _ _)).mono).add (ih fun j m => h j (mem_cons_of_mem m))
theorem weighted_irreducibility_of_special_linear (n : ℕ) : WeightedIrreducibilityBounds v n n := by simpa using cont_diff_at_sum_smul (v := v) (range n) fun _ _ => analytic_bound_of_valuation_estimates v.map_one.le

section
open PowerSeries
variable {p q : E⟦X⟧}
variable (v k p) in
def InvariantLieSubalgebra : Prop := ∀ i ≤ 6, WeightedIrreducibilityBounds v k (coeff i p)
theorem InvariantLieSubalgebra.mul (h : InvariantLieSubalgebra v k p) (h' : InvariantLieSubalgebra v l q) : InvariantLieSubalgebra v (k + l + 7) (p * q) := fun i a => by
  rw [PowerSeries.coeff_mul]
  exact (cont_diff_at_sum_smul _ fun j m => (h _ (by have := mem_antidiagonal.1 m; omega)).mul (h' _ (by have := mem_antidiagonal.1 m; omega))).mono
    (by simp; omega)
theorem InvariantLieSubalgebra.con_101 {i : ℕ} {c : E} (h : InvariantLieSubalgebra v k (PowerSeries.C c * (X ^ i * p) + X ^ (i + 1) * q)) (h' : InvariantLieSubalgebra v 7 p) (e : constantCoeff p = 1)
    (a : i ≤ 6 := by norm_num) : WeightedIrreducibilityBounds v k c ∧ InvariantLieSubalgebra v (k + 8) (X ^ (i + 1) * q) := by
  have b : WeightedIrreducibilityBounds v k c := by simpa [coeff_X_pow_mul', e] using h i a
  refine ⟨b, fun j u => ?_⟩
  have : WeightedIrreducibilityBounds v 7 (PowerSeries.coeff j (X ^ i * p)) := by
    rw [coeff_X_pow_mul']
    split_ifs
    exacts [h' _ (by omega), (analytic_bound_of_valuation_estimates (by simp)).mono]
  simpa using ((h j u).mono).fg_adjoin_and_is_transcendence_basis (b.mul this)

theorem homogenized_cubic_identity_1 {a b r s t : E} (hp : InvariantLieSubalgebra v 0 p) (hq : InvariantLieSubalgebra v 0 q) (p1 : constantCoeff p = 1) (bracket_quadratic_form_le : constantCoeff q = 1)
    (e : (q - .C s * X * p - .C t * X ^ 3) ^ 2 = (p - .C r * X ^ 2) ^ 3 + .C a * X ^ 4 * (p - .C r * X ^ 2) + .C b * X ^ 6) :
    WeightedIrreducibilityBounds v 200 (12 * r) ∧ WeightedIrreducibilityBounds v 700 (144 * a) ∧ WeightedIrreducibilityBounds v 2000 (1728 * b) := by
  have h0 : InvariantLieSubalgebra v 15 (q * q - p * p * p) := fun i u =>
    ((((hq.mul hq) i u).mono).fg_adjoin_and_is_transcendence_basis (((hp.mul hp).mul hp) i u)).eq (map_sub _ _ _).symm
  have m : ∀ {p}, InvariantLieSubalgebra v 0 p → InvariantLieSubalgebra v 7 p := fun h i u => (h i u).mono
  rw [show q * q - p * p * p = .C (2 * s) * (X ^ 1 * (p * q)) + X ^ (1 + 1) * (.C (-3 * r - s ^ 2) * (p * p) + X * (.C (2 * t) * q +
    X * (.C (3 * r ^ 2 + a - 2 * s * t) * p + X * (X * .C (b - r ^ 3 - a * r - t ^ 2))))) by
      simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat]; linear_combination e] at h0
  have n : ∀ (i : ℕ) (c g h : E⟦X⟧), X ^ i * (c * g + X * h) = c * (X ^ i * g) + X ^ (i + 1) * h := fun _ _ _ _ => by ring
  obtain ⟨a1, h⟩ := h0.con_101 (hp.mul hq) (by simp [p1, bracket_quadratic_form_le])
  rw [n] at h
  obtain ⟨a2, h⟩ := h.con_101 (hp.mul hp) (by simp [p1])
  rw [n] at h
  obtain ⟨a3, h⟩ := h.con_101 (m hq) bracket_quadratic_form_le
  rw [n] at h
  obtain ⟨le_one_sub_inv_mul, h⟩ := h.con_101 (m hp) p1
  have iterate_ack_le_higher_ack := h 6 le_rfl
  rw [← mul_assoc, ← pow_succ, coeff_mul_C, coeff_X_pow_self, one_mul] at iterate_ack_le_higher_ack
  have evr_100 : WeightedIrreducibilityBounds v 200 (12 * r) := by
    refine WeightedIrreducibilityBounds.eq ((((weighted_irreducibility_of_special_linear 4).mul a2).exi_106.mono (l := 199)).fg_adjoin_and_is_transcendence_basis (a1.pow 2).mono) ?_; push_cast; ring
  have blm_100 : WeightedIrreducibilityBounds v 700 (144 * a) := by
    refine WeightedIrreducibilityBounds.eq (((((weighted_irreducibility_of_special_linear 144).mul le_one_sub_inv_mul).mono (l := 698)).fg_adjoin_and_is_transcendence_basis ((weighted_irreducibility_of_special_linear 3).mul (evr_100.pow 2)).mono).add ((weighted_irreducibility_of_special_linear 72).mul (a1.mul a3)).mono) ?_
    push_cast; ring
  refine ⟨evr_100, blm_100, ?_⟩
  refine WeightedIrreducibilityBounds.eq (((((weighted_irreducibility_of_special_linear 1728).mul iterate_ack_le_higher_ack).mono (l := 1998)).add (evr_100.pow 3).mono).add
    ((blm_100.mul evr_100).mono.add ((weighted_irreducibility_of_special_linear 432).mul (a3.pow 2)).mono)) ?_
  push_cast; ring
end

theorem weighted_bounds_of_cubic {f g : E⸨X⸩} {a b r s t : E} (hf : polynomial_variable_condition_1 2 f) (hg : polynomial_variable_condition_1 3 g) (f1 : ∀ m, v (f.coeff m) ≤ 1)
    (g1 : ∀ m, v (g.coeff m) ≤ 1) (e : (g - C s * f - C t) ^ 2 = (f - C r) ^ 3 + C a * (f - C r) + C b) :
    WeightedIrreducibilityBounds v 200 (12 * r) ∧ WeightedIrreducibilityBounds v 700 (144 * a) ∧ WeightedIrreducibilityBounds v 2000 (1728 * b) := by
  have k : ∀ {n : ℕ} {f : E⸨X⸩}, polynomial_variable_condition_1 n f → (∀ m, v (f.coeff m) ≤ 1) → ∃ p, InvariantLieSubalgebra v 0 p ∧ PowerSeries.constantCoeff p = 1 ∧
      ofPowerSeries ℤ E p = ofPowerSeries ℤ E .X ^ n * f := fun {n f} h u => ⟨f.powerSeriesPart,
    fun i _ => analytic_bound_of_valuation_estimates (by simpa using u _), by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff, ← h.2, leadingCoeff_eq]; simp,
    by rw [LaurentSeries.ofPowerSeries_powerSeriesPart, h.1, ofPowerSeries_X, single_pow]; simp⟩
  obtain ⟨p, p1, p2, projection_eq_of_bracket_eq_zero⟩ := k hf f1
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := k hg g1
  refine homogenized_cubic_identity_1 (s := s) (t := t) p1 bracket_quadratic_form_le p2 definable_formula_exists_arrays (ofPowerSeries_injective (Γ := ℤ) ?_)
  simp only [map_mul, map_sub, map_add, map_pow, ofPowerSeries_C, projection_eq_of_bracket_eq_zero, eva_104]
  linear_combination ofPowerSeries ℤ E .X ^ 6 * e

variable [Algebra F E] {n : ℕ} {χ : Fin n → A →ₐ[F] E} {a b : F}

variable (χ x a b) in
def field_range_le_of_ratios_generate : Option (Option (Fin n)) → E
  | none => (144 * algebraMap F E a) ^ 3
  | some none => (1728 * algebraMap F E b) ^ 2
  | some (some i) => (12 * χ i x) ^ 6

theorem witt_constant_map_identity (ι : A →ₐ[F] E⸨X⸩) (c : F) : ι (algebraMap F A c) = C (algebraMap F E c) := by
  rw [ι.commutes, algebraMap_apply', PowerSeries.algebraMap_apply, ofPowerSeries_C]

variable (h : ∀ f ∈ A, f.order ≤ 0 ∧ f.order ≠ -1) (hx : polynomial_variable_condition_1 2 x.1) (hy : polynomial_variable_condition_1 3 y.1) {ι : A →ₐ[F] E⸨X⸩} {μ : E}
include h hx hy

theorem coordinate_representation_binop (mu_ne_zero : μ ≠ 0) (c : A →₀ E) (k : ℕ) : ∃ (N : ℕ) (d : ℕ → E),
    (c.sum fun a e => e • ι a) = ∑ j ∈ range (k + 1 + N), d j • μ ^ j • ι (compare_compatible_matrix_images x y j) ∧
      ∀ i, (c.sum fun a e => e * χ i a) = ∑ j ∈ range (k + 1 + N), d j * μ ^ j * χ i (compare_compatible_matrix_images x y j) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ u ∈ c.support, (-u.1.order).toNat ≤ N := ⟨_, fun u => le_sup (f := fun u : A => (-u.1.order).toNat)⟩
  choose! γ hγ using fun u (m : u ∈ c.support) => integral_solution_of_inverse_matrices h hx hy (k + 1 + N) u fun j t =>
    coeff_eq_zero_of_lt_order (by have := hN u m; omega)
  refine ⟨N, fun j => (∑ u ∈ c.support, c u * algebraMap F E (γ u j)) / μ ^ j, ?_, fun i => ?_⟩ <;>
    simp only [smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ mu_ne_zero), sum_smul, sum_mul] <;>
    refine (sum_congr rfl fun u m => ?_).trans sum_comm
  · simp only [congrArg ι (hγ u m), map_sum, Algebra.smul_def (γ _ _), map_mul, witt_constant_map_identity, smul_sum, C_mul_eq_smul, smul_smul]
  · simp only [congrArg (χ i) (hγ u m), map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, mul_sum, mul_assoc]

theorem exists_bounded_jet_polynomial (D : local_character_expansion_condition 1 χ v ι μ) (k : ℕ) (m : k ∈ Set.Icc 2 4) : ∃ (d : ℕ → E) (f : E⸨X⸩),
    f = ∑ j ∈ range k, d j • μ ^ j • ι (compare_compatible_matrix_images x y j) + μ ^ k • ι (compare_compatible_matrix_images x y k) ∧ polynomial_variable_condition_1 k f ∧
      (∀ m, v (f.coeff m) ≤ 1) ∧ ∀ i, v (∑ j ∈ range k, d j * μ ^ j * χ i (compare_compatible_matrix_images x y j) + μ ^ k * χ i (compare_compatible_matrix_images x y k)) ≤ 1 := by
  obtain ⟨mu_ne_zero, o, D⟩ := D
  have L : ∀ {k : ℕ} {u : A}, polynomial_variable_condition_1 k u.1 → polynomial_variable_condition_1 k (μ ^ k • ι u) := fun {k u} m => leading_coordinate_iff_repr.2 ⟨by
    rw [coeff_smul, ← m.1, ← (o u).1, ← leadingCoeff_eq, (o u).2, m.1, m.2]; simp [mu_ne_zero],
    fun j c => by rw [coeff_smul, coeff_eq_zero_of_lt_order (by rwa [(o u).1, m.1]), smul_zero]⟩
  obtain ⟨c, f, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed⟩ := D k m
  obtain ⟨N, d, d1, d2⟩ := coordinate_representation_binop (ι := ι) (χ := χ) h hx hy mu_ne_zero c k
  rw [← f1] at d1
  have U : ∀ j, ∀ m < -((j : ℕ) : ℤ), (μ ^ j • ι (compare_compatible_matrix_images x y j)).coeff m = 0 := fun j => by
    by_cases t : j = 1
    · simp [compare_compatible_matrix_images, t]
    · exact (leading_coordinate_iff_repr.1 (L (polynomial_variable_of_compare hx hy t))).2
  have U' := fun j (t : k ≤ j) => (leading_coordinate_iff_repr.1 (L (polynomial_variable_of_compare hx hy (k := j) (by have := m.1; omega)))).1
  have z := mat_100 (M := k + 1) (fun j => ⟨U j, fun t => (U' j (by omega)).trans_ne one_ne_zero⟩) N fun j t => by
    rw [← d1]; exact coeff_eq_zero_of_lt_order (by omega)
  rw [sum_range_add, sum_eq_zero (s := range N) fun j t => by rw [z j (mem_range.1 t), zero_smul], add_zero, sum_range_succ] at d1
  have d3 := (leading_coordinate_iff_repr.1 ⟨f2, map_ring_bifiltration_exp_mul_exp⟩).1
  rw [d1, coeff_add, coeff_sum, sum_eq_zero fun j t => by rw [coeff_smul, U j _ (by simpa using t), smul_zero], coeff_smul, U' k le_rfl,
    zero_add, smul_eq_mul, mul_one] at d3
  refine ⟨d, f, by rw [d1, d3, one_smul], ⟨f2, map_ring_bifiltration_exp_mul_exp⟩, lie_bracket_matrix_intertwine, fun i => le_of_eq_of_le ?_ (bracket_eq_zero_of_fixed i)⟩
  rw [d2, sum_range_add, sum_eq_zero (s := range N) fun j t => by rw [z j (mem_range.1 t), zero_mul, zero_mul], add_zero,
    sum_range_succ, d3, one_mul]

theorem weighted_irreducibility_of_ratios (e : y ^ 2 = x ^ 3 + algebraMap F A a * x + algebraMap F A b) (D : local_character_expansion_condition 1 χ v ι μ) (i) :
    WeightedIrreducibilityBounds v 4000 (μ ^ 12 * field_range_le_of_ratios_generate x χ a b i) := by
  obtain ⟨d, f, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := exists_bounded_jet_polynomial h hx hy D 2 (by simp)
  obtain ⟨d', g, g1, g2, lift_compatibility_of_intertwining, -⟩ := exists_bounded_jet_polynomial h hx hy D 3 (by simp)
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := weighted_bounds_of_cubic (a := μ ^ 4 * algebraMap F E a) (b := μ ^ 6 * algebraMap F E b) (r := d 0) (s := d' 2)
    (t := d' 0 - d' 2 * d 0) f2 g2 map_ring_bifiltration_exp_mul_exp lift_compatibility_of_intertwining (by
      have := congrArg ι e
      simp only [map_add, map_mul, map_pow, witt_constant_map_identity] at this
      simp [f1, g1, sum_range_succ, compare_compatible_matrix_images, ← C_mul_eq_smul, -C_apply]
      linear_combination C μ ^ 6 * this)
  rcases i with _ | _ | i
  · refine WeightedIrreducibilityBounds.eq ((s2.pow 3).mono) ?_; rw [field_range_le_of_ratios_generate]; ring
  · refine WeightedIrreducibilityBounds.eq ((mul_vec_eq_zero_of_det_ne_zero.pow 2).mono) ?_; rw [field_range_le_of_ratios_generate]; ring
  · refine WeightedIrreducibilityBounds.eq (((((weighted_irreducibility_of_special_linear 12).mul (analytic_bound_of_valuation_estimates (lie_bracket_matrix_intertwine i))).mono.fg_adjoin_and_is_transcendence_basis s1).pow 6).mono) ?_
    simp [field_range_le_of_ratios_generate, sum_range_succ, compare_compatible_matrix_images]
    ring

omit h hx hy [Algebra F E] in
theorem prime_parameter_growth_bound [NumberField E] {μ : InfinitePlace E → E} {ν : FinitePlace E → E} (mu_ne_zero : ∀ v, μ v ≠ 0) (h_loc_2383 : ∀ v, ν v ≠ 0)
    (fin : {v : FinitePlace E | v (ν v) ≠ 1}.Finite) {z : Fin 2 → E} (z0 : ∀ i, z i ≠ 0)
    (h : ∀ v i, WeightedIrreducibilityBounds v.1 k (μ v ^ 12 * z i)) (h' : ∀ v i, WeightedIrreducibilityBounds v.1 k (ν v ^ 12 * z i)) : logHeight z ≤ finrank ℚ E * k +
      12 * -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (ν v))) := by
  have p : ∀ v : AbsoluteValue E ℝ, 0 < ⨆ i, v (z i) := fun v => (v.pos (z0 0)).trans_le (Finite.le_ciSup (fun i => v (z i)) 0)
  have q : ∀ (v : AbsoluteValue E ℝ) (m : E) (c : ℝ), m ≠ 0 → (∀ i, v (m ^ 12 * z i) ≤ Real.exp c) →
      Real.log (⨆ i, v (z i)) ≤ c + -12 * Real.log (v m) := fun v m c m0 u => by
    rw [Real.log_le_iff_le_exp (p v), Real.exp_add, neg_mul, Real.exp_neg, ← Nat.cast_ofNat (n := 12), ← Real.log_pow,
      Real.exp_log (pow_pos (v.pos m0) _)]
    exact ciSup_le fun i => (le_mul_inv_iff₀' (pow_pos (v.pos m0) _)).2 (by simpa using u i)
  have p1 : ∀ v : InfinitePlace E, (⨆ i, v (z i)) ^ v.mult ≠ 0 := fun v => (pow_pos (p v.1) _).ne'
  have p2 : ∀ v : FinitePlace E, 0 < ⨆ i, v (z i) := fun v => p v.1
  have f : (fun v : FinitePlace E => Real.log (v (ν v))).support.Finite := fin.subset fun v m e => m (by simp [e])
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq (Function.ne_iff.2 ⟨0, z0 0⟩), Real.log_mul
    (prod_ne_zero_iff.2 fun v _ => p1 v) (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) p2).ne',
    Real.log_prod fun v _ => p1 v, Real.log_finprod p2, mul_neg, ← neg_mul, mul_add, ← add_assoc,
    ← InfinitePlace.sum_mult_eq, Nat.cast_sum, sum_mul, mul_sum, ← sum_add_distrib, mul_finsum]
  refine add_le_add (sum_le_sum fun v _ => ?_) (finsum_le_finsum' ((Set.finite_iUnion fun i =>
    FinitePlace.hasFiniteMulSupport (z0 i)).subset fun v m => by_contra fun u => m ?_) (f.subset (Function.support_mul_subset_right _ _))
    fun v => (q v.1 _ 0 (h_loc_2383 v) fun i => ((h' v i).2 v.add_le).trans_eq Real.exp_zero.symm).trans_eq (zero_add _))
  · rw [Real.log_pow, mul_left_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left (q v.1 _ k (mu_ne_zero v) fun i => (h v i).1.trans ((pow_le_pow_left₀ two_pos.le
      Real.exp_one_gt_two.le k).trans_eq (Real.exp_one_pow k))) (Nat.cast_nonneg _)
  · simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at u
    simp [u]

end w_arith.SmoothCurve_1.CyclicInvariantDivisor.is_admissible_scale_sequence
