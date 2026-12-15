import P.ComplexBaseFiberFamily_M23978
import P.ExistsBoundedCounterexampleCondition_M25243

namespace ArithmeticAnalysis

variable {σ α β γ S : Type} [Fintype σ] [Fintype α] [Fintype β] [Fintype γ] [Fintype S] {k m : ℕ}
  (X : ComplexBaseFiberFamily σ α β γ S k m)

private theorem prod_units_zpow_ne_zero (d : σ →₀ ℕ) (ξ : σ → ℂ) : prod_units_zpow d ξ ≠ 0 := Complex.exp_ne_zero _

private theorem bounded_polynomial_representation_prod {ι : Type} [Fintype ι] {H : Set (σ → ℂ)} {F : ι → (σ → ℂ) → ℂ}
    (h : ∀ i, ∃ B, has_bounded_polynomial_representation_1 H B (F i)) : ∃ B, has_bounded_polynomial_representation_1 H B fun ξ => ∏ i, F i ξ := by
  choose B hB using h
  obtain ⟨A, hA⟩ := Finite.exists_le B
  exact ⟨_, has_bounded_polynomial_representation_1.witt_filtration_finset_prod fun i _ => (hB i).mono (hA i)⟩

private theorem norm_shifted_unit_product_le (d : σ →₀ ℕ) (ξ : σ → ℂ) {B : ℕ} (hB : 0 < B) {t : ℂ} (ht : t.im = -1 / B) :
    ‖prod_units_zpow d fun j => ξ j + t‖ ≤ ‖prod_units_zpow d ξ‖ * Real.exp Real.pi ^ d.degree := by
  have b : (1 : ℝ) ≤ B := by exact_mod_cast hB
  rw [prod_units_zpow_translate, norm_mul, norm_pow, Complex.norm_exp]
  gcongr
  have : (Real.pi * Complex.I * t).re = Real.pi / B := by simp [ht]; ring
  rw [this]
  exact div_le_self Real.pi_pos.le b

private theorem has_bounded_polynomial_representation_1.differentiable_polynomial_along_line {H : Set (σ → ℂ)} {B : ℕ} {F : (σ → ℂ) → ℂ} (h : has_bounded_polynomial_representation_1 H B F)
    (hH : IsOpen H) {ξ : σ → ℂ} (hξ : ξ ∈ H) (v : σ → ℂ) : DifferentiableAt ℂ (fun t : ℂ => F (ξ + t • v)) 0 := by
  obtain ⟨a, ha, -⟩ := h
  exact DifferentiableAt.comp (g := F) 0 (by simpa using (ha.analytic_on_nhd_value hH ξ hξ).differentiableAt) (by fun_prop)

private theorem has_deriv_at_of_product {G f : ℂ → ℂ} {c : ℂ} (hG : DifferentiableAt ℂ G 0) (period_function_space : G 0 ≠ 0)
    (hf : DifferentiableAt ℂ f 0) (h : HasDerivAt (fun t => G t * f t) (c * (G 0 * f 0)) 0) :
    HasDerivAt f ((c - deriv G 0 / G 0) * f 0) 0 := by
  have e := (hG.hasDerivAt.fun_mul hf.hasDerivAt).unique h
  convert hf.hasDerivAt using 1
  field_simp
  linear_combination -e

omit [Fintype γ] [Fintype S] in
private theorem ComplexBaseFiberFamily.indexed_complex_term_bound (e : ℕ) (s : S) (o) :
    ∃ B, has_bounded_polynomial_representation_1 X.domain B fun ξ => X.complex_base_fiber_tuple_term (k * e) (m * e) e s ξ o := by
  cases o with
  | none =>
    obtain ⟨B, h⟩ := X.exists_bound_scaled_gram_form s
    exact ⟨_, (h.pow e).congr fun ξ _ => by simp [ComplexBaseFiberFamily.complex_base_fiber_tuple_term, mul_pow, pow_mul]⟩
  | some u =>
    obtain ⟨A, h₁⟩ := bounded_polynomial_representation_prod fun i => X.left_witness s (u.1 i)
    obtain ⟨B, h₂⟩ := bounded_polynomial_representation_prod fun i => X.right_witness s (u.2 i)
    exact ⟨_, (h₁.mul h₂).congr fun ξ _ => by simp [ComplexBaseFiberFamily.complex_base_fiber_tuple_term, Finset.prod_mul_distrib, mul_left_comm]⟩

omit [Fintype γ] [Fintype S] in
private theorem ComplexBaseFiberFamily.exists_nonzero_form_scalar (e : ℕ) {s s' : S} {ξ coordinate_values : σ → ℂ} (h : ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
    X.base s ξ = c • X.base s' coordinate_values ∧ X.fibre s ξ = d • X.fibre s' coordinate_values ∧ X.form s ξ = c ^ k * d ^ m * X.form s' coordinate_values) :
    ∃ c : ℂ, c ≠ 0 ∧ X.complex_base_fiber_tuple_term (k * e) (m * e) e s ξ = c • X.complex_base_fiber_tuple_term (k * e) (m * e) e s' coordinate_values := by
  obtain ⟨c, d, hc, hd, h₁, h₂, h₃⟩ := h
  have n := prod_units_zpow_ne_zero X.denominator ξ
  have n' := prod_units_zpow_ne_zero X.denominator coordinate_values
  refine ⟨(prod_units_zpow X.denominator ξ / prod_units_zpow X.denominator coordinate_values) ^ (m * e) * c ^ (k * e) * d ^ (m * e),
    by positivity, funext fun o => ?_⟩
  cases o <;>
  · simp only [ComplexBaseFiberFamily.complex_base_fiber_tuple_term, h₁, h₂, h₃, Option.elim, Pi.smul_apply, smul_eq_mul, mul_pow, div_pow,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    field_simp

omit [Fintype γ] [Fintype S] in
private theorem ComplexBaseFiberFamily.norm_indexed_term_le (K L e : ℕ) (s : S) {ξ : σ → ℂ} {C : ℝ} (hC : 1 ≤ C)
    (h₁ : ∀ a, ‖X.base s ξ a‖ ≤ C) (h₂ : ∀ b, ‖X.fibre s ξ b‖ ≤ C) (h₃ : ‖X.form s ξ‖ ≤ C) :
    ‖X.complex_base_fiber_tuple_term K L e s ξ‖ ≤ ‖prod_units_zpow X.denominator ξ‖ ^ L * C ^ (K + L + e) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun o => ?_
  rw [ComplexBaseFiberFamily.complex_base_fiber_tuple_term, norm_mul, norm_pow]
  gcongr
  cases o with
  | none =>
    rw [Option.elim, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) h₃ e).trans (pow_le_pow_right₀ hC (by omega))
  | some u =>
    rw [Option.elim, norm_mul, norm_prod, norm_prod]
    calc _ ≤ (∏ _i : Fin K, C) * ∏ _i : Fin L, C := by gcongr <;> simp [h₁, h₂]
      _ = C ^ (K + L) := by simp [pow_add]
      _ ≤ _ := pow_le_pow_right₀ hC (by omega)

omit [Fintype γ] [Fintype S] in
theorem ComplexBaseFiberFamily.denominator_norm_pow_le (K L e : ℕ) (s : S) {ξ : σ → ℂ} (hξ : ξ ∈ X.reduced) :
    ‖prod_units_zpow X.denominator ξ‖ ^ L ≤ 2 ^ (K + L) * ‖X.complex_base_fiber_tuple_term K L e s ξ ∘ some‖ := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := X.lower s ξ hξ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (fun _ => a, fun _ => b)) (by positivity))
  simp only [Function.comp, ComplexBaseFiberFamily.complex_base_fiber_tuple_term, Option.elim, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_mul, norm_pow]
  calc _ = 2 ^ (K + L) * (‖prod_units_zpow X.denominator ξ‖ ^ L * ((1 / 2) ^ K * (1 / 2) ^ L)) := by
        rw [← pow_add, mul_left_comm, ← mul_pow]
        simp
    _ ≤ _ := by gcongr

omit [Fintype γ] in
theorem ComplexBaseFiberFamily.exists_larger_reduced_system (e A : ℕ) : ∃ B, A ≤ B ∧ ∃ Y : System σ _ S B, Y.domain = X.domain ∧
    Y.reduced = X.reduced ∧ Y.value = X.complex_base_fiber_tuple_term (k * e) (m * e) e := by
  obtain ⟨R, C, U, -, hU, hR, hC⟩ := X.upper
  choose E hE using fun p : S × _ => X.indexed_complex_term_bound e p.1 p.2
  obtain ⟨E₀, h_loc_16118⟩ := Finite.exists_le E
  obtain ⟨T, hT⟩ := exists_nat_ge
    ((Real.exp Real.pi ^ X.denominator.degree) ^ (m * e) * max C 1 ^ (k * e + m * e + e) * 2 ^ (k * e + m * e))
  refine ⟨A + 1 + Fintype.card σ + Fintype.card S + R + E₀ + T, by omega,
    { domain := X.domain
      reduced := X.reduced
      value := X.complex_base_fiber_tuple_term (k * e) (m * e) e
      pos := by omega
      card_sym_square_le := by omega
      finite_and_card_torsion_phase_le := by omega
      isOpen := X.isOpen
      isPreconnected := X.isPreconnected
      differential_identity := X.differential_identity
      sub_add_mem_lattice_of_weierstrass_eq := X.sub_add_mem_lattice_of_weierstrass_eq
      exists_bound_on_forms := fun s o => (hE (s, o)).mono ((h_loc_16118 _).trans (by omega))
      conjugate := fun s s' ξ hξ => (X.conjugate s s' ξ hξ).imp fun _ h => ⟨h.1, X.exists_nonzero_form_scalar e h.2⟩
      reduce := fun s ξ hξ => (X.reduce s ξ hξ).imp fun _ h => h.imp fun _ h => ⟨h.1, X.exists_nonzero_form_scalar e h.2⟩
      lower := fun ξ hξ t ht => ?_ }, rfl, rfl, rfl⟩
  have mem := hR ξ hξ _ (by omega) t ht
  refine ⟨hU mem, fun s => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hC s _ mem
  have l₁ := X.norm_indexed_term_le (k * e) (m * e) e s (le_max_right C 1) (fun a => le_max_of_le_left (h₁ a))
    (fun b => le_max_of_le_left (h₂ b)) (le_max_of_le_left h₃)
  have l₂ := norm_shifted_unit_product_le X.denominator ξ (by omega) ht
  have l₃ := X.denominator_norm_pow_le (k * e) (m * e) e s hξ
  have l₄ : ‖X.complex_base_fiber_tuple_term (k * e) (m * e) e s ξ ∘ some‖ ≤ ‖X.complex_base_fiber_tuple_term (k * e) (m * e) e s ξ‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun u => norm_le_pi_norm _ (some u)
  calc _ ≤ (‖prod_units_zpow X.denominator ξ‖ * Real.exp Real.pi ^ X.denominator.degree) ^ (m * e) *
        max C 1 ^ (k * e + m * e + e) := l₁.trans (by gcongr)
    _ ≤ 2 ^ (k * e + m * e) * ‖X.complex_base_fiber_tuple_term (k * e) (m * e) e s ξ‖ *
        (Real.exp Real.pi ^ X.denominator.degree) ^ (m * e) * max C 1 ^ (k * e + m * e + e) := by
      rw [mul_pow]
      gcongr
      exact l₃.trans (by gcongr)
    _ = _ * ‖X.complex_base_fiber_tuple_term (k * e) (m * e) e s ξ‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hT.trans (Nat.cast_le.2 (by omega))) (norm_nonneg _)

omit [Fintype γ] [Fintype S] in
theorem ComplexBaseFiberFamily.period_variation_of_differentiability {K L : ℕ} (hK : K ≠ 0) (hL : L ≠ 0) (e : ℕ) (s : S) {ξ v : σ → ℂ}
    (hξ : ξ ∈ X.reduced) {c : ℂ} (h : ∀ u, HasDerivAt (fun t : ℂ => X.complex_base_fiber_tuple_term K L e s (ξ + t • v) (some u))
      (c * X.complex_base_fiber_tuple_term K L e s ξ (some u)) 0) : v = 0 := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL
  obtain ⟨⟨a₀, ha⟩, b₀, hb⟩ := X.lower s ξ hξ
  have mem := X.differential_identity hξ
  have a0 : X.base s ξ a₀ ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le ha)
  have exi_122 : X.fibre s ξ b₀ ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le hb)
  have n := prod_units_zpow_ne_zero X.denominator
  have deriv_adjoint_exponential : DifferentiableAt ℂ (fun t : ℂ => prod_units_zpow X.denominator (ξ + t • v)) 0 := by
    unfold prod_units_zpow
    fun_prop
  have dA (a) : DifferentiableAt ℂ (fun t : ℂ => X.base s (ξ + t • v) a) 0 :=
    (X.left_witness s a).choose_spec.differentiable_polynomial_along_line X.isOpen mem v
  have h_le_1636 (b) : DifferentiableAt ℂ (fun t : ℂ => X.fibre s (ξ + t • v) b) 0 := by
    simpa only [mul_div_cancel_left₀ _ (n _)] using
      ((X.right_witness s b).choose_spec.differentiable_polynomial_along_line X.isOpen mem v).fun_div deriv_adjoint_exponential (n _)
  have key (i j : ℕ) {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0) := has_deriv_at_of_product (c := c)
    (((deriv_adjoint_exponential.fun_pow (L + 1)).fun_mul ((dA a₀).fun_pow i)).fun_mul ((h_le_1636 b₀).fun_pow j)) (by simp [n, a0, exi_122]) hf
  have hA (a) := key K (L + 1) (dA a) (by
    convert h (Fin.cons a fun _ => a₀, fun _ => b₀) using 2 <;>
    · simp [ComplexBaseFiberFamily.complex_base_fiber_tuple_term, Fin.prod_univ_succ]
      ring)
  have hB (b) := key (K + 1) L (h_le_1636 b) (by
    convert h (fun _ => a₀, Fin.cons b fun _ => b₀) using 2 <;>
    · simp [ComplexBaseFiberFamily.complex_base_fiber_tuple_term, Fin.prod_univ_succ]
      ring)
  simp only [zero_smul, add_zero] at hA hB
  exact X.abs_diff_bound s ξ hξ _ _ v hA hB

end ArithmeticAnalysis
