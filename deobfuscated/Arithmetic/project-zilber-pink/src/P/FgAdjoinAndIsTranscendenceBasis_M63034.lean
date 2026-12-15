import P.PolynomialExpressionBoundMapOfMonomial_M04302
import P.ExistsMultipleOfEigenvalueMem_M29242

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.finite_encoding_bound
open Matrix Finset MatrixSubmoduleGeometry.N MvPolynomial

theorem coordinate_derivative_of_simple_root (q C : ℤ) {k : ℕ} (hk : k ≠ 0) :
    ∃ r : ℤ, r ∣ q ∧ q ∣ C * r ^ k ∧ ∀ t, q ∣ C * t ^ k → r ∣ t := by
  let I : Ideal ℤ :=
    { carrier := {t | q ∣ C * t ^ k}
      add_mem' := fun {a b} ha hb => by
        obtain ⟨g, a', b', hab, rfl, rfl⟩ : ∃ g a' b' : ℤ, IsCoprime a' b' ∧ a = g * a' ∧ b = g * b' := by
          obtain ⟨a', b', h1, h2, h3⟩ := extract_gcd a b
          exact ⟨_, a', b', (gcd_isUnit_iff _ _).1 h3, h1, h2⟩
        obtain ⟨x, y, e⟩ := hab.pow (m := k) (n := k)
        have : q ∣ C * g ^ k := by
          convert dvd_add (Dvd.dvd.mul_left ha x) (Dvd.dvd.mul_left hb y) using 1
          rw [mul_pow, mul_pow]; linear_combination -C * g ^ k * e
        show q ∣ _
        rw [← mul_add, mul_pow, ← mul_assoc]; exact this.mul_right _
      zero_mem' := by simp [hk]
      smul_mem' := fun c a ha => by
        show q ∣ _
        rw [smul_eq_mul, mul_pow, mul_left_comm]; exact Dvd.dvd.mul_left ha _ }
  refine ⟨Submodule.IsPrincipal.generator I, (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 ?_,
    Submodule.IsPrincipal.generator_mem I, fun t ht => (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 ht⟩
  exact (dvd_pow_self q hk).mul_left C

section Size
variable {σ : Type} {N : ℕ}

def tendsto_padic_of_pow_dvd_sub (N k : ℕ) (p : MvPolynomial σ ℤ) : Prop := PolynomialExpressionBound k ((N + 4) ^ k) p

theorem tendsto_padic_of_pow_dvd_sub.mono {a b : ℕ} {p : MvPolynomial σ ℤ} (h : tendsto_padic_of_pow_dvd_sub N a p) (hab : a ≤ b) : tendsto_padic_of_pow_dvd_sub N b p :=
  PolynomialExpressionBound.mono h hab (Nat.pow_le_pow_right (by omega) hab)
theorem tendsto_padic_of_pow_dvd_sub.X (i : σ) : tendsto_padic_of_pow_dvd_sub N 1 (X i) := (PolynomialExpressionBound.X i).mono le_rfl (by rw [pow_one]; omega)
theorem tendsto_padic_of_pow_dvd_sub.tendsto_of_flat_valuation_transfer : tendsto_padic_of_pow_dvd_sub N 0 (1 : MvPolynomial σ ℤ) := PolynomialExpressionBound.tendsto_of_flat_valuation_transfer
theorem tendsto_padic_of_pow_dvd_sub.mul {a b : ℕ} {p q : MvPolynomial σ ℤ} (hp : tendsto_padic_of_pow_dvd_sub N a p) (hq : tendsto_padic_of_pow_dvd_sub N b q) : tendsto_padic_of_pow_dvd_sub N (a + b) (p * q) :=
  (PolynomialExpressionBound.mul hp hq).mono le_rfl (pow_add _ _ _).ge
theorem tendsto_padic_of_pow_dvd_sub.fg_adjoin_and_is_transcendence_basis {a : ℕ} {p q : MvPolynomial σ ℤ} (hp : tendsto_padic_of_pow_dvd_sub N a p) (hq : tendsto_padic_of_pow_dvd_sub N a q) : tendsto_padic_of_pow_dvd_sub N (a + 1) (p - q) :=
  (PolynomialExpressionBound.fg_adjoin_and_is_transcendence_basis hp hq).mono (by omega) (by rw [pow_succ]; nlinarith [Nat.zero_le ((N + 4) ^ a)])
theorem tendsto_padic_of_pow_dvd_sub.pol_100 {ι : Type} [Fintype ι] {a j : ℕ} {p : ι → MvPolynomial σ ℤ} (hj : Fintype.card ι ≤ N ^ j)
    (h : ∀ i, tendsto_padic_of_pow_dvd_sub N a (p i)) : tendsto_padic_of_pow_dvd_sub N (a + j) (∑ i, p i) :=
  (PolynomialExpressionBound.pol_100 univ fun i _ => h i).mono (by omega) (by
    rw [sum_const, smul_eq_mul, pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (hj.trans (Nat.pow_le_pow_left (by omega) _)))
theorem tendsto_padic_of_pow_dvd_sub.small {k : ℕ} {p : MvPolynomial σ ℤ} (h : tendsto_padic_of_pow_dvd_sub N k p) (hk : k ≤ 2 * N + 9) :
    PolynomialExpressionBound ((N + 4) * (2 * N + 9)) (2 ^ ((N + 4) * (2 * N + 9))) p :=
  PolynomialExpressionBound.mono (h.mono hk) (Nat.le_mul_of_pos_left _ (by omega))
    (by rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

variable {n : Type} [Fintype n] [DecidableEq n] {a b : ℕ} {P Q : Matrix n n (MvPolynomial σ ℤ)}

def coordinate_transform_condition (k : ℕ) (P : Matrix n n (MvPolynomial σ ℤ)) : Prop := ∀ i j, tendsto_padic_of_pow_dvd_sub (Fintype.card n) k (P i j)

omit [DecidableEq n] in
theorem coordinate_transform_condition.mul (hP : coordinate_transform_condition a P) (hQ : coordinate_transform_condition b Q) : coordinate_transform_condition (a + b + 1) (P * Q) := fun i j =>
  tendsto_padic_of_pow_dvd_sub.pol_100 (pow_one _).ge fun k => (hP i k).mul (hQ k j)
omit [DecidableEq n] in
theorem coordinate_transform_condition.fg_adjoin_and_is_transcendence_basis (hP : coordinate_transform_condition a P) (hQ : coordinate_transform_condition a Q) : coordinate_transform_condition (a + 1) (P - Q) := fun i j => (hP i j).fg_adjoin_and_is_transcendence_basis (hQ i j)
omit [DecidableEq n] in
theorem coordinate_transform_condition.trace (hP : coordinate_transform_condition a P) : tendsto_padic_of_pow_dvd_sub (Fintype.card n) (a + 1) P.trace := tendsto_padic_of_pow_dvd_sub.pol_100 (pow_one _).ge fun k => hP k k
theorem coordinate_transform_condition.exists_base_coordinates_of_galois_stable_line {e : n × n → Matrix n n (MvPolynomial σ ℤ)} (he : ∀ p, coordinate_transform_condition 1 (e p)) (hP : coordinate_transform_condition a P) :
    coordinate_transform_condition (a + 4) (P - wei_100 e P) := fun i j => by
  refine ((hP i j).mono (by omega : a ≤ a + 1 + 2)).fg_adjoin_and_is_transcendence_basis ?_
  rw [wei_100, Matrix.sum_apply]
  exact tendsto_padic_of_pow_dvd_sub.pol_100 (by simp [sq]) fun p => (hP p.1 p.2).mul (he p i j)
theorem coordinate_transform_condition.pow (hP : coordinate_transform_condition 1 P) (k : ℕ) : coordinate_transform_condition (2 * k) (P ^ k) := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    exacts [tendsto_padic_of_pow_dvd_sub.tendsto_of_flat_valuation_transfer, PolynomialExpressionBound.exists_bounded_local_ideal_expansion _ _]
  | succ k ih => rw [pow_succ]; exact ih.mul hP
theorem coordinate_transform_condition.det (hP : coordinate_transform_condition 1 P) : tendsto_padic_of_pow_dvd_sub (Fintype.card n) (2 * Fintype.card n) P.det :=
  (PolynomialExpressionBound.det hP).mono (by omega) (by
    rw [pow_one, two_mul, pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))

end Size

variable {n : Type} [Fintype n] [DecidableEq n]

def transfer_of_algebraic_independent_images (N : ℕ) : ℕ := norm_sq_mul_pow_le_sum_of_squares ((N * N + (N * N + 3)) * (N * N) + 1) ((N + 4) * (2 * N + 9))

theorem spec {e b : n × n → Matrix n n ℤ} {u x a : Matrix n n ℤ} {q : ℤ} (hu : IsCoprime u.det q)
    (hl : ∀ p p', e p * e p' - e p' * e p = wei_100 e (e p * e p' - e p' * e p)) (hb : ∀ p, b p = wei_100 e (b p))
    (hn : ∀ p i j, q ∣ (u * e p - b p * u) i j) (hx : x = wei_100 e x) (ha : a = wei_100 e a) :
    ((∀ p, q ∣ (e p * x).trace) →
      q ∣ (2 ^ transfer_of_algebraic_independent_images (Fintype.card n)).factorial * (u * (a * x - x * a)).trace ^ transfer_of_algebraic_independent_images (Fintype.card n)) ∧
    ((∀ p i j, q ∣ (e p * x - x * e p) i j) → (∀ i j, q ∣ (x ^ Fintype.card n) i j) →
      q ∣ (2 ^ transfer_of_algebraic_independent_images (Fintype.card n)).factorial * (u * x).trace ^ transfer_of_algebraic_independent_images (Fintype.card n)) := by
  obtain ⟨v, v', wed_100⟩ := hu
  let μ := (n × n) ⊕ (n × n) ⊕ Fin 3
  let σ := Option (μ × n × n)
  let D : μ → Matrix n n ℤ := Sum.elim e (Sum.elim b ![u, x, a])
  let V : μ → Matrix n n (MvPolynomial σ ℤ) := fun k => of fun i j => X (some (k, i, j))
  have hV : ∀ k, coordinate_transform_condition 1 (V k) := fun k i j => tendsto_padic_of_pow_dvd_sub.X _
  let pt : σ → ℤ := fun o => o.elim v fun p => D p.1 p.2.1 p.2.2
  let φ : MvPolynomial σ ℤ →+* ℤ := (aeval pt).toRingHom
  have hφ : ∀ k, φ.mapMatrix (V k) = D k := fun k => Matrix.ext fun i j => aeval_X pt _
  have tr : ∀ {A : Type} [CommRing A] (ψ : MvPolynomial σ ℤ →+* A) (P : Matrix n n (MvPolynomial σ ℤ)),
      ψ P.trace = (ψ.mapMatrix P).trace := fun ψ P => by simp [Matrix.trace]
  have main : ∀ f k, tendsto_padic_of_pow_dvd_sub (Fintype.card n) k f → k ≤ 2 * Fintype.card n + 9 →
      (∀ (ψ : MvPolynomial σ ℤ →+* ℂ) (N : Submodule ℂ (Matrix n n ℂ)),
        (∀ E k, tendsto_padic_of_pow_dvd_sub (Fintype.card n) k E → k ≤ 2 * Fintype.card n + 9 → q ∣ φ E → ψ E = 0) →
        (∀ P k, coordinate_transform_condition k P → k ≤ 2 * Fintype.card n + 9 → (∀ i j, q ∣ φ.mapMatrix P i j) → ψ.mapMatrix P = 0) →
        (∀ w ∈ N, w ∈ Submodule.span ℂ (Set.range fun p => ψ.mapMatrix (V (.inl p)))) →
        (∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N) → IsUnit (ψ.mapMatrix (V (.inr (.inr 0)))).det →
        (∀ a ∈ N, ∃ b ∈ N, ψ.mapMatrix (V (.inr (.inr 0))) * a = b * ψ.mapMatrix (V (.inr (.inr 0)))) →
        ψ.mapMatrix (V (.inr (.inr 1))) ∈ N → ψ.mapMatrix (V (.inr (.inr 2))) ∈ N → ψ f = 0) →
      q ∣ (2 ^ transfer_of_algebraic_independent_images (Fintype.card n)).factorial * φ f ^ transfer_of_algebraic_independent_images (Fintype.card n) := fun f k hf hk H => by
    obtain ⟨c, c0, c1, c2⟩ := effective_nullstellensatz_int _ {E | PolynomialExpressionBound _ _ E ∧ q ∣ φ E} f (fun E hE => hE.1) (hf.small hk) fun z hz => by
      let ψ : MvPolynomial σ ℤ →+* ℂ := (aeval z).toRingHom
      have t1 : ∀ E k, tendsto_padic_of_pow_dvd_sub (Fintype.card n) k E → k ≤ 2 * Fintype.card n + 9 → q ∣ φ E → ψ E = 0 :=
        fun E k h1 h2 h3 => hz E ⟨h1.small h2, h3⟩
      have t2 : ∀ P k, coordinate_transform_condition k P → k ≤ 2 * Fintype.card n + 9 → (∀ i j, q ∣ φ.mapMatrix P i j) → ψ.mapMatrix P = 0 :=
        fun P k h1 h2 h3 => Matrix.ext fun i j => t1 _ k (h1 i j) h2 (h3 i j)
      have matrix_submodule_bound_combined : ∀ P k, coordinate_transform_condition k P → k ≤ 4 → φ.mapMatrix P = wei_100 e (φ.mapMatrix P) →
          ψ.mapMatrix P ∈ bou_100 fun p => ψ.mapMatrix (V (.inl p)) := fun P k h1 h2 h3 => by
        have := t2 _ _ (coordinate_transform_condition.exists_base_coordinates_of_galois_stable_line (fun p => hV (.inl p)) h1) (by omega) fun i j => by
          rw [map_sub, map_matrix_preserves_product, show (fun p => φ.mapMatrix (V (.inl p))) = e from funext fun p => hφ _, ← h3, sub_self]
          exact dvd_zero q
        rwa [map_sub, map_matrix_preserves_product, sub_eq_zero] at this
      refine H ψ _ t1 t2 (fun w => mem_span_of_mem_bounded) (fun a ha b hb => commutator_mem_of_mem_span ?_ (mem_span_of_mem_bounded ha) (mem_span_of_mem_bounded hb)) ?_
        (fun a ha => intertwining_mem_span _ ?_ (mem_span_of_mem_bounded ha)) (matrix_submodule_bound_combined _ 1 (hV _) (by omega) (by rw [hφ]; exact hx))
        (matrix_submodule_bound_combined _ 1 (hV _) (by omega) (by rw [hφ]; exact ha))
      · rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
        simpa only [map_sub, map_mul] using matrix_submodule_bound_combined _ _ (((hV (.inl p)).mul (hV (.inl p'))).fg_adjoin_and_is_transcendence_basis ((hV (.inl p')).mul
          (hV (.inl p)))) le_rfl (by simp only [map_sub, map_mul, hφ]; exact hl p p')
      · have := t1 _ _ (((tendsto_padic_of_pow_dvd_sub.X none).mul (hV (.inr (.inr 0))).det).fg_adjoin_and_is_transcendence_basis (tendsto_padic_of_pow_dvd_sub.tendsto_of_flat_valuation_transfer.mono (Nat.zero_le _))) (by omega)
          ⟨-v', by
            rw [map_sub, map_mul, map_one, RingHom.map_det, hφ, show φ (X none) = v from aeval_X pt _]
            change v * u.det - 1 = _
            linear_combination wed_100⟩
        rw [map_sub, map_mul, map_one, RingHom.map_det, sub_eq_zero] at this
        exact IsUnit.of_mul_eq_one_right _ this
      · rintro _ ⟨p, rfl⟩
        refine ⟨_, matrix_submodule_bound_combined _ 1 (hV (.inr (.inl p))) (by omega) (by rw [hφ]; exact hb p), ?_⟩
        have := t2 _ _ (((hV (.inr (.inr 0))).mul (hV (.inl p))).fg_adjoin_and_is_transcendence_basis ((hV (.inr (.inl p))).mul
          (hV (.inr (.inr 0))))) (by omega) (by simp only [map_sub, map_mul, hφ]; exact hn p)
        rwa [map_sub, map_mul, map_mul, sub_eq_zero] at this
    have hc : norm_sq_mul_pow_le_sum_of_squares (Fintype.card σ) ((Fintype.card n + 4) * (2 * Fintype.card n + 9)) = transfer_of_algebraic_independent_images (Fintype.card n) := by
      simp [transfer_of_algebraic_independent_images, σ, μ]
    rw [hc] at c1 c2
    exact (c2 pt q fun E hE => hE.2).trans (mul_dvd_mul_right
      (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 c0) c1))) _)
  constructor
  · intro h
    have := main _ _ ((hV (.inr (.inr 0))).mul (((hV (.inr (.inr 2))).mul (hV (.inr (.inr 1)))).fg_adjoin_and_is_transcendence_basis
      ((hV (.inr (.inr 1))).mul (hV (.inr (.inr 2)))))).trace (by omega) fun ψ N t1 _ sp lie u0 u1 hx' ha' => by
        simp only [tr, map_sub, map_mul]
        refine commutator_invariant_under_normalizer lie u0 u1 ha' hx' fun w hw => trace_mul_eq_zero_of_mem_span ?_ (sp w hw)
        rintro _ ⟨p, rfl⟩
        simpa only [tr, map_mul] using t1 _ _ ((hV (.inl p)).mul (hV (.inr (.inr 1)))).trace (by omega)
          (by simp only [tr, map_mul, hφ]; exact h p)
    simp only [tr, map_sub, map_mul, hφ] at this
    exact this
  · intro h h'
    have := main _ _ ((hV (.inr (.inr 0))).mul (hV (.inr (.inr 1)))).trace (by omega)
      fun ψ N _ t2 sp _ u0 u1 hx' _ => by
        simp only [tr, map_mul]
        refine trace_mul_nilpotent_eq_zero u0 u1 hx' (fun w hw => sub_eq_zero.1 (commutator_mem_of_mem_span (W := ⊥) ?_ (sp w hw)
          (Submodule.mem_span_singleton_self _))) ⟨Fintype.card n, ?_⟩
        · rintro _ ⟨p, rfl⟩ _ rfl
          simpa only [map_sub, map_mul, Submodule.mem_bot] using t2 _ _ (((hV (.inl p)).mul (hV (.inr (.inr 1)))).fg_adjoin_and_is_transcendence_basis
            ((hV (.inr (.inr 1))).mul (hV (.inl p)))) (by omega) (by simp only [map_sub, map_mul, hφ]; exact h p)
        · rw [← map_pow]
          exact t2 _ _ ((hV (.inr (.inr 1))).pow _) (by omega) (by simp only [map_pow, hφ]; exact h')
    simp only [tr, map_mul, hφ] at this
    exact this

def extension_test_set (N : ℕ) : ℕ := 2 ^ transfer_of_algebraic_independent_images N + N + (transfer_of_algebraic_independent_images N + 2) ^ 2

theorem ten_variable_degree_induction {W : Submodule ℚ (Matrix n n ℚ)} {U δ q} (h : CubicSplittingHeightData W U δ q) (q0 : q ≠ 0) {x} (hx : cartier_operator_of_perfect_field x ∈ W)
    (ht : ∀ w, cartier_operator_of_perfect_field w ∈ W → q ∣ (w * x).trace) : ∃ r, r ∣ q ∧ (∀ i j, r ∣ x i j) ∧
      (IsUnit r → q ∣ ((extension_test_set (Fintype.card n)).factorial * δ) ^ extension_test_set (Fintype.card n)) := by
  obtain ⟨e, e1, e2, spe_100⟩ := valuation_comparison_of_linear_forms W
  have exists_integral_commutator_expansion : ∀ a b, cartier_operator_of_perfect_field a ∈ W → cartier_operator_of_perfect_field b ∈ W → cartier_operator_of_perfect_field (a * b - b * a) ∈ W := fun a b ha hb => by
    rw [map_sub, map_mul, map_mul]; exact h.lie _ ha _ hb
  choose b evr_100 blm_100 using fun u hu p => h.exists_spanning_field_generators u hu _ (e1 p)
  have sp := fun r (hr : r ∣ q) u (hu : u ∈ U) a (ha : cartier_operator_of_perfect_field a ∈ W) =>
    spec (e := e) (x := x) (a := a) ((h.unit u hu).of_isCoprime_of_dvd_right hr)
      (fun p p' => e2 _ (exists_integral_commutator_expansion _ _ (e1 p) (e1 p'))) (fun p => e2 _ (evr_100 u hu p)) (fun p i j => hr.trans (blm_100 u hu p i j))
      (e2 x hx) (e2 a ha)
  clear evr_100 blm_100
  have hK : transfer_of_algebraic_independent_images (Fintype.card n) ≠ 0 := Nat.succ_ne_zero _
  have c1 : 2 ^ transfer_of_algebraic_independent_images (Fintype.card n) ≤ extension_test_set (Fintype.card n) := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have c2 : Fintype.card n ≤ extension_test_set (Fintype.card n) := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have curve_point_vanishing_of_fiber_hypotheses : (transfer_of_algebraic_independent_images (Fintype.card n) + 2) ^ 2 ≤ extension_test_set (Fintype.card n) := Nat.le_add_left _ _
  have d1 := Int.natCast_dvd_natCast.2 (Nat.factorial_dvd_factorial c1)
  have d2 := Int.natCast_dvd_natCast.2 (Nat.factorial_dvd_factorial c2)
  generalize transfer_of_algebraic_independent_images (Fintype.card n) = K at *
  generalize extension_test_set (Fintype.card n) = c at *
  obtain ⟨bracket_quadratic_form_le, a1, a2, a3⟩ := coordinate_derivative_of_simple_root q (2 ^ K).factorial hK
  obtain ⟨definable_formula_exists_arrays, evr_100, blm_100, def_100⟩ := coordinate_derivative_of_simple_root bracket_quadratic_form_le δ one_ne_zero
  obtain ⟨eva_104, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := coordinate_derivative_of_simple_root definable_formula_exists_arrays (Fintype.card n).factorial one_ne_zero
  obtain ⟨definable_exists_finite_coefficient_data, g1, g2, lift_compatibility_of_intertwining⟩ := coordinate_derivative_of_simple_root eva_104 (2 ^ K).factorial hK
  obtain ⟨normal_level_polynomial_bound, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := coordinate_derivative_of_simple_root definable_exists_finite_coefficient_data δ one_ne_zero
  simp only [pow_one] at blm_100 def_100 f2 map_ring_bifiltration_exp_mul_exp mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have s1 : ∀ p i j, definable_formula_exists_arrays ∣ (e p * x - x * e p) i j := fun p i j => def_100 _ (h.sep bracket_quadratic_form_le a1 _ (exists_integral_commutator_expansion _ _ (e1 p) hx)
    (fun u hu => a3 _ ((sp q dvd_rfl u hu _ (e1 p)).1 fun p => ht _ (e1 p))) i j)
  obtain ⟨m, cc, m0, hm⟩ := h.exists_integral_commutator_expansion spe_100 hx
  have h3 : eva_104 ∣ q := f1.trans (evr_100.trans a1)
  have s2 : ∀ i j, eva_104 ∣ (x ^ Fintype.card n) i j := fun i j => map_ring_bifiltration_exp_mul_exp _ (commutator_divisibility (fun p => e2 _ (e1 p))
    (ne_zero_of_dvd_ne_zero q0 (evr_100.trans a1)) (fun p => e2 _ (exists_integral_commutator_expansion _ _ hx (e1 p))) s1 m0 hm i j)
  refine ⟨normal_level_polynomial_bound, shifted_commutator_sandwich_eq_zero.trans (g1.trans h3), fun i j => ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ (h.sep definable_exists_finite_coefficient_data (g1.trans h3) x hx (fun u hu => lift_compatibility_of_intertwining _
    ((sp eva_104 h3 u hu x hx).2 (fun p i j => f1.trans (s1 p i j)) s2)) i j), fun hu => ?_⟩
  have integral_base_of_positive_level : definable_exists_finite_coefficient_data ∣ δ := (hu.dvd_mul_right).1 mul_106
  have matrix_submodule_bound_combined : eva_104 ∣ c.factorial * δ ^ K := g2.trans (mul_dvd_mul d1 (pow_dvd_pow_of_dvd integral_base_of_positive_level _))
  have t1 : bracket_quadratic_form_le ∣ δ * (c.factorial * (c.factorial * δ ^ K)) := blm_100.trans (mul_dvd_mul_left _ (f2.trans (mul_dvd_mul d2 matrix_submodule_bound_combined)))
  refine (a2.trans (mul_dvd_mul d1 (pow_dvd_pow_of_dvd t1 _))).trans ?_
  rw [show (c.factorial : ℤ) * (δ * (c.factorial * (c.factorial * δ ^ K))) ^ K =
    (c.factorial : ℤ) ^ (2 * K + 1) * δ ^ (K * K + K) by ring, mul_pow]
  exact mul_dvd_mul (pow_dvd_pow _ (by nlinarith)) (pow_dvd_pow _ (by nlinarith))

theorem prime_specialization_of_uniformizer (W : Submodule ℚ (Matrix n n ℚ)) (δ : ℤ) (k : ℕ) : ∀ U q x, q.natAbs = k → CubicSplittingHeightData W U δ q → q ≠ 0 →
    cartier_operator_of_perfect_field x ∈ W → (∀ w, cartier_operator_of_perfect_field w ∈ W → q ∣ (w * x).trace) →
    ∀ i j, q ∣ ((extension_test_set (Fintype.card n)).factorial * δ) ^ extension_test_set (Fintype.card n) * x i j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U q x hk h q0 hx ht i j
    obtain ⟨r, ⟨q', rfl⟩, r2, add_le_mul_add_div⟩ := ten_variable_degree_induction h q0 hx ht
    by_cases hr : IsUnit r
    · exact (add_le_mul_add_div hr).mul_right _
    choose y hy using r2
    obtain rfl : x = r • of y := Matrix.ext hy
    have tendsto_inv_pow_at_top_zero : r ≠ 0 := left_ne_zero_of_mul q0
    have h_loc_13298 : q' ≠ 0 := right_ne_zero_of_mul q0
    have lt : q'.natAbs < k := by
      rw [← hk, Int.natAbs_mul]
      have := mt Int.isUnit_iff_natAbs_eq.2 hr
      have := Int.natAbs_pos.2 tendsto_inv_pow_at_top_zero
      have := Int.natAbs_pos.2 h_loc_13298
      nlinarith [show 2 ≤ r.natAbs by omega]
    have := ih _ lt _ q' (of y) rfl (h.mono (dvd_mul_left q' r)) h_loc_13298
      (by rwa [real_coordinate_scaling, Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 tendsto_inv_pow_at_top_zero)] at hx)
      (fun w hw => by
        have := ht w hw
        rwa [mul_smul_comm, trace_smul, smul_eq_mul, mul_dvd_mul_iff_left tendsto_inv_pow_at_top_zero] at this) i j
    rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_dvd_mul_left r this

end PolynomialMatrix_4.finite_encoding_bound
