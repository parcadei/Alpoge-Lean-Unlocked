import P.AutomorphicNormDifference_M79515
import P.WeightedProductBound_M39788

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple is_dependent_over_set MvPolynomial Filter Topology
open private automorphic_norm_difference exists_nonzero_shifted_norm from P.AutomorphicNormDifference_M79515

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem exists_theta_product_expansion (h : Adj_101 Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ w : FiniteRelationWitnesses (Fin g) N → FiniteRelationWitnesses (Fin g) N,
    (∀ b, exi_109 N Ω 0 (w b) ≠ 0) ∧ ∀ (b : FiniteRelationWitnesses (Fin g) N × FiniteRelationWitnesses (Fin g) N), ∃ (u : FiniteRelationWitnesses (Fin g) 2 → ℂ)
      (t : _ → (FiniteRelationWitnesses (Fin g) N × FiniteRelationWitnesses (Fin g) N) × FiniteRelationWitnesses (Fin g) N × FiniteRelationWitnesses (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧ ∀ x y,
      2 ^ g * (exi_109 N Ω (x + y) b.1 * exi_109 N Ω 0 (w b.1) * (exi_109 N Ω (x - y) b.2 * exi_109 N Ω 0 (w b.2))) =
        ∑ d, u d * (exi_109 N Ω y (t d).1.1 * exi_109 N Ω y (t d).1.2 *
          (exi_109 N Ω x (t d).2.1 * exi_109 N Ω x (t d).2.2)) := by
  obtain ⟨k, hk⟩ := hN
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let S : AddSubgroup (V (Fin g)) :=
    (AddMonoidHom.mk' (torsion_card_le_degree_pow N) fun l l' => by rw [torsion_card_le_degree_pow, weierstrass_p_add, smul_add, torsion_card_le_degree_pow, torsion_card_le_degree_pow]).range
  have mem (b : FiniteRelationWitnesses (Fin g) N) : field_range_le_of_ratios_generate b ∈ S := ⟨up b, (integral_generator_mod_prime b).symm⟩
  have mat_110 (p : FiniteRelationWitnesses (Fin g) 2) : (2 : ℝ)⁻¹ • field_range_le_of_ratios_generate p ∈ S := ⟨(k : ℤ) • up p, by
    have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hk ▸ N₀))
    rw [AddMonoidHom.mk'_apply, torsion_card_le_degree_pow, period_pair_smul_1, integral_generator_mod_prime, smul_smul, smul_smul, hk]
    congr 1
    push_cast
    field_simp
    norm_num⟩
  have double (p : FiniteRelationWitnesses (Fin g) 2) : field_range_le_of_ratios_generate p = (2 : ℝ)⁻¹ • field_range_le_of_ratios_generate p + (2 : ℝ)⁻¹ • field_range_le_of_ratios_generate p := by module
  have two (p : FiniteRelationWitnesses (Fin g) 2) : field_range_le_of_ratios_generate p ∈ S := double p ▸ add_mem (mat_110 p) (mat_110 p)
  have coordinate {β} (hβ : β ∈ S) : ∃ (u : ℂ) (r : FiniteRelationWitnesses (Fin g) N), IsOfFinOrder u ∧
      ∀ a, trdeg_of_independent_coordinate_polynomials 1 β (EvenAutomorphicFunctionConditions Ω) a = u * exi_109 N Ω a r := hβ.elim fun l e => e ▸ normalized_point_scalar_identity h N₀ l
  have rat {β} (hβ : β ∈ S) : IsRat β := hβ.elim fun l e => e ▸ ⟨N, l, N₀, smul_inv_smul₀ N₁ _⟩
  choose p hp using fun b : FiniteRelationWitnesses (Fin g) N => exists_nonzero_shifted_norm h (field_range_le_of_ratios_generate b)
  choose v w wed_100 e using fun b => coordinate (add_mem (mem b) (two (p b)))
  have null (b) : EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b + field_range_le_of_ratios_generate (p b)) = v b * exi_109 N Ω 0 (w b) := by simpa [trdeg_of_independent_coordinate_polynomials, sym, ex_zero_2] using e b 0
  have inv (b) : IsOfFinOrder (v b)⁻¹ := by
    obtain ⟨n, n₀, q⟩ := isOfFinOrder_iff_pow_eq_one.1 (wed_100 b)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n₀, by rw [inv_pow, q, inv_one]⟩
  have ne (b) : v b ≠ 0 := left_ne_zero_of_mul (null b ▸ hp b)
  obtain ⟨c, hc⟩ := automorphic_norm_difference h
  refine ⟨w, fun b => right_ne_zero_of_mul (null b ▸ hp b), fun ⟨b₁, b₂⟩ => ?_⟩
  obtain ⟨σ, hσ, sum⟩ : ∃ σ ∈ S, field_range_le_of_ratios_generate b₁ + field_range_le_of_ratios_generate b₂ + (field_range_le_of_ratios_generate b₁ + field_range_le_of_ratios_generate (p b₁)) + (field_range_le_of_ratios_generate b₂ + field_range_le_of_ratios_generate (p b₂)) = σ + σ :=
    ⟨_, add_mem (add_mem (mem b₁) (mem b₂)) (add_mem (mat_110 (p b₁)) (mat_110 (p b₂))), by module⟩
  have shift {β} (hβ : β ∈ S) (d : FiniteRelationWitnesses (Fin g) 2) : β - σ + field_range_le_of_ratios_generate d ∈ S := add_mem (sub_mem hβ hσ) (two d)
  choose u₁ r₁ f₁ e₁ using fun d => coordinate (shift (mem b₁) d)
  choose finite_index_system_data r₂ f₂ e₂ using fun d => coordinate (neg_mem (shift (mem b₂) d))
  choose u₃ r₃ f₃ e₃ using fun d => coordinate (neg_mem (shift (add_mem (mem b₁) (two (p b₁))) d))
  choose u₄ r₄ f₄ e₄ using fun d => coordinate (neg_mem (shift (add_mem (mem b₂) (two (p b₂))) d))
  refine ⟨_, fun d => ((r₁ d, r₂ d), r₃ d, r₄ d), fun d => (((inv b₁).mul (inv b₂)).mul
    ((finite_order_symmetric_phase (c d)).mul (finite_order_exp_integer_sym (exists_equivariant_coordinate_algebra_1 d) (rat hσ) (-2)))).mul
      (((f₁ d).mul (f₂ d)).mul ((f₃ d).mul (f₄ d))),
    fun x y => mul_left_cancel₀ (mul_ne_zero (ne b₁) (ne b₂)) ?_⟩
  have key := hc x y _ _ _ _ σ sum
  simp only [e₁, e₂, e₃, e₄, null, ← generic_point_eq_orbit_eval h] at key
  rw [Finset.mul_sum]
  refine Eq.trans (by ring) (key.trans (Finset.sum_congr rfl fun d _ => ?_))
  have := ne b₁
  have := ne b₂
  field_simp

theorem uni_100 (h : Adj_101 Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) {L : Type} [Field L] [NumberField L] {i : L →+* ℂ}
    {a : V (Fin g)} {x y : FiniteRelationWitnesses (Fin g) N → L} (hx : is_etale_polynomial_presentation i x (exi_109 N Ω a)) (hy : is_etale_polynomial_presentation i y (exi_109 N Ω 0)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* ℂ), ∀ n : ℕ, ∃ z, is_etale_polynomial_presentation j z (exi_109 N Ω (n • a)) := by
  obtain ⟨w, w₀, law⟩ := exists_theta_product_expansion h N₀ hN
  choose u t fin law using law
  obtain ⟨K, _, _, j, f, -, v, hf, -, wed_100⟩ := exi_120 i i (x := fun s : _ × _ => u s.1 s.2) fun s =>
    let ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (fin s.1 s.2)
    .of_pow n₀ (e ▸ isAlgebraic_one)
  obtain ⟨κ, infinite_place_bounds_1, hx⟩ := hx
  obtain ⟨μ, μ₀, hy⟩ := hy
  refine ⟨K, _, ‹_›, j, Nat.twoStepInduction ⟨f ∘ y, μ, μ₀, by simp [hy, funext_iff, hf]⟩
    ⟨f ∘ x, κ, infinite_place_bounds_1, by simp [hx, funext_iff, hf]⟩ ?_⟩
  rintro n - ⟨z, ν, finset_spec, hz⟩
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (normalized_point_ne_zero h (even_iff_two_dvd.2 (dvd_trans ⟨2, rfl⟩ hN)) N₀ (n • a))
  have c₀ := mul_ne_zero hc (w₀ c)
  have m₀ : 2 ^ g * μ ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) μ₀
  refine ⟨fun b => (∑ d, v ((b, c), d) * (f (x (t (b, c) d).1.1) * f (x (t (b, c) d).1.2) *
    (z (t (b, c) d).2.1 * z (t (b, c) d).2.2))) / f (y (w b)), κ ^ 2 * ν ^ 2 / (2 ^ g * μ * _),
    div_ne_zero (by positivity) (mul_ne_zero m₀ c₀), funext fun b => ?_⟩
  have e := law (b, c) ((n + 1) • a) a
  have b₀ := w₀ b
  rw [← succ_nsmul, succ_nsmul a n, add_sub_cancel_right, ← succ_nsmul, hz, hx, congrFun hy (w b)] at e
  rw [hy] at b₀
  simp only [Pi.smul_apply, Function.comp, smul_eq_mul, map_div₀, map_sum, map_mul, wed_100, hf] at e b₀ ⊢
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (mul_ne_zero m₀ c₀) (right_ne_zero_of_mul b₀)),
    Finset.mul_sum]
  exact Eq.trans (by ring) (e.trans (Finset.sum_congr rfl fun d _ => by ring))

theorem exists_scalar_multiple_of_evaluation (h : Adj_101 Ω) : ∃ φ : FiniteRelationWitnesses (Fin g) N → (Fin g → ℂ) → ℂ, (∀ b, Differentiable ℂ (φ b)) ∧
    ∀ a, ∃ c : ℂ, c ≠ 0 ∧ exi_109 N Ω a = c • fun b => φ b (eve_101 Ω a) := by
  choose φ d e using fun b : FiniteRelationWitnesses (Fin g) N => h.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials h (field_range_le_of_ratios_generate b)
  refine ⟨φ, d, fun a => ⟨_, ex_ne_zero_2 ((1 : ℝ) * (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a)), funext fun b => ?_⟩⟩
  rw [generic_point_eq_orbit_eval h, e, Pi.smul_apply, smul_eq_mul]

theorem sie_100 {ι : Type} {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) {c : ℂ} (c₀ : c ≠ 0)
    (v : ι → ℂ) : eval (c • v) Q = 0 ↔ eval v Q = 0 := by
  simpa using is_etale_polynomial_presentation.hom_103 (i := RingHom.id ℂ) ⟨c, c₀, rfl⟩ hQ

private theorem theta_projective_period (h : Adj_101 Ω) (N₀ : N ≠ 0) (a : V (Fin g)) (l) :
    ∃ c : ℂ, c ≠ 0 ∧ exi_109 N Ω a = c • exi_109 N Ω (a + exists_kernel_vector_or_bounded_multiplier ((N : ℤ) • l)) := by
  have n : (-1 : ℂ) ^ (((N : ℤ) • l).1 ⬝ᵥ ((N : ℤ) • l).2) ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨_, div_ne_zero (ex_ne_zero_2 (sym (exists_kernel_vector_or_bounded_multiplier ((N : ℤ) • l)) a)) n, funext fun b => ?_⟩
  have e := congrFun (h.lattice_action_eq_sign_smul ((N : ℤ) • l)) (a + field_range_le_of_ratios_generate b)
  have s : sym (field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier ((N : ℤ) • l)) = sym (exists_kernel_vector_or_bounded_multiplier (up b)) (exists_kernel_vector_or_bounded_multiplier l) := by
    rw [integral_generator_mod_prime, period_pair_smul_1, sym_smul_right_2, sym_smul_left, Int.cast_natCast,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 N₀)]
  simp only [generic_point_eq_orbit_eval h, trdeg_of_independent_coordinate_polynomials, Complex.ofReal_one, one_mul, Pi.smul_apply, smul_eq_mul] at e ⊢
  rw [div_mul_eq_mul_div, eq_div_iff n, mul_assoc, mul_comm (EvenAutomorphicFunctionConditions _ _), ← e, add_right_comm, ← mul_assoc, ← mul_assoc,
    ← determinant_product_equations_add, ← determinant_product_equations_add, eq_comm, ex_eq_of_sub_even ((up b).1 ⬝ᵥ l.2 - (up b).2 ⬝ᵥ l.1)]
  rw [sym_add_right_1, sym_add_right_1, sym_skew _ (field_range_le_of_ratios_generate b), s, sym_lattice_embedding]
  push_cast
  ring

theorem van_101 {Ω : Matrix (Fin 1) (Fin 1) ℂ} (h : Adj_101 Ω) (N₀ : N ≠ 0) {a : V (Fin 1)} (ha : ¬ IsRat a)
    {Q : MvPolynomial (FiniteRelationWitnesses (Fin 1) N) ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n)
    (zero : ∀ j : ℕ, eval (exi_109 N Ω (j • a)) Q = 0) (x) : eval (exi_109 N Ω x) Q = 0 := by
  obtain ⟨φ, d, e⟩ := exists_scalar_multiple_of_evaluation (N := N) h
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  let G (w : ℂ) := eval (fun b => φ b fun _ => w) Q
  have hG : ∀ x, G (P x 0) = 0 ↔ eval (exi_109 N Ω x) Q = 0 := fun x => by
    obtain ⟨c, c₀, k⟩ := e x
    rw [k, sie_100 hQ c₀, ← hP, show P x = fun _ => P x 0 from funext fun i => by rw [Subsingleton.elim i 0]]
  have ana_103 : AnalyticOnNhd ℂ G Set.univ := by
    refine fun w _ => Differentiable.analyticAt ?_ w
    simp only [G, eval_eq']
    exact .fun_sum fun _ _ => .const_mul (.fun_finsetProd fun b _ => ((d b).comp (by fun_prop)).pow _) _
  have N₁ : (0 : ℝ) < N := by positivity
  have cut : ∀ r : ℝ, ‖r + ((N : ℤ) • -⌊r / N⌋ : ℤ)‖ ≤ N := fun r => by
    rw [smul_eq_mul, Real.norm_eq_abs, abs_le]
    push_cast
    constructor <;> linarith [Int.sub_floor_div_mul_nonneg r N₁, Int.sub_floor_div_mul_lt r N₁]
  choose l hl using fun j : ℕ => show ∃ l, j • a + exists_kernel_vector_or_bounded_multiplier ((N : ℤ) • l) ∈ Metric.closedBall 0 (N : ℝ) from
    ⟨(fun i => -⌊(j • a).1 i / N⌋, fun i => -⌊(j • a).2 i / N⌋), mem_closedBall_zero_iff.2 (max_le
      ((pi_norm_le_iff_of_nonneg N₁.le).2 fun i => cut _) ((pi_norm_le_iff_of_nonneg N₁.le).2 fun i => cut _))⟩
  have inj : Function.Injective fun j : ℕ => P (j • a + exists_kernel_vector_or_bounded_multiplier ((N : ℤ) • l j)) 0 :=
    Function.Injective.of_lt_imp_ne fun j k lt q => ha ⟨k - j, (N : ℤ) • l j - (N : ℤ) • l k, by omega, by
      have := P.injective (funext fun i => Subsingleton.elim 0 i ▸ q)
      rw [Nat.cast_smul_eq_nsmul, sub_nsmul _ lt.le, eq_sub_of_add_eq this, neg_sub, ← sub_sub,
        add_sub, add_sub_cancel]
      ext <;> simp [exists_kernel_vector_or_bounded_multiplier]⟩
  obtain ⟨w, -, acc⟩ := (Set.infinite_range_of_injective inj).exists_accPt_of_subset_isCompact
    ((isCompact_closedBall (0 : V (Fin 1)) N).image (f := fun x => P x 0) (by fun_prop))
    (Set.range_subset_iff.2 fun j => ⟨_, hl j, rfl⟩)
  refine (hG x).1 (ana_103.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ trivial
    ((accPt_iff_frequently_nhdsNE.1 acc).mono ?_) trivial)
  rintro _ ⟨j, rfl⟩
  obtain ⟨c, c₀, k⟩ := theta_projective_period h N₀ (j • a) (l j)
  rw [hG, ← sie_100 hQ c₀, ← k, zero]

end NumberFieldEmbeddings_1
