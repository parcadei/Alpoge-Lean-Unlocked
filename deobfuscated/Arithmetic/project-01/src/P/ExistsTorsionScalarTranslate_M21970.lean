import P.SeparatedBasisData_M52151
import P.AutomorphicNormDifference_M79515

namespace NumberFieldEmbeddings_1.RelativeForm_1

open ComplexArithmetic.K is_dependent_over_set Matrix Eff_100 NumberField Height Module ComplexTorusAction exponential_integrability_flag_lifting w_arith.AbelianHeights_1.RelativeForm_1
open scoped Polynomial AlgebraicGeometry

namespace ArithmeticSchemeEmbeddings

open ComplexArithmetic.K.AdjointGeneratingTriple

open private theta_product_translation automorphic_norm_difference exists_nonzero_shifted_norm from P.AutomorphicNormDifference_M79515

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem exists_integral_preimage_of_finite_order {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (φ : F →+* ℂ) {u : ℂ} (hu : IsOfFinOrder u) :
    ∃ ζ : F, IsIntegral ℤ ζ ∧ φ ζ = u := by
  obtain ⟨n, n₀, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 hu
  have : NeZero n := ⟨n₀.ne'⟩
  have : NeZero (n : F) := ⟨Nat.cast_ne_zero.2 n₀.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n F)
    (Polynomial.degree_cyclotomic_pos n F n₀).ne'
  have hp : IsPrimitiveRoot z n := (Polynomial.isRoot_cyclotomic_iff).1 hz
  obtain ⟨i, -, hi⟩ := (hp.map_of_injective φ.injective).eq_pow_of_pow_eq_one hn
  refine ⟨z ^ i, IsIntegral.of_pow n₀ ?_, by rw [map_pow, hi]⟩
  rw [← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
  exact isIntegral_one

theorem sum_smul_by_fibers {δ ι R : Type} [Fintype δ] [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra R ℂ]
    (f : δ → ι) (X : δ → R) (F : ι → ℂ) :
    ∑ s, (∑ d ∈ Finset.univ.filter fun d => f d = s, X d) • F s = ∑ d, X d • F (f d) := by
  refine Eq.trans ?_ (Finset.sum_fiberwise Finset.univ f fun d => X d • F (f d))
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.1 hd).2]

noncomputable def exists_affine_denominator (g N : ℕ) : AddSubgroup (V (Fin g)) :=
  (AddMonoidHom.mk' (torsion_card_le_degree_pow N) fun l l' => by rw [torsion_card_le_degree_pow, weierstrass_p_add, smul_add, torsion_card_le_degree_pow, torsion_card_le_degree_pow]).range

theorem combined_coordinates_mem_range (b : FiniteRelationWitnesses (Fin g) N) : field_range_le_of_ratios_generate b ∈ exists_affine_denominator g N := ⟨up b, (integral_generator_mod_prime b).symm⟩

theorem half_characteristic_mem_level (N₀ : N ≠ 0) (hN : 4 ∣ N) (p : FiniteRelationWitnesses (Fin g) 2) : (2 : ℝ)⁻¹ • field_range_le_of_ratios_generate p ∈ exists_affine_denominator g N := by
  obtain ⟨k, hk⟩ := hN
  refine ⟨(k : ℤ) • up p, ?_⟩
  have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hk ▸ N₀))
  rw [AddMonoidHom.mk'_apply, torsion_card_le_degree_pow, period_pair_smul_1, integral_generator_mod_prime, smul_smul, smul_smul, hk]
  congr 1
  push_cast
  field_simp
  norm_num

theorem directional_product_mem (N₀ : N ≠ 0) (hN : 4 ∣ N) (p : FiniteRelationWitnesses (Fin g) 2) : field_range_le_of_ratios_generate p ∈ exists_affine_denominator g N := by
  rw [show field_range_le_of_ratios_generate p = (2 : ℝ)⁻¹ • field_range_le_of_ratios_generate p + (2 : ℝ)⁻¹ • field_range_le_of_ratios_generate p by module]
  exact add_mem (half_characteristic_mem_level N₀ hN p) (half_characteristic_mem_level N₀ hN p)

theorem exists_torsion_scalar_translate (h : Adj_101 Ω) (N₀ : N ≠ 0) {β : V (Fin g)} (hβ : β ∈ exists_affine_denominator g N) :
    ∃ (u : ℂ) (r : FiniteRelationWitnesses (Fin g) N), IsOfFinOrder u ∧ ∀ a, trdeg_of_independent_coordinate_polynomials 1 β (EvenAutomorphicFunctionConditions Ω) a = u * exi_109 N Ω a r :=
  hβ.elim fun l e => e ▸ normalized_point_scalar_identity h N₀ l

theorem valuation_height_sum_estimate (h : Adj_101 Ω) : ∃ c : FiniteRelationWitnesses (Fin g) 2 → ℚ, ∀ x y i j : V (Fin g),
    (2 : ℂ) ^ g * (trdeg_of_independent_coordinate_polynomials 1 i (EvenAutomorphicFunctionConditions Ω) x ^ 2 * trdeg_of_independent_coordinate_polynomials 1 j (EvenAutomorphicFunctionConditions Ω) y ^ 2) =
      ∑ b, ex (c b) * ex ((2 : ℤ) * sym (field_range_le_of_ratios_generate b) i) * (trdeg_of_independent_coordinate_polynomials 1 (i + j + field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions Ω) (x + y) *
        trdeg_of_independent_coordinate_polynomials 1 (i - j + field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions Ω) (x - y) * trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions Ω) 0 ^ 2) := by
  obtain ⟨c, hc⟩ := theta_product_translation h
  refine ⟨c, fun x y i j => ?_⟩
  have e := hc ![x + y + (i + j), x - y + (i - j), 0, 0]
  have sum : x + y + (i + j) + (x - y + (i - j)) + 0 + 0 = (2 : ℝ) • (x + i) := by module
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, Matrix.cons_val, sum,
    inv_smul_smul₀ (two_ne_zero (α := ℝ))] at e
  rw [show x + y + (i + j) - (x + i) = y + j by abel, show x - y + (i - j) - (x + i) = -(y + j) by abel,
    show (0 : V (Fin g)) - (x + i) = -(x + i) by abel, automorphic_norm_neg, automorphic_norm_neg] at e
  simp only [trdeg_of_independent_coordinate_polynomials, Complex.ofReal_one, one_mul]
  refine Eq.trans (b := ex (sym i x) * ex (sym i x) * (ex (sym j y) * ex (sym j y)) * _) ?_
    ((congrArg _ e).trans ?_)
  · ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have phase : ex (sym i x) * ex (sym i x) * (ex (sym j y) * ex (sym j y)) *
      ex (c b + sym (field_range_le_of_ratios_generate b) ((2 : ℝ) • (x + i))) = ex (c b) * ex ((2 : ℤ) * sym (field_range_le_of_ratios_generate b) i) *
        (ex (sym (i + j + field_range_le_of_ratios_generate b) (x + y)) * ex (sym (i - j + field_range_le_of_ratios_generate b) (x - y)) * ex (sym (field_range_le_of_ratios_generate b) 0) ^ 2) := by
    have minus (u v : V (Fin g)) : sym u (-v) = -sym u v := by rw [sym_skew, sym_neg_left, ← sym_skew, sym_skew]
    simp only [sym_zero_1, Complex.ofReal_zero, ex_zero_2, one_pow, mul_one, ← determinant_product_equations_add]
    congr 1
    simp only [sub_eq_add_neg, sym_add_left_2, sym_add_right_1, sym_neg_left, minus, sym_smul_right_2]
    push_cast
    ring
  rw [← mul_assoc, phase, zero_add, add_assoc (x + y), add_assoc (x - y)]
  ring

theorem exists_theta_translation_factors (h : Adj_101 Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ w : FiniteRelationWitnesses (Fin g) N → FiniteRelationWitnesses (Fin g) N,
    (∀ b, exi_109 N Ω 0 (w b) ≠ 0) ∧ ∀ b : FiniteRelationWitnesses (Fin g) N × FiniteRelationWitnesses (Fin g) N, ∃ (u : FiniteRelationWitnesses (Fin g) 2 → ℂ)
      (t : _ → (FiniteRelationWitnesses (Fin g) N × FiniteRelationWitnesses (Fin g) N) × FiniteRelationWitnesses (Fin g) N × FiniteRelationWitnesses (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧ ∀ x y,
      2 ^ g * (exi_109 N Ω (x + y) b.1 * exi_109 N Ω 0 (w b.1) * (exi_109 N Ω (x - y) b.2 * exi_109 N Ω 0 (w b.2))) =
        ∑ d, u d * (exi_109 N Ω y (t d).1.1 * exi_109 N Ω y (t d).1.2 *
          (exi_109 N Ω x (t d).2.1 * exi_109 N Ω x (t d).2.2)) := by
  have mem := combined_coordinates_mem_range (g := g) (N := N)
  have mat_110 := half_characteristic_mem_level (g := g) N₀ hN
  have two := directional_product_mem (g := g) N₀ hN
  choose p hp using fun b : FiniteRelationWitnesses (Fin g) N => exists_nonzero_shifted_norm h (field_range_le_of_ratios_generate b)
  choose v w wed_100 e using fun b => exists_torsion_scalar_translate h N₀ (add_mem (mem b) (two (p b)))
  have null (b) : EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b + field_range_le_of_ratios_generate (p b)) = v b * exi_109 N Ω 0 (w b) := by simpa [trdeg_of_independent_coordinate_polynomials, sym, ex_zero_2] using e b 0
  have inv (b) : IsOfFinOrder (v b)⁻¹ := by
    obtain ⟨n, n₀, q⟩ := isOfFinOrder_iff_pow_eq_one.1 (wed_100 b)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n₀, by rw [inv_pow, q, inv_one]⟩
  have ne (b) : v b ≠ 0 := left_ne_zero_of_mul (null b ▸ hp b)
  obtain ⟨c, hc⟩ := automorphic_norm_difference h
  refine ⟨w, fun b => right_ne_zero_of_mul (null b ▸ hp b), fun ⟨b₁, b₂⟩ => ?_⟩
  obtain ⟨σ, hσ, sum⟩ : ∃ σ ∈ exists_affine_denominator g N, field_range_le_of_ratios_generate b₁ + field_range_le_of_ratios_generate b₂ + (field_range_le_of_ratios_generate b₁ + field_range_le_of_ratios_generate (p b₁)) + (field_range_le_of_ratios_generate b₂ + field_range_le_of_ratios_generate (p b₂)) = σ + σ :=
    ⟨_, add_mem (add_mem (mem b₁) (mem b₂)) (add_mem (mat_110 (p b₁)) (mat_110 (p b₂))), by module⟩
  have shift {β} (hβ : β ∈ exists_affine_denominator g N) (d : FiniteRelationWitnesses (Fin g) 2) : β - σ + field_range_le_of_ratios_generate d ∈ exists_affine_denominator g N :=
    add_mem (sub_mem hβ hσ) (two d)
  choose u₁ r₁ f₁ e₁ using fun d => exists_torsion_scalar_translate h N₀ (shift (mem b₁) d)
  choose finite_index_system_data r₂ f₂ e₂ using fun d => exists_torsion_scalar_translate h N₀ (neg_mem (shift (mem b₂) d))
  choose u₃ r₃ f₃ e₃ using fun d => exists_torsion_scalar_translate h N₀ (neg_mem (shift (add_mem (mem b₁) (two (p b₁))) d))
  choose u₄ r₄ f₄ e₄ using fun d => exists_torsion_scalar_translate h N₀ (neg_mem (shift (add_mem (mem b₂) (two (p b₂))) d))
  have rat {β} (hβ : β ∈ exists_affine_denominator g N) : IsRat β :=
    hβ.elim fun l e => e ▸ ⟨N, l, N₀, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀) _⟩
  refine ⟨fun d => (v b₁)⁻¹ * (v b₂)⁻¹ * (ex (c d) * ex ((-2 : ℤ) * sym (field_range_le_of_ratios_generate d) σ)) * (u₁ d * finite_index_system_data d * (u₃ d * u₄ d)),
    fun d => ((r₁ d, r₂ d), r₃ d, r₄ d), fun d => (((inv b₁).mul (inv b₂)).mul
      ((finite_order_symmetric_phase (c d)).mul (finite_order_exp_integer_sym (exists_equivariant_coordinate_algebra_1 d) (rat hσ) (-2)))).mul
        (((f₁ d).mul (f₂ d)).mul ((f₃ d).mul (f₄ d))), fun x y => mul_left_cancel₀ (mul_ne_zero (ne b₁) (ne b₂)) ?_⟩
  have key := hc x y _ _ _ _ σ sum
  simp only [e₁, e₂, e₃, e₄, null, ← generic_point_eq_orbit_eval h] at key
  rw [Finset.mul_sum]
  refine Eq.trans (by ring) (key.trans (Finset.sum_congr rfl fun d _ => ?_))
  have := ne b₁
  have := ne b₂
  field_simp

theorem finite_order_relation_witnesses (h : Adj_101 Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) (t : FiniteRelationWitnesses (Fin g) N × FiniteRelationWitnesses (Fin g) N) :
    ∃ (v : FiniteRelationWitnesses (Fin g) 2 → ℂ) (r : FiniteRelationWitnesses (Fin g) 2 → (FiniteRelationWitnesses (Fin g) N × FiniteRelationWitnesses (Fin g) N) × FiniteRelationWitnesses (Fin g) N),
      (∀ d, IsOfFinOrder (v d)) ∧ ∀ x y, 2 ^ g * (exi_109 N Ω x t.1 ^ 2 * exi_109 N Ω y t.2 ^ 2) =
        ∑ d, v d * (exi_109 N Ω (x + y) (r d).1.1 * exi_109 N Ω (x - y) (r d).1.2 * exi_109 N Ω 0 (r d).2 ^ 2) := by
  obtain ⟨c, hc⟩ := valuation_height_sum_estimate h
  have two := directional_product_mem (g := g) N₀ hN
  choose u₁ r₁ f₁ e₁ using fun d => exists_torsion_scalar_translate h N₀ (add_mem (add_mem (combined_coordinates_mem_range t.1) (combined_coordinates_mem_range t.2)) (two d))
  choose finite_index_system_data r₂ f₂ e₂ using fun d => exists_torsion_scalar_translate h N₀ (add_mem (sub_mem (combined_coordinates_mem_range t.1) (combined_coordinates_mem_range t.2)) (two d))
  choose u₃ r₃ f₃ e₃ using fun d => exists_torsion_scalar_translate h N₀ (two d)
  refine ⟨fun d => ex (c d) * ex ((2 : ℤ) * sym (field_range_le_of_ratios_generate d) (field_range_le_of_ratios_generate t.1)) * (u₁ d * finite_index_system_data d * u₃ d ^ 2),
    fun d => ((r₁ d, r₂ d), r₃ d), fun d => ((finite_order_symmetric_phase (c d)).mul
      (finite_order_exp_integer_sym (exists_equivariant_coordinate_algebra_1 d) (exists_equivariant_coordinate_algebra_1 t.1) 2)).mul (((f₁ d).mul (f₂ d)).mul (f₃ d).pow), fun x y => ?_⟩
  rw [generic_point_eq_orbit_eval h, generic_point_eq_orbit_eval h, hc x y]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [e₁, e₂, e₃]
  ring

end ArithmeticSchemeEmbeddings

open ArithmeticSchemeEmbeddings in
theorem integral_matrix_property_3 : theta_coordinate_finite_sum_condition := by
  intro _ G Ω o m h ho hd
  obtain ⟨κ, -, hκ⟩ := ho
  have N₀ : (4 : ℕ) ≠ 0 := four_ne_zero
  obtain ⟨w, hw, fwd⟩ := exists_theta_translation_factors h N₀ dvd_rfl
  choose u t hu hut using fwd
  choose v r wed_100 h_loc_306 using finite_order_relation_witnesses h N₀ dvd_rfl
  have val (b) : exi_109 4 Ω 0 b = κ * algebraMap Alg_100 ℂ (o b) := congrFun hκ b
  choose o' ho' h_arg_13302 using fun b => (hd (w b)).2 fun e => hw b (by rw [val, e, map_zero, mul_zero])
  choose ζ hζ h_arg_4380 using fun a d => exists_integral_preimage_of_finite_order (algebraMap Alg_100 ℂ) (hu a d)
  choose η hη h_mem_78 using fun s d => exists_integral_preimage_of_finite_order (algebraMap Alg_100 ℂ) (wed_100 s d)
  have inv (b) : algebraMap Alg_100 ℂ (o (w b)) * algebraMap Alg_100 ℂ (o' b) = m := by rw [← map_mul, h_arg_13302, map_natCast]
  have inf_eq_map_ad_range (b : V (Fin G)) (i) : level_four_theta_coordinate Ω b i = exi_109 4 Ω (((4 : ℕ) : ℝ) • b) i := rfl
  set φ := algebraMap Alg_100 ℂ
  have cont_diff_at_smul_fderiv_apply (q : Alg_100) (z : ℂ) : q • z = φ q * z := Algebra.smul_def q z
  refine ⟨fun a s => ∑ d ∈ Finset.univ.filter fun d => (t a d).swap = s, ζ a d * (o' a.1 * o' a.2),
    fun s a => ∑ d ∈ Finset.univ.filter fun d => (r s d).1 = a, η s d * o (r s d).2 ^ 2,
    fun a s => IsIntegral.sum _ fun d _ => (hζ a d).mul ((ho' _).mul (ho' _)),
    fun s a => IsIntegral.sum _ fun d _ => (hη s d).mul ((hd _).1.pow 2), fun b c => ?_⟩
  refine ⟨fun a => 2 ^ G * m ^ 2 * κ ^ 2 * level_four_theta_coordinate Ω (b - c) a, fun a => ?_, fun s => ?_⟩
  · rw [sum_smul_by_fibers]
    have e := hut a (((4 : ℕ) : ℝ) • b) (((4 : ℕ) : ℝ) • c)
    rw [val, val] at e
    simp only [inf_eq_map_ad_range, smul_add, smul_sub, cont_diff_at_smul_fderiv_apply, map_mul, h_arg_4380, Prod.fst_swap, Prod.snd_swap]
    set X : V (Fin G) := ((4 : ℕ) : ℝ) • b
    set Y : V (Fin G) := ((4 : ℕ) : ℝ) • c
    rw [Finset.sum_congr rfl fun d _ => show u a d * (φ (o' a.1) * φ (o' a.2)) * (exi_109 4 Ω X (t a d).2.1 *
        exi_109 4 Ω X (t a d).2.2 * (exi_109 4 Ω Y (t a d).1.1 * exi_109 4 Ω Y (t a d).1.2)) = u a d *
          (exi_109 4 Ω Y (t a d).1.1 * exi_109 4 Ω Y (t a d).1.2 * (exi_109 4 Ω X (t a d).2.1 * exi_109 4 Ω X (t a d).2.2)) *
            (φ (o' a.1) * φ (o' a.2)) by ring, ← Finset.sum_mul, ← e]
    linear_combination (-(2 ^ G * κ ^ 2 * exi_109 4 Ω (X + Y) a.1 * exi_109 4 Ω (X - Y) a.2) * φ (o (w a.2)) *
      φ (o' a.2)) * inv a.1 + (-(2 ^ G * κ ^ 2 * exi_109 4 Ω (X + Y) a.1 * exi_109 4 Ω (X - Y) a.2) * m) * inv a.2
  · rw [sum_smul_by_fibers]
    have e := h_loc_306 s (((4 : ℕ) : ℝ) • b) (((4 : ℕ) : ℝ) • c)
    simp only [val] at e
    simp only [inf_eq_map_ad_range, smul_add, smul_sub, cont_diff_at_smul_fderiv_apply, map_mul, map_pow, h_mem_78]
    set X : V (Fin G) := ((4 : ℕ) : ℝ) • b
    set Y : V (Fin G) := ((4 : ℕ) : ℝ) • c
    rw [Finset.sum_congr rfl fun d _ => show v s d * φ (o (r s d).2) ^ 2 * (exi_109 4 Ω (X + Y) (r s d).1.1 *
        (2 ^ G * m ^ 2 * κ ^ 2 * exi_109 4 Ω (X - Y) (r s d).1.2)) = 2 ^ G * m ^ 2 * (v s d *
          (exi_109 4 Ω (X + Y) (r s d).1.1 * exi_109 4 Ω (X - Y) (r s d).1.2 * (κ * φ (o (r s d).2)) ^ 2)) by ring,
      ← Finset.mul_sum, ← e]
    push_cast
    rw [show (4 : ℂ) ^ G = 2 ^ G * 2 ^ G by rw [← mul_pow]; norm_num]
    ring

end NumberFieldEmbeddings_1.RelativeForm_1
