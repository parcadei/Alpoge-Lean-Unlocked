module
public import P.LocalValuationCondition_M30898
public import P.PointComplexityCoordinateBound_M81123

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations.local_valuation_condition_7
open AbcStatement_1 NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1 w_arith.V.SchemeSetting_1 ProperIntegralVariety
open w_arith.MonotoneChainCompleteness.local_valuation_condition_7 MvPolynomial

theorem place_norm_one_3 (hPL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F) : w.norm 1 = 1 := by
  obtain ⟨hm, -⟩ := hPL F
  have h := (hm w 1 1).1
  have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
  rw [mul_one] at h
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

private theorem place_norm_pow_2 (hPL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F) (x : F) (n : ℕ) :
    w.norm (x ^ n) = w.norm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, place_norm_one_3 hPL]
  | succ n ih => rw [pow_succ, pow_succ, ((hPL F).1 w _ _).1, ih]

private theorem point_val_of_mem {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {c : K} (h : c ∈ z.A) :
    z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem point_val_zero {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  rw [point_val_of_mem z (zero_mem _)]
  exact map_zero z.φ

private theorem val_pow_of_mem {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {c : K} (h : c ∈ z.A) (n : ℕ) :
    z.val (c ^ n) = z.val c ^ n := by
  rw [point_val_of_mem z (pow_mem h n), point_val_of_mem z h, ← map_pow]
  rfl

private theorem bounded_mul_variable_powers {σ : Type} {g a b : ℕ} (i j : σ) (h : a + b ≤ g) :
    Bounded_1 g (X i ^ a * X j ^ b : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow]; exact h), ?_⟩
  classical
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton, coeff_monomial, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem alg_size_of_bounded_data {G : ℕ → ℕ} (hS : Pol_100.EquivariantRadialContraction G) {n : ℕ} {K : Type} [Field K] [CharZero K]
    {y : Fin n → K} (hy : AlgebraicIndependent ℚ y) {g d m : ℕ} (hdm : d + m ≤ g) {κ φ h j : K}
    (hκ : Alg_102 g y κ) (hφ : Alg_102 g y φ) (hh : Alg_102 g y h) (hj : Alg_102 g y j)
    (h_le_170 : φ ≠ 0) (hj0 : j ≠ 0) :
    Alg_102 (G (2 * g)) y ((κ / (φ * j)) ^ d * h ^ m) := by
  let E : FinitelyIndexedField := ⟨K, Fin n, y, hy⟩
  have h2 : g ≤ 2 * g := by omega
  refine ((hS.2.1 E (2 * g) (Fin 4)).1 ![κ, φ, h, j] _ (fun l => ?_) ?_ :)
  · fin_cases l
    exacts [alg_111 h2 hκ, alg_111 h2 hφ, alg_111 h2 hh, alg_111 h2 hj]
  · refine ⟨MvPolynomial.X 0 ^ d * MvPolynomial.X 2 ^ m, MvPolynomial.X 1 ^ d * MvPolynomial.X 3 ^ d,
      bounded_mul_variable_powers _ _ (by omega),
      bounded_mul_variable_powers _ _ (by omega), ?_, ?_⟩
    · simp [h_le_170, hj0]
    · simp only [map_mul, map_pow, aeval_X]
      simp only [Matrix.cons_val, div_pow, mul_pow]
      field_simp

private theorem neg_log_le_of_product_bound {A j J hi H B : ℝ} {num den : ℕ} (hA : 0 < A) (hj : 0 < j) (blo_104 : 0 ≤ J)
    (hhi : 0 ≤ hi) (hH : hi ≤ H) (hB : 1 ≤ B) (hden : 1 ≤ den)
    (h : 1 ≤ B * ((A * j⁻¹) ^ den * hi ^ num * J ^ den)) :
    -Real.log A - (num / den : ℝ) * Real.log H + Real.log j ≤ Real.log J + Real.log B := by
  have hB0 : 0 < B := by linarith
  have height_bound_prod : 0 < (A * j⁻¹) ^ den * hi ^ num * J ^ den := by
    by_contra hle
    have := not_lt.mp hle
    nlinarith
  have h_loc_16021 : 0 < J := by
    rcases blo_104.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_pow (by omega), mul_zero] at height_bound_prod
      exact absurd height_bound_prod (lt_irrefl 0)
  have h_le_3798 : 0 < hi ^ num := by
    rcases (pow_nonneg hhi num).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero, zero_mul] at height_bound_prod
      exact absurd height_bound_prod (lt_irrefl 0)
  have hji : 0 < j⁻¹ := inv_pos.2 hj
  have exh_100 := Real.log_le_log one_pos h
  rw [Real.log_one, Real.log_mul hB0.ne' height_bound_prod.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) h_le_3798.ne', Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul hA.ne' hji.ne', Real.log_inv] at exh_100
  have hnum : (num : ℝ) * Real.log hi ≤ num * Real.log H := by
    rcases Nat.eq_zero_or_pos num with h0 | h0
    · simp [h0]
    · have mul_vec_mem_kernel : 0 < hi := by
        rcases hhi.lt_or_eq with h' | h'
        · exact h'
        · rw [← h', zero_pow h0.ne'] at h_le_3798
          exact absurd h_le_3798 (lt_irrefl 0)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log mul_vec_mem_kernel hH) (Nat.cast_nonneg _)
  have hd : (1 : ℝ) ≤ den := by exact_mod_cast hden
  have has_matrix_derivative_at_ratio : (0 : ℝ) < den := by linarith
  have hle_127 : 0 ≤ Real.log B := Real.log_nonneg hB
  have h_loc_15222 : Real.log B ≤ den * Real.log B := by nlinarith
  have expand : (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den =
      den * Real.log J + den * Real.log B + den * Real.log A + num * Real.log H - den * Real.log j := by
    field_simp
    ring
  have h_loc_3471 : 0 ≤ (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den := by
    rw [expand]
    nlinarith
  have := (mul_nonneg_iff_of_pos_right has_matrix_derivative_at_ratio).1 h_loc_3471
  linarith

variable {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k} {q s : ℕ}

theorem derivation_basis_size_bound_1 (hPL : AbsoluteValueExtensionLaws) (h_loc_13446 : local_number_field_criterion) {G : ℕ → ℕ} (hG : Num_100 G)
    (hS : Pol_100.EquivariantRadialContraction G) (h_loc_6093 : local_jacobian_norm_lower_bound G) {g : ℕ} (𝒜 : V.PolynomialReconstructionConditions q s) (h𝒜 : 𝒜.Pol_100 g)
    (aev_100 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (has_deriv_at_radial_eval : ∀ a b, aev_100 b (𝒜.τ a) = if a = b then 1 else 0) {K : V.CartierDivisor} {φ κ : V.K} {i : Fin (q + 1)}
    (hK : K.is_admissible_volume_form (φ • plucker_coordinates 𝒜.τ)) (hφ : Alg_102 g 𝒜.τ φ) (hκ : 𝒜.IntegralMonicRelation g K i κ)
    (hU : ∃ x, x ∈ (𝒜.U i).1) {Y W : V.X.IdealSheafData} {c : ℚ≥0} {h j : Fin g → V.K}
    (hYW : complex_curve_relation Y c W) (hc : c.num + c.den ≤ g) (hY : regular_on_affine_open Y (𝒜.U i) h)
    (hW : regular_on_affine_open W (𝒜.U i) j) (h_loc_4860 : ∀ l, Alg_102 g 𝒜.τ (h l) ∧ Alg_102 g 𝒜.τ (j l))
    {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint V.K F) (hz : point_complexity_bound (G (triple_iterate_succ G g)) 𝒜.τ z)
    (w : Place_1 F) (hb : ∀ l, w.norm (z.val (𝒜.t i l)) ≤ w.bound (counting_profile_condition_factorial (triple_iterate_succ G g))) :
    ∃ u : Fin V.dim → V.K, (∀ l, Alg_102 (G (triple_iterate_succ G g)) 𝒜.τ (u l)) ∧
      (pair_of_derivation_basis_1 𝒜 aev_100).der_117 u ≠ 0 ∧
      -Real.log (w.norm (z.val κ / z.val φ)) - (c : ℝ) * Real.log (⨆ l, w.norm (z.val (h l))) +
          Real.log (⨆ l, w.norm (z.val (j l))) ≤
        Real.log (w.norm (z.val ((pair_of_derivation_basis_1 𝒜 aev_100).der_117 u))) +
          Real.log (w.bound (counting_profile_condition_factorial (G (triple_iterate_succ G g)))) := by
  obtain ⟨hm, noe_100, -⟩ := hPL F
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  have hg1 : g ≤ triple_iterate_succ G g := by have := (degree_cost_le_iterate hG (fun _ _ => 0) g 0).1; omega
  have h_le_422 : G g ≤ G (triple_iterate_succ G g) := hG.1 hg1
  have h2g : G (2 * g) ≤ triple_iterate_succ G g := by
    have h1 : 2 * g ≤ G (g + 1) := by
      have h3 := hG.2 (g + 1)
      have h4 : (g + 1 + 2) * (g + 1 + 2) ≤ (g + 1 + 2) ^ (g + 1 + 2) := by
        rw [← sq]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have h2 := prime_power_window_bounds_1 hG (G (G (g + 1)))
    have h5 := hG.1 (hG.1 h1)
    show G (2 * g) ≤ G (G (G (g + 1)))
    have abv_100 : G (2 * g) ≤ G (G (g + 1)) := hG.1 h1
    omega
  have h_mem_2380 : point_complexity_bound (G g) 𝒜.τ z := point_complexity_bound_antitone h_le_422 hz
  have h_le_7478 : g ≤ G g := (Nat.le_succ g).trans (prime_power_window_bounds_1 hG g)
  have h_le_170 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have h_loc_8506 : κ ≠ 0 := regular_nonzero_of_nonempty hU hκ.1
  obtain ⟨h_mem_884, -, -, h_loc_15533⟩ := specialization_bound_of_alg_size hG hS 𝒜.independent h_mem_2380 hκ.2 h_loc_8506
  obtain ⟨-, h_arg_3810, h_arg_12159, h_loc_2569⟩ := specialization_bound_of_alg_size hG hS 𝒜.independent h_mem_2380 hφ h_le_170
  obtain ⟨⟨i₀, hi₀⟩, ⟨l₀, hl₀⟩, hO⟩ := h_loc_13446 k V (𝒜.U i) s g (𝒜.t i) 𝒜.τ aev_100 K φ κ Y W c h j hU
    (𝒜.exists_derivation_test_family i) has_deriv_at_radial_eval hK hκ.1 hYW hY hW
  have : Nonempty (Fin g) := ⟨l₀⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => w.norm (z.val (j l)))
    ⟨l₀, Finset.mem_univ _⟩
  have h_lt_36 : 0 < w.norm (z.val (j l₀)) :=
    hpos _ (specialization_bound_of_alg_size hG hS 𝒜.independent h_mem_2380 (h_loc_4860 l₀).2 hl₀).2.2.2
  have hjl : j l ≠ 0 := by
    intro h0
    have := hl l₀ (Finset.mem_univ _)
    rw [h0, point_val_zero, ((hm w 0 0).2.2.2.1).mpr rfl] at this
    linarith
  obtain ⟨-, h_arg_2032, h_arg_14284, h_ne_41⟩ := specialization_bound_of_alg_size hG hS 𝒜.independent h_mem_2380 (h_loc_4860 l).2 hjl
  have h_loc_9930 : (⨆ l', w.norm (z.val (j l'))) = w.norm (z.val (j l)) :=
    le_antisymm (ciSup_le fun l' => hl l' (Finset.mem_univ _))
      (le_ciSup (f := fun l' => w.norm (z.val (j l'))) (Set.finite_range _).bddAbove l)
  set b : Fin g → V.K := fun i' => (κ / (φ * j l)) ^ c.den * h i' ^ c.num with h_arg_12842
  have hbs : ∀ i', Alg_102 (triple_iterate_succ G g) 𝒜.τ (b i') := fun i' =>
    alg_111 h2g (alg_size_of_bounded_data hS 𝒜.independent (by omega) hκ.2 hφ (h_loc_4860 i').1 (h_loc_4860 l).2 h_le_170 hjl)
  have analytic_polynomial_condition_of_special_linear : b i₀ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (div_ne_zero h_loc_8506 (mul_ne_zero h_le_170 hjl))) (pow_ne_zero _ hi₀)
  obtain ⟨u, i', hu, blo_104, hle⟩ := h_loc_6093 (triple_iterate_succ G g) (pair_of_derivation_basis_1 𝒜 aev_100) (reconstruction_index 𝒜) s g c.den (𝒜.t i) b
    (polynomial_reconstruction_bound h𝒜 (degree_cost_le_iterate hG (fun _ _ => 0) g 0).1 aev_100) (derivation_index_admissible 𝒜 aev_100 has_deriv_at_radial_eval)
    (by have := h𝒜.1; omega) hg1 (by omega) (fun l' => alg_111 hg1 (h𝒜.2 i l')) hbs ⟨i₀, analytic_polynomial_condition_of_special_linear⟩
    (fun O h_loc_12522 h_loc_20009 => hO l hjl O h_loc_12522 h_loc_20009) F z w hz hb
  refine ⟨u, hu, blo_104, ?_⟩
  have weighted_polynomial_element_1 : h i' ∈ z.A := h_mem_2380 _ (alg_111 h_le_7478 (h_loc_4860 i').1)
  have h_loc_3933 : b i' = (κ * φ⁻¹ * (j l)⁻¹) ^ c.den * h i' ^ c.num := by
    rw [h_arg_12842, div_eq_mul_inv, mul_inv, ← mul_assoc]
  have hlo_100 : κ * φ⁻¹ * (j l)⁻¹ ∈ z.A := mul_mem (mul_mem h_mem_884 h_arg_3810) h_arg_2032
  have hbv : z.val (b i') = (z.val κ / z.val φ * (z.val (j l))⁻¹) ^ c.den * z.val (h i') ^ c.num := by
    rw [h_loc_3933, residue_congr_mul z (pow_mem hlo_100 _) (pow_mem weighted_polynomial_element_1 _), val_pow_of_mem z hlo_100, val_pow_of_mem z weighted_polynomial_element_1,
      residue_congr_mul z (mul_mem h_mem_884 h_arg_3810) h_arg_2032, residue_congr_mul z h_mem_884 h_arg_3810, h_arg_12159, h_arg_14284, div_eq_mul_inv]
  have admissible_forms_criterion : w.norm (z.val (b i')) =
      (w.norm (z.val κ / z.val φ) * (w.norm (z.val (j l)))⁻¹) ^ c.den * w.norm (z.val (h i')) ^ c.num := by
    rw [hbv, (hm w ((z.val κ / z.val φ * (z.val (j l))⁻¹) ^ c.den) (z.val (h i') ^ c.num)).1,
      place_norm_pow_2 hPL, place_norm_pow_2 hPL, (hm w (z.val κ / z.val φ) (z.val (j l))⁻¹).1,
      (hm w (z.val (j l)) (z.val (j l))).2.1]
  have hle' : 1 ≤ w.bound (counting_profile_condition_factorial (G (triple_iterate_succ G g))) *
      (w.norm (z.val (b i')) * w.norm (z.val ((pair_of_derivation_basis_1 𝒜 aev_100).der_117 u)) ^ c.den) := hle
  rw [admissible_forms_criterion] at hle'
  have hH : w.norm (z.val (h i')) ≤ ⨆ l', w.norm (z.val (h l')) :=
    le_ciSup (f := fun l' => w.norm (z.val (h l'))) (Set.finite_range _).bddAbove i'
  have key := neg_log_le_of_product_bound (hpos _ (div_ne_zero h_loc_15533 h_loc_2569)) (hpos _ h_ne_41) (hm w _ 0).2.2.1 (hm w _ 0).2.2.1 hH
    (noe_100 w _ 1).1 c.den_pos hle'
  rw [h_loc_9930, NNRat.cast_def]
  exact key

end w_arith.MonotoneChainCompleteness.ArithmeticValuations.local_valuation_condition_7
