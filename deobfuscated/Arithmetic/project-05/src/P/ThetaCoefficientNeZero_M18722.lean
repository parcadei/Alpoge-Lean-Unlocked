import P.ExistsCommonFieldEmbeddings_M93345
import P.FlatGradedFrame_M49019

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g h : ℕ}

def period_matrix_relation_1 (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (k : ℕ) : Prop :=
  ∃ r ≤ k, ∃ (A : Fin r → Matrix (Fin h) (Fin g) ℂ) (Φ : Fin r →
    Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ),
    (∀ i, A i * period_matrix_1 Ω = period_matrix_1 W * (Φ i).map ((↑) : ℤ → ℂ)) ∧
      ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1 ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g h k M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}

noncomputable def period_linear_map_1 (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ) :
    period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin h) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (Φ.map ((↑) : ℤ → ℝ)).mulVecLin ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm.toLinearMap

variable (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ)

private theorem block_matrix_application (a : period_coordinate_space (Fin g)) :
    Sum.elim (period_linear_map_1 Φ a).1 (period_linear_map_1 Φ a).2 = Φ.map ((↑) : ℤ → ℝ) *ᵥ Sum.elim a.1 a.2 := by
  ext (i | i) <;> rfl

private theorem maps_period_lattice_to_period_lattice (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ l', period_linear_map_1 Φ (period_lattice_vector l) = period_lattice_vector l' := by
  refine ⟨(fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inl i), fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inr i)),
    ?_⟩
  ext i
  · exact (congrFun (block_matrix_application Φ _) (.inl i)).trans (by simp [period_lattice_vector, mulVec, dotProduct])
  · exact (congrFun (block_matrix_application Φ _) (.inr i)).trans (by simp [period_lattice_vector, mulVec, dotProduct])

private theorem period_vector_map {A : Matrix (Fin h) (Fin g) ℂ}
    (e : A * period_matrix_1 Ω = period_matrix_1 W * Φ.map ((↑) : ℤ → ℂ))
    (a : period_coordinate_space (Fin g)) : period_vector W (period_linear_map_1 Φ a) = A *ᵥ period_vector Ω a := by
  have p {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (a : period_coordinate_space (Fin n)) :
      period_vector X a = period_matrix_1 X *ᵥ complexify_vector_1 (Sum.elim a.1 a.2) := by
    rw [fromCols_mulVec, one_mulVec]
    rfl
  rw [p, p, mulVec_mulVec, e, block_matrix_application, ← mulVec_mulVec]
  congr 1
  ext i
  simp [complexify_vector_1, mulVec, dotProduct, -Fintype.sum_sum_type]

theorem real_pairing_eq_neg_symplectic_product (a b : period_coordinate_space (Fin g)) :
    real_pairing a b = -(Sum.elim a.1 a.2 ⬝ᵥ (J (Fin g) ℤ).map ((↑) : ℤ →
      ℝ) *ᵥ Sum.elim b.1 b.2) := by
  have : (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [this, J, fromBlocks_mulVec]
  simp [real_pairing, neg_mulVec, sub_eq_neg_add]

private theorem real_pairing_map {r : ℕ} {Φ : Fin r →
    Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ}
    (e : ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ) (a b : period_coordinate_space (Fin g)) :
    ∑ i, real_pairing (period_linear_map_1 (Φ i) a) (period_linear_map_1 (Φ i) b) = k ^ 2 * real_pairing a b := by
  have m {α β γ : Type} [Fintype β] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
      (X * Y).map ((↑) : ℤ → ℝ) = X.map ((↑) : ℤ → ℝ) * Y.map ((↑) : ℤ → ℝ) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have e' := congrArg (Int.castRingHom ℝ).mapMatrix e
  rw [map_sum, map_nsmul] at e'
  replace e' : ∑ i, ((Φ i)ᵀ * J (Fin h) ℤ * Φ i).map ((↑) : ℤ → ℝ) = k ^ 2 • (J (Fin g) ℤ).map
    ((↑) : ℤ → ℝ) := e'
  rw [real_pairing_eq_neg_symplectic_product, mul_neg, ← Nat.cast_pow, ← nsmul_eq_mul, ← dotProduct_smul, ← smul_mulVec,
    ← e', sum_mulVec,
    dotProduct_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_pairing_eq_neg_symplectic_product, block_matrix_application, block_matrix_application, m, m, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec _ ((Φ i)ᵀ.map _),
    transpose_map, vecMul_transpose]

theorem period_matrix_relation_1.exists_finite_order_relation_expansion (s : period_matrix_relation_1 Ω W k) (k₀ : k ≠ 0) (M₀ : M ≠ 0)
    (h_mem_2487 : is_period_matrix Ω) (hW : is_period_matrix W) :
    ∃ r ≤ k, ∃ c : ℂ, c ≠ 0 ∧ ∀ b, ∃ (u : paired_residue_indices (Fin g) (2 * k) → ℂ) (s : _ → Fin r →
      paired_residue_indices (Fin h) (2 * M * k * k)),
      (∀ d, IsOfFinOrder (u d)) ∧ c * theta_coefficient M Ω b = ∑ d, u d * ∏ i,
        theta_coefficient (2 * M * k * k) W (s d i) := by
  obtain ⟨r, hr, A, Φ, hA, hΦ⟩ := s
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (normalized_point_ne_zero hW even_two two_ne_zero 0)
  rw [period_coordinate_eval_eq hW] at hβ
  let T (i) := (k : ℝ)⁻¹ • period_linear_map_1 (Φ i)
  have form (a b) : ∑ i, 1 * real_pairing (T i a) (T i b) = 1 * real_pairing a b := by
    simp only [T, LinearMap.smul_apply, real_pairing_smul_left_1, real_pairing_smul_right_2,
      ← Finset.mul_sum, real_pairing_map hΦ]
    field_simp
  have integral_of_derivation_valuation_bounds := period_transformation_law.witt_filtration_finset_prod h_mem_2487 (fun _ => hW) (fun _ =>
    hW.period_matrix_level_one.stable_of_integral_pairing hW (residue_period_coordinates β)) T (fun i =>
      ((k : ℝ)⁻¹ : ℝ) • A i)
    (fun i a => by
      rw [LinearMap.smul_apply, period_map_real_smul, period_vector_map _ (hA i),
        smul_mulVec]; rfl) form
  choose c hc using period_function_eq_smul_theta (m := 2 * k) h_mem_2487 (even_two_mul k) integral_of_derivation_valuation_bounds fun l =>
    funext fun x => by
    obtain ⟨w, hw⟩ := smul_residue_coordinates_mem_lattice β
    have shift (i) :
      stable_of_integral_pairing 1 (residue_period_coordinates β) (theta_value_1 W)
      (T i (x + ((2 * k : ℕ) : ℝ) • period_lattice_vector l)) =
        complex_phase (-(1 * real_pairing (T i (((2 * k : ℕ) : ℝ) • period_lattice_vector l)) (T i x) : ℝ)) *
          stable_of_integral_pairing 1 (residue_period_coordinates β) (theta_value_1 W) (T i x) := by
      obtain ⟨l', e⟩ := maps_period_lattice_to_period_lattice (Φ i) l
      have : T i (((2 * k : ℕ) : ℝ) • period_lattice_vector l) = period_lattice_vector ((2 : ℤ) • l') := by
        rw [map_smul, LinearMap.smul_apply, e, smul_smul, period_lattice_vector_zsmul]
        congr 1
        push_cast
        field_simp
      rw [map_add, this, theta_translate_lattice_shift hW, ← complex_phase_eq_neg_one_pow,
        ← complex_phase_add, ← complex_phase_add, ← real_pairing_smul_left_1,
        show (2 : ℝ) • residue_period_coordinates β = period_lattice_vector w from hw,
          real_pairing_period_vectors, one_mul]
      congr 1
      refine complex_phase_eq_of_even_shift_1 (2 * (l'.1 ⬝ᵥ l'.2) + (w.1 ⬝ᵥ l'.2 - w.2 ⬝ᵥ l'.1)) ?_
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring
    rw [stable_of_integral_pairing, Finset.prod_congr rfl fun i _ => shift i, Finset.prod_mul_distrib,
      ← complex_phase_sum_2, ← mul_assoc, ← complex_phase_add,
      Finset.sum_neg_distrib, ← Complex.ofReal_sum, form, Complex.ofReal_mul, add_neg_cancel,
        complex_phase_zero, one_mul]
  obtain ⟨e, he⟩ : ∃ e, c e ≠ 0 := by
    by_contra! z
    have := congrFun (sum_residue_action (m := 2 * k) (F := fun a => ∏ i,
      stable_of_integral_pairing 1 (residue_period_coordinates β) (theta_value_1 W) (T i a))) 0
    simp only [hc, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, map_zero,
      smul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (Finset.prod_ne_zero_iff.2 fun _ _ => hβ) this.symm
  refine ⟨r, hr, c e, he, fun b => ?_⟩
  have value (d : paired_residue_indices (Fin g) (2 * k)) (i) :
    ∃ (u : ℂ) (s : paired_residue_indices (Fin h) (2 * M * k * k)), IsOfFinOrder u ∧
      stable_of_integral_pairing 1 (residue_period_coordinates β) (theta_value_1 W)
        (T i (residue_period_coordinates b - residue_period_coordinates e + period_lattice_vector (integer_series_to_laurent d))) = u *
        theta_coefficient (2 * M * k * k) W s := by
    obtain ⟨l, q⟩ :=
      maps_period_lattice_to_period_lattice (Φ i) ((2 * k : ℤ) • integer_series_to_laurent b + (-M : ℤ) • integer_series_to_laurent e +
      (2 * M * k : ℤ) • integer_series_to_laurent d)
    convert theta_coefficient_translation hW (M := 2 * M * k * k) (by positivity) ⟨M * k * k, by
      ring⟩ l β
    rw [torsion_card_le_degree_pow, ← q, LinearMap.smul_apply, ← map_smul, ← map_smul, period_lattice_vector_add,
      period_lattice_vector_add, period_lattice_vector_zsmul, period_lattice_vector_zsmul, period_lattice_vector_zsmul,
      residue_vector_eq_inv_smul_period, residue_vector_eq_inv_smul_period]
    congr 1
    push_cast
    match_scalars <;> field_simp
  choose u s hu value using value
  have rat : admissible_period_coordinates (residue_period_coordinates b - residue_period_coordinates e) := by
    simpa [sub_eq_add_neg] using admissible_coordinates_add (residue_coordinates_admissible b)
      (admissible_period_int_smul (residue_coordinates_admissible e) (-1))
  refine ⟨_, s, fun d =>
    (finite_order_phase_of_pairing (residue_coordinates_admissible e) rat (-1)).mul
    ((finite_order_phase_of_pairing (residue_coordinates_admissible e)
      (period_lattice_vector_condition (integer_series_to_laurent d)) (-2)).mul
      ((complex_phase_is_of_fin_order ((integer_series_to_laurent d).1 ⬝ᵥ (integer_series_to_laurent d).2 : ℤ)).mul
      ((finite_order_phase_of_pairing (period_lattice_vector_condition (integer_series_to_laurent d)) rat 1).mul
        (Finset.prod_induction (s := Finset.univ) (u d) _ (fun _ _ => .mul) .one fun i _ =>
          hu d i)))), ?_⟩
  have q := congrFun (hc e) (residue_period_coordinates b - residue_period_coordinates e)
  simp only [residue_action_on_period_function, period_translate, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ArithmeticLinearAlgebra.stable_of_integral_pairing.eq_1 1 (period_lattice_vector _),
    ArithmeticLinearAlgebra.stable_of_integral_pairing.eq_1 1 (residue_period_coordinates e), value,
    sub_add_cancel, Finset.prod_mul_distrib] at q
  simp only [mul_assoc, ← Finset.mul_sum]
  push_cast at q ⊢
  rw [q, mul_left_comm, ← mul_assoc (complex_phase _), ← complex_phase_add, neg_mul, neg_add_cancel, complex_phase_zero,
    one_mul, theta_coefficient]

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Module Height

theorem theta_coefficient_ne_zero {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : is_period_matrix Ω) (hM : Even M)
    (M₀ : M ≠ 0) :
    theta_coefficient M Ω ≠ 0 := fun e => normalized_point_ne_zero h hM M₀ 0 (funext fun b => by
  rw [period_coordinate_eval_eq h, stable_of_integral_pairing, zero_add, show theta_value_1 _ _ = 0 from congrFun e b,
    mul_zero, Pi.zero_apply])

theorem log_height_le_of_orbit_approximation :
    ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : AlgebraicPeriodData g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 →
      finrank ℚ L ≤ n → is_period_matrix W →
      period_matrix_height_condition n W → period_matrix_relation_1 z.Ω W k → logHeight z.y ≤ H n := by
  refine ⟨fun n => n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n)), by fun_prop, ?_⟩
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.exists_finite_order_relation_expansion k₀ hM z.exi_130 hW
  obtain ⟨μ, μ₀, hμ⟩ := z.torsion_subgroup_reduction
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => theta_coefficient_ne_zero hW (M := 8) (by decide) (by
    decide) (funext fun b => by
    rw [theta_coefficient_eq_phase_mul_constant hW, e, q, Pi.zero_apply, mul_zero])
  have infinite_place_bounds_1 := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := embedding_power_comparison (δ := paired_residue_indices (Fin h) 2) (ε := paired_residue_indices (Fin g)
    (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • theta_coefficient (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero infinite_place_bounds_1) (theta_coefficient_ne_zero hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h)
      (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := theta_fourth_power_expansion hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib,
        Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) :
    Fintype.card (paired_residue_indices (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by
    omega, card _ _ _ (by omega) le_rfl two_pos]

end NumberFieldEmbeddings_1

end
