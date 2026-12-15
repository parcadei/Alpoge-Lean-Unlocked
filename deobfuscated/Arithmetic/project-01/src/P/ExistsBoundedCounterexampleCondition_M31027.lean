import P.InseparableResidueComparison_M45289
import P.ExistsAdjoinCoeffsOfValuationCover_M91424
import P.ExistsAnalyticInverseAdd_M14224
set_option autoImplicit false

namespace ProjectiveVarieties_1.E.is_locally_admissible
open NumberField Module SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1
variable {K : Type} [Field K] [NumberField K]
def PolynomialExpressionBound (H : ℝ) (k : ℕ) (x : K) : Prop := Pol_100 (norm_sq_mul_pow_le_sum_of_squares k (finrank ℚ K) H) x

section
variable (block_diagonal_adjoint : dedekind_domain_arithmetic_condition_2) {H : ℝ} (H1 : 1 ≤ H) {a b : ℕ} {x y : K}
include block_diagonal_adjoint H1
theorem mono (h : PolynomialExpressionBound H a x) (l : a ≤ b) : PolynomialExpressionBound H b x := adjoint_translation_formula.mono h ((block_diagonal_adjoint a b _ _ 0 H H finrank_pos H1).2.2.1 l le_rfl le_rfl)
theorem mul (h : PolynomialExpressionBound H a x) (k : PolynomialExpressionBound H b y) : PolynomialExpressionBound H (a + b + 1) (x * y) := adjoint_translation_formula.mono (adjoint_translation_formula.mul h k) (block_diagonal_adjoint a b _ 0 0 H H finrank_pos H1).2.2.2.1
theorem finrank_le_sum_local_contributions (a : ℕ) : 1 ≤ norm_sq_mul_pow_le_sum_of_squares a (finrank ℚ K) H := H1.trans (block_diagonal_adjoint a 0 _ 0 0 H H finrank_pos H1).1
theorem add (h : PolynomialExpressionBound H a x) (k : PolynomialExpressionBound H b y) : PolynomialExpressionBound H (a + b + 4) (x + y) := by
  have p := (block_diagonal_adjoint a b _ 0 0 H H (finrank_pos (R := ℚ) (M := K)) H1).2.2.2.1
  have q : (2 : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares 2 (finrank ℚ K) H := by exact_mod_cast (block_diagonal_adjoint 0 0 _ 0 2 H H finrank_pos H1).2.1
  have r := (block_diagonal_adjoint (a + b + 1) 2 _ 0 0 H H (finrank_pos (R := ℚ) (M := K)) H1).2.2.2.1
  rw [show a + b + 1 + 2 + 1 = a + b + 4 from rfl] at r
  exact adjoint_translation_formula.mono (adjoint_translation_formula.add h k) ((mul_le_mul p q zero_le_two (zero_le_one.trans (finrank_le_sum_local_contributions block_diagonal_adjoint H1 (a + b + 1)))).trans r)
theorem exi_104 (h : PolynomialExpressionBound H a x) (x0 : x ≠ 0) : PolynomialExpressionBound H (a + 4) x⁻¹ := by
  refine adjoint_translation_formula.mono (adjoint_translation_formula.exi_104 le_rfl h x0) ((pow_le_pow_right₀ (finrank_le_sum_local_contributions block_diagonal_adjoint H1 a) (show _ ≤ finrank ℚ K * 3 by have := finrank_pos (R := ℚ) (M := K); omega)).trans ?_)
  rw [pow_mul]
  have p := (block_diagonal_adjoint a 0 _ 0 0 H H (finrank_pos (R := ℚ) (M := K)) H1).2.2.2.2.2.1
  have q := (block_diagonal_adjoint (a + 1) 0 _ 0 3 H H (finrank_pos (R := ℚ) (M := K)) H1).2.2.2.2.1
  rw [show a + 1 + 3 = a + 4 from rfl] at q
  exact (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans (finrank_le_sum_local_contributions block_diagonal_adjoint H1 a)) _) p 3).trans q
theorem polynomial_bound_of_arithmetic_point (h : arithmetic_point_condition (norm_sq_mul_pow_le_sum_of_squares a (finrank ℚ K) H) x) : PolynomialExpressionBound H a x := ⟨⟨1, one_pos, by simpa using finrank_le_sum_local_contributions block_diagonal_adjoint H1 a, by simpa using h.1⟩, h.2⟩
theorem linear_differential_operator_identity {t : ℕ} (h : (t : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares a (finrank ℚ K) H) : PolynomialExpressionBound H a (t : K) := polynomial_bound_of_arithmetic_point block_diagonal_adjoint H1 ⟨adjoint_translation_formula.linear_differential_operator_identity t, fun ι => by simpa using h⟩
theorem homogeneous_pullback_vanishing (a : ℕ) : PolynomialExpressionBound H a (0 : K) := by simpa using linear_differential_operator_identity (K := K) (t := 0) block_diagonal_adjoint H1 (by simpa using zero_le_one.trans (finrank_le_sum_local_contributions block_diagonal_adjoint H1 a))
theorem tendsto_of_flat_valuation_transfer (a : ℕ) : PolynomialExpressionBound H a (1 : K) := by simpa using linear_differential_operator_identity (K := K) (t := 1) block_diagonal_adjoint H1 (by simpa using finrank_le_sum_local_contributions block_diagonal_adjoint H1 a)
omit block_diagonal_adjoint H1 in
theorem exi_106 (h : PolynomialExpressionBound H a x) : PolynomialExpressionBound H a (-x) := ⟨h.1.imp fun _ q => ⟨q.1, q.2.1, by simpa using q.2.2.neg⟩, fun ι => by simpa using h.2 ι⟩
theorem pol_100 {ι : Type} [Fintype ι] {f : ι → K} (h : ∀ i, PolynomialExpressionBound H a (f i)) {n : ℕ} (c : Fintype.card ι ≤ n) : PolynomialExpressionBound H (n * (a + 4)) (∑ i, f i) := by
  refine mono block_diagonal_adjoint H1 (a := (Finset.univ : Finset ι).card * (a + 4)) ?_ (Nat.mul_le_mul_right _ c)
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => exact homogeneous_pullback_vanishing block_diagonal_adjoint H1 _
  | cons i s m k => rw [Finset.sum_cons, Finset.card_cons]; exact mono block_diagonal_adjoint H1 (add block_diagonal_adjoint H1 (h i) k) (le_of_eq (by ring))
theorem witt_filtration_finset_prod {ι : Type} [Fintype ι] {f : ι → K} (h : ∀ i, PolynomialExpressionBound H 0 (f i)) {n : ℕ} (c : Fintype.card ι ≤ n) : PolynomialExpressionBound H n (∏ i, f i) := by
  refine mono block_diagonal_adjoint H1 (a := (Finset.univ : Finset ι).card) ?_ c
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => exact tendsto_of_flat_valuation_transfer block_diagonal_adjoint H1 _
  | cons i s m k => rw [Finset.prod_cons, Finset.card_cons]; exact mono block_diagonal_adjoint H1 (mul block_diagonal_adjoint H1 (h i) k) (le_of_eq (by ring))
theorem det {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ K) (h : ∀ i j, PolynomialExpressionBound H 0 (A i j)) {n : ℕ} (c : Fintype.card μ ≤ n) : PolynomialExpressionBound H (n.factorial * (n + 4)) A.det := by
  rw [Matrix.det_apply]
  refine pol_100 block_diagonal_adjoint H1 (fun σ => ?_) (by rw [Fintype.card_perm]; exact Nat.factorial_le c)
  have p := witt_filtration_finset_prod block_diagonal_adjoint H1 (fun i => h (σ i) i) c
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact exi_106 p

theorem exi_110 {c : ℕ} (red : ∀ D : ℕ, 0 < D → ∀ y : 𝓞 K, ∃ z : 𝓞 K, arithmetic_point_condition (D * norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) H) ((y - D * z : 𝓞 K) : K)) {ι : Type} [Fintype ι] (d : ι → K) {M n : ℕ} (M0 : 0 < M)
    (cn : Fintype.card ι ≤ n) (s : ∀ i, PolynomialExpressionBound H a (d i)) (h : ∀ O : ValuationSubring K, O.valuation (M : K) = 1 → (∀ i, d i ∈ O) ∧ ∃ i, O.valuation (d i) = 1) :
    ∃ y : ι → K, ∑ i, y i * d i = 1 ∧ ∀ i, PolynomialExpressionBound H ((n + 2) * (2 * a + c + 20)) (y i) ∧ ∀ O : ValuationSubring K, O.valuation (M : K) = 1 → y i ∈ O := by
  classical
  obtain ⟨i₀, z⟩ := (h ⊤ (((⊤ : ValuationSubring K).valuation_eq_one_iff ⟨M, trivial⟩).1 (IsUnit.of_mul_eq_one ⟨(M : K)⁻¹, trivial⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 M0.ne')))))).2
  have z : d i₀ ≠ 0 := fun e => by simp [e] at z
  have is_term_sum := exi_104 block_diagonal_adjoint H1 (s i₀) z
  obtain ⟨D, padic_field_derivation, ana_102, u⟩ := is_term_sum.1
  obtain ⟨t, k, y, t0, packing_degree_bound_1, ⟨t', matrix_family_bounded_sum⟩, e⟩ := exists_adjoin_coeffs_of_valuation_cover d i₀ padic_field_derivation ⟨_, u⟩ (inv_mul_cancel_right₀ z _) fun O o => (h O o).2
  choose q hq using red D padic_field_derivation
  have adjoint_relation_of_local_coordinates : (t : K) ≠ 0 := Nat.cast_ne_zero.2 t0.ne'
  have st : PolynomialExpressionBound H (a + 4) (t : K) := linear_differential_operator_identity block_diagonal_adjoint H1 ((Nat.cast_le.2 packing_degree_bound_1).trans ana_102)
  let r : ι → K := fun i => ((y i - D * q (y i) : 𝓞 K) : K)
  have sr : ∀ i, PolynomialExpressionBound H (a + 4 + c + 1) (r i) := fun i => polynomial_bound_of_arithmetic_point block_diagonal_adjoint H1 ⟨(hq _).1, fun ι => ((hq _).2 ι).trans
    ((mul_le_mul_of_nonneg_right ana_102 (zero_le_one.trans (finrank_le_sum_local_contributions block_diagonal_adjoint H1 c))).trans (block_diagonal_adjoint _ c _ 0 0 H H finrank_pos H1).2.2.2.1)⟩
  have ope_100 := mul block_diagonal_adjoint H1 (add block_diagonal_adjoint H1 st (exi_106 (pol_100 block_diagonal_adjoint H1 (fun i => mul block_diagonal_adjoint H1 (sr i) (s i)) cn))) is_term_sum
  refine ⟨fun i => (t : K)⁻¹ * (r i + if i = i₀ then (t + -∑ i, r i * d i) * (d i₀)⁻¹ else 0), ?_, fun i => ⟨?_, fun O o => mul_mem ?_ (add_mem (int O _) ?_)⟩⟩
  · simp only [mul_assoc, add_mul (r _), ite_mul, zero_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    field_simp
    ring
  · refine mono block_diagonal_adjoint H1 (mul block_diagonal_adjoint H1 (exi_104 block_diagonal_adjoint H1 st adjoint_relation_of_local_coordinates) (add block_diagonal_adjoint H1 (sr i) (b := a + 4 + n * (a + 4 + c + 1 + a + 1 + 4) + 4 + (a + 4) + 1) ?_)) (by nlinarith)
    split_ifs
    exacts [ope_100, homogeneous_pullback_vanishing block_diagonal_adjoint H1 _]
  · have m : (t : K) * t' = M ^ k := by exact_mod_cast matrix_family_bounded_sum.symm
    rw [show (t : K)⁻¹ = t' * (M : K)⁻¹ ^ k by rw [inv_pow, ← m, mul_inv, mul_left_comm, mul_inv_cancel₀ fun e => pow_ne_zero k (Nat.cast_ne_zero.2 M0.ne') (by rw [← m, e, mul_zero]), mul_one]]
    exact mul_mem (natCast_mem O _) (pow_mem (by rw [← O.valuation_le_one_iff, map_inv₀, o, inv_one]) k)
  · split_ifs
    · rw [show (t + -∑ i, r i * d i) * (d i₀)⁻¹ = D * (d i₀)⁻¹ * ∑ i, q (y i) * d i by
        rw [← e, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [r]; push_cast; ring]
      exact mul_mem (int O ⟨_, u⟩) (sum_mem fun i _ => mul_mem (int O _) ((h O o).1 i))
    · exact zero_mem _

theorem prime_specialization_of_uniformizer {c σ : ℕ} (red : ∀ D : ℕ, 0 < D → ∀ y : 𝓞 K, ∃ z : 𝓞 K, arithmetic_point_condition (D * norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) H) ((y - D * z : 𝓞 K) : K)) {μ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype ν]
    (A : Matrix μ ν K) {M : ℕ} (cs : Fintype.card μ + Fintype.card ν ≤ σ) (M0 : 0 < M) (s : ∀ i j, PolynomialExpressionBound H 0 (A i j))
    (h : ∀ O : ValuationSubring K, O.valuation (M : K) = 1 → (∀ i j, A i j ∈ O) ∧ ∃ I : μ → ν, O.valuation (A.submatrix id I).det = 1) : ∃ B : Matrix ν μ K, A * B = 1 ∧ ∀ i j,
      PolynomialExpressionBound H ((σ + 1) ^ σ * (((σ + 1) ^ σ + 2) * (2 * (σ.factorial * (σ + 4)) + c + 20) + σ * (σ.factorial * (σ + 4) + 5) + 5)) (B i j) ∧ ∀ O : ValuationSubring K, O.valuation (M : K) = 1 → B i j ∈ O := by
  classical
  have cm : Fintype.card μ ≤ σ := by omega
  have cn : Fintype.card (μ → ν) ≤ (σ + 1) ^ σ := by
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right σ.succ_pos cm)
  obtain ⟨y, e, hy⟩ := exi_110 block_diagonal_adjoint H1 red (fun I : μ → ν => (A.submatrix id I).det) M0 cn (fun I => det block_diagonal_adjoint H1 _ (fun i j => s _ _) cm) fun O o => ⟨fun I => mollify_support_and_fderiv O _ fun i j => (h O o).1 _ _, (h O o).2⟩
  refine ⟨∑ I, y I • ((1 : Matrix ν ν K).submatrix id I * (A.submatrix id I).adjugate), ?_, fun i j => ?_⟩
  · rw [Matrix.mul_sum, ← one_smul K (1 : Matrix μ μ K), ← e, Finset.sum_smul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, show A * (1 : Matrix ν ν K).submatrix id I = A.submatrix id I by ext; simp [Matrix.mul_apply, Matrix.one_apply], Matrix.mul_adjugate, mul_smul]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Matrix.adjugate_apply, Matrix.submatrix_apply, Matrix.one_apply]
  refine ⟨pol_100 block_diagonal_adjoint H1 (a := _ + _ + 1) (fun I => mul block_diagonal_adjoint H1 (hy I).1 (pol_100 block_diagonal_adjoint H1 (a := _ + 1) (fun k => ?_) cm)) cn, fun O o => sum_mem fun I _ => mul_mem ((hy I).2 O o) (sum_mem fun k _ => mul_mem ?_
    (mollify_support_and_fderiv O _ (valuation_of_transcendence_basis (· ∈ O) O.zero_mem O.one_mem _ (fun _ _ => (h O o).1 _ _) _ _)))⟩
  · refine mono block_diagonal_adjoint H1 (mul block_diagonal_adjoint H1 (a := 0) ?_ (det block_diagonal_adjoint H1 _ (valuation_of_transcendence_basis (PolynomialExpressionBound H 0) (homogeneous_pullback_vanishing block_diagonal_adjoint H1 0) (tendsto_of_flat_valuation_transfer block_diagonal_adjoint H1 0) (A.submatrix id I) (fun _ _ => s _ _) j k) cm)) (by omega)
    split_ifs
    exacts [tendsto_of_flat_valuation_transfer block_diagonal_adjoint H1 0, homogeneous_pullback_vanishing block_diagonal_adjoint H1 0]
  · split_ifs
    exacts [O.one_mem, O.zero_mem]
end

theorem exists_computable_bound (k : primrec_computable_arithmetic_closure) (c : ℕ) : Computable fun σ : ℕ => (σ + 1) ^ σ * (((σ + 1) ^ σ + 2) * (2 * (σ.factorial * (σ + 4)) + c + 20) + σ * (σ.factorial * (σ + 4) + 5) + 5) := by
  have A := fun {f g : ℕ → ℕ} a b => ((k f g).1 a b).1
  have M := fun {f g : ℕ → ℕ} a b => ((k f g).1 a b).2.1
  have p : Primrec fun σ : ℕ => (σ + 1) ^ σ := ((k _ _).1 Primrec.succ Primrec.id).2.2.1
  have f : Primrec fun σ : ℕ => σ.factorial * (σ + 4) := M ((k _ _).1 Primrec.id Primrec.id).2.2.2 (A Primrec.id (.const 4))
  exact (M p (A (A (M (A p (.const 2)) (A (A (M (.const 2) f) (.const c)) (.const 20))) (M Primrec.id (A f (.const 5)))) (.const 5))).to_comp
end ProjectiveVarieties_1.E.is_locally_admissible

namespace ProjectiveVarieties_1.E
open NumberField Module SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1

theorem matrix_height_of_ideal_bound : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → dedekind_valuation_hypothesis_1 → right_inverse_with_bounded_entries := by
  rintro - e ⟨c, hc⟩
  refine ⟨_, is_locally_admissible.exists_computable_bound e.primitive_recursive c, fun σ μ ν K _ _ _ _ _ A M H cs M0 H1 s h => ?_⟩
  have d : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have extend_with_witnesses : 1 ≤ H * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le H1 d
  refine is_locally_admissible.prime_specialization_of_uniformizer e.log_exp_condition extend_with_witnesses (fun D padic_field_derivation y => ((hc K D padic_field_derivation).2 y).imp fun z q => ⟨q.1, fun ι => (q.2 ι).trans (mul_le_mul_of_nonneg_left ?_ D.cast_nonneg)⟩) A cs M0
    (fun i j => adjoint_translation_formula.mono (s i j) ((le_mul_of_one_le_right (zero_le_one.trans H1) d).trans (e.log_exp_condition 0 0 _ 0 0 _ 0 finrank_pos extend_with_witnesses).1)) h
  exact (e.log_exp_condition c c _ _ 0 _ _ finrank_pos d).2.2.1 le_rfl le_rfl (le_mul_of_one_le_left (zero_le_one.trans d) H1)
end ProjectiveVarieties_1.E
