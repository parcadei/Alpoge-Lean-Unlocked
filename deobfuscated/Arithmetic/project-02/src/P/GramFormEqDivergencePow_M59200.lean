import P.PrescribedLocalFactors_M90224
import P.ExistsPolynomialRelationOnCone_M01928

namespace NumberFieldEmbeddings_1

open w_arith.AbelianHeights_1 Matrix

variable {g : ℕ}

noncomputable def upper_triangular_entry (Z : Matrix (Fin g) (Fin g) ℂ) (p : upper_triangular_indices g) : ℂ :=
  Z p.1.1 p.1.2 / if p.1.1 = p.1.2 then 2 else 1

noncomputable def symmetric_square_matrix_1 (A : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (upper_triangular_indices g) (upper_triangular_indices g) ℂ :=
  of fun q p => upper_triangular_entry (A * upper_triangular_basis_matrix p * Aᵀ) q

private theorem upper_triangular_basis_is_symm (p : upper_triangular_indices g) : (upper_triangular_basis_matrix p).IsSymm := by
  simp [upper_triangular_basis_matrix, Matrix.IsSymm, add_comm]

private theorem upper_triangular_basis_entry (p q : upper_triangular_indices g) :
    upper_triangular_entry (upper_triangular_basis_matrix p) q = if p = q then 1 else 0 := by
  obtain ⟨⟨i, j⟩, h : i ≤ j⟩ := p
  obtain ⟨⟨k, l⟩, h' : k ≤ l⟩ := q
  simp only [upper_triangular_entry, upper_triangular_basis_matrix, Matrix.add_apply, single_apply, Subtype.mk.injEq,
    Prod.mk.injEq]
  split_ifs <;> first | omega | norm_num

private theorem sum_upper_triangular_basis_eq_self {Z : Matrix (Fin g) (Fin g) ℂ} (h : Z.IsSymm) :
    ∑ p, upper_triangular_entry Z p • upper_triangular_basis_matrix p = Z := by
  have key : ∀ q : upper_triangular_indices g,
    (∑ p, upper_triangular_entry Z p • upper_triangular_basis_matrix p) q.1.1 q.1.2 = Z q.1.1 q.1.2 :=
    fun q => by
      have h0 : (if q.1.1 = q.1.2 then 2 else 1 : ℂ) ≠ 0 := by split_ifs <;> norm_num
      rw [← div_left_inj' h0, Matrix.sum_apply, Finset.sum_div]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_div_assoc]
      change ∑ p, upper_triangular_entry Z p * upper_triangular_entry (upper_triangular_basis_matrix p) q = upper_triangular_entry Z
        q
      simp [upper_triangular_basis_entry]
  ext i j
  rcases le_total i j with k | k
  · exact key ⟨(i, j), k⟩
  · rw [← h.apply i j, ← key ⟨(j, i), k⟩, Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ =>
      congrArg (upper_triangular_entry Z p * ·) ((upper_triangular_basis_is_symm p).apply j i)

private theorem sum_basis_eq_congruence (A : Matrix (Fin g) (Fin g) ℂ) (p : upper_triangular_indices g) :
    ∑ q, symmetric_square_matrix_1 A q p • upper_triangular_basis_matrix q = A * upper_triangular_basis_matrix p * Aᵀ :=
  sum_upper_triangular_basis_eq_self (by simp [Matrix.IsSymm, (upper_triangular_basis_is_symm p).eq, Matrix.mul_assoc])

private theorem symmetric_square_mul (A B : Matrix (Fin g) (Fin g) ℂ) :
    symmetric_square_matrix_1 (A * B) = symmetric_square_matrix_1 A * symmetric_square_matrix_1 B := by
  ext q p
  have : A * B * upper_triangular_basis_matrix p * (A * B)ᵀ = A * (B * upper_triangular_basis_matrix p * Bᵀ) * Aᵀ := by
    simp [Matrix.mul_assoc]
  rw [symmetric_square_matrix_1, of_apply, this, ← sum_basis_eq_congruence, Matrix.mul_sum, Matrix.sum_mul,
    upper_triangular_entry,
    Matrix.sum_apply, Finset.sum_div, mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_div_assoc, mul_comm]
  rfl

private theorem symmetric_square_diagonal (d : Fin g → ℂ) :
    symmetric_square_matrix_1 (diagonal d) = diagonal fun p => d p.1.1 * d p.1.2 := by
  ext q p
  have : symmetric_square_matrix_1 (diagonal d) q p = d q.1.1 * d q.1.2 * upper_triangular_entry
    (upper_triangular_basis_matrix p) q := by
    simp only [symmetric_square_matrix_1, of_apply, upper_triangular_entry, diagonal_transpose, mul_diagonal,
      diagonal_mul]
    ring
  simp [this, upper_triangular_basis_entry, diagonal_apply, eq_comm]

private theorem prod_upper_triangular_eq_pow (d : Fin g → ℂ) :
    ∏ p : upper_triangular_indices g, d p.1.1 * d p.1.2 = (∏ i, d i) ^ (g + 1) := by
  have h (f : Fin g × Fin g → ℂ) :
    ∏ p : upper_triangular_indices g, f p.1 = ∏ i, ∏ j, if i ≤ j then f (i, j) else 1 := by
    rw [← Fintype.prod_prod_type' fun i j => if i ≤ j then f (i, j) else 1, ← Finset.prod_filter]
    exact (Finset.prod_subtype _ (by simp) f).symm
  rw [Finset.prod_mul_distrib, h fun p => d p.1, h fun p => d p.2,
    Finset.prod_comm (f := fun i j => ite (i ≤ j) (d j) 1), ← Finset.prod_mul_distrib,
      ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have k (j : Fin g) :
    ((if i ≤ j then d i else 1) * if j ≤ i then d i else 1) = d i * if i = j then d i else 1 := by
    split_ifs <;> first | omega | simp
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ => k j, Finset.prod_mul_distrib]
  simp [pow_succ]

theorem det_symmetric_square_1 (A : Matrix (Fin g) (Fin g) ℂ) :
    (symmetric_square_matrix_1 A).det = A.det ^ (g + 1) := by
  have hd (d : Fin g → ℂ) : (symmetric_square_matrix_1 (diagonal d)).det = (diagonal d).det ^ (g + 1) := by
    rw [symmetric_square_diagonal, det_diagonal, det_diagonal, prod_upper_triangular_eq_pow]
  have hm (A B : Matrix (Fin g) (Fin g) ℂ) :
      (symmetric_square_matrix_1 (A * B)).det = (symmetric_square_matrix_1 A).det * (symmetric_square_matrix_1 B).det := by
    rw [symmetric_square_mul, det_mul]
  refine diagonal_transvection_induction (fun A => (symmetric_square_matrix_1 A).det = A.det ^ (g + 1)) A
    (fun d _ => hd d)
    (fun t => ?_) fun A B hA hB => by rw [hm, hA, hB, det_mul, mul_pow]
  obtain ⟨i, j, h, c⟩ := t
  have e : diagonal (Function.update 1 i 2) * transvection i j c =
      transvection i j c * transvection i j c * diagonal (Function.update 1 i 2) := by
    rw [transvection_mul_transvection_same _ _ h]
    ext k l
    simp only [diagonal_mul, mul_diagonal, transvection, Matrix.add_apply, Matrix.one_apply,
      single_apply,
      Function.update_apply, Pi.one_apply]
    split_ifs <;> first | omega | ring
  have h₁ := hm (transvection i j c) (transvection i j (-c))
  rw [transvection_mul_transvection_same _ _ h, add_neg_cancel, transvection_zero, ← diagonal_one,
    hd] at h₁
  have h₂ : (symmetric_square_matrix_1 (transvection i j c)).det ≠ 0 :=
    left_ne_zero_of_mul (h₁.symm.trans_ne (by simp))
  have h₃ : (symmetric_square_matrix_1 (diagonal (Function.update 1 i 2))).det ≠ 0 := by
    rw [hd, det_diagonal]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun k _ => by
      rw [Function.update_apply]; split_ifs <;> simp)
  have h₄ := congrArg (fun A => (symmetric_square_matrix_1 A).det) e
  simp only [hm] at h₄
  rw [mul_comm, mul_left_inj' h₃, left_eq_mul₀ h₂] at h₄
  rw [TransvectionStruct.toMatrix_mk, h₄, det_transvection_of_ne _ _ h, one_pow]

theorem card_upper_triangular_indices_3 (g : ℕ) : Fintype.card (upper_triangular_indices g) = g * (g + 1) / 2 := by
  have h := prod_upper_triangular_eq_pow (g := g) fun _ => 2
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← sq, ← pow_mul] at h
  have h' : 2 * Fintype.card (upper_triangular_indices g) = g * (g + 1) :=
    Nat.pow_right_injective le_rfl (by exact_mod_cast h)
  omega

private theorem upper_triangular_basis_quadratic_form (u : Fin g → ℂ) (p : upper_triangular_indices g) :
    u ⬝ᵥ upper_triangular_basis_matrix p *ᵥ u = 2 * (u p.1.1 * u p.1.2) := by
  simp only [upper_triangular_basis_matrix, add_mulVec, single_mulVec, dotProduct_add, one_mul]
  change u ⬝ᵥ Pi.single _ _ + u ⬝ᵥ Pi.single _ _ = _
  rw [dotProduct_single, dotProduct_single]
  ring

theorem exists_symmetric_square_matrix (A : Matrix (Fin g) (Fin g) ℂ) :
    ∃ B : Matrix (upper_triangular_indices g) (upper_triangular_indices g) ℂ,
    B.det = A.det ^ (g + 1) ∧ ∀ (u : Fin g → ℂ) (p : upper_triangular_indices g),
      (u ᵥ* A) p.1.1 * (u ᵥ* A) p.1.2 = ∑ q : upper_triangular_indices g, u q.1.1 * u q.1.2 * B q p := by
  refine ⟨_, det_symmetric_square_1 A, fun u p => mul_left_cancel₀ two_ne_zero ?_⟩
  rw [← upper_triangular_basis_quadratic_form, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    mulVec_mulVec,
    ← sum_basis_eq_congruence, sum_mulVec, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mulVec, dotProduct_smul, upper_triangular_basis_quadratic_form, smul_eq_mul]
  ring

end NumberFieldEmbeddings_1

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex w_arith.AbelianHeights_1

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : IntegralSymplecticAffineMap ν} {κ : ℂ}
    {A : Matrix ν ν ℂ}

omit [DecidableEq ν] in
theorem theta_term_translate_2 (h : Ω.IsSymm) (c a : period_coordinate_space ν) (l : ν → ℤ) :
    complex_phase (real_pairing c a) * term Ω (a + c) l =
    complex_phase (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a) *
      (complex_phase (2 * (exists_uniform_model_threshold c l ⬝ᵥ period_vector Ω a)) * term Ω c l) := by
  have e₁ : exists_uniform_model_threshold (a + c) l = complexify_vector_1 a.1 + exists_uniform_model_threshold c l :=
    funext fun i => by simp [exists_uniform_model_threshold, complexify_vector_1]; ring
  have e₂ : ∀ b : period_coordinate_space ν,
    (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • exists_uniform_model_threshold b l - complexify_vector_1 b.1 := fun b =>
    funext fun i => by simp [exists_uniform_model_threshold, complexify_vector_1]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [← complex_phase_add, real_pairing, period_vector, ofReal_sub, ← complexify_dot_product_2,
    Prod.fst_add, Prod.snd_add, complexify_add_1, mulVec_add,
    add_dotProduct, dotProduct_add, two_smul, sub_dotProduct,
      dot_mul_vec_comm_of_symm h (complexify_vector_1 a.1) (exists_uniform_model_threshold c l),
    dotProduct_comm (complexify_vector_1 c.2)]
  congr 1
  ring

theorem has_deriv_at_theta_moment (h : (Ω.map im).PosDef) (c : period_coordinate_space ν) (z : ν → ℂ) (j : ν) :
    HasDerivAt (fun s : ℂ => ∑' l,
      complex_phase (s * (2 * (exists_uniform_model_threshold c l ⬝ᵥ z))) * (exists_uniform_model_threshold c l j * term Ω c l))
      (Real.pi * I * ∑' l, 2 * (exists_uniform_model_threshold c l ⬝ᵥ z) * (exists_uniform_model_threshold c l j * term Ω c l)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := exists_exponential_term_bound h c (Real.pi * (2 * ‖z‖) + 1)
  refine has_deriv_at_phase_sum one_pos ((summable_exp_neg_sum_abs_1.mul_left K).mul_left
    (Real.exp ((Real.pi * (2 * ‖z‖) + 1) * ∑ i, |c.1 i|))) fun l s hs => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by
    simpa using hε.le) l) (Real.exp_pos _).le)
  have h1 (i) : ‖exists_uniform_model_threshold c l i‖ ≤ |c.1 i| + |(l i : ℝ)| :=
    (norm_add_le _ _).trans (by simp [add_comm])
  have h2 : ‖exists_uniform_model_threshold c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_le_pi_norm z i) (h1 i) (norm_nonneg _) (norm_nonneg _)
  have h3 := Finset.single_le_sum (f := fun i => |c.1 i| + |(l i : ℝ)|) (fun _ _ => by
    positivity) (Finset.mem_univ j)
  rw [norm_mul, norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, norm_complex_phase_eq_exp, ← mul_add,
    ← Finset.sum_add_distrib,
    add_mul, one_mul, Real.exp_add, ← mul_assoc (Real.exp _), mul_assoc Real.pi, ← mul_neg]
  gcongr
  · refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
    exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  · linarith [h1 j, Real.add_one_le_exp (∑ i, (|c.1 i| + |(l i : ℝ)|))]

theorem weighted_term_expansion (h : is_period_matrix Ω) (c a : period_coordinate_space ν) (j : ν) :
    HasDerivAt (fun t : ℝ => complex_phase (real_pairing c (t • a)) * period_coordinate_2 Ω (t • a + c) (some j))
      (a.1 j * theta_value_1 Ω c + Real.pi * I * ∑' l,
        2 * (exists_uniform_model_threshold c l ⬝ᵥ period_vector Ω a) * (exists_uniform_model_threshold c l j * term Ω c l)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => complex_phase (s * s * (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a))) 0
    0 := by
    simpa [complex_phase] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const
      (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := ((((hasDerivAt_id' (0 : ℝ)).mul_const (a.1 j)).ofReal_comp).mul
    (period_coordinate_derivative h c a)).add
    (HasDerivAt.comp_ofReal (z := 0) (h1.mul (has_deriv_at_theta_moment h.2 c (period_vector Ω a) j)))
  convert h2 using 1
  · funext t
    have h3 := ((summable_norm_weighted_theta_term h.2 (t • a + c) (some j)).of_norm.hasSum.sub
      ((summable_norm_weighted_theta_term h.2 (t • a + c) none).of_norm.hasSum.mul_left
        ((t * a.1 j : ℝ) : ℂ))).mul_left
        (complex_phase (real_pairing c (t • a)))
    rw [← period_coordinate_eq_tsum, ← period_coordinate_eq_tsum, period_coordinate_none_1 h.1] at h3
    rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, stable_of_integral_pairing, ofReal_one, one_mul,
      mul_left_comm, ← sub_eq_iff_eq_add',
      ← mul_sub, ← h3.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have h4 := theta_term_translate_2 h.1 c (t • a) l
    simp only [period_map_real_smul, Prod.smul_fst, complexify_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul,
      mul_left_comm 2 (t : ℂ), ← mul_assoc (t : ℂ) t] at h4
    simp only [Option.elim, exists_uniform_model_threshold, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ofReal_add]
    linear_combination ((l j : ℂ) + c.1 j) * h4
  · simp [complex_phase, stable_of_integral_pairing, real_pairing]

theorem IntegralSymplecticAffineMap.symplectic_period_relation.symplectic_period_transform (h : T.symplectic_period_relation Ω W κ) (h_mem_2487 : is_period_matrix Ω)
    (hW : is_period_matrix W)
    (hA : ∀ a, period_vector W (T.map a) = A *ᵥ period_vector Ω a) (c : period_coordinate_space ν) (j : ν) :
      period_coordinate_2 Ω c (some j) =
      κ * complex_phase (real_pairing (torsion_card_le_degree_pow 2 T.mat_110) (T.map c)) * ∑ i,
        period_coordinate_2 W (T.map c + torsion_card_le_degree_pow 2 T.mat_110) (some i) * A i j := by
  obtain ⟨P, hP⟩ := h_mem_2487.exists_period_linear_equiv
  obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
  have h1 := period_coordinate_derivative h_mem_2487 c a
  simp only [h.theta_period_translation_1 c, map_smul] at h1
  have h2 := h1.unique ((period_coordinate_derivative hW (T.map c + torsion_card_le_degree_pow 2 T.mat_110)
    (T.map a)).const_mul _)
  rw [hA, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h2
  simp [h2, dotProduct]

theorem IntegralSymplecticAffineMap.symplectic_period_relation.theta_quadratic_moment_series (h : T.symplectic_period_relation Ω W κ) (h_mem_2487 : is_period_matrix Ω)
    (hW : is_period_matrix W)
    (hA : ∀ a, period_vector W (T.map a) = A *ᵥ period_vector Ω a) (j k : ν) :
      ∃ δ, ∀ c d, d = T.map c + torsion_card_le_degree_pow 2 T.mat_110 →
      ∑' l, exists_uniform_model_threshold c l j * exists_uniform_model_threshold c l k * term Ω c l = κ * complex_phase
        (real_pairing (torsion_card_le_degree_pow 2 T.mat_110) (T.map c)) *
        (theta_value_1 W d * δ + ∑' l, (exists_uniform_model_threshold d l ᵥ* A) j * (exists_uniform_model_threshold d l ᵥ* A) k * term W d l) := by
  obtain ⟨P, hP⟩ := h_mem_2487.exists_period_linear_equiv
  obtain ⟨a, ha⟩ := P.surjective (Pi.single k 1)
  refine ⟨(∑ i, (T.map a).1 i * A i j - a.1 j) / (2 * Real.pi * I), fun c d hd => ?_⟩
  have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (weighted_term_expansion hW d (T.map a) i).mul_const (A i j)).const_mul
      (κ * complex_phase (real_pairing (torsion_card_le_degree_pow 2 T.mat_110) (T.map c)))
  have h2 := (weighted_term_expansion h_mem_2487 c a j).unique (h1.congr_of_eventuallyEq (.of_forall fun t => by
    simp only [h.symplectic_period_transform h_mem_2487 hW hA, hd, map_add, map_smul, ← T.sym_map c,
      real_pairing_add_left, real_pairing_add_right_1,
      ofReal_add, complex_phase_add, add_assoc, mul_assoc, ← Finset.mul_sum]
    ring))
  have h3 (i) : Summable fun l => (exists_uniform_model_threshold d l ᵥ* A) k * (exists_uniform_model_threshold d l i * term W d l) * A i j := by
    simp only [vecMul, dotProduct, Finset.sum_mul]
    exact summable_sum fun m _ =>
      (((summable_norm_weighted_term hW.2 d [m, i]).of_norm.mul_left (A m k)).mul_right
      (A i j)).congr fun l => by simp only [List.map, List.prod_cons, List.prod_nil]; ring
  have h4 : ∑' l, (exists_uniform_model_threshold d l ᵥ* A) j * (exists_uniform_model_threshold d l ᵥ* A) k * term W d l =
      ∑ i, (∑' l, (exists_uniform_model_threshold d l ᵥ* A) k * (exists_uniform_model_threshold d l i * term W d l)) * A i j := by
    simp only [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun i _ => h3 i]
    refine tsum_congr fun l => ?_
    rw [vecMul, dotProduct, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : ∑' l, exists_uniform_model_threshold c l j * exists_uniform_model_threshold c l k * term Ω c l = ∑' l,
    exists_uniform_model_threshold c l k * (exists_uniform_model_threshold c l j * term Ω c l) :=
    tsum_congr fun l => by ring
  have abv_100 : ∑ i, (T.map a).1 i * (theta_value_1 W d * A i j) = theta_value_1 W d * ∑ i,
    (T.map a).1 i * A i j := by
    simp only [Finset.mul_sum, mul_left_comm]
  simp only [hA, ← hP, ha, dotProduct_mulVec, dotProduct_single_one, mul_assoc, tsum_mul_left,
    add_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, h.2.2 c, stable_of_integral_pairing, ofReal_one, one_mul, ← hd,
      abv_100] at h2
  have h7 := two_pi_I_ne_zero
  rw [h4, h5, ← mul_right_inj' h7, ← mul_div_assoc, mul_left_comm, mul_add, mul_div_cancel₀ _ h7]
  linear_combination h2

end

variable {g : ℕ} {Ω W : Matrix (Fin g) (Fin g) ℂ} {T : IntegralSymplecticAffineMap (Fin g)} {κ : ℂ}

theorem IntegralSymplecticAffineMap.symplectic_period_relation.transformed_entry_formula (h : T.symplectic_period_relation Ω W κ) (h_mem_2487 : is_period_matrix Ω)
    (hW : is_period_matrix W) :
    ∃ B : Matrix (Option (upper_triangular_indices g)) (Option (upper_triangular_indices g)) ℂ,
      B.det ^ 4 = κ ^ (8 * (g + 1)) ∧ ∀ c,
      period_matrix_entry_1 Ω c = (κ * complex_phase (real_pairing (torsion_card_le_degree_pow 2 T.mat_110) (T.map c))) • period_matrix_entry_1 W
        (T.map c + torsion_card_le_degree_pow 2 T.mat_110) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨B, hB, hq⟩ := exists_symmetric_square_matrix A
  choose δ hδ using h.theta_quadratic_moment_series h_mem_2487 hW hper
  refine ⟨of fun q p => q.elim (p.elim 1 fun p => δ p.1.1 p.1.2) fun q => p.elim 0 (B q), ?_,
    fun c => funext fun p => ?_⟩
  · rw [pow_mul, ← hA, pow_right_comm, ← hB, ← det_reindex_self (Equiv.optionEquivSumPUnit.{0} _)]
    congr 1
    convert det_fromBlocks_zero₁₂ B (of fun (_ : PUnit.{1}) p => δ p.1.1 p.1.2) 1 using 2
    · ext (i | i) (j | j) <;> simp
    · simp
  cases p with
  | none =>
    simp [vecMul, dotProduct, Fintype.sum_option, period_entry_none h_mem_2487.1, period_entry_none hW.1, h.2.2 c,
      stable_of_integral_pairing, mul_assoc]
  | some p =>
    rw [weighted_term_bound, Pi.smul_apply, vecMul, dotProduct, Fintype.sum_option, period_entry_none hW.1]
    refine (hδ _ _ c _ rfl).trans (congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) rfl ?_))
    simp only [weighted_term_bound, hq, Option.elim, of_apply, ← tsum_mul_right, Finset.sum_mul]
    rw [← Summable.tsum_finsetSum fun q _ => ?_]
    · exact tsum_congr fun l => Finset.sum_congr rfl fun q _ => mul_right_comm _ _ _
    · simpa using (summable_norm_weighted_term hW.2 _ [q.1.1, q.1.2]).of_norm.mul_right (B q p)

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem IntegralSymplecticAffineMap.exists_phase_representation (T : IntegralSymplecticAffineMap (Fin g)) : ∃ γ : PhasedCongruenceEquiv (Fin g),
    (∀ a, γ.map a = T.map a + torsion_card_le_degree_pow 2 T.mat_110) ∧ ∀ a,
      γ.phase a = complex_phase (real_pairing (torsion_card_le_degree_pow 2 T.mat_110) (T.map a)) := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (torsion_card_le_degree_pow n l) = torsion_card_le_degree_pow n l' := fun n l =>
    (T.map_lattice l).imp fun l' e => by rw [torsion_card_le_degree_pow, torsion_card_le_degree_pow, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (torsion_card_le_degree_pow 2 T.mat_110)),
    fun a => complex_phase (real_pairing (torsion_card_le_degree_pow 2 T.mat_110) (T.map a)), fun n a a' => ?_, ⟨T.mat_110, by
      simp⟩,
    fun a => norm_complex_phase_eq_one _, fun M l _ => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · simp only [congruent_mod_valuation, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.symm_preserves_lattice l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, torsion_card_le_degree_pow, torsion_card_le_degree_pow, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, torsion_card_le_degree_pow, torsion_card_le_degree_pow, real_pairing_smul_left_1, real_pairing_smul_right_2,
      real_pairing_period_vectors, complex_phase, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.mat_110.1 ⬝ᵥ l'.2 - T.mat_110.2 ⬝ᵥ l'.1)]
    generalize T.mat_110.1 ⬝ᵥ l'.2 - T.mat_110.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring

theorem residue_coordinates_injective_mod_one {b b' : paired_residue_indices (Fin g) M}
    (h : congruent_mod_valuation 1 (residue_period_coordinates b) (residue_period_coordinates b')) : b = b' := by
  obtain ⟨l, hl⟩ := h
  have key (u v : Fin M) (k : ℤ) (e : (u : ℝ) / M - (v : ℝ) / M = k) : u = v := by
    have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 u.pos.ne'
    rw [← sub_div, div_eq_iff M0] at e
    have e' : ((u : ℕ) : ℤ) - (v : ℕ) = k * M := by exact_mod_cast e
    have := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left k e'.symm) (abs_lt.2 (by omega))
    omega
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (by
    simpa [residue_period_coordinates, torsion_card_le_degree_pow, period_lattice_vector] using congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (by
      simpa [residue_period_coordinates, torsion_card_le_degree_pow, period_lattice_vector] using congrFun (congrArg Prod.snd hl) i))

theorem period_phase_pow_eq_one (hM : M ≠ 0) (b : paired_residue_indices (Fin g) M) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    complex_phase ((l.1 ⬝ᵥ l.2 : ℤ) + real_pairing (residue_period_coordinates b) (period_lattice_vector l)) ^ (2 * M) =
      1 := by
  have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [residue_vector_eq_inv_smul_period, real_pairing_smul_left_1,
    real_pairing_period_vectors]
  generalize (integer_series_to_laurent b).1 ⬝ᵥ l.2 - (integer_series_to_laurent b).2 ⬝ᵥ l.1 = k
  generalize l.1 ⬝ᵥ l.2 = m
  rw [complex_phase, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (M * m + k)]
  congr 1
  push_cast
  field_simp

theorem IntegralSymplecticAffineMap.exists_characteristic_phase_action (T : IntegralSymplecticAffineMap (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : CharacteristicPhaseAction g M, ∀ Ω W κ, is_period_matrix Ω → is_period_matrix W → T.symplectic_period_relation Ω W κ →
      s.PrescribedLocalFactors Ω W := by
  obtain ⟨γ, hγ, hφ⟩ := T.exists_phase_representation
  have h₁ (b : paired_residue_indices (Fin g) M) :
    ∃ (b' : paired_residue_indices (Fin g) M) (l : _),
    γ.map (residue_period_coordinates b) = residue_period_coordinates b' + period_lattice_vector l := by
    obtain ⟨b', l, e⟩ :=
      (((γ.map_relation_iff M _ _).2 (period_coordinates_congruent_zero hM dvd_rfl b)).trans
      (γ.map_zero.congruent_of_even_modulus h₂ hM)).exists_congruent_residue_pair hM
    exact ⟨b', l, by simpa [torsion_card_le_degree_pow, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₁
  have h₃ (b) : congruent_mod_valuation 1 (γ.map (residue_period_coordinates b)) (residue_period_coordinates (σ b)) :=
    ⟨l b, by simp [hσ, torsion_card_le_degree_pow]⟩
  have h₄ (b : paired_residue_indices (Fin g) M) : complex_relation_coefficient b ≠ 0 := complex_phase_ne_zero _
  refine ⟨⟨σ, fun b => complex_relation_coefficient b * γ.phase (residue_period_coordinates b) * complex_phase
    (((l b).1 ⬝ᵥ (l b).2 : ℤ) + real_pairing (residue_period_coordinates (σ b)) (period_lattice_vector (l b))) /
    complex_relation_coefficient (σ b), fun b => ?_, fun b => ?_, fun χ hχ q hq => ?_⟩, fun Ω W κ h_mem_2487 hW h => ?_⟩
  · obtain ⟨b', e⟩ :=
      γ.exists_congruent_period_vector hM h₂ (period_coordinates_congruent_zero hM dvd_rfl b)
    exact ⟨b', residue_coordinates_injective_mod_one ((h₃ b').symm.trans e)⟩
  · have k (b : paired_residue_indices (Fin g) M) : complex_relation_coefficient b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, relation_factor_pow_eq_one, one_pow]
    have k' : γ.phase (residue_period_coordinates b) ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 4 * M * M by
        ring, pow_mul, residue_vector_eq_inv_smul_period, ← torsion_card_le_degree_pow, γ.phase_pow_eq_one M _ h₂,
          one_pow]
    rw [div_pow, mul_pow, mul_pow, k, k, k', show 4 * M ^ 2 = 2 * M * (2 * M) by
      ring, pow_mul, period_phase_pow_eq_one hM]
    simp
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc⟩ :=
      hχ q ((γ.map_relation_iff 4 _ _).1 (hq.trans (γ.map_zero.congruent_of_even_modulus (by decide) four_ne_zero).symm))
    exact ⟨c, ((h₃ _).symm.integral_condition_of_dvd two_ne_zero (one_dvd 2)).trans ((γ.map_relation_iff 2 _ _).2 hc)⟩
  obtain ⟨B, hB, hj⟩ := h.transformed_entry_formula h_mem_2487 hW
  refine ⟨κ, h.1, funext fun b => ?_, funext fun f => ?_⟩
  · have := h₄ (σ b)
    rw [Pi.smul_apply, CharacteristicPhaseAction.null, theta_value_factorization h_mem_2487.1,
      theta_value_factorization hW.1,
      h.2.2, stable_of_integral_pairing, ofReal_one, one_mul, ← hφ, ← hγ, hσ, ← period_entry_none hW.1,
        period_matrix_translation, period_entry_none hW.1,
      smul_eq_mul]
    field_simp
  · have e : (of fun i j => period_matrix_entry_1 Ω (residue_period_coordinates (f i)) j) = of (fun i j =>
      (κ * (γ.phase (residue_period_coordinates (f i)) *
        complex_phase (((l (f i)).1 ⬝ᵥ (l (f i)).2 : ℤ) + real_pairing (residue_period_coordinates (σ (f i)))
          (period_lattice_vector (l (f i)))))) *
          ((of fun i j => period_matrix_entry_1 W (residue_period_coordinates (σ (f i))) j) * B) i j) := by
      ext i j
      simp only [of_apply, hj, ← hφ, ← hγ, hσ, Pi.smul_apply, vecMul, dotProduct, mul_apply,
        period_matrix_translation,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have k : ∏ i, complex_relation_coefficient (σ (f i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h₄ _
    rw [Pi.smul_apply, CharacteristicPhaseAction.gram_form_eq_quadratic_of_sum, siegel_divergence_bound h_mem_2487, siegel_divergence_bound hW, period_coordinate_expression, e,
      det_mul_column,
      det_mul, period_coordinate_expression, smul_eq_mul]
    simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ,
      Fintype.card_option, card_upper_triangular_indices_3, Function.comp_apply, matrix_size_bound_3]
    rw [← mul_assoc (_ / _), div_mul_cancel₀ _ k, ← mul_assoc, ← mul_assoc, mul_pow _ B.det, hB]
    ring

theorem CharacteristicPhaseAction.gram_form_eq_divergence_pow :
    ∃ s : CharacteristicPhaseAction g M, s.torsion_phase_transformation ∧ ∀ Ω, s.null Ω = theta_value_at_level M Ω ∧
    s.gram_form_eq_quadratic_of_sum Ω = fun f => derivation_divergence M Ω f ^ 4 := by
  let s : CharacteristicPhaseAction g M :=
    ⟨id, fun _ => 1, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩
  have h (Ω) : s.null Ω = theta_value_at_level M Ω ∧ s.gram_form_eq_quadratic_of_sum Ω = fun f => derivation_divergence M Ω f ^ 4 :=
    ⟨funext fun b => one_mul _, funext fun f => by simp [CharacteristicPhaseAction.gram_form_eq_quadratic_of_sum, s]⟩
  have k (Ω) : s.PrescribedLocalFactors Ω Ω := ⟨1, one_ne_zero, by simp [h], by simp [h]⟩
  exact ⟨s, ⟨fun Ω h_mem_2487 => ⟨Ω, h_mem_2487, k Ω⟩, fun Ω h_mem_2487 => ⟨Ω, h_mem_2487, k Ω⟩⟩, h⟩

theorem CharacteristicPhaseAction.exists_phase_composition (r s : CharacteristicPhaseAction g M) :
    ∃ u : CharacteristicPhaseAction g M, ∀ Ω W Z, r.PrescribedLocalFactors Ω W → s.PrescribedLocalFactors W Z → u.PrescribedLocalFactors Ω Z := by
  refine ⟨⟨s.map ∘ r.map, fun b => r.phase b * s.phase (r.map b), s.surjective.comp r.surjective,
    fun b => by rw [mul_pow, r.phase_pow_eq_one, s.phase_pow_eq_one,
      one_mul], fun χ h => s.perturbed_intersection_bound _ (r.perturbed_intersection_bound χ h)⟩, ?_⟩
  rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
  refine ⟨c * d, mul_ne_zero c0 d0, funext fun b => ?_, funext fun f => ?_⟩
  · simp only [h₁, Pi.smul_apply, CharacteristicPhaseAction.null, k₁, smul_eq_mul, Function.comp_apply]
    ring
  · have k := congrFun k₂ (r.map ∘ f)
    rw [congrFun h₂ f]
    simp only [Pi.smul_apply, CharacteristicPhaseAction.gram_form_eq_quadratic_of_sum, smul_eq_mul, Function.comp_apply, mul_pow,
      Finset.prod_mul_distrib,
      Function.comp_assoc] at k ⊢
    rw [k]
    ring

theorem SiegelGeneratorStep.exists_orbit_approximation_and_period {W : Matrix (Fin g) (Fin g) ℂ} (s : SiegelGeneratorStep Ω W) :
    ∃ (T : IntegralSymplecticAffineMap (Fin g)) (f : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ), f Ω = W ∧
      ∀ Z, is_period_matrix Z → is_period_matrix (f Z) ∧ (∃ Y, is_period_matrix Y ∧ f Y = Z) ∧ ∃ κ,
        T.symplectic_period_relation Z (f Z) κ := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := symplectic_period_relation_translation hS
    exact ⟨T, fun Z => Z + S.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨orbit_approximation_add_symmetric_integral k hS, exists_symmetric_translation_preimage k hS, _, hT Z k⟩⟩
  | rotate U hU =>
    obtain ⟨T, hT⟩ := symplectic_period_relation_congruence hU
    exact ⟨T, fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨orbit_approximation_unimodular_congruence k hU, exists_congruence_preimage k hU, _, hT Z k⟩⟩
  | invert i =>
    exact ⟨_, period_matrix_first_pivot_transform i, rfl, fun Z k =>
      ⟨siegel_period_transform k i, period_matrix_transform_surjective k i, _, symplectic_period_transform_1 k i⟩⟩

theorem exists_characteristic_phase_action (hM : M ≠ 0) (h₂ : Even M) (h : is_period_matrix Ω)
    {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen SiegelGeneratorStep Ω W) : ∃ s : CharacteristicPhaseAction g M, s.torsion_phase_transformation ∧ s.PrescribedLocalFactors Ω W := by
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := CharacteristicPhaseAction.gram_form_eq_divergence_pow (g := g) (M := M)
    exact ⟨s, hs, 1, one_ne_zero, by simp [k], by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.exists_orbit_approximation_and_period
    obtain ⟨s, hs⟩ := T.exists_characteristic_phase_action hM h₂
    have k (Z) (int_109 : is_period_matrix Z) : s.PrescribedLocalFactors Z (f Z) :=
      (hf Z int_109).2.2.elim fun κ => hs _ _ κ int_109 (hf Z int_109).1
    obtain ⟨u, hu⟩ := r.exists_phase_composition s
    refine ⟨u, ⟨fun X hX => ?_, fun Z int_109 => ?_⟩, hu _ _ _ r₂ (k _ (adjoint_approximation_of_generator_chain c h))⟩
    · obtain ⟨Y, hY, e⟩ := r₁.1 X hX
      exact ⟨_, (hf Y hY).1, hu _ _ _ e (k Y hY)⟩
    · obtain ⟨Y, hY, rfl⟩ := (hf Z int_109).2.1
      obtain ⟨X, hX, e⟩ := r₁.2 Y hY
      exact ⟨X, hX, hu _ _ _ e (k Y hY)⟩

end NumberFieldEmbeddings_1

end
