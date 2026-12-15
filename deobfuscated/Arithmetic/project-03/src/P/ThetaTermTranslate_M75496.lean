import P.ThetaValueFactorization_M02744
import P.CardUpperTriangularIndices_M39170
import P.SymplecticTransformFormula_M78616

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : IntegralSymplecticAffineMap ν} {κ : ℂ} {A : Matrix ν ν ℂ}

omit [DecidableEq ν] in
theorem theta_term_translate_2 (h : Ω.IsSymm) (c a : V ν) (l : ν → ℤ) : ex (sym c a) * term Ω (a + c) l =
    ex (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a) * (ex (2 * (exists_uniform_model_threshold c l ⬝ᵥ eve_101 Ω a)) * term Ω c l) := by
  have e₁ : exists_uniform_model_threshold (a + c) l = complex_of_rooted_direction_system a.1 + exists_uniform_model_threshold c l := funext fun i => by simp [exists_uniform_model_threshold, complex_of_rooted_direction_system]; ring
  have e₂ : ∀ b : V ν, (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • exists_uniform_model_threshold b l - complex_of_rooted_direction_system b.1 := fun b =>
    funext fun i => by simp [exists_uniform_model_threshold, complex_of_rooted_direction_system]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [← ex_add, sym, eve_101, ofReal_sub, ← complexify_dot_product_1, Prod.fst_add, Prod.snd_add, transcendence_estimate_add, mulVec_add,
    add_dotProduct, dotProduct_add, two_smul, sub_dotProduct, dot_mulvec_comm_of_symmetric h (complex_of_rooted_direction_system a.1) (exists_uniform_model_threshold c l),
    dotProduct_comm (complex_of_rooted_direction_system c.2)]
  congr 1
  ring

theorem has_deriv_at_theta_moment (h : (Ω.map im).PosDef) (c : V ν) (z : ν → ℂ) (j : ν) :
    HasDerivAt (fun s : ℂ => ∑' l, ex (s * (2 * (exists_uniform_model_threshold c l ⬝ᵥ z))) * (exists_uniform_model_threshold c l j * term Ω c l))
      (Real.pi * I * ∑' l, 2 * (exists_uniform_model_threshold c l ⬝ᵥ z) * (exists_uniform_model_threshold c l j * term Ω c l)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := exists_exponential_term_bound h c (Real.pi * (2 * ‖z‖) + 1)
  refine has_deriv_at_exponential_series one_pos ((summable_lattice_exp_neg.mul_left K).mul_left
    (Real.exp ((Real.pi * (2 * ‖z‖) + 1) * ∑ i, |c.1 i|))) fun l s hs => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by simpa using hε.le) l) (Real.exp_pos _).le)
  have h1 (i) : ‖exists_uniform_model_threshold c l i‖ ≤ |c.1 i| + |(l i : ℝ)| := (norm_add_le _ _).trans (by simp [add_comm])
  have h2 : ‖exists_uniform_model_threshold c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_le_pi_norm z i) (h1 i) (norm_nonneg _) (norm_nonneg _)
  have h3 := Finset.single_le_sum (f := fun i => |c.1 i| + |(l i : ℝ)|) (fun _ _ => by positivity) (Finset.mem_univ j)
  rw [norm_mul, norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, norm_ex_2, ← mul_add, ← Finset.sum_add_distrib,
    add_mul, one_mul, Real.exp_add, ← mul_assoc (Real.exp _), mul_assoc Real.pi, ← mul_neg]
  gcongr
  · refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
    exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  · linarith [h1 j, Real.add_one_le_exp (∑ i, (|c.1 i| + |(l i : ℝ)|))]

theorem weighted_term_expansion (h : Adj_101 Ω) (c a : V ν) (j : ν) :
    HasDerivAt (fun t : ℝ => ex (sym c (t • a)) * exists_glued_residue_data Ω (t • a + c) (some j))
      (a.1 j * EvenAutomorphicFunctionConditions Ω c + Real.pi * I * ∑' l, 2 * (exists_uniform_model_threshold c l ⬝ᵥ eve_101 Ω a) * (exists_uniform_model_threshold c l j * term Ω c l)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => ex (s * s * (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a))) 0 0 := by
    simpa [ex] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := ((((hasDerivAt_id' (0 : ℝ)).mul_const (a.1 j)).ofReal_comp).mul (glued_residue_phase_identity h c a)).add
    (HasDerivAt.comp_ofReal (z := 0) (h1.mul (has_deriv_at_theta_moment h.2 c (eve_101 Ω a) j)))
  convert h2 using 1
  · funext t
    have h3 := ((summable_weighted_theta_term h.2 (t • a + c) (some j)).of_norm.hasSum.sub
      ((summable_weighted_theta_term h.2 (t • a + c) none).of_norm.hasSum.mul_left ((t * a.1 j : ℝ) : ℂ))).mul_left
        (ex (sym c (t • a)))
    rw [← residue_coordinate_eq, ← residue_coordinate_eq, glued_value_none h.1] at h3
    rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, trdeg_of_independent_coordinate_polynomials, ofReal_one, one_mul, mul_left_comm, ← sub_eq_iff_eq_add',
      ← mul_sub, ← h3.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have h4 := theta_term_translate_2 h.1 c (t • a) l
    simp only [scale_estimate_real_smul, Prod.smul_fst, valuation_estimate_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      mul_left_comm 2 (t : ℂ), ← mul_assoc (t : ℂ) t] at h4
    simp only [Option.elim, exists_uniform_model_threshold, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add]
    linear_combination ((l j : ℂ) + c.1 j) * h4
  · simp [ex, trdeg_of_independent_coordinate_polynomials, sym]

theorem IntegralSymplecticAffineMap.symplectic_period_relation.symplectic_theta_sum_formula (h : T.symplectic_period_relation Ω W κ) (h_mem_2487 : Adj_101 Ω) (hW : Adj_101 W)
    (hA : ∀ a, eve_101 W (T.map a) = A *ᵥ eve_101 Ω a) (c : V ν) (j : ν) : exists_glued_residue_data Ω c (some j) =
      κ * ex (sym (torsion_card_le_degree_pow 2 T.mat_110) (T.map c)) * ∑ i, exists_glued_residue_data W (T.map c + torsion_card_le_degree_pow 2 T.mat_110) (some i) * A i j := by
  obtain ⟨P, hP⟩ := h_mem_2487.exists_continuous_linear_equiv_uniformization
  obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
  have h1 := glued_residue_phase_identity h_mem_2487 c a
  simp only [h.symplectic_transform_formula c, map_smul] at h1
  have h2 := h1.unique ((glued_residue_phase_identity hW (T.map c + torsion_card_le_degree_pow 2 T.mat_110) (T.map a)).const_mul _)
  rw [hA, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h2
  simp [h2, dotProduct]

theorem IntegralSymplecticAffineMap.symplectic_period_relation.theta_quadratic_moment_series (h : T.symplectic_period_relation Ω W κ) (h_mem_2487 : Adj_101 Ω) (hW : Adj_101 W)
    (hA : ∀ a, eve_101 W (T.map a) = A *ᵥ eve_101 Ω a) (j k : ν) : ∃ δ, ∀ c d, d = T.map c + torsion_card_le_degree_pow 2 T.mat_110 →
      ∑' l, exists_uniform_model_threshold c l j * exists_uniform_model_threshold c l k * term Ω c l = κ * ex (sym (torsion_card_le_degree_pow 2 T.mat_110) (T.map c)) *
        (EvenAutomorphicFunctionConditions W d * δ + ∑' l, (exists_uniform_model_threshold d l ᵥ* A) j * (exists_uniform_model_threshold d l ᵥ* A) k * term W d l) := by
  obtain ⟨P, hP⟩ := h_mem_2487.exists_continuous_linear_equiv_uniformization
  obtain ⟨a, ha⟩ := P.surjective (Pi.single k 1)
  refine ⟨(∑ i, (T.map a).1 i * A i j - a.1 j) / (2 * Real.pi * I), fun c d hd => ?_⟩
  have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (weighted_term_expansion hW d (T.map a) i).mul_const (A i j)).const_mul (κ * ex (sym (torsion_card_le_degree_pow 2 T.mat_110) (T.map c)))
  have h2 := (weighted_term_expansion h_mem_2487 c a j).unique (h1.congr_of_eventuallyEq (.of_forall fun t => by
    simp only [h.symplectic_theta_sum_formula h_mem_2487 hW hA, hd, map_add, map_smul, ← T.sym_map c, AdjointGeneratingTriple.sym_add_left_2, AdjointGeneratingTriple.sym_add_right_1,
      ofReal_add, AdjointGeneratingTriple.determinant_product_equations_add, add_assoc, mul_assoc, ← Finset.mul_sum]
    ring))
  have h3 (i) : Summable fun l => (exists_uniform_model_threshold d l ᵥ* A) k * (exists_uniform_model_threshold d l i * term W d l) * A i j := by
    simp only [vecMul, dotProduct, Finset.sum_mul]
    exact summable_sum fun m _ => (((summable_norm_weighted_term hW.2 d [m, i]).of_norm.mul_left (A m k)).mul_right
      (A i j)).congr fun l => by simp only [List.map, List.prod_cons, List.prod_nil]; ring
  have h4 : ∑' l, (exists_uniform_model_threshold d l ᵥ* A) j * (exists_uniform_model_threshold d l ᵥ* A) k * term W d l =
      ∑ i, (∑' l, (exists_uniform_model_threshold d l ᵥ* A) k * (exists_uniform_model_threshold d l i * term W d l)) * A i j := by
    simp only [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun i _ => h3 i]
    refine tsum_congr fun l => ?_
    rw [vecMul, dotProduct, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : ∑' l, exists_uniform_model_threshold c l j * exists_uniform_model_threshold c l k * term Ω c l = ∑' l, exists_uniform_model_threshold c l k * (exists_uniform_model_threshold c l j * term Ω c l) :=
    tsum_congr fun l => by ring
  have abv_100 : ∑ i, (T.map a).1 i * (EvenAutomorphicFunctionConditions W d * A i j) = EvenAutomorphicFunctionConditions W d * ∑ i, (T.map a).1 i * A i j := by
    simp only [Finset.mul_sum, mul_left_comm]
  simp only [hA, ← hP, ha, dotProduct_mulVec, dotProduct_single_one, mul_assoc, tsum_mul_left, add_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, h.2.2 c, trdeg_of_independent_coordinate_polynomials, ofReal_one, one_mul, ← hd, abv_100] at h2
  have h7 := two_pi_I_ne_zero
  rw [h4, h5, ← mul_right_inj' h7, ← mul_div_assoc, mul_left_comm, mul_add, mul_div_cancel₀ _ h7]
  linear_combination h2

end

variable {g : ℕ} {Ω W : Matrix (Fin g) (Fin g) ℂ} {T : IntegralSymplecticAffineMap (Fin g)} {κ : ℂ}

theorem IntegralSymplecticAffineMap.symplectic_period_relation.transformed_entry_formula (h : T.symplectic_period_relation Ω W κ) (h_mem_2487 : Adj_101 Ω) (hW : Adj_101 W) :
    ∃ B : Matrix (Option (upper_triangular_indices g)) (Option (upper_triangular_indices g)) ℂ, B.det ^ 4 = κ ^ (8 * (g + 1)) ∧ ∀ c,
      period_matrix_entry_1 Ω c = (κ * ex (sym (torsion_card_le_degree_pow 2 T.mat_110) (T.map c))) • period_matrix_entry_1 W (T.map c + torsion_card_le_degree_pow 2 T.mat_110) ᵥ* B := by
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
  | none => simp [vecMul, dotProduct, Fintype.sum_option, period_entry_none h_mem_2487.1, period_entry_none hW.1, h.2.2 c, trdeg_of_independent_coordinate_polynomials, mul_assoc]
  | some p =>
    rw [weighted_term_bound, Pi.smul_apply, vecMul, dotProduct, Fintype.sum_option, period_entry_none hW.1]
    refine (hδ _ _ c _ rfl).trans (congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) rfl ?_))
    simp only [weighted_term_bound, hq, Option.elim, of_apply, ← tsum_mul_right, Finset.sum_mul]
    rw [← Summable.tsum_finsetSum fun q _ => ?_]
    · exact tsum_congr fun l => Finset.sum_congr rfl fun q _ => mul_right_comm _ _ _
    · simpa using (summable_norm_weighted_term hW.2 _ [q.1.1, q.1.2]).of_norm.mul_right (B q p)

end NumberFieldEmbeddings_1
