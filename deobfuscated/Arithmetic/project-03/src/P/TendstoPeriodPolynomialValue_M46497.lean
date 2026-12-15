module
public import P.EliminationOfContinuousPolynomials_M21670

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialRestriction_4

open Matrix Complex MvPolynomial Filter Topology

def period_diagonal_shift {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (j : Fin g) (y : ℝ) :
    Matrix (Fin g) (Fin g) ℂ :=
  τ + Matrix.single j j ((y : ℂ) * I)

def delete_rank_coordinate {g M : ℕ} (j : Fin (g + 1)) (c : Der_100 (g + 1) M) :
    Der_100 g M :=
  (c.1 ∘ j.succAbove, c.2 ∘ j.succAbove)

def principal_minor_matrix {g : ℕ} (j : Fin (g + 1)) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  τ.submatrix j.succAbove j.succAbove

theorem siegel_diagonal_shift {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (j : Fin g) {y : ℝ} (hy : 0 ≤ y) : Siegel_1 (period_diagonal_shift τ j y) := by
  classical
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsSymm period_diagonal_shift
    rw [Matrix.transpose_add, Matrix.transpose_single, hτ.1.eq]
  · have is_unit_of_matrix_base_change : (period_diagonal_shift τ j y).map Complex.im = τ.map Complex.im + Matrix.single j j y := by
      ext a b
      simp only [period_diagonal_shift, Matrix.map_apply, Matrix.add_apply, Matrix.single_apply,
        Complex.add_im]
      split_ifs <;> simp
    rw [is_unit_of_matrix_base_change, ← Matrix.diagonal_single]
    refine hτ.2.add_posSemidef (Matrix.PosSemidef.diagonal fun i => ?_)
    by_cases h : i = j
    · subst h; simp [hy]
    · simp [h]

theorem mem_period_set_of_siegel {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    τ ∈ period_matrix_set g := by
  have is_unit_of_matrix_base_change : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]
    ext a b
    simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [is_unit_of_matrix_base_change]
  exact hτ.2.add hτ.2

theorem theta_summand_diagonal_shift {g : ℕ} (M : ℕ) (P : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M) (n : Fin g → ℤ) (j : Fin g) (y : ℝ) :
    polynomial_theta_summand M P (period_diagonal_shift τ j y) c n =
      (Real.exp (-(Real.pi * y * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2)) : ℂ) *
        polynomial_theta_summand M P τ c n := by
  have key : complex_lattice_vector_2 c n ⬝ᵥ (period_diagonal_shift τ j y) *ᵥ complex_lattice_vector_2 c n =
      complex_lattice_vector_2 c n ⬝ᵥ τ *ᵥ complex_lattice_vector_2 c n + (y : ℂ) * I * complex_lattice_vector_2 c n j ^ 2 := by
    simp only [period_diagonal_shift, Matrix.add_mulVec, dotProduct_add]
    congr 1
    simp [Matrix.single_mulVec, dotProduct, Function.update_apply]
    ring
  have hu : complex_lattice_vector_2 c n j = (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
    simp [complex_lattice_vector_2]
  unfold polynomial_theta_summand
  rw [key, hu, Complex.ofReal_exp]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem shifted_coordinate_eq_zero_iff {g M : ℕ} (hM : 0 < M) (c : Der_100 g M)
    (n : Fin g → ℤ) (j : Fin g) :
    (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M = 0 ↔ n j = 0 ∧ (c.1 j : ℕ) = 0 := by
  constructor
  · intro h
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hlt : ((c.1 j : ℕ) : ℝ) < M := by exact_mod_cast (c.1 j).isLt
    have h0 : (0 : ℝ) ≤ ((c.1 j : ℕ) : ℝ) := by positivity
    have h' : (n j : ℝ) * M + ((c.1 j : ℕ) : ℝ) = 0 := by
      field_simp at h
      linarith
    have hn1 : (n j : ℝ) ≤ 0 := by nlinarith
    have hn2 : (-1 : ℝ) < n j := by nlinarith
    have hn : n j = 0 := by
      have a1 : n j ≤ 0 := by exact_mod_cast hn1
      have a2 : -1 < n j := by exact_mod_cast hn2
      omega
    refine ⟨hn, ?_⟩
    rw [hn] at h'
    simp at h'
    exact_mod_cast h'
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

theorem tendsto_period_polynomial_value (hS : differential_chart_condition) {g M : ℕ} (hM : 0 < M)
    (P : MvPolynomial (Fin g) ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (c : Der_100 g M) (j : Fin g) :
    Tendsto (fun y : ℝ => period_polynomial_value M P (period_diagonal_shift τ j y) c) atTop
      (𝓝 (∑' n : Fin g → ℤ,
        if n j = 0 ∧ (c.1 j : ℕ) = 0 then polynomial_theta_summand M P τ c n else 0)) := by
  obtain ⟨U, hU, b, hb, noe_100⟩ := hS g M P τ (mem_period_set_of_siegel hτ)
  have h_loc_15684 : τ ∈ U := mem_of_mem_nhds hU
  show Tendsto (fun y : ℝ => ∑' n, polynomial_theta_summand M P (period_diagonal_shift τ j y) c n) atTop _
  refine tendsto_tsum_of_dominated_convergence hb (fun n => ?_) ?_
  · simp only [theta_summand_diagonal_shift]
    split_ifs with h
    · have h0 : (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M = 0 := (shifted_coordinate_eq_zero_iff hM c n j).2 h
      simp only [h0]
      simp
    · have h0 : (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M ≠ 0 := fun h' =>
        h ((shifted_coordinate_eq_zero_iff hM c n j).1 h')
      have hpos : 0 < Real.pi * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 := by positivity
      have hlim : Tendsto (fun y : ℝ => Real.exp (-(Real.pi * y *
          ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2))) atTop (𝓝 0) := by
        have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hpos)
        refine this.congr (fun y => ?_)
        simp only [Function.comp_apply, id]
        ring_nf
      have := ((Complex.continuous_ofReal.tendsto 0).comp hlim).mul_const
        (polynomial_theta_summand M P τ c n)
      simpa using this
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy n
    rw [theta_summand_diagonal_shift, norm_mul]
    refine le_trans ?_ (noe_100 τ h_loc_15684 c n)
    have h1 : ‖((Real.exp (-(Real.pi * y * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2)) : ℝ) : ℂ)‖
        ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_le_one_iff]
      have : 0 ≤ Real.pi * y * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 := by positivity
      linarith
    calc _ ≤ 1 * ‖polynomial_theta_summand M P τ c n‖ := by gcongr
      _ = _ := one_mul _

theorem lattice_vector_insert_zero {g M : ℕ} (c : Der_100 (g + 1) M) (j : Fin (g + 1))
    (hc : (c.1 j : ℕ) = 0) (n : Fin g → ℤ) :
    complex_lattice_vector_2 c (Fin.insertNth j 0 n) = Fin.insertNth j 0 (complex_lattice_vector_2 (delete_rank_coordinate j c) n) := by
  funext i
  induction i using Fin.succAboveCases j with
  | x => simp [complex_lattice_vector_2, hc]
  | p k => simp [complex_lattice_vector_2, delete_rank_coordinate]

theorem theta_summand_principal_minor {g M : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (c : Der_100 (g + 1) M) (j : Fin (g + 1)) (hc : (c.1 j : ℕ) = 0) (n : Fin g → ℤ) :
    polynomial_theta_summand M 1 τ c (Fin.insertNth j 0 n) =
      polynomial_theta_summand M 1 (principal_minor_matrix j τ) (delete_rank_coordinate j c) n := by
  set u := complex_lattice_vector_2 (delete_rank_coordinate j c) n with hu
  have h1 : (Fin.insertNth j 0 u : Fin (g + 1) → ℂ) ⬝ᵥ τ *ᵥ Fin.insertNth j 0 u =
      u ⬝ᵥ principal_minor_matrix j τ *ᵥ u := by
    simp only [dotProduct, mulVec, Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, zero_mul, mul_zero, zero_add, principal_minor_matrix, submatrix_apply]
  have h2 : (Fin.insertNth j 0 u : Fin (g + 1) → ℂ) ⬝ᵥ (fun i => ((c.2 i : ℕ) : ℂ) / M) =
      u ⬝ᵥ fun i => (((delete_rank_coordinate j c).2 i : ℕ) : ℂ) / M := by
    simp only [dotProduct, Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, zero_mul, zero_add, delete_rank_coordinate, Function.comp_apply]
  unfold polynomial_theta_summand
  rw [lattice_vector_insert_zero c j hc n, ← hu, h1, h2]
  simp

theorem theta_slice_sum_eq_minor {g M : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (c : Der_100 (g + 1) M) (j : Fin (g + 1)) (hc : (c.1 j : ℕ) = 0) :
    (∑' n : Fin (g + 1) → ℤ, if n j = 0 ∧ (c.1 j : ℕ) = 0 then polynomial_theta_summand M 1 τ c n else 0) =
      period_polynomial_value M 1 (principal_minor_matrix j τ) (delete_rank_coordinate j c) := by
  have hinj : Function.Injective (fun n : Fin g → ℤ => (Fin.insertNth j 0 n : Fin (g + 1) → ℤ)) :=
    fun n m h => by simpa using congrArg (Fin.removeNth j) h
  rw [← hinj.tsum_eq]
  · unfold period_polynomial_value
    congr 1
    funext n
    simp only [Fin.insertNth_apply_same, true_and, hc, ite_true]
    exact theta_summand_principal_minor τ c j hc n
  · intro n hn
    have h0 : n j = 0 := by
      by_contra h
      exact hn (by simp [h])
    exact ⟨Fin.removeNth j n, by simp [← h0]⟩

theorem tendsto_theta_value_at_cusp (hS : differential_chart_condition)
    (hD : lattice_differential_continuity_condition) {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ}
    (hτ : Siegel_1 τ) (j : Fin (g + 1)) (c : Der_100 (g + 1) M) :
    Tendsto (fun y : ℝ => theta_value_at_level M (period_diagonal_shift τ j y) c) atTop
      (𝓝 (if (c.1 j : ℕ) = 0 then theta_value_at_level M (principal_minor_matrix j τ) (delete_rank_coordinate j c) else 0)) := by
  have h := tendsto_period_polynomial_value hS hM 1 hτ c j
  simp only [← (hD _ _ _ _).1] at h
  by_cases hc : (c.1 j : ℕ) = 0
  · simp only [hc, ↓reduceIte]
    rw [(hD _ _ _ _).1, ← theta_slice_sum_eq_minor τ c j hc]
    exact h
  · simp only [hc, ↓reduceIte]
    simpa [hc] using h

theorem tendsto_divergence_zero (hS : differential_chart_condition)
    (hD : lattice_differential_continuity_condition) {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) (j : Fin g) (f : Frame g M) :
    Tendsto (fun y : ℝ => derivation_divergence M (period_diagonal_shift τ j y) f) atTop (𝓝 0) := by
  classical
  set S : MvPolynomial (Fin g) ℂ → Der_100 g M → ℂ := fun P c =>
    ∑' n : Fin g → ℤ, if n j = 0 ∧ (c.1 j : ℕ) = 0 then polynomial_theta_summand M P τ c n else 0
      with h_loc_17124
  set A : Matrix (Option (upper_triangular_indices g)) (Option (upper_triangular_indices g)) ℂ :=
    Matrix.of fun s t => t.elim (S 1 (f s)) fun p => S (X p.1.1 * X p.1.2) (f s) with h_arg_14139
  have h_ne_zero_861 : A.det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero (some ⟨(j, j), le_rfl⟩)
    intro s
    simp only [h_arg_14139, Matrix.of_apply, Option.elim_some, h_loc_17124]
    refine (tsum_congr fun n => ?_).trans tsum_zero
    split_ifs with h
    · simp [polynomial_theta_summand, complex_lattice_vector_2, h.1, h.2]
    · rfl
  have h_loc_576 : ∀ s t, Tendsto (fun y : ℝ => (Matrix.of fun s t : Option (upper_triangular_indices g) =>
      t.elim (theta_value_at_level M (period_diagonal_shift τ j y) (f s)) fun p =>
        period_upper_entry M (period_diagonal_shift τ j y) (f s) p) s t) atTop (𝓝 (A s t)) := by
    intro s t
    cases t with
    | none =>
      simp only [h_arg_14139, Matrix.of_apply, Option.elim_none]
      refine (tendsto_period_polynomial_value hS hM 1 hτ (f s) j).congr' ?_
      filter_upwards with y
      exact ((hD g M _ (f s)).1).symm
    | some p =>
      simp only [h_arg_14139, Matrix.of_apply, Option.elim_some]
      refine (tendsto_period_polynomial_value hS hM _ hτ (f s) j).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with y hy
      exact ((hD g M _ (f s)).2 (mem_period_set_of_siegel (siegel_diagonal_shift hτ j hy)) p).symm
  rw [← h_ne_zero_861]
  simp only [derivation_divergence, Matrix.det_apply]
  refine tendsto_finsetSum _ fun e _ => ?_
  exact (tendsto_finsetProd _ fun i _ => h_loc_576 (e i) i).const_smul _

def frame_evaluation_point {g M : ℕ} (j : Fin (g + 1))
    (σ : Der_100 (g + 1) M ≃ Der_100 (g + 1) M) (ζ : Der_100 (g + 1) M → ℂ)
    (τ' : Matrix (Fin g) (Fin g) ℂ) : Der_100 (g + 1) M ⊕ Frame (g + 1) M → ℂ :=
  Sum.elim (fun c => ζ c * if ((σ c).1 j : ℕ) = 0 then
    theta_value_at_level M τ' (delete_rank_coordinate j (σ c)) else 0) fun _ => 0

theorem theta_rank_polynomial_expansion (hS : differential_chart_condition) (hD : lattice_differential_continuity_condition)
    {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel_1 τ)
    (j : Fin (g + 1)) (σ : Der_100 (g + 1) M ≃ Der_100 (g + 1) M)
    (ζ : Der_100 (g + 1) M → ℂ)
    (G : MvPolynomial (Der_100 (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    Tendsto (fun y : ℝ => aeval (twisted_period_family σ ζ (period_diagonal_shift τ j y)) G) atTop
      (𝓝 (aeval (frame_evaluation_point j σ ζ (principal_minor_matrix j τ)) G)) := by
  have wed_100 : Tendsto (fun y : ℝ => twisted_period_family σ ζ (period_diagonal_shift τ j y)) atTop
      (𝓝 (frame_evaluation_point j σ ζ (principal_minor_matrix j τ))) := by
    rw [tendsto_pi_nhds]
    rintro (c | f)
    · simp only [twisted_period_family, frame_evaluation_point, Sum.elim_inl]
      exact (tendsto_theta_value_at_cusp hS hD hM hτ j (σ c)).const_mul (ζ c)
    · simp only [twisted_period_family, frame_evaluation_point, Sum.elim_inr]
      simpa using (tendsto_divergence_zero hS hD hM hτ j (fun s => σ (f s))).const_mul
        (∏ s, ζ (f s))
  exact ((MvPolynomial.continuous_eval (p := G)).tendsto _).comp wed_100

theorem siegel_principal_minor {g : ℕ} (j : Fin (g + 1))
    {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel_1 τ) : Siegel_1 (principal_minor_matrix j τ) := by
  refine ⟨hτ.1.submatrix _, ?_⟩
  have : (principal_minor_matrix j τ).map Complex.im = (τ.map Complex.im).submatrix j.succAbove j.succAbove := by
    ext a b
    simp [principal_minor_matrix]
  rw [this]
  exact hτ.2.submatrix (Fin.succAbove_right_injective)

end w_arith.AbelianHeights_1.PolynomialRestriction_4
