module
public import P.PeriodFrameCoordinates_M57805

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private theorem im_quadratic_form_real (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℝ) :
    ((fun j => (v j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v j : ℂ)).im = v ⬝ᵥ τ.map Complex.im *ᵥ v := by
  simp [dotProduct, mulVec, Complex.im_sum, Complex.mul_im]

private theorem norm_exp_quadratic_form (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℝ) :
    ‖exp (Real.pi * I * ((fun j => (v j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v j : ℂ)))‖ =
      Real.exp (-(Real.pi * (v ⬝ᵥ τ.map Complex.im *ᵥ v))) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, ofReal_re, ofReal_im, I_re, I_im]
  rw [im_quadratic_form_real]
  ring

private def period_lattice_vector_2 {M : ℕ} (c : Der_100 g M) (n : Fin g → ℤ) : Fin g → ℝ :=
  fun j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M

private theorem complex_lattice_vector_eq_cast {M : ℕ} (c : Der_100 g M) (n : Fin g → ℤ) :
    complex_lattice_vector_2 c n = fun j => ((period_lattice_vector_2 c n j : ℝ) : ℂ) := by
  funext j
  simp [complex_lattice_vector_2, period_lattice_vector_2]

private theorem norm_theta_term_1 (M : ℕ) (P : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M) (n : Fin g → ℤ) :
    ‖polynomial_theta_summand M P τ c n‖ = ‖eval (complex_lattice_vector_2 c n) P‖ *
      Real.exp (-(Real.pi * (period_lattice_vector_2 c n ⬝ᵥ τ.map Complex.im *ᵥ period_lattice_vector_2 c n))) := by
  rw [polynomial_theta_summand, norm_mul, Complex.exp_add, norm_mul, ← norm_exp_quadratic_form τ (period_lattice_vector_2 c n),
    ← complex_lattice_vector_eq_cast]
  have h : ‖exp (2 * Real.pi * I * (complex_lattice_vector_2 c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M))‖ = 1 := by
    rw [Complex.norm_exp, complex_lattice_vector_eq_cast]
    simp [dotProduct, Complex.mul_re, Complex.re_sum, Complex.im_sum, Complex.div_re,
      Complex.div_im]
  rw [h, mul_one]

private def integer_gaussian_weight (t : ℝ) (m : ℤ) : ℝ :=
  (|(m : ℝ)| + 1) ^ 2 * Real.exp (-Real.pi * (t * (m : ℝ) ^ 2 - 2 * t * |(m : ℝ)|))

private theorem gaussian_term_nonneg (t : ℝ) (m : ℤ) : 0 ≤ integer_gaussian_weight t m := by
  unfold integer_gaussian_weight
  positivity

private theorem summable_gaussian_series {t : ℝ} (ht : 0 < t) : Summable (integer_gaussian_weight t) := by
  have h0 := summable_pow_mul_jacobiTheta₂_term_bound t ht 0
  have h1 := summable_pow_mul_jacobiTheta₂_term_bound t ht 1
  have h2 := summable_pow_mul_jacobiTheta₂_term_bound t ht 2
  refine ((h2.add (h1.mul_left 2)).add h0).congr fun m => ?_
  simp only [integer_gaussian_weight, Int.cast_abs]
  ring

private theorem summable_lattice_product {β : ℤ → ℝ} (h0 : ∀ m, 0 ≤ β m) (hβ : Summable β) :
    Summable (fun n : Fin g → ℤ => ∏ i, β (n i)) ∧
      ∑' n : Fin g → ℤ, ∏ i, β (n i) ≤ (∑' m, β m) ^ g := by
  classical
  have key : ∀ s : Finset (Fin g → ℤ), ∑ n ∈ s, ∏ i, β (n i) ≤ (∑' m, β m) ^ g := by
    intro s
    set u : Finset ℤ := s.biUnion fun l => Finset.univ.image l
    have hs : s ⊆ Fintype.piFinset fun _ : Fin g => u := fun l hl =>
      Fintype.mem_piFinset.2 fun i =>
        Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
    calc ∑ n ∈ s, ∏ i, β (n i)
        ≤ ∑ n ∈ Fintype.piFinset fun _ : Fin g => u, ∏ i, β (n i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
            Finset.prod_nonneg fun _ _ => h0 _
      _ = ∏ _i : Fin g, ∑ m ∈ u, β m := (Finset.prod_univ_sum _ _).symm
      _ ≤ ∏ _i : Fin g, ∑' m, β m :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => h0 _)
            fun _ _ => hβ.sum_le_tsum u fun _ _ => h0 _
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ⟨summable_of_sum_le (fun _ => Finset.prod_nonneg fun _ _ => h0 _) key,
    Real.tsum_le_of_sum_le (fun _ => Finset.prod_nonneg fun _ _ => h0 _) key⟩

private theorem imaginary_quadratic_form_lower_bound_1 {c₀ : ℝ} (hc₀ : 0 < c₀) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : period_matrix_bound_2 c₀ τ) (x : Fin g → ℝ) :
    c₀ ^ 2 * ∑ i, x i ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x := by
  refine le_trans ?_ (hτ.2.2.1 x)
  rw [sq, mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hc₀.le
  exact mul_le_mul_of_nonneg_right (hτ.1 i) (sq_nonneg _)

private theorem factor_le_prod {f : Fin g → ℝ} (hf : ∀ i, 1 ≤ f i) (j : Fin g) :
    f j ≤ ∏ i, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  refine le_mul_of_one_le_right (by linarith [hf j]) ?_
  calc (1 : ℝ) = ∏ _i ∈ Finset.univ.erase j, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => hf i

private def derivation_rank_polynomial_condition {M : ℕ} (c : Der_100 g M) (P : MvPolynomial (Fin g) ℂ) : Prop :=
  ∀ n : Fin g → ℤ, ‖eval (complex_lattice_vector_2 c n) P‖ ≤ ∏ i, (|(n i : ℝ)| + 1) ^ 2

private theorem lattice_coordinate_abs_and_sq_bounds {M : ℕ} (c : Der_100 g M) (n : Fin g → ℤ) (i : Fin g) :
    |period_lattice_vector_2 c n i| ≤ |(n i : ℝ)| + 1 ∧
      (n i : ℝ) ^ 2 - 2 * |(n i : ℝ)| ≤ period_lattice_vector_2 c n i ^ 2 := by
  have ha0 : 0 ≤ ((c.1 i : ℕ) : ℝ) / M := by positivity
  have harnack_imaginary_part : ((c.1 i : ℕ) : ℝ) / M ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (c.1 i).isLt.le) (Nat.cast_nonneg M)
  set a := ((c.1 i : ℕ) : ℝ) / M
  have hr : period_lattice_vector_2 c n i = (n i : ℝ) + a := rfl
  rw [hr]
  refine ⟨(abs_add_le _ _).trans (by rw [abs_of_nonneg ha0]; linarith), ?_⟩
  have h1 := neg_abs_le (n i : ℝ)
  have h2 : -|(n i : ℝ)| * a ≤ (n i : ℝ) * a := mul_le_mul_of_nonneg_right h1 ha0
  have h3 : |(n i : ℝ)| * a ≤ |(n i : ℝ)| := mul_le_of_le_one_right (abs_nonneg _) harnack_imaginary_part
  nlinarith [sq_nonneg a]

private theorem polynomial_condition_one_1 {M : ℕ} (c : Der_100 g M) : derivation_rank_polynomial_condition c 1 := by
  intro n
  rw [map_one, norm_one]
  calc (1 : ℝ) = ∏ _i : Fin g, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => by
      nlinarith [abs_nonneg (n i : ℝ)]

private theorem quadratic_monomial_condition {M : ℕ} (c : Der_100 g M) (j k : Fin g) :
    derivation_rank_polynomial_condition c (X j * X k) := by
  intro n
  have hf : ∀ i, 1 ≤ |(n i : ℝ)| + 1 := fun i => by linarith [abs_nonneg (n i : ℝ)]
  rw [map_mul, eval_X, eval_X, norm_mul, complex_lattice_vector_eq_cast, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Finset.prod_pow, sq]
  exact mul_le_mul ((lattice_coordinate_abs_and_sq_bounds c n j).1.trans (factor_le_prod hf j))
    ((lattice_coordinate_abs_and_sq_bounds c n k).1.trans (factor_le_prod hf k)) (abs_nonneg _)
    (Finset.prod_nonneg fun i _ => by linarith [hf i])

private theorem norm_theta_term_le_prod {c₀ : ℝ} (hc₀ : 0 < c₀) {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : period_matrix_bound_2 c₀ τ) {c : Der_100 g M} {P : MvPolynomial (Fin g) ℂ}
    (hP : derivation_rank_polynomial_condition c P) (n : Fin g → ℤ) :
    ‖polynomial_theta_summand M P τ c n‖ ≤ ∏ i, integer_gaussian_weight (c₀ ^ 2) (n i) := by
  rw [norm_theta_term_1]
  simp only [integer_gaussian_weight]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  refine mul_le_mul (hP n) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (Finset.prod_nonneg fun i _ => by positivity)
  have h1 := imaginary_quadratic_form_lower_bound_1 hc₀ hτ (period_lattice_vector_2 c n)
  have h2 : ∑ i, ((n i : ℝ) ^ 2 - 2 * |(n i : ℝ)|) ≤ ∑ i, period_lattice_vector_2 c n i ^ 2 :=
    Finset.sum_le_sum fun i _ => (lattice_coordinate_abs_and_sq_bounds c n i).2
  have h3 : ∑ i, -Real.pi * (c₀ ^ 2 * (n i : ℝ) ^ 2 - 2 * c₀ ^ 2 * |(n i : ℝ)|) =
      -Real.pi * c₀ ^ 2 * ∑ i, ((n i : ℝ) ^ 2 - 2 * |(n i : ℝ)|) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3]
  have hπ := Real.pi_pos
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg c₀)]

private theorem summable_theta_and_period_bound {c₀ : ℝ} (hc₀ : 0 < c₀) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : period_matrix_bound_2 c₀ τ) {c : Der_100 g M}
    {P : MvPolynomial (Fin g) ℂ} (hP : derivation_rank_polynomial_condition c P) :
    Summable (polynomial_theta_summand M P τ c) ∧
      ‖period_polynomial_value M P τ c‖ ≤ (∑' m, integer_gaussian_weight (c₀ ^ 2) m) ^ g := by
  obtain ⟨hs, hle⟩ := summable_lattice_product (g := g) (gaussian_term_nonneg (c₀ ^ 2))
    (summable_gaussian_series (by positivity))
  have hn : Summable fun n => ‖polynomial_theta_summand M P τ c n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_theta_term_le_prod hc₀ hτ hP) hs
  refine ⟨hn.of_norm, ?_⟩
  calc ‖period_polynomial_value M P τ c‖ ≤ ∑' n, ‖polynomial_theta_summand M P τ c n‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : Fin g → ℤ, ∏ i, integer_gaussian_weight (c₀ ^ 2) (n i) :=
      hn.tsum_le_tsum (norm_theta_term_le_prod hc₀ hτ hP) hs
    _ ≤ _ := hle

private theorem norm_det_le_factorial_mul_pow {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    {B : ℝ} (h : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [det_apply']
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (B ^ Fintype.card ι)
    fun σ _ => ?_).trans_eq ?_)
  · rw [norm_mul]
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul, norm_prod]
    calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : ι, B :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
      _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  · rw [Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

private theorem siegel_mem_period_matrix_set_1 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    τ ∈ period_matrix_set g := by
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]
    ext i j
    simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private theorem uniform_frame_divergence_bound (h_arg_13642 : lattice_differential_continuity_condition) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (M : ℕ) : ∃ K : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      period_matrix_bound_2 c₀ τ → ∀ f : Frame g M, ‖derivation_divergence M τ f‖ ≤ K := by
  refine ⟨(Fintype.card (Option (upper_triangular_indices g))).factorial *
    ((∑' m, integer_gaussian_weight (c₀ ^ 2) m) ^ g) ^ Fintype.card (Option (upper_triangular_indices g)),
    fun τ hτ h_loc_10644 f => norm_det_le_factorial_mul_pow _ fun s t => ?_⟩
  cases t with
  | none =>
    simp only [Matrix.of_apply, Option.elim_none]
    rw [(h_arg_13642 g M τ (f s)).1]
    exact (summable_theta_and_period_bound hc₀ h_loc_10644 (polynomial_condition_one_1 _)).2
  | some p =>
    simp only [Matrix.of_apply, Option.elim_some]
    rw [(h_arg_13642 g M τ (f s)).2 (siegel_mem_period_matrix_set_1 hτ) p]
    exact (summable_theta_and_period_bound hc₀ h_loc_10644 (quadratic_monomial_condition _ _ _)).2

private theorem cyclic_character_sum {M : ℕ} (hM : M ≠ 0) (l : ℤ) :
    ∑ b : Fin M, exp (2 * Real.pi * I * ((l : ℂ) * (((b : ℕ) : ℂ) / M))) =
      if (M : ℤ) ∣ l then (M : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp M hM
  set ζ := exp (2 * Real.pi * I / M) with h_diff_4
  have h1 : ∀ b : ℕ, exp (2 * Real.pi * I * ((l : ℂ) * ((b : ℂ) / M))) = (ζ ^ l) ^ b := fun b => by
    rw [h_diff_4, ← exp_int_mul, ← exp_nat_mul]
    congr 1
    ring
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range fun b => (ζ ^ l) ^ b]
  split_ifs with h
  · simp [(hζ.zpow_eq_one_iff_dvd l).2 h]
  · have h2 : (ζ ^ l) ^ M = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
        hζ.pow_eq_one, _root_.one_zpow]
    rw [geom_sum_eq (mt (hζ.zpow_eq_one_iff_dvd l).1 h), h2, sub_self, zero_div]

private theorem vector_character_sum {M : ℕ} (hM : M ≠ 0) (l : Fin g → ℤ) :
    ∑ b : Fin g → Fin M, exp (2 * Real.pi * I * ∑ j, (l j : ℂ) * (((b j : ℕ) : ℂ) / M)) =
      if ∀ j, (M : ℤ) ∣ l j then (M : ℂ) ^ g else 0 := by
  simp only [Finset.mul_sum, Complex.exp_sum]
  rw [← Fintype.prod_sum fun j (b : Fin M) =>
    exp (2 * Real.pi * I * ((l j : ℂ) * (((b : ℕ) : ℂ) / M)))]
  simp only [cyclic_character_sum hM]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem theta_sum_zero_characteristic {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hsum : ∀ c : Der_100 g M, Summable (polynomial_theta_summand M 1 τ c)) :
    ∑ b : Fin g → Fin M, period_polynomial_value M 1 τ ((fun _ => ⟨0, hM⟩), b) =
      (M : ℂ) ^ g * ∑' k : Fin g → ℤ, exp (Real.pi * I *
        ((fun j => (M : ℂ) * k j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * k j)) := by
  set T : (Fin g → ℤ) → ℂ := fun n =>
    exp (Real.pi * I * ((fun j => (n j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (n j : ℂ))) with hT
  set F : (Fin g → ℤ) → ℂ := fun n =>
    if ∀ j, (M : ℤ) ∣ n j then (M : ℂ) ^ g * T n else 0 with hF
  have hi : Function.Injective fun (k : Fin g → ℤ) j => (M : ℤ) * k j := fun k k' h =>
    funext fun j => mul_left_cancel₀ (by exact_mod_cast hM.ne') (congrFun h j)
  have h1 : ∀ n, ∑ b : Fin g → Fin M, polynomial_theta_summand M 1 τ ((fun _ => ⟨0, hM⟩), b) n = F n := by
    intro n
    have e : ∀ b : Fin g → Fin M, polynomial_theta_summand M 1 τ ((fun _ => ⟨0, hM⟩), b) n =
        T n * exp (2 * Real.pi * I * ∑ j, (n j : ℂ) * (((b j : ℕ) : ℂ) / M)) := by
      intro b
      have hs : complex_lattice_vector_2 ((fun _ => ⟨0, hM⟩), b) n = fun j => (n j : ℂ) := by
        funext j
        simp [complex_lattice_vector_2]
      simp only [polynomial_theta_summand, hs, map_one, one_mul, hT, ← Complex.exp_add]
      simp [dotProduct]
    simp only [e, ← Finset.mul_sum, vector_character_sum hM.ne' n, hF]
    split_ifs <;> ring
  have h2 : Function.support F ⊆ Set.range fun (k : Fin g → ℤ) j => (M : ℤ) * k j := by
    intro n hn
    have h : ∀ j, (M : ℤ) ∣ n j := by
      by_contra h
      exact hn (by simp [hF, h])
    choose k hk using h
    exact ⟨k, funext fun j => (hk j).symm⟩
  calc ∑ b : Fin g → Fin M, period_polynomial_value M 1 τ ((fun _ => ⟨0, hM⟩), b)
      = ∑' n, ∑ b : Fin g → Fin M, polynomial_theta_summand M 1 τ ((fun _ => ⟨0, hM⟩), b) n := by
        simp only [period_polynomial_value]
        exact (Summable.tsum_finsetSum fun b _ => hsum _).symm
    _ = ∑' n, F n := tsum_congr h1
    _ = ∑' k : Fin g → ℤ, F fun j => (M : ℤ) * k j := (hi.tsum_eq h2).symm
    _ = ∑' k : Fin g → ℤ, (M : ℂ) ^ g * exp (Real.pi * I *
        ((fun j => (M : ℂ) * k j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * k j)) := by
        refine tsum_congr fun k => ?_
        have hd : ∀ j, (M : ℤ) ∣ (M : ℤ) * k j := fun j => Dvd.intro _ rfl
        simp only [hF, hd, implies_true, ↓reduceIte, hT]
        push_cast
        rfl
    _ = _ := tsum_mul_left

private theorem imaginary_part_matrix_bounds {c₀ : ℝ} (hc₀ : 0 < c₀) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) (h_loc_10644 : period_matrix_bound_2 c₀ τ) :
    matrix_size_bounds c₀ (1 / c₀) (τ.map Complex.im) := by
  refine ⟨?_, fun i j => ?_, h_loc_10644.2.2.1, h_loc_10644.1⟩
  · ext i j
    simp [hτ.1.apply i j]
  · have h := h_loc_10644.2.1 i j
    simp only [Matrix.map_apply]
    rw [one_div_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
    exact h

private theorem exists_theta_norm_ge_half (h_arg_13642 : lattice_differential_continuity_condition) (h_loc_22387 : exponential_gaussian_polynomial_estimate) {c₀ : ℝ}
    (hc₀ : 0 < c₀) : ∃ M₁ : ℕ, ∀ M : ℕ, 0 < M → M₁ ≤ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      Siegel_1 τ → period_matrix_bound_2 c₀ τ → ∃ c : Der_100 g M, 1 / 2 ≤ ‖theta_value_at_level M τ c‖ := by
  obtain ⟨N₀, K, κ, hκ, hD⟩ := h_loc_22387 g 0 c₀ (1 / c₀) 0 hc₀
  have hlim : Tendsto (fun M : ℕ => K * Real.exp (-κ * M)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hκ))
    simpa using h.const_mul K
  have exi_115 := hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1
    (exi_115.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop N₀))
  refine ⟨M₁, fun M hM h_le_3578 τ hτ h_loc_10644 => ?_⟩
  obtain ⟨h_loc_18716, hN⟩ := hM₁ M h_le_3578
  set Y := τ.map Complex.im
  obtain ⟨hs, hb⟩ := hD M hN Y (imaginary_part_matrix_bounds hc₀ hτ h_loc_10644) 0 (by simp) 1 (by simp)
  set D : (Fin g → ℤ) → ℝ := fun k =>
    ‖MvPolynomial.eval (fun i => (derivation_lattice_coordinate_1 0 M k i : ℂ)) (1 : MvPolynomial (Fin g) ℂ)‖ *
      Real.exp (-Real.pi * (derivation_lattice_coordinate_1 0 M k ⬝ᵥ Y *ᵥ derivation_lattice_coordinate_1 0 M k)) with h_arg_1973
  set S : (Fin g → ℤ) → ℂ := fun k =>
    exp (Real.pi * I * ((fun j => (M : ℂ) * k j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * k j)) with hS
  have hnorm : ∀ k, ‖S k‖ = D k := by
    intro k
    have e : (fun j => (M : ℂ) * k j) = fun j => ((derivation_lattice_coordinate_1 0 M k j : ℝ) : ℂ) := by
      funext j
      simp [derivation_lattice_coordinate_1]
    simp only [hS, h_arg_1973, e, norm_exp_quadratic_form, map_one, norm_one, one_mul, neg_mul]
    rfl
  have h_mem_2445 : Summable S := Summable.of_norm (hs.congr fun k => (hnorm k).symm)
  have h_loc_23221 : ∀ k : Fin g → ℤ, ‖(if k = 0 then 0 else S k)‖ = if k = 0 then 0 else D k := by
    intro k
    split_ifs <;> simp [hnorm]
  have h_exists_127 : ∀ k, 0 ≤ D k := fun k => by rw [← hnorm]; exact norm_nonneg _
  have h_loc_24635 : Summable fun k : Fin g → ℤ => ‖(if k = 0 then 0 else S k)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hs
    rw [h_loc_23221]
    split_ifs
    · exact h_exists_127 k
    · exact le_rfl
  have hcoeff : ∑ m ∈ (1 : MvPolynomial (Fin g) ℂ).support, ‖(1 : MvPolynomial (Fin g) ℂ).coeff m‖
      = 1 := by
    rw [MvPolynomial.support_one]
    simp
  have hE : ‖∑' k : Fin g → ℤ, (if k = 0 then 0 else S k)‖ ≤ K * Real.exp (-κ * M) := by
    refine (norm_tsum_le_tsum_norm h_loc_24635).trans ?_
    simp only [h_loc_23221]
    refine hb.trans (le_of_eq ?_)
    rw [hcoeff]
    simp
  have hS0 : S 0 = 1 := by simp [hS]
  have hsum : ‖∑' k, S k‖ ≥ 1 / 2 := by
    rw [h_mem_2445.tsum_eq_add_tsum_ite 0, hS0]
    have := norm_sub_norm_le (1 : ℂ) (-∑' k : Fin g → ℤ, (if k = 0 then 0 else S k))
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  have h_loc_5629 : ∀ c : Der_100 g M, Summable (polynomial_theta_summand M 1 τ c) := fun c =>
    (summable_theta_and_period_bound hc₀ h_loc_10644 (polynomial_condition_one_1 c)).1
  have hav := theta_sum_zero_characteristic hM h_loc_5629
  have : Nonempty (Fin g → Fin M) := ⟨fun _ => ⟨0, hM⟩⟩
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hlt : ‖∑ b : Fin g → Fin M, period_polynomial_value M 1 τ ((fun _ => ⟨0, hM⟩), b)‖ <
      (M : ℝ) ^ g * (1 / 2) := by
    refine (norm_sum_le _ _).trans_lt ?_
    calc ∑ b : Fin g → Fin M, ‖period_polynomial_value M 1 τ ((fun _ => ⟨0, hM⟩), b)‖
        < ∑ _b : Fin g → Fin M, (1 / 2 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ => by
            rw [← (h_arg_13642 g M τ _).1]
            exact hcon _
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  rw [hav, norm_mul, norm_pow, Complex.norm_natCast] at hlt
  have hMg : 0 < (M : ℝ) ^ g := by positivity
  nlinarith

theorem multivariate_polynomial_relation_9 : polynomial_growth_hypothesis_1 := by
  intro h_loc_2800 hSA hSR h_loc_22387 h_arg_13642 g
  obtain ⟨c₀, hc₀, h_loc_10644⟩ := hSR g
  obtain ⟨M₁, hM₁⟩ := exists_theta_norm_ge_half (g := g) h_arg_13642 h_loc_22387 hc₀
  refine ⟨2 * (M₁ + 1), by positivity, fun M hM hdvd => ?_⟩
  have h2 : 2 ∣ M := (Dvd.intro _ rfl).trans hdvd
  have h_le_3578 : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  obtain ⟨K₃, hK₃⟩ := uniform_frame_divergence_bound (g := g) h_arg_13642 hc₀ M
  refine ⟨max K₃ 0 * 2 ^ matrix_size_bound_3 g, fun τ hτ f' => ?_⟩
  obtain ⟨γ, hγ, h_arg_13933⟩ := h_loc_10644 τ hτ
  obtain ⟨hunit, h_loc_7053, -⟩ := hSA g γ hγ τ hτ
  obtain ⟨σ, ζ, hζ, H⟩ := h_loc_2800 g M h2 hM γ hγ
  obtain ⟨h, hh, hθ, hW⟩ := H τ hτ
  obtain ⟨c, hc⟩ := hM₁ M hM h_le_3578 _ h_loc_7053 h_arg_13933
  refine ⟨σ c, ?_⟩
  have log_height_linear_family : h ≠ 0 := by
    rintro rfl
    exact hunit.ne_zero (by rw [← hh]; simp)
  have h_loc_18103 := hW fun s => σ.symm (f' s)
  simp only [Equiv.apply_symm_apply] at h_loc_18103
  have height_bound_prod : ‖∏ s, ζ (σ.symm (f' s))‖ = 1 := by
    rw [norm_prod]
    simp [hζ]
  have h_loc_21665 : ‖derivation_divergence M (siegel_transform γ τ) fun s => σ.symm (f' s)‖ =
      ‖h‖ ^ matrix_size_bound_3 g * ‖derivation_divergence M τ f'‖ := by
    rw [h_loc_18103, norm_mul, norm_mul, norm_pow, height_bound_prod, mul_one]
  have h_loc_10444 : ‖theta_value_at_level M (siegel_transform γ τ) c‖ = ‖h‖ * ‖theta_value_at_level M τ (σ c)‖ := by
    rw [hθ c, norm_mul, norm_mul, hζ, mul_one]
  have hbound := hK₃ _ h_loc_7053 h_arg_13933 fun s => σ.symm (f' s)
  have hpos : 0 < ‖h‖ ^ matrix_size_bound_3 g := pow_pos (norm_pos_iff.2 log_height_linear_family) _
  have bounded_field_representation_one : 1 ≤ 2 ^ matrix_size_bound_3 g *
      ‖theta_value_at_level M (siegel_transform γ τ) c‖ ^ matrix_size_bound_3 g := by
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith)
  have key : ‖h‖ ^ matrix_size_bound_3 g * ‖derivation_divergence M τ f'‖ ≤
      ‖h‖ ^ matrix_size_bound_3 g * (max K₃ 0 * 2 ^ matrix_size_bound_3 g *
        ‖theta_value_at_level M τ (σ c)‖ ^ matrix_size_bound_3 g) := by
    rw [← h_loc_21665]
    calc _ ≤ max K₃ 0 := hbound.trans (le_max_left _ _)
      _ = max K₃ 0 * 1 := (mul_one _).symm
      _ ≤ max K₃ 0 * (2 ^ matrix_size_bound_3 g *
          ‖theta_value_at_level M (siegel_transform γ τ) c‖ ^ matrix_size_bound_3 g) :=
        mul_le_mul_of_nonneg_left bounded_field_representation_one (le_max_right _ _)
      _ = _ := by
        rw [h_loc_10444, mul_pow]
        ring
  exact le_of_mul_le_mul_left key hpos

end w_arith.AbelianHeights_1
