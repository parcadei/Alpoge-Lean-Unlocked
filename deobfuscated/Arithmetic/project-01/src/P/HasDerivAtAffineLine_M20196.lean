module
public import P.PeriodFrameCoordinates_M57805

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex Filter Topology

variable {g : ℕ}

private def triangular_coordinate (p : upper_triangular_indices g) : ℂ := if p.1.1 = p.1.2 then 1 / 2 else 1

private def upper_entry (p : upper_triangular_indices g) (X : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  triangular_coordinate p * X p.1.1 p.1.2

private lemma upper_entry_sum_smul {ι : Type} (s : Finset ι) (p : upper_triangular_indices g) (c : ι → ℂ)
    (X : ι → Matrix (Fin g) (Fin g) ℂ) :
    upper_entry p (∑ i ∈ s, c i • X i) = ∑ i ∈ s, c i * upper_entry p (X i) := by
  simp only [upper_entry, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma upper_entry_basis_matrix (p q : upper_triangular_indices g) :
    upper_entry p (upper_triangular_basis_matrix q) = if p = q then 1 else 0 := by
  obtain ⟨⟨a, b⟩, hab⟩ := p
  obtain ⟨⟨c, d⟩, hcd⟩ := q
  simp only [upper_entry, triangular_coordinate, upper_triangular_basis_matrix, Matrix.add_apply, Matrix.single_apply,
    Subtype.mk.injEq, Prod.mk.injEq]
  by_cases h1 : c = a ∧ d = b
  · obtain ⟨rfl, rfl⟩ := h1
    by_cases h : c = d
    · subst h; norm_num
    · simp [h, Ne.symm h]
  · have h2 : ¬ (a = c ∧ b = d) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
    by_cases h3 : d = a ∧ c = b
    · obtain ⟨rfl, rfl⟩ := h3
      have : c = d := le_antisymm hcd hab
      subst this; simp at h1
    · simp [h1, h2, h3]

private lemma sum_upper_entries_smul_basis {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ p : upper_triangular_indices g, upper_entry p X • upper_triangular_basis_matrix p = X := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : upper_triangular_indices g)]
  · simp only [Matrix.smul_apply, upper_triangular_basis_matrix, Matrix.add_apply, Matrix.single_apply,
      upper_entry, triangular_coordinate, smul_eq_mul]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [min_eq_left h.le, max_eq_right h.le, h.ne, h.ne']
    · simp; ring
    · simp [min_eq_right h.le, max_eq_left h.le, h.ne, h.ne', hX.apply a b]
  · rintro ⟨⟨j, k⟩, hjk⟩ _ eva_108
    simp only [Matrix.smul_apply, upper_triangular_basis_matrix, Matrix.add_apply, Matrix.single_apply,
      smul_eq_mul]
    have h1 : ¬ (j = a ∧ k = b) := by
      rintro ⟨rfl, rfl⟩; exact eva_108 (Subtype.ext (by simp [min_eq_left hjk, max_eq_right hjk]))
    have h2 : ¬ (k = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩; exact eva_108 (Subtype.ext (by simp [min_eq_right hjk, max_eq_left hjk]))
    simp [h1, h2]
  · simp

private def symmetric_square_matrix_2 (P : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (upper_triangular_indices g) (upper_triangular_indices g) ℂ :=
  Matrix.of fun p q => upper_entry p (P * upper_triangular_basis_matrix q * Pᵀ)

private lemma upper_triangular_basis_matrix_symmetric (p : upper_triangular_indices g) : (upper_triangular_basis_matrix p).IsSymm := by
  simp [Matrix.IsSymm, upper_triangular_basis_matrix, Matrix.transpose_add, Matrix.transpose_single, add_comm]

private lemma symm_mul_transpose (P : Matrix (Fin g) (Fin g) ℂ) {X : Matrix (Fin g) (Fin g) ℂ}
    (hX : X.IsSymm) : (P * X * Pᵀ).IsSymm := by
  simp [Matrix.IsSymm, Matrix.transpose_mul, hX.eq, Matrix.mul_assoc]

private lemma matrix_map_mul (P Q : Matrix (Fin g) (Fin g) ℂ) :
    symmetric_square_matrix_2 (P * Q) = symmetric_square_matrix_2 P * symmetric_square_matrix_2 Q := by
  ext p q
  have hQ := sum_upper_entries_smul_basis (symm_mul_transpose Q (upper_triangular_basis_matrix_symmetric q))
  have : P * Q * upper_triangular_basis_matrix q * (P * Q)ᵀ = P * (Q * upper_triangular_basis_matrix q * Qᵀ) * Pᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  simp only [symmetric_square_matrix_2, Matrix.of_apply, Matrix.mul_apply]
  rw [this]
  calc upper_entry p (P * (Q * upper_triangular_basis_matrix q * Qᵀ) * Pᵀ)
      = upper_entry p (∑ r, upper_entry r (Q * upper_triangular_basis_matrix q * Qᵀ) •
          (P * upper_triangular_basis_matrix r * Pᵀ)) := by
        congr 1
        conv_lhs => rw [← hQ]
        simp [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
        rw [upper_entry_sum_smul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma symmetric_square_one_1 : symmetric_square_matrix_2 (1 : Matrix (Fin g) (Fin g) ℂ) = 1 := by
  ext p q
  simp [symmetric_square_matrix_2, upper_entry_basis_matrix, Matrix.one_apply]

private lemma diagonal_pair_action (d : Fin g → ℂ) :
    symmetric_square_matrix_2 (diagonal d) = diagonal fun p => d p.1.1 * d p.1.2 := by
  ext p q
  have := upper_entry_basis_matrix p q
  simp only [upper_entry] at this
  simp only [symmetric_square_matrix_2, Matrix.of_apply, upper_entry, Matrix.diagonal_transpose,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply]
  calc triangular_coordinate p * (d p.1.1 * upper_triangular_basis_matrix q p.1.1 p.1.2 * d p.1.2)
      = d p.1.1 * d p.1.2 * (triangular_coordinate p * upper_triangular_basis_matrix q p.1.1 p.1.2) := by ring
    _ = _ := by rw [this]; split_ifs <;> simp_all

private lemma det_symmetric_square_transvection_1 {i j : Fin g} (hij : i ≠ j) (c : ℂ) :
    (symmetric_square_matrix_2 (transvection i j c)).det = 1 := by
  let D : ℂ → ℂ := fun c => (symmetric_square_matrix_2 (transvection i j c)).det
  let Λ : Matrix (Fin g) (Fin g) ℂ := diagonal fun k => if k = i then 2 else 1
  have hcomm : Λ * transvection i j c = transvection i j (2 * c) * Λ := by
    ext a b
    simp only [Λ, transvection, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply]
    by_cases h1 : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hij, Ne.symm hij]
    · simp only [h1, ite_false, add_zero]
      by_cases hab : a = b
      · subst hab; simp [mul_comm]
      · simp [hab]
  have hΛ : (symmetric_square_matrix_2 Λ).det ≠ 0 := by
    rw [diagonal_pair_action, det_diagonal]
    refine Finset.prod_ne_zero_iff.2 fun p _ => mul_ne_zero ?_ ?_ <;>
      · split_ifs <;> norm_num
  have h2 : D (2 * c) = D c := by
    have := congr_arg (fun M => (symmetric_square_matrix_2 M).det) hcomm
    simp only [matrix_map_mul, det_mul] at this
    exact (mul_left_cancel₀ hΛ (this.trans (mul_comm _ _))).symm
  have hsq : D (2 * c) = D c * D c := by
    simp only [D, ← det_mul, ← matrix_map_mul, transvection_mul_transvection_same i j hij, two_mul]
  have hinv : D c * D (-c) = 1 := by
    simp only [D, ← det_mul, ← matrix_map_mul, transvection_mul_transvection_same i j hij,
      add_neg_cancel, transvection_zero, symmetric_square_one_1, det_one]
  have eva_108 : D c ≠ 0 := left_ne_zero_of_mul_eq_one hinv
  have : D c * D c = D c * 1 := by rw [← hsq, h2, mul_one]
  exact mul_left_cancel₀ eva_108 this

private lemma prod_upper_triangular_eq_pow (d : Fin g → ℂ) :
    ∏ p : upper_triangular_indices g, (d p.1.1 * d p.1.2) = (∏ i, d i) ^ (g + 1) := by
  rw [Finset.prod_mul_distrib]
  have hs : ∀ x : Fin g × Fin g, x ∈ Finset.univ.filter (fun x : Fin g × Fin g => x.1 ≤ x.2) ↔
      x.1 ≤ x.2 := by simp
  have h1 : ∏ p : upper_triangular_indices g, d p.1.1 = ∏ i, d i ^ (g - i : ℕ) := by
    rw [← Finset.prod_subtype _ hs (fun x => d x.1), Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      show Finset.univ.filter (fun k : Fin g => i ≤ k) = Finset.Ici i by ext; simp, Fin.card_Ici]
  have h2 : ∏ p : upper_triangular_indices g, d p.1.2 = ∏ i, d i ^ ((i : ℕ) + 1) := by
    rw [← Finset.prod_subtype _ hs (fun x => d x.2), Finset.prod_filter, Fintype.prod_prod_type,
      Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      show Finset.univ.filter (fun k : Fin g => k ≤ i) = Finset.Iic i by ext; simp, Fin.card_Iic]
  rw [h1, h2, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add]
  congr 1
  have := i.isLt
  omega

private lemma card_upper_triangular_indices_3 : Fintype.card (upper_triangular_indices g) = g * (g + 1) / 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have h : ∀ b : Fin g, (∑ a : Fin g, if a ≤ b then 1 else 0) = (b : ℕ) + 1 := by
    intro b
    rw [← Finset.card_filter,
      show Finset.univ.filter (fun k : Fin g => k ≤ b) = Finset.Iic b by ext; simp,
      Fin.card_Iic]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) g]
  have := Finset.sum_range_succ' (fun i : ℕ => i) g
  rw [Finset.sum_range_id] at this
  simp only [add_zero, Nat.add_sub_cancel] at this
  rw [← this, mul_comm]

private lemma det_symmetric_square_2 (P : Matrix (Fin g) (Fin g) ℂ) :
    (symmetric_square_matrix_2 P).det = P.det ^ (g + 1) := by
  refine Matrix.diagonal_transvection_induction
    (fun M => (symmetric_square_matrix_2 M).det = M.det ^ (g + 1)) P ?_ ?_ ?_
  · intro d _
    rw [diagonal_pair_action, det_diagonal, det_diagonal, prod_upper_triangular_eq_pow]
  · intro t
    show (symmetric_square_matrix_2 (transvection t.i t.j t.c)).det = (transvection t.i t.j t.c).det ^ (g + 1)
    rw [det_symmetric_square_transvection_1 t.hij, det_transvection_of_ne _ _ t.hij, one_pow]
  · intro A B hA hB
    rw [matrix_map_mul, det_mul, det_mul, hA, hB, mul_pow]

private lemma eventually_positive_quadratic_form {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∀ᶠ Z in 𝓝 Y, ∀ x : Fin g → ℝ, x ≠ 0 → 0 < x ⬝ᵥ Z *ᵥ x := by
  have hF : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × (Fin g → ℝ) => p.2 ⬝ᵥ p.1 *ᵥ p.2 :=
    continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  have hK := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (x₀ := Y) (P := fun Z x => 0 < x ⬝ᵥ Z *ᵥ x) fun x hx => by
      have hx0 : x ≠ 0 := by rintro rfl; simp at hx
      have : 0 < x ⬝ᵥ Y *ᵥ x := by simpa using hY.dotProduct_mulVec_pos hx0
      exact (hF.tendsto (Y, x)).eventually (lt_mem_nhds this)
  filter_upwards [hK] with Z int_109 x hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, hn.ne']
  have h := int_109 _ hu
  simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h
  rw [← mul_assoc] at h
  exact pos_of_mul_pos_right h (by positivity)

private lemma is_hermitian_im_of_symmetric {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    (X.map Complex.im).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, hX.apply i j]

private lemma mem_period_set_of_siegel {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : Siegel_1 σ) :
    σ ∈ period_matrix_set g := by
  have h : (σ + σᵀ).map Complex.im = (2 : ℝ) • σ.map Complex.im := by
    rw [hσ.1.eq]; ext i j; simp [two_mul]
  show ((σ + σᵀ).map Complex.im).PosDef
  rw [h]
  exact hσ.2.smul (by norm_num)

private lemma period_matrix_set_mem_nhds {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : σ ∈ period_matrix_set g) :
    {x : Fin g → Fin g → ℂ | Matrix.of x ∈ period_matrix_set g} ∈ 𝓝 (Matrix.of.symm σ) := by
  let F : (Fin g → Fin g → ℂ) → Matrix (Fin g) (Fin g) ℝ :=
    fun x => (Matrix.of x + (Matrix.of x)ᵀ).map Complex.im
  have hF : Continuous F := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [F, Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    fun_prop
  have := (hF.tendsto (Matrix.of.symm σ)).eventually (eventually_positive_quadratic_form hσ)
  filter_upwards [this] with x hx
  exact Matrix.PosDef.of_dotProduct_mulVec_pos
    (is_hermitian_im_of_symmetric (Matrix.isSymm_add_transpose_self _)) fun v wed_100 => by simpa using hx v wed_100

private lemma eventually_siegel_add_smul {τ E : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (hE : E.IsSymm) : ∀ᶠ t : ℂ in 𝓝 0, Siegel_1 (τ + t • E) := by
  let F : ℂ → Matrix (Fin g) (Fin g) ℝ := fun t => (τ + t • E).map Complex.im
  have hF : Continuous F := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [F, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have h0 : F 0 = τ.map Complex.im := by simp [F]
  have hT := hF.tendsto 0
  rw [h0] at hT
  filter_upwards [hT.eventually (eventually_positive_quadratic_form hτ.2)] with t ht
  have hS : (τ + t • E).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hτ.1.eq, hE.eq]
  exact ⟨hS, Matrix.PosDef.of_dotProduct_mulVec_pos (is_hermitian_im_of_symmetric hS)
    fun v wed_100 => by simpa using ht v wed_100⟩

private lemma differentiable_at_inverse_entry_2 {B₀ B₁ : Matrix (Fin g) (Fin g) ℂ} (h : B₀.det ≠ 0)
    (i j : Fin g) : DifferentiableAt ℂ (fun t : ℂ => (B₀ + t • B₁)⁻¹ i j) 0 := by
  let B : Matrix (Fin g) (Fin g) (Polynomial ℂ) :=
    B₀.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • B₁.map Polynomial.C
  have hB : ∀ t : ℂ, (Polynomial.evalRingHom t).mapMatrix B = B₀ + t • B₁ := by
    intro t; ext a b; simp [B]; ring
  have dif_105 : ∀ t : ℂ, (B₀ + t • B₁).det = B.det.eval t := by
    intro t; rw [← hB t, ← RingHom.map_det]; rfl
  have hadj : ∀ t : ℂ, (B₀ + t • B₁).adjugate i j = (B.adjugate i j).eval t := by
    intro t; rw [← hB t, ← RingHom.map_adjugate]; rfl
  have : (fun t : ℂ => (B₀ + t • B₁)⁻¹ i j) =
      fun t => (B.det.eval t)⁻¹ * (B.adjugate i j).eval t := by
    funext t
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', dif_105, hadj]
  rw [this]
  refine ((B.det.differentiableAt (x := (0 : ℂ))).inv ?_).mul
    ((B.adjugate i j).differentiableAt (x := (0 : ℂ)))
  rw [← dif_105]
  simpa using h

private lemma has_deriv_at_matrix_mul {F G : ℂ → Matrix (Fin g) (Fin g) ℂ}
    {F' G' : Matrix (Fin g) (Fin g) ℂ}
    (hF : HasDerivAt (fun t => Matrix.of.symm (F t)) (Matrix.of.symm F') 0)
    (hG : HasDerivAt (fun t => Matrix.of.symm (G t)) (Matrix.of.symm G') 0) :
    HasDerivAt (fun t => Matrix.of.symm (F t * G t)) (Matrix.of.symm (F' * G 0 + F 0 * G')) 0 := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  simp only [Matrix.of_symm_apply, Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h1 := hasDerivAt_pi.1 (hasDerivAt_pi.1 hF i) k
  have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 hG k) j
  simp only [Matrix.of_symm_apply] at h1 h2
  exact h1.mul h2

private lemma has_deriv_at_fractional_transform {τ C E A : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hC : C.IsSymm) (h_arg_14139 : A = C * τ + 1) (hA : A.det ≠ 0) :
    HasDerivAt (fun t : ℂ => Matrix.of.symm ((τ + t • E) * (C * (τ + t • E) + 1)⁻¹))
      (Matrix.of.symm ((A⁻¹)ᵀ * E * A⁻¹)) 0 := by
  have h_loc_504 : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hR : ∀ t : ℂ, C * (τ + t • E) + 1 = A + t • (C * E) := by
    intro t; rw [h_arg_14139, Matrix.mul_add, Matrix.mul_smul]; abel
  let ψ : ℂ → Matrix (Fin g) (Fin g) ℂ := fun t => (τ + t • E) * (C * (τ + t • E) + 1)⁻¹
  have hdiff : DifferentiableAt ℂ (fun t => Matrix.of.symm (ψ t)) 0 := by
    refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => ?_
    simp only [ψ, hR, Matrix.of_symm_apply, Matrix.mul_apply]
    refine DifferentiableAt.fun_sum fun k _ => ?_
    have h1 : DifferentiableAt ℂ (fun t : ℂ => (τ + t • E) i k) 0 := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
    exact h1.mul (differentiable_at_inverse_entry_2 hA k j)
  have hψ' : HasDerivAt (fun t => Matrix.of.symm (ψ t))
      (Matrix.of.symm (Matrix.of (deriv (fun t => Matrix.of.symm (ψ t)) 0))) 0 :=
    hdiff.hasDerivAt
  set X := Matrix.of (deriv (fun t => Matrix.of.symm (ψ t)) 0) with h_loc_21112
  have h_loc_13445 : HasDerivAt (fun t : ℂ => Matrix.of.symm (C * (τ + t • E) + 1))
      (Matrix.of.symm (C * E)) 0 := by
    simp only [hR]
    have := ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm (C * E))).const_add
      (Matrix.of.symm A)
    rw [one_smul] at this
    exact this
  have height_bound_prod := has_deriv_at_matrix_mul hψ' h_loc_13445
  have hc : Continuous fun t : ℂ => (C * (τ + t • E) + 1).det := by
    simp only [hR]
    exact (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have exi_115 : (fun t => Matrix.of.symm (ψ t * (C * (τ + t • E) + 1))) =ᶠ[𝓝 0]
      fun t => Matrix.of.symm (τ + t • E) := by
    filter_upwards [hc.continuousAt.eventually_ne (by simpa [← h_arg_14139] using hA)] with t ht
    simp only [ψ, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 ht),
      Matrix.mul_one]
  have h_loc_17868 : HasDerivAt (fun t : ℂ => Matrix.of.symm (τ + t • E)) (Matrix.of.symm E) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm E)).const_add (Matrix.of.symm τ)
    rw [one_smul] at this
    exact this
  have hlo_102 := height_bound_prod.unique (h_loc_17868.congr_of_eventuallyEq exi_115)
  have hX : X * A + τ * A⁻¹ * (C * E) = E := by
    have := Matrix.of.symm.injective hlo_102
    simpa [ψ, ← h_arg_14139] using this
  have hT : (A⁻¹)ᵀ = 1 - τ * A⁻¹ * C := by
    rw [Matrix.transpose_nonsing_inv]
    have h_le_675 : Aᵀ = τ * C + 1 := by
      rw [h_arg_14139]; simp [Matrix.transpose_add, Matrix.transpose_mul, hτ.eq, hC.eq]
    rw [h_le_675]
    refine Matrix.inv_eq_left_inv ?_
    have key : τ * A⁻¹ * C * (τ * C + 1) = τ * C := by
      calc τ * A⁻¹ * C * (τ * C + 1) = τ * (A⁻¹ * (C * τ + 1)) * C := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_one]
        _ = τ * C := by rw [← h_arg_14139, Matrix.nonsing_inv_mul _ h_loc_504, Matrix.mul_one]
    rw [Matrix.sub_mul, Matrix.one_mul, key, add_sub_cancel_left]
  have h_loc_23846 : X = (A⁻¹)ᵀ * E * A⁻¹ := by
    calc X = X * A * A⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h_loc_504, Matrix.mul_one]
      _ = (E - τ * A⁻¹ * (C * E)) * A⁻¹ := by rw [eq_sub_of_add_eq hX]
      _ = (A⁻¹)ᵀ * E * A⁻¹ := by
          rw [hT]; simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  rw [← h_loc_23846]
  exact hψ'

private def upper_bordered_matrix_1 {n : Type} (a : ℂ) (u : n → ℂ) (B : Matrix n n ℂ) :
    Matrix (Option n) (Option n) ℂ :=
  Matrix.of fun x y => x.elim (y.elim a u) fun p => y.elim 0 fun q => B p q

private lemma det_block_triangular_1 {n : Type} [Fintype n] [DecidableEq n] (a : ℂ) (u : n → ℂ)
    (B : Matrix n n ℂ) : (upper_bordered_matrix_1 a u B).det = a * B.det := by
  rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0} n)]
  have : Matrix.reindex (Equiv.optionEquivSumPUnit.{0} n) (Equiv.optionEquivSumPUnit.{0} n)
      (upper_bordered_matrix_1 a u B) =
      Matrix.fromBlocks B 0 (Matrix.of fun _ q => u q) (Matrix.of fun _ _ => a) := by
    ext (x | x) (y | y) <;> simp [upper_bordered_matrix_1]
  rw [this, Matrix.det_fromBlocks_zero₁₂, mul_comm]
  congr 1
  rw [Matrix.det_unique]
  rfl

private def rank_coordinate_evaluation (M : ℕ) (c : Der_100 g M) (x : Fin g → Fin g → ℂ) : ℂ :=
  theta_value_at_level M (Matrix.of x) c

private lemma differentiable_at_theta_matrix (h_loc_1609 : continuous_differential_condition_2)
    (h_loc_4808 : lattice_differential_continuity_condition) {M : ℕ} (c : Der_100 g M) {σ : Matrix (Fin g) (Fin g) ℂ}
    (hσ : σ ∈ period_matrix_set g) : DifferentiableAt ℂ (rank_coordinate_evaluation M c) (Matrix.of.symm σ) := by
  have h : rank_coordinate_evaluation M c = fun x => period_polynomial_value M 1 (Matrix.of x) c := by
    funext x; exact (h_loc_4808 g M (Matrix.of x) c).1
  rw [h]
  exact ((h_loc_1609 g M 1 c).2.2.1).differentiableAt (period_matrix_set_mem_nhds hσ)

private lemma has_deriv_at_affine_line (σ E : Matrix (Fin g) (Fin g) ℂ) :
    HasDerivAt (fun t : ℂ => Matrix.of.symm (σ + t • E)) (Matrix.of.symm E) 0 := by
  have := ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm E)).const_add (Matrix.of.symm σ)
  rw [one_smul] at this
  exact this

private lemma has_deriv_at_theta_line (h_loc_1609 : continuous_differential_condition_2) (h_loc_4808 : lattice_differential_continuity_condition)
    {M : ℕ} (c : Der_100 g M) {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : σ ∈ period_matrix_set g)
    (E : Matrix (Fin g) (Fin g) ℂ) :
    HasDerivAt (fun t : ℂ => theta_value_at_level M (σ + t • E) c)
      (fderiv ℂ (rank_coordinate_evaluation M c) (Matrix.of.symm σ) (Matrix.of.symm E)) 0 :=
  (differentiable_at_theta_matrix h_loc_1609 h_loc_4808 c hσ).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (has_deriv_at_affine_line σ E) (by ext; simp)

private lemma triangular_matrix_differential_identity (h_loc_1609 : continuous_differential_condition_2) (h_loc_4808 : lattice_differential_continuity_condition)
    {M : ℕ} (c : Der_100 g M) {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : σ ∈ period_matrix_set g)
    (p : upper_triangular_indices g) : period_upper_entry M σ c p =
      fderiv ℂ (rank_coordinate_evaluation M c) (Matrix.of.symm σ) (Matrix.of.symm (upper_triangular_basis_matrix p)) /
        (2 * Real.pi * I) := by
  unfold period_upper_entry
  rw [(has_deriv_at_theta_line h_loc_1609 h_loc_4808 c hσ _).deriv]

private lemma linear_map_eq_sum_upper_entries (F : (Fin g → Fin g → ℂ) →L[ℂ] ℂ) {Y : Matrix (Fin g) (Fin g) ℂ}
    (hY : Y.IsSymm) : F (Matrix.of.symm Y) =
      ∑ p, upper_entry p Y * F (Matrix.of.symm (upper_triangular_basis_matrix p)) := by
  conv_lhs => rw [← sum_upper_entries_smul_basis hY]
  have : Matrix.of.symm (∑ p, upper_entry p Y • upper_triangular_basis_matrix p) =
      ∑ p, upper_entry p Y • Matrix.of.symm (upper_triangular_basis_matrix p) := by
    ext i j; simp [Matrix.sum_apply, Finset.sum_apply]
  rw [this, map_sum]
  simp [map_smul]

theorem differential_polynomial_identity : polynomial_evaluation_condition_49 := by
  intro h_lt_1099 h_loc_1609 h_loc_4808 h_loc_11407 g M hM2 first_period_eq
  obtain ⟨L, hL, h_arg_11227⟩ := h_lt_1099 g M hM2 first_period_eq
  refine ⟨L, hL, fun C hC intermediate_field_matrix_2 τ hτ => ?_⟩
  obtain ⟨hunit, h_loc_7532, κ, hκ, hθ⟩ := h_arg_11227 C hC intermediate_field_matrix_2 τ hτ
  refine ⟨hunit, h_loc_7532, κ, hκ, hθ, fun f => ?_⟩
  have hCs : (C.map (Int.cast : ℤ → ℂ)).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.transpose_map, hC.eq]
  generalize h_loc_4856 : C.map (Int.cast : ℤ → ℂ) = has_scaled_derivative_denominators at hCs hunit h_loc_7532 hκ hθ ⊢
  have h_ne_zero_323 : (has_scaled_derivative_denominators * τ + 1).det ≠ 0 := hunit.ne_zero
  have h_loc_8506 : κ ≠ 0 := by
    rintro rfl; apply h_ne_zero_323; rw [← hκ]; ring
  obtain ⟨c₀, hc₀⟩ := h_loc_11407 g M hM2 first_period_eq τ hτ
  have h_loc_23239 := mem_period_set_of_siegel hτ
  have h_loc_10266 := mem_period_set_of_siegel h_loc_7532
  have h_loc_10413 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  let P : Matrix (Fin g) (Fin g) ℂ := ((has_scaled_derivative_denominators * τ + 1)⁻¹)ᵀ
  let h_loc_7929 := fun c => fderiv ℂ (rank_coordinate_evaluation M c) (Matrix.of.symm (τ * (has_scaled_derivative_denominators * τ + 1)⁻¹))
  let h_loc_6255 := fun c => fderiv ℂ (rank_coordinate_evaluation M c) (Matrix.of.symm τ)
  have key : ∀ q : upper_triangular_indices g, ∃ k : ℂ, ∀ c : Der_100 g M,
      h_loc_7929 c (Matrix.of.symm (P * upper_triangular_basis_matrix q * Pᵀ)) =
        k * theta_value_at_level M τ c + κ * h_loc_6255 c (Matrix.of.symm (upper_triangular_basis_matrix q)) := by
    intro q
    have hψ : ∀ c : Der_100 g M, HasDerivAt (fun t : ℂ => theta_value_at_level M
        ((τ + t • upper_triangular_basis_matrix q) * (has_scaled_derivative_denominators * (τ + t • upper_triangular_basis_matrix q) + 1)⁻¹) c)
        (h_loc_7929 c (Matrix.of.symm (P * upper_triangular_basis_matrix q * Pᵀ))) 0 := by
      intro c
      have h := has_deriv_at_fractional_transform (E := upper_triangular_basis_matrix q) hτ.1 hCs rfl h_ne_zero_323
      have hP : P * upper_triangular_basis_matrix q * Pᵀ =
          ((has_scaled_derivative_denominators * τ + 1)⁻¹)ᵀ * upper_triangular_basis_matrix q * (has_scaled_derivative_denominators * τ + 1)⁻¹ := by
        simp only [P, Matrix.transpose_transpose]
      rw [hP]
      exact (differentiable_at_theta_matrix h_loc_1609 h_loc_4808 c h_loc_10266).hasFDerivAt.comp_hasDerivAt_of_eq 0
        h (by rw [zero_smul, add_zero]; rfl)
    have hl : ∀ c : Der_100 g M, HasDerivAt
        (fun t : ℂ => theta_value_at_level M (τ + t • upper_triangular_basis_matrix q) c)
        (h_loc_6255 c (Matrix.of.symm (upper_triangular_basis_matrix q))) 0 :=
      fun c => has_deriv_at_theta_line h_loc_1609 h_loc_4808 c h_loc_23239 _
    have hden : theta_value_at_level M (τ + (0 : ℂ) • upper_triangular_basis_matrix q) c₀ ≠ 0 := by simpa using hc₀
    have hr := (hψ c₀).div (hl c₀) hden
    refine ⟨(h_loc_7929 c₀ (Matrix.of.symm (P * upper_triangular_basis_matrix q * Pᵀ)) *
        theta_value_at_level M τ c₀ - theta_value_at_level M (τ * (has_scaled_derivative_denominators * τ + 1)⁻¹) c₀ *
        h_loc_6255 c₀ (Matrix.of.symm (upper_triangular_basis_matrix q))) / theta_value_at_level M τ c₀ ^ 2, fun c => ?_⟩
    have exi_115 : (fun t : ℂ => theta_value_at_level M
        ((τ + t • upper_triangular_basis_matrix q) * (has_scaled_derivative_denominators * (τ + t • upper_triangular_basis_matrix q) + 1)⁻¹) c) =ᶠ[𝓝 0]
        fun t => theta_value_at_level M
          ((τ + t • upper_triangular_basis_matrix q) * (has_scaled_derivative_denominators * (τ + t • upper_triangular_basis_matrix q) + 1)⁻¹) c₀ /
          theta_value_at_level M (τ + t • upper_triangular_basis_matrix q) c₀ *
          theta_value_at_level M (τ + t • upper_triangular_basis_matrix q) c := by
      filter_upwards [eventually_siegel_add_smul hτ (upper_triangular_basis_matrix_symmetric q),
        (hl c₀).continuousAt.eventually_ne hden] with t hS eva_108
      obtain ⟨-, -, h_arg_3078, -, h_loc_9489⟩ := h_arg_11227 C hC intermediate_field_matrix_2 _ hS
      rw [h_loc_4856] at h_loc_9489
      rw [h_loc_9489 c, h_loc_9489 c₀]
      field_simp
    have h2 := (hψ c).unique ((hr.mul (hl c)).congr_of_eventuallyEq exi_115)
    rw [h2]
    simp only [Pi.div_apply, zero_smul, add_zero]
    rw [hθ c₀, mul_div_assoc, div_self hc₀, mul_one]
  choose k hk using key
  have height_bihomogeneous_le : ∀ (c : Der_100 g M) (q : upper_triangular_indices g),
      ∑ p, period_upper_entry M (τ * (has_scaled_derivative_denominators * τ + 1)⁻¹) c p * symmetric_square_matrix_2 P p q =
        theta_value_at_level M τ c * (k q / (2 * Real.pi * I)) + period_upper_entry M τ c q * κ := by
    intro c q
    have e1 := linear_map_eq_sum_upper_entries (h_loc_7929 c) (symm_mul_transpose P (upper_triangular_basis_matrix_symmetric q))
    have h := hk q c
    rw [e1] at h
    simp only [triangular_matrix_differential_identity h_loc_1609 h_loc_4808 c h_loc_10266, triangular_matrix_differential_identity h_loc_1609 h_loc_4808 c h_loc_23239,
      symmetric_square_matrix_2, Matrix.of_apply]
    have hs : ∑ p, fderiv ℂ (rank_coordinate_evaluation M c) (Matrix.of.symm (τ * (has_scaled_derivative_denominators * τ + 1)⁻¹))
        (Matrix.of.symm (upper_triangular_basis_matrix p)) / (2 * Real.pi * I) *
          upper_entry p (P * upper_triangular_basis_matrix q * Pᵀ) =
        (∑ p, upper_entry p (P * upper_triangular_basis_matrix q * Pᵀ) *
          h_loc_7929 c (Matrix.of.symm (upper_triangular_basis_matrix p))) / (2 * Real.pi * I) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ => by simp only [h_loc_7929]; ring
    rw [hs, h]
    simp only [h_loc_6255]
    ring
  let J : Matrix (Fin g) (Fin g) ℂ → Matrix (Option (upper_triangular_indices g)) (Option (upper_triangular_indices g)) ℂ :=
    fun σ => Matrix.of fun s t => t.elim (theta_value_at_level M σ (f s)) fun p =>
      period_upper_entry M σ (f s) p
  have blo_104 : J (τ * (has_scaled_derivative_denominators * τ + 1)⁻¹) * upper_bordered_matrix_1 1 (fun _ => 0) (symmetric_square_matrix_2 P) =
      J τ * upper_bordered_matrix_1 κ (fun q => k q / (2 * Real.pi * I)) (diagonal fun _ => κ) := by
    ext s (_ | q)
    · simp [J, upper_bordered_matrix_1, Matrix.mul_apply, Fintype.sum_option, hθ, mul_comm]
    · simp only [J, upper_bordered_matrix_1, Matrix.mul_apply, Fintype.sum_option, Matrix.of_apply,
        Option.elim_none, Option.elim_some, mul_zero, zero_add, Matrix.diagonal_apply]
      rw [height_bihomogeneous_le (f s) q]
      simp
  have dif_105 := congr_arg Matrix.det blo_104
  rw [det_mul, det_mul, det_block_triangular_1, det_block_triangular_1, det_symmetric_square_2, det_diagonal,
    Finset.prod_const, Finset.card_univ, card_upper_triangular_indices_3] at dif_105
  have hP : P.det = (has_scaled_derivative_denominators * τ + 1).det⁻¹ := by
    simp only [P, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [hP, ← hκ, one_mul] at dif_105
  have hW : derivation_divergence M (τ * (has_scaled_derivative_denominators * τ + 1)⁻¹) f =
      derivation_divergence M τ f * (κ * κ ^ (g * (g + 1) / 2)) * (κ ^ 2) ^ (g + 1) := by
    have : derivation_divergence M (τ * (has_scaled_derivative_denominators * τ + 1)⁻¹) f = (J (τ * (has_scaled_derivative_denominators * τ + 1)⁻¹)).det := rfl
    rw [this, show derivation_divergence M τ f = (J τ).det from rfl]
    rw [← dif_105, mul_assoc, ← mul_pow, inv_mul_cancel₀ (pow_ne_zero 2 h_loc_8506), one_pow, mul_one]
  rw [hW, matrix_size_bound_3]
  ring

end w_arith.AbelianHeights_1
