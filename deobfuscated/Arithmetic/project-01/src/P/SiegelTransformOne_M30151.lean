module
public import P.PeriodFrameValue_M35908

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private lemma theta_lattice_translation {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (w : Fin g → ℂ) (m q : Fin g → ℤ) (c : Der_100 g M) :
    the_102 M τ (w + τ *ᵥ complex_of_integer_vector ((M : ℤ) • m) + complex_of_integer_vector ((M : ℤ) • q)) c =
      exp (-(Real.pi * I * (complex_of_integer_vector ((M : ℤ) • m) ⬝ᵥ τ *ᵥ complex_of_integer_vector ((M : ℤ) • m))) -
        2 * Real.pi * I * (complex_of_integer_vector ((M : ℤ) • m) ⬝ᵥ w)) * the_102 M τ w c := by
  have first_period_eq : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set m' : Fin g → ℂ := complex_of_integer_vector ((M : ℤ) • m) with hm'
  set q' : Fin g → ℂ := complex_of_integer_vector ((M : ℤ) • q) with hq'
  have key : ∀ u : Fin g → ℂ, (u + m') ⬝ᵥ τ *ᵥ (u + m') =
      u ⬝ᵥ τ *ᵥ u + 2 * (u ⬝ᵥ τ *ᵥ m') + m' ⬝ᵥ τ *ᵥ m' := by
    intro u
    have hs : m' ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ m' := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hτ.eq]
    simp only [mulVec_add, dotProduct_add, add_dotProduct, hs]
    ring
  unfold the_102
  conv_rhs => rw [← (Equiv.addRight ((M : ℤ) • m)).tsum_eq, ← tsum_mul_left]
  congr 1
  funext n
  simp only [Equiv.coe_addRight]
  set bM : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M with h_le_6898
  set u : Fin g → ℂ := fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M with hu
  have wed_100 : (fun j => (((n + (M : ℤ) • m) j : ℤ) : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = u + m' := by
    funext j
    simp [hu, hm', complex_of_integer_vector]
    ring
  have hz : (fun j => (w + τ *ᵥ m' + q') j + ((c.2 j : ℕ) : ℂ) / M) =
      (w + bM) + τ *ᵥ m' + q' := by
    funext j
    simp [h_le_6898]
    ring
  have hw : (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) = w + bM := by
    funext j
    simp [h_le_6898]
  simp only [wed_100, hz, hw]
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, (n j * ((M : ℤ) * q j) + ((c.1 j : ℕ) : ℤ) * q j - m j * ((c.2 j : ℕ) : ℤ)), ?_⟩
  have hN : u ⬝ᵥ q' - m' ⬝ᵥ bM = ((∑ j, (n j * ((M : ℤ) * q j) + ((c.1 j : ℕ) : ℤ) * q j -
      m j * ((c.2 j : ℕ) : ℤ)) : ℤ) : ℂ) := by
    simp only [dotProduct, hu, hq', hm', h_le_6898, complex_of_integer_vector, ← Finset.sum_sub_distrib, Pi.smul_apply,
      smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [key]
  simp only [dotProduct_add, add_dotProduct]
  linear_combination (2 * Real.pi * I) * hN

private def upper_triangular_entry_2 (D : Matrix (Fin g) (Fin g) ℂ) : upper_triangular_indices g → ℂ :=
  fun p => if p.1.1 = p.1.2 then D p.1.1 p.1.1 / 2 else D p.1.1 p.1.2

private lemma continuous_upper_triangular_entry : Continuous (upper_triangular_entry_2 (g := g)) := by
  refine continuous_pi fun p => ?_
  by_cases h : p.1.1 = p.1.2
  · simp only [upper_triangular_entry_2, h, ite_true]
    fun_prop
  · simp only [upper_triangular_entry_2, h, ite_false]
    fun_prop

private lemma sum_upper_triangular_basis_eq {D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) :
    ∑ p, upper_triangular_entry_2 D p • upper_triangular_basis_matrix p = D := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, upper_triangular_basis_matrix, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Fintype.sum_eq_single ⟨(i, j), hij.le⟩]
    · simp [upper_triangular_entry_2, hij.ne]
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun h => hp (Subtype.ext (Prod.ext h.1 h.2))
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun h => by
        have := p.2; rw [h.1, h.2] at this; exact absurd hij (not_lt.mpr this)
      simp [h1, h2]
  · rw [Fintype.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [upper_triangular_entry_2]; ring
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = i) := fun h => hp (Subtype.ext (Prod.ext h.1 h.2))
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = i) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2]
  · rw [Fintype.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [upper_triangular_entry_2, hij.ne, hD.apply]
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun h => by
        have := p.2; rw [h.1, h.2] at this; exact absurd hij (not_lt.mpr this)
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun h => hp (Subtype.ext (Prod.ext h.2 h.1))
      simp [h1, h2]

private lemma theta_limit_symmetric_matrices (hS : mv_polynomial_elimination_hypothesis) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) {w : Fin g → ℂ} (c : Der_100 g M)
    {h_loc_16948 : ℕ → Matrix (Fin g) (Fin g) ℂ} {ws : ℕ → Fin g → ℂ} (hsym : ∀ k, (h_loc_16948 k).IsSymm)
    (h_mem_2368 : Tendsto h_loc_16948 atTop (𝓝 τ)) (hws : Tendsto ws atTop (𝓝 w)) :
    Tendsto (fun k => the_102 M (h_loc_16948 k) (ws k) c) atTop (𝓝 (the_102 M τ w c)) := by
  obtain ⟨ε, hε, -, hcd⟩ := hS g M τ hτ
  have hcont : ContinuousAt (fun p : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) =>
      the_102 M (upper_triangular_deformation τ p.1) p.2 c) (0, w) :=
    (hcd c).continuousOn.continuousAt
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨by simpa using hε, trivial⟩)
  have h1 : Tendsto (fun k => upper_triangular_entry_2 (h_loc_16948 k - τ)) atTop (𝓝 0) := by
    have := ((continuous_upper_triangular_entry.comp
      (continuous_id.sub (continuous_const (y := τ)))).tendsto τ).comp h_mem_2368
    have h0 : upper_triangular_entry_2 (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
      ext p; simp [upper_triangular_entry_2]
    simpa [Function.comp_def, h0] using this
  have := hcont.tendsto.comp (h1.prodMk_nhds hws)
  have h_loc_84 : ∀ k, upper_triangular_deformation τ (upper_triangular_entry_2 (h_loc_16948 k - τ)) = h_loc_16948 k := fun k => by
    rw [upper_triangular_deformation, sum_upper_triangular_basis_eq ((hsym k).sub hτ.1)]; abel
  have h0 : upper_triangular_deformation τ 0 = τ := by simp [upper_triangular_deformation]
  convert this using 2 with k
  · simp only [Function.comp_apply, h_loc_84]
  · simp only [h0]


private lemma siegel_of_period_matrix_bound {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hs : τ.IsSymm) (hr : period_matrix_bound_2 c τ) : Siegel_1 τ := by
  refine ⟨hs, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hs.apply i j]
  · intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have h1 := hr.2.2.1 x
    have hpos : 0 < ∑ k, (τ k k).im * x k ^ 2 := by
      apply Finset.sum_pos' (fun k _ => mul_nonneg (hc.le.trans (hr.1 k)) (sq_nonneg _))
      exact ⟨i, Finset.mem_univ _, mul_pos (hc.trans_le (hr.1 i))
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))⟩
    simpa using (mul_pos hc hpos).trans_le h1

private lemma compact_bounded_period_matrices {c : ℝ} (hc : 0 < c) (R : ℝ) :
    IsCompact {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ period_matrix_bound_2 c τ ∧ ∑ i, (τ i i).im ≤ R} := by
  apply IsCompact.of_isClosed_subset (isCompact_univ_pi fun i =>
    isCompact_univ_pi fun j => isCompact_closedBall (0 : ℂ) (1 / 2 + R / c))
  · have h_loc_10644 : IsClosed {τ : Matrix (Fin g) (Fin g) ℂ | period_matrix_bound_2 c τ} := by
      simp only [period_matrix_bound_2, Set.ofPred_and, Set.ofPred_forall]
      refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
      · exact isClosed_iInter fun i => isClosed_le continuous_const
          (Complex.continuous_im.comp (continuous_id.matrix_elem i i))
      · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
          (continuous_const.mul (Complex.continuous_im.comp
            (continuous_id.matrix_elem i j)).abs)
          ((Complex.continuous_im.comp (continuous_id.matrix_elem i i)).min
            (Complex.continuous_im.comp (continuous_id.matrix_elem j j)))
      · refine isClosed_iInter fun m => isClosed_le ?_ ?_
        · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
            (Complex.continuous_im.comp (continuous_id.matrix_elem i i)).mul continuous_const)
        · simp only [dotProduct, mulVec, Matrix.map_apply]
          exact continuous_finsetSum _ fun i _ => continuous_const.mul
            (continuous_finsetSum _ fun j _ =>
              (Complex.continuous_im.comp (continuous_id.matrix_elem i j)).mul continuous_const)
      · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
          (Complex.continuous_re.comp (continuous_id.matrix_elem i j)).abs continuous_const
    simp only [Set.ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter h_loc_10644 ?_)
    · exact isClosed_eq continuous_id.matrix_transpose continuous_id
    · exact isClosed_le (continuous_finsetSum _ fun i _ =>
        Complex.continuous_im.comp (continuous_id.matrix_elem i i)) continuous_const
  · rintro τ ⟨hs, hr, trace_bound_of_entry_bounds⟩
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
    intro i j
    have hii : (τ i i).im ≤ R :=
      (Finset.single_le_sum (fun k _ => hc.le.trans (hr.1 k)) (Finset.mem_univ i)).trans trace_bound_of_entry_bounds
    have hij : |(τ i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc]
      nlinarith [hr.2.1 i j, min_le_left (τ i i).im (τ j j).im]
    calc ‖τ i j‖ ≤ |(τ i j).re| + |(τ i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 / 2 + R / c := by linarith [hr.2.2.2 i j]


private lemma scaled_period_vector_norm_bound {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) (w : Fin g → ℂ) :
    ∃ m q : Fin g → ℤ, ‖w - τ *ᵥ complex_of_integer_vector ((M : ℤ) • m) - complex_of_integer_vector ((M : ℤ) • q)‖ ≤
      M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by
  classical
  set Y : Matrix (Fin g) (Fin g) ℝ := τ.map Complex.im with hY
  have dif_105 : IsUnit Y.det := (hτ.2.det_pos).ne'.isUnit
  set a : Fin g → ℝ := Y⁻¹ *ᵥ (fun j => (w j).im) with ha
  have h_loc_20638 : Y *ᵥ a = fun j => (w j).im := by
    rw [ha, mulVec_mulVec, mul_nonsing_inv _ dif_105, one_mulVec]
  set b : Fin g → ℝ := fun i => (w i - ∑ j, τ i j * (a j : ℂ)).re with hb
  have h_loc_22675 : ∀ i, w i - ∑ j, τ i j * (a j : ℂ) = (b i : ℂ) := by
    intro i
    apply Complex.ext
    · simp [hb]
    · have h := congrFun h_loc_20638 i
      simp only [mulVec, dotProduct, hY, map_apply] at h
      simp [Complex.im_sum, Complex.mul_im, h]
  have h_lt_1269 : (0 : ℝ) < M := by exact_mod_cast hM
  have hfl : ∀ x : ℝ, 0 ≤ x - M * ⌊x / M⌋ ∧ x - M * ⌊x / M⌋ ≤ M := by
    intro x
    have h1 := Int.floor_le (x / M)
    have h2 := Int.lt_floor_add_one (x / M)
    rw [le_div_iff₀ h_lt_1269] at h1
    rw [div_lt_iff₀ h_lt_1269] at h2
    constructor <;> nlinarith
  refine ⟨fun j => ⌊a j / M⌋, fun j => ⌊b j / M⌋, ?_⟩
  have key : ∀ i, (w - τ *ᵥ complex_of_integer_vector ((M : ℤ) • fun j => ⌊a j / M⌋) -
      complex_of_integer_vector ((M : ℤ) • fun j => ⌊b j / M⌋)) i =
      ∑ j, τ i j * ((a j - M * ⌊a j / M⌋ : ℝ) : ℂ) + ((b i - M * ⌊b i / M⌋ : ℝ) : ℂ) := by
    intro i
    have h := h_loc_22675 i
    simp only [Pi.sub_apply, mulVec, dotProduct, complex_of_integer_vector, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [← h]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hnn : (0 : ℝ) ≤ M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by positivity
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro i
  rw [key i]
  calc ‖∑ j, τ i j * ((a j - M * ⌊a j / M⌋ : ℝ) : ℂ) + ((b i - M * ⌊b i / M⌋ : ℝ) : ℂ)‖
      ≤ ∑ j, ‖τ i j‖ * M + M := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)) ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hfl (a j)], (hfl (a j)).2⟩)
            (norm_nonneg _)
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.2 ⟨by linarith [hfl (b i)], (hfl (b i)).2⟩
    _ ≤ M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by
        rw [← Finset.sum_mul]
        have : ∑ j, ‖τ i j‖ ≤ ∑ i, ∑ j, ‖τ i j‖ :=
          Finset.single_le_sum (f := fun i => ∑ j, ‖τ i j‖)
            (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)
        nlinarith


private lemma exists_smul_of_tendsto_smul {ι : Type*} {a : ℕ → ℂ} {v : ℕ → ι → ℂ}
    {v₀ x : ι → ℂ} (wed_100 : Tendsto v atTop (𝓝 v₀)) (hx : Tendsto (fun k => a k • v k) atTop (𝓝 x))
    (eva_108 : v₀ ≠ 0) : ∃ b : ℂ, x = b • v₀ := by
  obtain ⟨i, hi⟩ : ∃ i, v₀ i ≠ 0 := by
    by_contra h
    push Not at h
    exact eva_108 (funext h)
  have h_loc_18471 : Tendsto (fun k => v k i) atTop (𝓝 (v₀ i)) := (tendsto_pi_nhds.mp wed_100) i
  have hxi : Tendsto (fun k => a k * v k i) atTop (𝓝 (x i)) := (tendsto_pi_nhds.mp hx) i
  have ha : Tendsto a atTop (𝓝 (x i / v₀ i)) := by
    refine (hxi.div h_loc_18471 hi).congr' ?_
    filter_upwards [h_loc_18471.eventually_ne hi] with k hk
    simp only [Pi.div_apply]
    field_simp
  exact ⟨x i / v₀ i, tendsto_nhds_unique hx (ha.smul wed_100)⟩

private lemma siegel_transform_one (τ : Matrix (Fin g) (Fin g) ℂ) :
    siegel_transform (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have h_loc_8636 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have h_loc_20796 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j; simp [Matrix.toBlocks₁₂]
  have frame_difference_ne_zero : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j; simp [Matrix.toBlocks₂₁]
  have h_loc_20452 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  simp only [siegel_transform, siegel_matrix_transform, period_matrix_action, h_loc_8636, h_loc_20796, frame_difference_ne_zero, h_loc_20452]
  simp

private lemma exists_siegel_transform_preimage (h_arg_4449 : siegel_transform_action_laws)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    ∃ τ₀, Siegel_1 τ₀ ∧ siegel_transform γ τ₀ = τ := by
  have hinv : γ⁻¹ ∈ symplecticGroup (Fin g) ℤ := by
    have h := (⟨γ, hγ⟩⁻¹ : symplecticGroup (Fin g) ℤ).2
    rwa [SymplecticGroup.coe_inv'] at h
  refine ⟨siegel_transform γ⁻¹ τ, (h_arg_4449 g _ hinv τ hτ).2.1, ?_⟩
  rw [← (h_arg_4449 g _ hinv τ hτ).2.2 γ hγ, Matrix.mul_nonsing_inv _ (SymplecticGroup.symplectic_det hγ),
    siegel_transform_one]

private lemma exists_theta_value_level_lift {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (h : Der_100 g 2) :
    ∃ c : Der_100 g M, the_102 M τ w c = the_102 2 τ w h := by
  obtain ⟨k, rfl⟩ := h2
  have hk : 0 < k := by omega
  have hlt : ∀ a : Fin 2, k * (a : ℕ) < 2 * k := fun a => by
    have := a.isLt
    interval_cases (a : ℕ) <;> omega
  have key : ∀ a : ℕ, ((k * a : ℕ) : ℂ) / ((2 * k : ℕ) : ℂ) = (a : ℂ) / ((2 : ℕ) : ℂ) := by
    intro a
    have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast
    field_simp
  refine ⟨(fun j => ⟨k * h.1 j, hlt _⟩, fun j => ⟨k * h.2 j, hlt _⟩), ?_⟩
  simp only [the_102, key]

private lemma exists_constant_subsequence {M : ℕ} (hM : 0 < M)
    (π : ℕ → Der_100 g M ≃ Der_100 g M) (ζ : ℕ → Der_100 g M → ℂ)
    (hζ : ∀ k c, ζ k c ^ (8 * M ^ 2) = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ π₀ h_loc_4676, ∀ k, π (φ k) = π₀ ∧ ζ (φ k) = h_loc_4676 := by
  let S : Set ((Der_100 g M ≃ Der_100 g M) × (Der_100 g M → ℂ)) :=
    Set.univ ×ˢ Set.pi Set.univ (fun _ => {z : ℂ | z ^ (8 * M ^ 2) = 1})
  have hroots : {z : ℂ | z ^ (8 * M ^ 2) = 1}.Finite := by
    refine (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => ?_
    simpa [Polynomial.mem_nthRoots (by positivity : 0 < 8 * M ^ 2)] using hz
  have hfin : S.Finite := Set.finite_univ.prod (Set.Finite.pi fun _ => hroots)
  have := hfin.to_subtype
  let f : ℕ → S := fun k => ⟨(π k, ζ k), ⟨trivial, fun c _ => hζ k c⟩⟩
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  replace hy := Set.infinite_coe_iff.mp hy
  refine ⟨Nat.nth (fun k => f k ∈ ({y} : Set S)), Nat.nth_strictMono hy, y.1.1, y.1.2,
    fun k => ?_⟩
  have h := congrArg Subtype.val (Set.mem_singleton_iff.mp (Nat.nth_mem_of_infinite hy k))
  exact Prod.ext_iff.mp h

private lemma global_period_bound_of_local (h_arg_4449 : siegel_transform_action_laws)
    (h_loc_22687 : mv_polynomial_elimination_hypothesis) (h_loc_4524 : exists_nonzero_level_two_theta_value) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {C δ : ℝ} (hδ : 0 < δ)
    (hB : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → period_matrix_bound_2 c₀ τ →
      (∃ c' : Der_100 g M, δ ≤ ‖theta_value_at_level M τ c'‖) ∧
      (∀ c' : Der_100 g M, ‖theta_value_at_level M τ c'‖ ≤ C) ∧
      ∀ T : Finset (Der_100 g M), admissible_rank_indices M T →
        ‖eval (period_coordinate_value M τ) (rank_condition_polynomial_1 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    (π₀ : Der_100 g M ≃ Der_100 g M) (h_loc_4676 : Der_100 g M → ℂ)
    (h_loc_21639 : ∀ c, h_loc_4676 c ^ (8 * M ^ 2) = 1)
    (h_loc_16457 : ∀ T : Finset (Der_100 g M), admissible_rank_indices M T →
      admissible_rank_indices M (T.map π₀.toEmbedding))
    (γ : ℕ → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hγ : ∀ k, γ k ∈ symplecticGroup (Fin g) ℤ)
    (complex_function_pairing : ∀ k, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ∃ (s : ℂ) (A N : Matrix (Fin g) (Fin g) ℂ), s ≠ 0 ∧ IsUnit A.det ∧
        ∀ (z : Fin g → ℂ) (c : Der_100 g M),
          the_102 M (siegel_transform (γ k) τ) (A *ᵥ z) (π₀ c) =
            s * h_loc_4676 c * exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * the_102 M τ z c)
    (τ : ℕ → Matrix (Fin g) (Fin g) ℂ) (hτ : ∀ k, Siegel_1 (τ k))
    (h_loc_16019 : ∀ k, period_matrix_bound_2 c₀ (siegel_transform (γ k) (τ k)))
    (z : ℕ → Fin g → ℂ) (s r : ℕ → ℂ) {x : Der_100 g M ⊕ Der_100 g M → ℂ}
    (h_loc_24253 : Tendsto (fun k => Sum.elim (s k • period_coordinate_value M (τ k))
      (r k • fun c => the_102 M (τ k) (z k) c)) atTop (𝓝 x))
    {T : Finset (Der_100 g M)} (hT : admissible_rank_indices M T)
    (h_loc_8028 : eval (fun c => x (Sum.inl c)) (rank_condition_polynomial_1 T) ≠ 0) :
    x ∈ paired_coordinate_locus g M := by
  set U := fun k => Sum.elim (s k • period_coordinate_value M (τ k))
    (r k • fun c => the_102 M (τ k) (z k) c) with hU
  choose σ A N hσ hA hN using fun k => complex_function_pairing k (τ k) (hτ k)
  set τ' := fun k => siegel_transform (γ k) (τ k) with h_arg_1740
  have hτ' : ∀ k, Siegel_1 (τ' k) := fun k => (h_arg_4449 g _ (hγ k) _ (hτ k)).2.1
  have h_ne_zero_1182 : ∀ c, h_loc_4676 c ≠ 0 := fun c h => by
    have := h_loc_21639 c
    rw [h, zero_pow (by positivity)] at this
    exact zero_ne_one this
  have h_loc_12521 : ∀ c, ‖h_loc_4676 c‖ = 1 := fun c => norm_eq_one_of_pow_eq_one (h_loc_21639 c) (by positivity)
  set lam : ℕ → ℂ := fun k => s k * (σ k)⁻¹ with homogeneous_pred
  set v : ℕ → Der_100 g M → ℂ :=
    fun k c => (h_loc_4676 c)⁻¹ * the_102 M (τ' k) 0 (π₀ c) with wed_100
  have h_loc_15793 : ∀ k c, U k (Sum.inl c) = lam k * v k c := by
    intro k c
    have h := hN k 0 c
    simp only [mulVec_zero, dotProduct_zero, mul_zero, Complex.exp_zero, mul_one] at h
    simp only [hU, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, period_coordinate_value, theta_value_at_level, homogeneous_pred, wed_100,
      h_arg_1740, h]
    field_simp [hσ k, h_ne_zero_1182 c]
  choose m q parabolic_lie_automorphism_iff_real using fun k => scaled_period_vector_norm_bound hM (hτ' k) (A k *ᵥ z k)
  set w : ℕ → Fin g → ℂ := fun k => A k *ᵥ z k - τ' k *ᵥ complex_of_integer_vector ((M : ℤ) • m k) -
    complex_of_integer_vector ((M : ℤ) • q k) with hw
  set mu : ℕ → ℂ := fun k => r k * (σ k * exp (Real.pi * I * (z k ⬝ᵥ N k *ᵥ z k)))⁻¹ *
    exp (-(Real.pi * I * (complex_of_integer_vector ((M : ℤ) • m k) ⬝ᵥ τ' k *ᵥ complex_of_integer_vector ((M : ℤ) • m k))) -
      2 * Real.pi * I * (complex_of_integer_vector ((M : ℤ) • m k) ⬝ᵥ w k)) with h_loc_24055
  set v2 : ℕ → Der_100 g M → ℂ :=
    fun k c => (h_loc_4676 c)⁻¹ * the_102 M (τ' k) (w k) (π₀ c) with polynomial_span_condition_holds
  have h_loc_13279 : ∀ k c, U k (Sum.inr c) = mu k * v2 k c := by
    intro k c
    have h1 := hN k (z k) c
    have h2 := theta_lattice_translation hM (hτ' k).1 (w k) (m k) (q k) (π₀ c)
    have hsum : w k + τ' k *ᵥ complex_of_integer_vector ((M : ℤ) • m k) + complex_of_integer_vector ((M : ℤ) • q k) =
        A k *ᵥ z k := by
      simp only [hw]
      abel
    rw [hsum] at h2
    simp only [h_arg_1740] at h2
    rw [h2] at h1
    simp only [hU, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, h_loc_24055, polynomial_span_condition_holds]
    have he : exp (Real.pi * I * (z k ⬝ᵥ N k *ᵥ z k)) ≠ 0 := Complex.exp_ne_zero _
    have hθ : the_102 M (τ k) (z k) c = (σ k * h_loc_4676 c * exp (Real.pi * I *
        (z k ⬝ᵥ N k *ᵥ z k)))⁻¹ * (exp (-(Real.pi * I * (complex_of_integer_vector ((M : ℤ) • m k) ⬝ᵥ
        τ' k *ᵥ complex_of_integer_vector ((M : ℤ) • m k))) - 2 * Real.pi * I * (complex_of_integer_vector ((M : ℤ) • m k) ⬝ᵥ
        w k)) * the_102 M (τ' k) (w k) (π₀ c)) := by
      rw [h1]
      field_simp [hσ k, h_ne_zero_1182 c, he]
    rw [hθ]
    field_simp [hσ k, h_ne_zero_1182 c, he]
  obtain ⟨rational_matrix_prime_condition, h_ne_zero_1238⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto U h_loc_24253)
  have h_le_7868 : ∀ k, ‖lam k‖ ≤ rational_matrix_prime_condition / δ := by
    intro k
    obtain ⟨c', hc'⟩ := (hB (τ' k) (hτ' k) (h_loc_16019 k)).1
    have h1 : ‖U k (Sum.inl (π₀.symm c'))‖ ≤ rational_matrix_prime_condition :=
      (norm_le_pi_norm (U k) _).trans (h_ne_zero_1238 _ ⟨k, rfl⟩)
    rw [h_loc_15793, wed_100] at h1
    simp only [Equiv.apply_symm_apply, norm_mul, norm_inv, h_loc_12521, inv_one, one_mul] at h1
    rw [le_div_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_left hc' (norm_nonneg _)).trans h1
  have h_loc_15538 : ∀ k, eval (fun c => U k (Sum.inl c)) (rank_condition_polynomial_1 T) =
      ∏ c ∈ T, U k (Sum.inl c) := fun k => by simp [rank_condition_polynomial_1, map_prod]
  have h_loc_14395 : ∀ k, ‖eval (fun c => U k (Sum.inl c)) (rank_condition_polynomial_1 T)‖ ≤
      (rational_matrix_prime_condition / δ) ^ T.card * (C * Real.exp (-(δ * ∑ i, (τ' k i i).im))) := by
    intro k
    have hT' := (hB (τ' k) (hτ' k) (h_loc_16019 k)).2.2 _ (h_loc_16457 T hT)
    have he : eval (period_coordinate_value M (τ' k)) (rank_condition_polynomial_1 (T.map π₀.toEmbedding)) =
        ∏ c ∈ T, the_102 M (τ' k) 0 (π₀ c) := by
      simp [rank_condition_polynomial_1, map_prod, period_coordinate_value, theta_value_at_level, Finset.prod_map]
    rw [he] at hT'
    rw [h_loc_15538, norm_prod]
    simp only [h_loc_15793, wed_100, norm_mul, norm_inv, h_loc_12521, inv_one, one_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← norm_prod]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h_le_7868 k) _) hT' (norm_nonneg _)
      (pow_nonneg ((norm_nonneg _).trans (h_le_7868 0)) _)
  have h_loc_315 : Tendsto (fun k => eval (fun c => U k (Sum.inl c)) (rank_condition_polynomial_1 T)) atTop
      (𝓝 (eval (fun c => x (Sum.inl c)) (rank_condition_polynomial_1 T))) := by
    have h_loc_18213 : ∀ c, Tendsto (fun k => U k (Sum.inl c)) atTop (𝓝 (x (Sum.inl c))) :=
      fun c => (tendsto_pi_nhds.mp h_loc_24253) (Sum.inl c)
    simp only [h_loc_15538]
    rw [show eval (fun c => x (Sum.inl c)) (rank_condition_polynomial_1 T) = ∏ c ∈ T, x (Sum.inl c) by
      simp [rank_condition_polynomial_1, map_prod]]
    exact tendsto_finsetProd _ fun c _ => h_loc_18213 c
  set η := ‖eval (fun c => x (Sum.inl c)) (rank_condition_polynomial_1 T)‖ / 2 with hη
  have hlt_103 : 0 < η := by positivity
  have exi_115 : ∀ᶠ k in atTop, η < ‖eval (fun c => U k (Sum.inl c)) (rank_condition_polynomial_1 T)‖ :=
    h_loc_315.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr h_loc_8028)))
  set K := (rational_matrix_prime_condition / δ) ^ T.card * C with hK
  set R := (Real.log K - Real.log η) / δ with hR
  have trace_bound_of_entry_bounds : ∀ᶠ k in atTop, ∑ i, (τ' k i i).im ≤ R := by
    filter_upwards [exi_115] with k hk
    have h := hk.trans_le (h_loc_14395 k)
    rw [← mul_assoc, ← hK] at h
    have hK0 : 0 < K := by
      by_contra hK0
      push Not at hK0
      have : K * Real.exp (-(δ * ∑ i, (τ' k i i).im)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hK0 (Real.exp_pos _).le
      linarith
    have hl := Real.log_lt_log hlt_103 h
    rw [Real.log_mul hK0.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    rw [hR, le_div_iff₀ hδ]
    linarith
  have h_exists_106 : ∃ᶠ k in atTop, τ' k ∈ {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ period_matrix_bound_2 c₀ τ ∧ ∑ i, (τ i i).im ≤ R} :=
    (trace_bound_of_entry_bounds.mono fun k hk => ⟨(hτ' k).1, h_loc_16019 k, hk⟩).frequently
  have : FirstCountableTopology (Matrix (Fin g) (Fin g) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin g → Fin g → ℂ))
  obtain ⟨h_loc_16948, ⟨h_arg_11630, h_arg_8495, -⟩, φ₁, hφ₁, h_arg_6432⟩ :=
    (compact_bounded_period_matrices hc₀ R).tendsto_subseq' h_exists_106
  have h_mem_2368 : Siegel_1 h_loc_16948 := siegel_of_period_matrix_bound hc₀ h_arg_11630 h_arg_8495
  have hβ : Tendsto (fun k => (M : ℝ) * (∑ i, ∑ j, ‖τ' (φ₁ k) i j‖ + 1)) atTop
      (𝓝 ((M : ℝ) * (∑ i, ∑ j, ‖h_loc_16948 i j‖ + 1))) := by
    refine ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_).add
      tendsto_const_nhds).const_mul _
    exact ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp h_arg_6432) i)) j).norm
  obtain ⟨map_mem_valuation_subring_of_integrality, h_mem_1474⟩ := hβ.bddAbove_range
  have hwball : ∀ k, w (φ₁ k) ∈ Metric.closedBall (0 : Fin g → ℂ) map_mem_valuation_subring_of_integrality := fun k => by
    rw [mem_closedBall_zero_iff]
    exact (parabolic_lie_automorphism_iff_real (φ₁ k)).trans (h_mem_1474 ⟨k, rfl⟩)
  obtain ⟨ws, -, φ₂, hφ₂, h_arg_1848⟩ := (isCompact_closedBall (0 : Fin g → ℂ) map_mem_valuation_subring_of_integrality).tendsto_subseq hwball
  set ψ := φ₁ ∘ φ₂ with hψ
  have h_loc_24390 : StrictMono ψ := hφ₁.comp hφ₂
  have h_loc_16686 : Tendsto (fun k => τ' (ψ k)) atTop (𝓝 h_loc_16948) := h_arg_6432.comp hφ₂.tendsto_atTop
  have h_loc_18546 : Tendsto (fun k => w (ψ k)) atTop (𝓝 ws) := h_arg_1848
  have h_loc_3695 : Tendsto (fun k => U (ψ k)) atTop (𝓝 x) := h_loc_24253.comp h_loc_24390.tendsto_atTop
  have h_loc_7255 : Tendsto (fun k => v (ψ k)) atTop
      (𝓝 fun c => (h_loc_4676 c)⁻¹ * the_102 M h_loc_16948 0 (π₀ c)) :=
    tendsto_pi_nhds.mpr fun c => (theta_limit_symmetric_matrices h_loc_22687 h_mem_2368 (π₀ c) (fun k => (hτ' _).1)
      h_loc_16686 tendsto_const_nhds).const_mul _
  have height_cons_one_le_sum : (fun c => (h_loc_4676 c)⁻¹ * the_102 M h_loc_16948 0 (π₀ c)) ≠ 0 := by
    obtain ⟨c', hc'⟩ := (hB h_loc_16948 h_mem_2368 h_arg_8495).1
    intro h
    have h' := congrFun h (π₀.symm c')
    simp only [Equiv.apply_symm_apply, Pi.zero_apply, mul_eq_zero, inv_eq_zero, h_ne_zero_1182,
      false_or] at h'
    rw [theta_value_at_level, h', norm_zero] at hc'
    linarith
  have hx1 : Tendsto (fun k => lam (ψ k) • v (ψ k)) atTop (𝓝 fun c => x (Sum.inl c)) := by
    refine tendsto_pi_nhds.mpr fun c => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← h_loc_15793]
    exact (tendsto_pi_nhds.mp h_loc_3695) (Sum.inl c)
  obtain ⟨a, ha⟩ := exists_smul_of_tendsto_smul h_loc_7255 hx1 height_cons_one_le_sum
  have h_loc_18277 : Tendsto (fun k => v2 (ψ k)) atTop
      (𝓝 fun c => (h_loc_4676 c)⁻¹ * the_102 M h_loc_16948 ws (π₀ c)) :=
    tendsto_pi_nhds.mpr fun c => (theta_limit_symmetric_matrices h_loc_22687 h_mem_2368 (π₀ c) (fun k => (hτ' _).1)
      h_loc_16686 h_loc_18546).const_mul _
  have h_loc_17347 : (fun c => (h_loc_4676 c)⁻¹ * the_102 M h_loc_16948 ws (π₀ c)) ≠ 0 := by
    obtain ⟨e, he⟩ := h_loc_4524 g h_loc_16948 h_mem_2368 ws
    obtain ⟨c', hc'⟩ := exists_theta_value_level_lift hM h2 h_loc_16948 ws e
    intro h
    have h' := congrFun h (π₀.symm c')
    simp only [Equiv.apply_symm_apply, Pi.zero_apply, mul_eq_zero, inv_eq_zero, h_ne_zero_1182,
      false_or] at h'
    exact he (hc' ▸ h')
  have hx2 : Tendsto (fun k => mu (ψ k) • v2 (ψ k)) atTop (𝓝 fun c => x (Sum.inr c)) := by
    refine tendsto_pi_nhds.mpr fun c => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← h_loc_13279]
    exact (tendsto_pi_nhds.mp h_loc_3695) (Sum.inr c)
  obtain ⟨b, hb⟩ := exists_smul_of_tendsto_smul h_loc_18277 hx2 h_loc_17347
  obtain ⟨τ₀, h_loc_6163, h_arg_7574⟩ := exists_siegel_transform_preimage h_arg_4449 (hγ 0) h_mem_2368
  obtain ⟨σ₀, A₀, N₀, h_ne_zero_819, hA₀, hN₀⟩ := complex_function_pairing 0 τ₀ h_loc_6163
  rw [h_arg_7574] at hN₀
  have h_loc_5046 : A₀ *ᵥ (A₀⁻¹ *ᵥ ws) = ws := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hA₀, one_mulVec]
  refine ⟨τ₀, h_loc_6163, A₀⁻¹ *ᵥ ws, a * σ₀,
    b * σ₀ * exp (Real.pi * I * ((A₀⁻¹ *ᵥ ws) ⬝ᵥ N₀ *ᵥ (A₀⁻¹ *ᵥ ws))), ?_⟩
  funext i
  cases i with
  | inl c =>
    have h := hN₀ 0 c
    simp only [mulVec_zero, dotProduct_zero, mul_zero, Complex.exp_zero, mul_one] at h
    have hx := congrFun ha c
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, period_coordinate_value, theta_value_at_level, hx, h]
    field_simp [h_ne_zero_1182 c]
  | inr c =>
    have h := hN₀ (A₀⁻¹ *ᵥ ws) c
    rw [h_loc_5046] at h
    have hx := congrFun hb c
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, hx, h]
    field_simp [h_ne_zero_1182 c]

public theorem polynomial_transform_condition : period_frame_vanishing_condition := by
  intro h_arg_4449 h_loc_9872 h_loc_8922 h_loc_22687 h_arg_6247 h_loc_4524 g
  obtain ⟨c₀, hc₀, h_loc_10644⟩ := h_loc_9872 g
  obtain ⟨M₁, hM₁⟩ := h_arg_6247 g c₀ hc₀
  refine ⟨4 * max M₁ 1, by positivity, fun M hM hdvd x hx hT _ => ?_⟩
  obtain ⟨T, hT, h_loc_8028⟩ := hT
  have h2 : 2 ∣ M := dvd_trans ⟨2 * max M₁ 1, by ring⟩ hdvd
  have hle : M₁ ≤ M := le_trans (by omega : M₁ ≤ 4 * max M₁ 1) (Nat.le_of_dvd hM hdvd)
  obtain ⟨C, δ, hδ, hB⟩ := hM₁ M hle
  obtain ⟨u, hu, h_loc_24253⟩ := mem_closure_iff_seq_limit.mp hx
  choose τ hτ z s r hu using hu
  choose γ hγ h_loc_16019 using fun k => h_loc_10644 (τ k) (hτ k)
  choose π ζ hζ h_loc_16457 complex_function_pairing using fun k => h_loc_8922 g M h2 (γ k) (hγ k)
  obtain ⟨φ, hφ, π₀, h_loc_4676, h_loc_22146⟩ := exists_constant_subsequence hM π ζ hζ
  rw [show u = _ from funext hu] at h_loc_24253
  refine global_period_bound_of_local h_arg_4449 h_loc_22687 h_loc_4524 hc₀ hM h2 hδ hB π₀ h_loc_4676
    (fun c => (h_loc_22146 0).2 ▸ hζ (φ 0) c) (fun T hT => (h_loc_22146 0).1 ▸ h_loc_16457 (φ 0) T hT)
    (fun k => γ (φ k)) (fun k => hγ (φ k)) (fun k => ?_) (fun k => τ (φ k)) (fun k => hτ (φ k))
    (fun k => h_loc_16019 (φ k)) (fun k => z (φ k)) (fun k => s (φ k)) (fun k => r (φ k))
    (h_loc_24253.comp hφ.tendsto_atTop) hT h_loc_8028
  rw [← (h_loc_22146 k).1, ← (h_loc_22146 k).2]
  exact complex_function_pairing (φ k)

end w_arith.AbelianHeights_1
