module
public import P.PolynomialRelationCondition_M49949

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex Filter Topology

section Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def complex_function_matrix (F : Option ι → (ι → ℂ) → ℂ) :
    Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun s t => t.elim (F s 0) fun p =>
    fderiv ℂ (F s) 0 (Pi.single p 1) / (2 * Real.pi * I)

private def augmented_derivative_matrix_1 (Φ : (ι → ℂ) → ι → ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun q p => q.elim (p.elim 1 fun _ => 0) fun q =>
    p.elim 0 fun p => fderiv ℂ Φ 0 (Pi.single p 1) q

private def bordered_derivative_matrix (S : (ι → ℂ) → ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun q p => q.elim (p.elim (S 0) fun p => fderiv ℂ S 0 (Pi.single p 1) /
    (2 * Real.pi * I)) fun q => p.elim 0 fun p => if q = p then S 0 else 0

private lemma eq_sum_single_coeff (v : ι → ℂ) : v = ∑ q, v q • (Pi.single q 1 : ι → ℂ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma jet_matrix_comp {G : Option ι → (ι → ℂ) → ℂ} {Φ : (ι → ℂ) → ι → ℂ}
    (h_loc_3015 : Φ 0 = 0) (hΦ : DifferentiableAt ℂ Φ 0) (hG : ∀ s, DifferentiableAt ℂ (G s) 0) :
    complex_function_matrix G * augmented_derivative_matrix_1 Φ = complex_function_matrix fun s => G s ∘ Φ := by
  ext s t
  cases t with
  | none => simp [complex_function_matrix, augmented_derivative_matrix_1, Matrix.mul_apply, Fintype.sum_option, h_loc_3015]
  | some p =>
    have h_diff_45 : DifferentiableAt ℂ (G s) (Φ 0) := by rw [h_loc_3015]; exact hG s
    simp only [complex_function_matrix, augmented_derivative_matrix_1, Matrix.mul_apply, Fintype.sum_option,
      Matrix.of_apply, Option.elim_none, Option.elim_some, mul_zero, zero_add,
      fderiv_comp 0 h_diff_45 hΦ, ContinuousLinearMap.comp_apply, h_loc_3015]
    conv_rhs => rw [eq_sum_single_coeff (fderiv ℂ Φ 0 (Pi.single p 1))]
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, smul_eq_mul]
    ring

private lemma jet_matrix_scaled_product {F : Option ι → (ι → ℂ) → ℂ} {S : (ι → ℂ) → ℂ}
    (κ : Option ι → ℂ) (hF : ∀ s, DifferentiableAt ℂ (F s) 0) (hS : DifferentiableAt ℂ S 0) :
    complex_function_matrix (fun s t => S t * κ s * F s t) =
      diagonal κ * (complex_function_matrix F * bordered_derivative_matrix S) := by
  ext s t
  rw [diagonal_mul]
  cases t with
  | none =>
    simp [complex_function_matrix, bordered_derivative_matrix, Matrix.mul_apply, Fintype.sum_option]
    ring
  | some p =>
    have hd : HasFDerivAt (fun t => S t * κ s * F s t)
        ((S 0 * κ s) • fderiv ℂ (F s) 0 + F s 0 • κ s • fderiv ℂ S 0) 0 :=
      (hS.hasFDerivAt.mul_const (κ s)).mul (hF s).hasFDerivAt
    simp only [complex_function_matrix, bordered_derivative_matrix, Matrix.mul_apply, Fintype.sum_option,
      Matrix.of_apply, Option.elim_none, Option.elim_some, hd.fderiv,
      _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

private lemma det_scalar_jet_matrix (S : (ι → ℂ) → ℂ) :
    (bordered_derivative_matrix S).det = S 0 ^ Fintype.card ι * S 0 := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ι)]
  have h_loc_781 : reindex (Equiv.optionEquivSumPUnit.{0} ι) (Equiv.optionEquivSumPUnit.{0} ι)
      (bordered_derivative_matrix S) = fromBlocks (diagonal fun _ => S 0) 0
        (Matrix.of fun (_ : Unit) p => fderiv ℂ S 0 (Pi.single p 1) / (2 * Real.pi * I))
        (Matrix.of fun (_ : Unit) (_ : Unit) => S 0) := by
    ext (i | i) (j | j) <;> simp [bordered_derivative_matrix, diagonal_apply]
  rw [h_loc_781, det_fromBlocks_zero₁₂, det_diagonal, det_unique]
  simp

private lemma jet_determinant_transformation {F G : Option ι → (ι → ℂ) → ℂ}
    {Φ : (ι → ℂ) → ι → ℂ} {S : (ι → ℂ) → ℂ} (κ : Option ι → ℂ) (h_loc_3015 : Φ 0 = 0)
    (hΦ : DifferentiableAt ℂ Φ 0) (hG : ∀ s, DifferentiableAt ℂ (G s) 0)
    (hF : ∀ s, DifferentiableAt ℂ (F s) 0) (hS : DifferentiableAt ℂ S 0)
    (heq : ∀ s, (fun t => G s (Φ t)) =ᶠ[𝓝 0] fun t => S t * κ s * F s t) :
    (complex_function_matrix G).det * (augmented_derivative_matrix_1 Φ).det =
      (∏ s, κ s) * (complex_function_matrix F).det * (S 0 ^ Fintype.card ι * S 0) := by
  have h_loc_24305 : complex_function_matrix (fun s => G s ∘ Φ) =
      complex_function_matrix (fun s t => S t * κ s * F s t) := by
    ext s t
    cases t with
    | none => simp [complex_function_matrix, (heq s).eq_of_nhds]
    | some p =>
      have := (heq s).fderiv_eq (𝕜 := ℂ)
      simp only [complex_function_matrix, Matrix.of_apply, Option.elim_some]
      rw [show (G s ∘ Φ) = fun t => G s (Φ t) from rfl, this]
  rw [← det_mul, jet_matrix_comp h_loc_3015 hΦ hG, h_loc_24305, jet_matrix_scaled_product κ hF hS,
    det_mul, det_mul, det_diagonal, det_scalar_jet_matrix, mul_assoc]

end Algebra

variable {g : ℕ}

private lemma deformation_zero (τ : Matrix (Fin g) (Fin g) ℂ) : upper_triangular_deformation τ 0 = τ := by
  simp [upper_triangular_deformation]

private lemma deformation_single_coordinate (σ : Matrix (Fin g) (Fin g) ℂ) (p : upper_triangular_indices g)
    (t : ℂ) : upper_triangular_deformation σ (t • Pi.single p 1) = σ + t • upper_triangular_basis_matrix p := by
  simp [upper_triangular_deformation, Pi.single_apply, ite_smul, Finset.sum_ite_eq']

private lemma triangular_matrix_differential_identity {M : ℕ} {σ : Matrix (Fin g) (Fin g) ℂ}
    {c : Der_100 g M} (p : upper_triangular_indices g)
    (hd : DifferentiableAt ℂ (fun t => theta_value_at_level M (upper_triangular_deformation σ t) c) 0) :
    period_upper_entry M σ c p = fderiv ℂ (fun t => theta_value_at_level M (upper_triangular_deformation σ t) c) 0
      (Pi.single p 1) / (2 * Real.pi * I) := by
  unfold period_upper_entry
  have h_loc_24996 : (fun t : ℂ => theta_value_at_level M (σ + t • upper_triangular_basis_matrix p) c) =
      (fun t => theta_value_at_level M (upper_triangular_deformation σ t) c) ∘
        fun t : ℂ => t • (Pi.single p 1 : upper_triangular_indices g → ℂ) := by
    funext t
    simp [deformation_single_coordinate]
  have h_loc_17868 : HasDerivAt (fun t : ℂ => t • (Pi.single p 1 : upper_triangular_indices g → ℂ))
      (Pi.single p 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p 1 : upper_triangular_indices g → ℂ)
  rw [h_loc_24996, (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h_loc_17868 (by simp)).deriv]

private lemma differentiable_theta_frame_det {M : ℕ} (σ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M)
    (hd : ∀ s, DifferentiableAt ℂ (fun t => theta_value_at_level M (upper_triangular_deformation σ t) (f s)) 0) :
    derivation_divergence M σ f =
      (complex_function_matrix fun s t => theta_value_at_level M (upper_triangular_deformation σ t) (f s)).det := by
  unfold derivation_divergence
  congr 1
  ext s t
  cases t with
  | none => simp [complex_function_matrix, deformation_zero]
  | some p => simp [complex_function_matrix, triangular_matrix_differential_identity p (hd s)]


private def upper_triangular_entry_1 (X : Matrix (Fin g) (Fin g) ℂ) : upper_triangular_indices g → ℂ :=
  fun p => if p.1.1 = p.1.2 then X p.1.1 p.1.2 / 2 else X p.1.1 p.1.2

private lemma symmetric_coordinate_apply (p : upper_triangular_indices g) (i j : Fin g) :
    upper_triangular_basis_matrix p i j =
      (if p.1.1 = i ∧ p.1.2 = j then 1 else 0) + (if p.1.2 = i ∧ p.1.1 = j then 1 else 0) := by
  simp [upper_triangular_basis_matrix, Matrix.single_apply]

private lemma deformation_entries_of_symmetric (σ X : Matrix (Fin g) (Fin g) ℂ) (hX : X.IsSymm) :
    upper_triangular_deformation σ (upper_triangular_entry_1 X) = σ + X := by
  ext i j
  simp only [upper_triangular_deformation, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    symmetric_coordinate_apply, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
  congr 1
  have hsub : ∀ p q : upper_triangular_indices g, p.1.1 = q.1.1 → p.1.2 = q.1.2 → p = q :=
    fun p q h1 h2 => Subtype.ext (Prod.ext h1 h2)
  rcases lt_trichotomy i j with h | rfl | h
  · have h0 : ∀ p : upper_triangular_indices g, (if p.1.2 = i ∧ p.1.1 = j then upper_triangular_entry_1 X p else 0) = 0 := by
      intro p
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      have hp := p.2
      rw [h1, h2] at hp
      exact absurd hp (not_le.2 h)
    rw [Finset.sum_eq_single ⟨(i, j), h.le⟩, Finset.sum_eq_zero fun p _ => h0 p]
    · simp [upper_triangular_entry_1, h.ne]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, j), h.le⟩ h1 h2) hp
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩, Finset.sum_eq_single (f := fun p : upper_triangular_indices g =>
      if p.1.2 = i ∧ p.1.1 = i then upper_triangular_entry_1 X p else 0) ⟨(i, i), le_rfl⟩]
    · simp [upper_triangular_entry_1]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, i), le_rfl⟩ h2 h1) hp
    · simp
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, i), le_rfl⟩ h1 h2) hp
    · simp
  · have h0 : ∀ p : upper_triangular_indices g, (if p.1.1 = i ∧ p.1.2 = j then upper_triangular_entry_1 X p else 0) = 0 := by
      intro p
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      have hp := p.2
      rw [h1, h2] at hp
      exact absurd hp (not_le.2 h)
    rw [Finset.sum_eq_zero fun p _ => h0 p, Finset.sum_eq_single ⟨(j, i), h.le⟩]
    · simp [upper_triangular_entry_1, h.ne, hX.apply i j]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(j, i), h.le⟩ h2 h1) hp
    · simp

section Entries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}

private lemma differentiable_at_matrix_mul_entry {P Q : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x)
    (hQ : ∀ i j, DifferentiableAt ℂ (fun t => Q t i j) x) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => (P t * Q t) i j) x := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (hP i k).mul (hQ k j)

private lemma differentiable_at_det_of_entries_2 {P : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x) :
    DifferentiableAt ℂ (fun t => (P t).det) x := by
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ =>
    (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i t => P t (σ i) i)
      fun i _ => (hP (σ i) i).hasFDerivAt).differentiableAt.const_mul _

private lemma differentiable_at_inverse_entry {P : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x) (h0 : (P x).det ≠ 0) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => (P t)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine ((differentiable_at_det_of_entries_2 hP).inv h0).mul (differentiable_at_det_of_entries_2 fun k l => ?_)
  by_cases hk : k = j
  · simp [Matrix.updateRow_apply, hk]
  · simpa [Matrix.updateRow_apply, hk] using hP k l

private lemma differentiable_at_affine_matrix_entry {P : E → Matrix (Fin g) (Fin g) ℂ}
    (K L : Matrix (Fin g) (Fin g) ℂ) (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x)
    (i j : Fin g) : DifferentiableAt ℂ (fun t => (K * P t + L) i j) x := by
  simp only [Matrix.add_apply]
  exact (differentiable_at_matrix_mul_entry (P := fun _ => K) (fun _ _ => differentiableAt_const _) hP i
    j).add_const (L i j)

end Entries

private lemma differentiable_at_deformation_entry (τ : Matrix (Fin g) (Fin g) ℂ)
    (t₀ : upper_triangular_indices g → ℂ) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => upper_triangular_deformation τ t i j) t₀ := by
  simp only [upper_triangular_deformation, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact (differentiableAt_const _).add
    (DifferentiableAt.fun_sum fun p _ => (differentiableAt_apply p t₀).mul_const _)

private lemma differentiable_at_siegel_deformation_entry
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (h0 : (period_matrix_action γ τ).det ≠ 0) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => siegel_transform γ (upper_triangular_deformation τ t) i j) 0 := by
  have hC := differentiable_at_deformation_entry τ (0 : upper_triangular_indices g → ℂ)
  unfold siegel_transform siegel_matrix_transform period_matrix_action
  refine differentiable_at_matrix_mul_entry (differentiable_at_affine_matrix_entry _ _ hC)
    (differentiable_at_inverse_entry (differentiable_at_affine_matrix_entry _ _ hC) ?_) i j
  simpa [deformation_zero, period_matrix_action] using h0

private def upper_triangular_transform (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (t : upper_triangular_indices g → ℂ) : upper_triangular_indices g → ℂ :=
  upper_triangular_entry_1 (siegel_transform γ (upper_triangular_deformation τ t) - siegel_transform γ τ)

private lemma siegel_coordinate_change_zero (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : upper_triangular_transform γ τ 0 = 0 := by
  ext p
  simp [upper_triangular_transform, upper_triangular_entry_1, deformation_zero]

private lemma differentiable_at_siegel_coordinate_change (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (h0 : (period_matrix_action γ τ).det ≠ 0) :
    DifferentiableAt ℂ (upper_triangular_transform γ τ) 0 := by
  refine differentiableAt_pi.2 fun p => ?_
  have hE := differentiable_at_siegel_deformation_entry γ τ h0 p.1.1 p.1.2
  by_cases hp : p.1.1 = p.1.2
  · simp only [upper_triangular_transform, upper_triangular_entry_1, hp, ↓reduceIte, Matrix.sub_apply] at hE ⊢
    simp only [div_eq_mul_inv]
    exact (hE.sub_const _).mul_const _
  · simp only [upper_triangular_transform, upper_triangular_entry_1, hp, ↓reduceIte, Matrix.sub_apply]
    exact hE.sub_const _

private lemma differentiable_at_theta_deformation (hS : polynomial_relation_condition_8) {M : ℕ}
    {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : Siegel_1 σ) (c : Der_100 g M) :
    DifferentiableAt ℂ (fun t => theta_value_at_level M (upper_triangular_deformation σ t) c) 0 := by
  obtain ⟨ε, hε, -, hd⟩ := hS g M σ hσ
  exact ((hd c).contDiffAt (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero

theorem weighted_polynomial_condition_holds : polynomial_relation_degree_condition := by
  intro h_arg_4449 h_arg_12723 h_loc_15878 g M hM γ hγ τ hτ ⟨f, hf⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨f, by rwa [Subsingleton.elim (siegel_transform γ τ) τ]⟩
  obtain ⟨π, ζ, hζ, -, hθ⟩ := h_arg_12723 g M hM γ hγ
  have h_lt_1269 : 0 < M := ((f none).1 ⟨0, hg⟩).pos
  have prime_measure_eq_1 : ∀ c, ζ c ≠ 0 := fun c h => by
    have := hζ c
    rw [h, zero_pow (by positivity)] at this
    exact zero_ne_one this
  have h_ne_zero_1249 : ∀ τ', Siegel_1 τ' → ∃ s : ℂ, s ≠ 0 ∧ ∀ c,
      theta_value_at_level M (siegel_transform γ τ') (π c) = s * ζ c * theta_value_at_level M τ' c := by
    intro τ' hτ'
    obtain ⟨s, A, N, hs, -, h⟩ := hθ τ' hτ'
    exact ⟨s, hs, fun c => by simpa [theta_value_at_level] using h 0 c⟩
  obtain ⟨hden, h_loc_7053, -⟩ := h_arg_4449 g γ hγ τ hτ
  obtain ⟨ε, hε, h_arg_13893, -⟩ := h_loc_15878 g M τ hτ
  set Φ := upper_triangular_transform γ τ with h_arg_2180
  set F : Option (upper_triangular_indices g) → (upper_triangular_indices g → ℂ) → ℂ :=
    fun s t => theta_value_at_level M (upper_triangular_deformation τ t) (f s) with h_loc_13165
  set G : Option (upper_triangular_indices g) → (upper_triangular_indices g → ℂ) → ℂ :=
    fun s u => theta_value_at_level M (upper_triangular_deformation (siegel_transform γ τ) u) ((π ∘ f) s) with h_loc_7129
  have hF : ∀ s, DifferentiableAt ℂ (F s) 0 :=
    fun s => differentiable_at_theta_deformation h_loc_15878 hτ (f s)
  have hG : ∀ s, DifferentiableAt ℂ (G s) 0 :=
    fun s => differentiable_at_theta_deformation h_loc_15878 h_loc_7053 (π (f s))
  have h_loc_3015 : Φ 0 = 0 := siegel_coordinate_change_zero γ τ
  have hΦ : DifferentiableAt ℂ Φ 0 := differentiable_at_siegel_coordinate_change γ τ hden.ne_zero
  have h_loc_19040 : ∀ᶠ t in 𝓝 (0 : upper_triangular_indices g → ℂ), Siegel_1 (upper_triangular_deformation τ t) :=
    Metric.eventually_nhds_iff.2 ⟨ε, hε, fun t ht => h_arg_13893 t (by simpa using ht)⟩
  have h_loc_84 : ∀ᶠ t in 𝓝 (0 : upper_triangular_indices g → ℂ),
      upper_triangular_deformation (siegel_transform γ τ) (Φ t) = siegel_transform γ (upper_triangular_deformation τ t) := by
    filter_upwards [h_loc_19040] with t ht
    rw [h_arg_2180, upper_triangular_transform, deformation_entries_of_symmetric _ _
      (((h_arg_4449 g γ hγ _ ht).2.1.1).sub h_loc_7053.1), add_sub_cancel]
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, theta_value_at_level M τ (f s₀) ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (det_eq_zero_of_column_eq_zero none fun s => by simp [h s])
  have hF0 : F s₀ 0 ≠ 0 := by simpa [h_loc_13165, deformation_zero] using hs₀
  have h_loc_2347 : ∀ᶠ t in 𝓝 (0 : upper_triangular_indices g → ℂ), F s₀ t ≠ 0 :=
    (hF s₀).continuousAt.eventually_ne hF0
  set S : (upper_triangular_indices g → ℂ) → ℂ := fun t => G s₀ (Φ t) * (ζ (f s₀) * F s₀ t)⁻¹ with h_loc_17124
  have h_diff_45 : DifferentiableAt ℂ (G s₀) (Φ 0) := by rw [h_loc_3015]; exact hG s₀
  have hS : DifferentiableAt ℂ S 0 := by
    show DifferentiableAt ℂ (fun t => G s₀ (Φ t) * (ζ (f s₀) * F s₀ t)⁻¹) 0
    exact (DifferentiableAt.comp (x := 0) h_diff_45 hΦ).mul
      (((hF s₀).const_mul _).inv (mul_ne_zero (prime_measure_eq_1 _) hF0))
  have heq : ∀ s, (fun t => G s (Φ t)) =ᶠ[𝓝 0] fun t => S t * ζ (f s) * F s t := by
    intro s
    filter_upwards [h_loc_19040, h_loc_84, h_loc_2347] with t ht hc eva_108
    obtain ⟨σ, -, hσ⟩ := h_ne_zero_1249 _ ht
    simp only [h_loc_7129, h_loc_17124, h_loc_13165, hc, Function.comp_apply, hσ] at eva_108 ⊢
    field_simp [prime_measure_eq_1 (f s₀)]
  have hS0 : S 0 ≠ 0 := by
    obtain ⟨σ, h_le_6533, hσ⟩ := h_ne_zero_1249 τ hτ
    simp only [h_loc_17124, h_loc_7129, h_loc_13165, h_loc_3015, deformation_zero, Function.comp_apply, hσ] at hF0 ⊢
    simp [h_le_6533, prime_measure_eq_1 (f s₀), hF0]
  have key := jet_determinant_transformation (fun s => ζ (f s)) h_loc_3015 hΦ hG hF hS heq
  refine ⟨π ∘ f, fun h => ?_⟩
  rw [differentiable_theta_frame_det _ _ hG] at h
  rw [← differentiable_theta_frame_det _ _ hF] at key
  rw [h, zero_mul] at key
  refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s _ => prime_measure_eq_1 _) hf)
    (mul_ne_zero (pow_ne_zero _ hS0) hS0) key.symm

end w_arith.AbelianHeights_1
