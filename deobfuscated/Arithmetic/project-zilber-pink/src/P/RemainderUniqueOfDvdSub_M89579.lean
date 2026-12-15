module
public import P.PeriodFrameCoordinates_M57805

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g M : ℕ}

private def level_matrix_condition (M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  ∃ (σ : Der_100 g M ≃ Der_100 g M) (ζ : Der_100 g M → ℂ),
    (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ∃ h : ℂ, h ^ 2 = (period_matrix_action γ τ).det ∧
        ∀ c, theta_value_at_level M (siegel_transform γ τ) c = h * ζ c * theta_value_at_level M τ (σ c)

private lemma lower_left_block_mul (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₁ * γ₂).toBlocks₂₁ = γ₁.toBlocks₂₁ * γ₂.toBlocks₁₁ + γ₁.toBlocks₂₂ * γ₂.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma lower_right_block_mul (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₁ * γ₂).toBlocks₂₂ = γ₁.toBlocks₂₁ * γ₂.toBlocks₁₂ + γ₁.toBlocks₂₂ * γ₂.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma map_int_cast_mul_2 {R : Type*} [Ring R] (A B : Matrix (Fin g) (Fin g) ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

private lemma int_cast_matrix_add {R : Type*} [Ring R] (A B : Matrix (Fin g) (Fin g) ℤ) :
    (A + B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) + B.map (Int.cast : ℤ → R) :=
  Matrix.map_add _ (fun a b => Int.cast_add a b) A B

private lemma period_matrix_action_mul (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hD : IsUnit (period_matrix_action γ₂ τ).det) :
    period_matrix_action (γ₁ * γ₂) τ =
      period_matrix_action γ₁ (siegel_transform γ₂ τ) * period_matrix_action γ₂ τ := by
  have hinv : (period_matrix_action γ₂ τ)⁻¹ * period_matrix_action γ₂ τ = 1 :=
    Matrix.nonsing_inv_mul _ hD
  have key : ∀ C E N D : Matrix (Fin g) (Fin g) ℂ, D⁻¹ * D = 1 →
      (C * (N * D⁻¹) + E) * D = C * N + E * D := by
    intro C E N D h
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one]
  rw [show period_matrix_action γ₁ (siegel_transform γ₂ τ) * period_matrix_action γ₂ τ =
    (γ₁.toBlocks₂₁.map (Int.cast : ℤ → ℂ) *
      (siegel_matrix_transform γ₂ τ * (period_matrix_action γ₂ τ)⁻¹) +
        γ₁.toBlocks₂₂.map (Int.cast : ℤ → ℂ)) * period_matrix_action γ₂ τ from rfl,
    key _ _ _ _ hinv]
  simp only [period_matrix_action, siegel_matrix_transform, lower_left_block_mul, lower_right_block_mul,
    int_cast_matrix_add, map_int_cast_mul_2, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

private lemma period_matrix_action_one_1 (τ : Matrix (Fin g) (Fin g) ℂ) :
    period_matrix_action (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = 1 := by
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j; simp [toBlocks₂₁]
  have h_loc_5346 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j; simp [toBlocks₂₂, Matrix.one_apply]
  simp [period_matrix_action, h21, h_loc_5346]

private lemma siegel_transform_one_1 (τ : Matrix (Fin g) (Fin g) ℂ) :
    siegel_transform (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have h_loc_5274 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j; simp [toBlocks₁₁, Matrix.one_apply]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j; simp [toBlocks₁₂]
  simp [siegel_transform, period_matrix_action_one_1, siegel_matrix_transform, h_loc_5274, h12]

private lemma norm_exp_eq_one_of_re_zero {z : ℂ} (hz : z.re = 0) : ‖exp z‖ = 1 := by
  rw [Complex.norm_exp, hz, Real.exp_zero]

private lemma exists_unit_norm_square_root (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ w : ℂ, w ^ 2 = z ∧ ‖w‖ = 1 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  refine ⟨w, hw, ?_⟩
  have h2 : ‖w‖ ^ 2 = 1 := by rw [← norm_pow, hw, hz]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).mp h2

private def reduce_vector_mod (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) : Fin g → Fin M :=
  fun j => ⟨(u j % M).toNat, by
    have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (u j) (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

private lemma residue_cast_eq_sub_mul (hM : 0 < M) (u : Fin g → ℤ) (j : Fin g) :
    ((reduce_vector_mod M hM u j : ℕ) : ℤ) = u j - M * (u j / M) := by
  have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
  simp only [reduce_vector_mod]
  rw [Int.toNat_of_nonneg h1, Int.emod_def]

private lemma div_eq_residue_div_add_quotient (hM : 0 < M) (u : Fin g → ℤ) :
    (fun j => (u j : ℝ) / M) =
      (fun j => ((reduce_vector_mod M hM u j : ℕ) : ℝ) / M) + fun j => ((u j / M : ℤ) : ℝ) := by
  funext j
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have h := congrArg (fun x : ℤ => (x : ℝ)) (residue_cast_eq_sub_mul hM u j)
  simp only [Int.cast_natCast, Int.cast_sub, Int.cast_mul] at h
  simp only [Pi.add_apply, h]
  field_simp
  ring

private lemma dvd_sub_of_residue_eq (hM : 0 < M) {u u' : Fin g → ℤ}
    (h : reduce_vector_mod M hM u = reduce_vector_mod M hM u') (j : Fin g) : (M : ℤ) ∣ u j - u' j := by
  have h1 := congrArg (fun w => ((w j : ℕ) : ℤ)) h
  simp only [residue_cast_eq_sub_mul] at h1
  exact ⟨u j / M - u' j / M, by rw [mul_sub]; linarith⟩

private lemma remainder_unique_of_dvd_sub {a a' : Fin g → Fin M}
    (h : ∀ j, (M : ℤ) ∣ ((a j : ℕ) : ℤ) - ((a' j : ℕ) : ℤ)) : a = a' := by
  funext j
  apply Fin.ext
  have orbit_height := Int.modEq_iff_dvd.mpr (h j)
  unfold Int.ModEq at orbit_height
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a' j).isLt),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a j).isLt)] at orbit_height
  exact_mod_cast orbit_height.symm

private lemma norm_exp_two_pi_mul_1 (x : ℝ) : ‖exp (2 * Real.pi * I * (x : ℂ))‖ = 1 :=
  norm_exp_eq_one_of_re_zero (by simp)

private lemma theta_value_reduce_characteristics (hS : polynomial_expansion_condition_1) (hM : 0 < M) (u v : Fin g → ℤ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      theta_characteristic_value τ (fun j => (u j : ℝ) / M) (fun j => (v j : ℝ) / M) =
        ζ * theta_value_at_level M τ (reduce_vector_mod M hM u, reduce_vector_mod M hM v) := by
  obtain ⟨hshift, -, hconst⟩ := hS g
  refine ⟨exp (2 * Real.pi * I * ((fun j => ((reduce_vector_mod M hM u j : ℕ) : ℝ) / M) ⬝ᵥ
    fun j => ((v j / M : ℤ) : ℝ) : ℝ)), norm_exp_two_pi_mul_1 _, fun τ => ?_⟩
  have h1 := (hshift τ (fun j => ((reduce_vector_mod M hM u j : ℕ) : ℝ) / M)
    (fun j => (v j : ℝ) / M) (fun j => u j / M)).1
  have h2 := (hshift τ (fun j => ((reduce_vector_mod M hM u j : ℕ) : ℝ) / M)
    (fun j => ((reduce_vector_mod M hM v j : ℕ) : ℝ) / M) (fun j => v j / M)).2
  rw [hconst, div_eq_residue_div_add_quotient hM u, h1, div_eq_residue_div_add_quotient hM v, h2]

private lemma derivation_rank_of_injective_residues (hS : polynomial_expansion_condition_1) (hM : 0 < M)
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (u v : Der_100 g M → Fin g → ℤ)
    (hinj : ∀ c c', (∀ j, (M : ℤ) ∣ u c j - u c' j) → (∀ j, (M : ℤ) ∣ v c j - v c' j) → c = c')
    (h_loc_4676 : Der_100 g M → ℂ) (h_loc_21639 : ∀ c, ‖h_loc_4676 c‖ = 1)
    (hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ∃ h : ℂ, h ^ 2 = (period_matrix_action γ τ).det ∧ ∀ c,
        theta_value_at_level M (siegel_transform γ τ) c =
          h * h_loc_4676 c * theta_characteristic_value τ (fun j => (u c j : ℝ) / M) (fun j => (v c j : ℝ) / M)) :
    level_matrix_condition M γ := by
  choose ζ₁ hζ₁ h_loc_10644 using fun c => theta_value_reduce_characteristics hS hM (u c) (v c)
  have h_inj_67 : Function.Injective
      fun c => (reduce_vector_mod M hM (u c), reduce_vector_mod M hM (v c)) := by
    intro c c' hcc
    simp only [Prod.mk.injEq] at hcc
    exact hinj c c' (dvd_sub_of_residue_eq hM hcc.1) (dvd_sub_of_residue_eq hM hcc.2)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h_inj_67), fun c => h_loc_4676 c * ζ₁ c,
    fun c => by rw [norm_mul, h_loc_21639, hζ₁, one_mul], fun τ hτ => ?_⟩
  obtain ⟨h, hh, hc⟩ := hθ τ hτ
  refine ⟨h, hh, fun c => ?_⟩
  rw [hc, h_loc_10644, Equiv.ofBijective_apply]
  ring

private lemma theta_transformation_mul (h_arg_4449 : siegel_transform_action_laws)
    {γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (h₁ : γ₁ ∈ symplecticGroup (Fin g) ℤ)
    (h₂ : γ₂ ∈ symplecticGroup (Fin g) ℤ) (P₁ : level_matrix_condition M γ₁)
    (P₂ : level_matrix_condition M γ₂) : level_matrix_condition M (γ₁ * γ₂) := by
  obtain ⟨σ₁, ζ₁, hζ₁, hθ₁⟩ := P₁
  obtain ⟨σ₂, ζ₂, hζ₂, h_arg_9825⟩ := P₂
  refine ⟨σ₁.trans σ₂, fun c => ζ₁ c * ζ₂ (σ₁ c),
    fun c => by rw [norm_mul, hζ₁, hζ₂, one_mul], fun τ hτ => ?_⟩
  obtain ⟨h_loc_679, hS₂, hcomp⟩ := h_arg_4449 g γ₂ h₂ τ hτ
  obtain ⟨k₁, hk₁, hc₁⟩ := hθ₁ _ hS₂
  obtain ⟨k₂, hk₂, hc₂⟩ := h_arg_9825 τ hτ
  refine ⟨k₁ * k₂, ?_, fun c => ?_⟩
  · rw [mul_pow, hk₁, hk₂, ← Matrix.det_mul, period_matrix_action_mul _ _ _ h_loc_679]
  · rw [hcomp γ₁ h₁, hc₁, hc₂, Equiv.trans_apply]
    ring

private lemma theta_transformation_of_right_inverse (h_arg_4449 : siegel_transform_action_laws)
    {γ γ' : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hγ' : γ' ∈ symplecticGroup (Fin g) ℤ) (hmul : γ * γ' = 1) (P : level_matrix_condition M γ) :
    level_matrix_condition M γ' := by
  obtain ⟨σ, ζ, hζ, hθ⟩ := P
  refine ⟨σ.symm, fun c => (ζ (σ.symm c))⁻¹, fun c => by rw [norm_inv, hζ, inv_one],
    fun τ hτ => ?_⟩
  obtain ⟨hD', hS', hcomp⟩ := h_arg_4449 g γ' hγ' τ hτ
  obtain ⟨k, hk, hc⟩ := hθ _ hS'
  have hlo_120 : siegel_transform γ (siegel_transform γ' τ) = τ := by
    rw [← hcomp γ hγ, hmul, siegel_transform_one_1]
  have hden := congrArg Matrix.det (period_matrix_action_mul γ γ' τ hD')
  rw [hmul, period_matrix_action_one_1, Matrix.det_one, Matrix.det_mul, ← hk] at hden
  have matrix_comparison_of_local_data : k ≠ 0 := by
    rintro rfl
    simp at hden
  refine ⟨k⁻¹, ?_, fun c => ?_⟩
  · rw [inv_pow]
    exact (eq_inv_of_mul_eq_one_right hden.symm).symm
  · have hz : ζ (σ.symm c) ≠ 0 := by
      intro h0
      have := hζ (σ.symm c)
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have := hc (σ.symm c)
    rw [hlo_120, Equiv.apply_symm_apply] at this
    rw [this]
    field_simp

private lemma theta_transformation_one :
    level_matrix_condition M (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :=
  ⟨Equiv.refl _, fun _ => 1, fun _ => norm_one, fun τ _ => ⟨1, by
    rw [period_matrix_action_one_1, Matrix.det_one, one_pow], fun c => by
    rw [siegel_transform_one_1, Equiv.refl_apply, one_mul, one_mul]⟩⟩

private lemma siegel_transform_symplectic_unit (τ : Matrix (Fin g) (Fin g) ℂ) :
    siegel_transform (J (Fin g) ℤ) τ = -τ⁻¹ := by
  have h : (-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = -1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  simp [siegel_transform, siegel_matrix_transform, period_matrix_action, Matrix.J, h]

private lemma period_action_symplectic_unit (τ : Matrix (Fin g) (Fin g) ℂ) :
    period_matrix_action (J (Fin g) ℤ) τ = τ := by
  simp [period_matrix_action, Matrix.J]

private lemma theta_transformation_symplectic_unit (hInv : theta_characteristic_inversion_formula) (hS : polynomial_expansion_condition_1)
    (hM : 0 < M) : level_matrix_condition M (J (Fin g) ℤ) := by
  obtain ⟨w, hw, hw1⟩ := exists_unit_norm_square_root (I ^ g) (by simp)
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw1
  refine derivation_rank_of_injective_residues hS hM _ (fun c j => ((c.2 j : ℕ) : ℤ))
    (fun c j => -((c.1 j : ℕ) : ℤ)) (fun c c' h1 h2 => ?_)
    (fun c => w⁻¹ * exp (2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℝ) / M) ⬝ᵥ
      (fun j => ((c.2 j : ℕ) : ℝ) / M) : ℝ))) (fun c => ?_) (fun τ hτ => ?_)
  · refine Prod.ext (remainder_unique_of_dvd_sub fun j => ?_) (remainder_unique_of_dvd_sub h1)
    have := (h2 j).neg_right
    convert this using 1
    ring
  · rw [norm_mul, norm_inv, hw1, norm_exp_two_pi_mul_1, inv_one, one_mul]
  · obtain ⟨h, hh, hθ⟩ := hInv g τ hτ
    refine ⟨h * w, ?_, fun c => ?_⟩
    · rw [period_action_symplectic_unit, mul_pow, hh, hw, ← neg_smul, Matrix.det_smul, Fintype.card_fin,
        mul_comm, ← mul_assoc, ← mul_pow]
      simp
    · rw [siegel_transform_symplectic_unit, (hS g).2.2, hθ]
      have e1 : (fun j => (((c.2 j : ℕ) : ℤ) : ℝ) / M) = fun j => ((c.2 j : ℕ) : ℝ) / M := by
        funext j
        simp
      have e2 : (fun j => ((-((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M) =
          -fun j => ((c.1 j : ℕ) : ℝ) / M := by
        funext j
        simp [neg_div]
      rw [e1, e2]
      field_simp

private lemma siegel_transform_translation (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    siegel_transform (fromBlocks 1 B 0 1) τ = τ + B.map (Int.cast : ℤ → ℂ) := by
  simp [siegel_transform, siegel_matrix_transform, period_matrix_action]

private lemma period_action_translation (B : Matrix (Fin g) (Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : period_matrix_action (fromBlocks 1 B 0 1) τ = 1 := by
  simp [period_matrix_action]

private lemma cast_matrix_mul_vec_div (L : Matrix (Fin g) (Fin g) ℤ) (w : Fin g → ℤ) :
    L.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => (w j : ℝ) / M) = fun j => ((L *ᵥ w) j : ℝ) / M := by
  funext j
  simp only [mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div,
    mul_div_assoc]

private lemma theta_transformation_translation (h_loc_8922 : polynomial_coefficient_condition_22) (hS : polynomial_expansion_condition_1)
    (hM2 : 2 ∣ M) (hM : 0 < M) (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) :
    level_matrix_condition M (fromBlocks 1 B 0 1) := by
  obtain ⟨m, rfl⟩ := hM2
  have hm : (m : ℝ) ≠ 0 := by
    have : 0 < m := by omega
    positivity
  refine derivation_rank_of_injective_residues hS hM _ (fun c j => ((c.1 j : ℕ) : ℤ))
    (fun c j => ((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j)
    (fun c c' h1 h2 => ?_) (fun c => exp (-(Real.pi * I *
      (((fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) ⬝ᵥ B.map (Int.cast : ℤ → ℝ) *ᵥ
        (fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) : ℝ) +
      ((fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))))
    (fun c => norm_exp_eq_one_of_re_zero (by simp))
    (fun τ hτ => ⟨1, by rw [period_action_translation, Matrix.det_one, one_pow], fun c => ?_⟩)
  · obtain ⟨a, b⟩ := c
    obtain ⟨a', b'⟩ := c'
    have ha : a = a' := remainder_unique_of_dvd_sub h1
    subst ha
    refine Prod.ext rfl (remainder_unique_of_dvd_sub fun j => ?_)
    convert h2 j using 1
    ring
  · have e1 : (fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / ((2 * m : ℕ) : ℝ)) =
        fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) := by
      funext j
      simp
    have e2 : (fun j => ((((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j +
        m * B j j : ℤ) : ℝ) / ((2 * m : ℕ) : ℝ)) =
        (fun j => ((c.2 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) + B.map (Int.cast : ℤ → ℝ) *ᵥ
          (fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) + fun j => (B j j : ℝ) / 2 := by
      funext j
      simp only [Pi.add_apply, mulVec, dotProduct, Matrix.map_apply, Int.cast_add, Int.cast_sum,
        Int.cast_mul, Int.cast_natCast, add_div, Finset.sum_div, mul_div_assoc]
      push_cast
      field_simp
    rw [siegel_transform_translation, (hS g).2.2, h_loc_8922 g τ hτ B hB, one_mul, e1, e2]

private lemma dvd_sub_of_unimodular_mul_vec (L K : Matrix (Fin g) (Fin g) ℤ) (hKL : K * L = 1)
    (x y : Fin g → ℤ) (h : ∀ j, (M : ℤ) ∣ (L *ᵥ x) j - (L *ᵥ y) j) (j : Fin g) :
    (M : ℤ) ∣ x j - y j := by
  have e : x - y = K *ᵥ (L *ᵥ x - L *ᵥ y) := by
    rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec, hKL, Matrix.one_mulVec]
  have e' : x j - y j = (K *ᵥ (L *ᵥ x - L *ᵥ y)) j := by rw [← e]; rfl
  rw [e']
  simp only [mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (by simpa [mulVec, dotProduct] using h k) _

private lemma theta_transformation_unimodular (h_loc_14801 : theta_characteristic_change_of_basis) (hS : polynomial_expansion_condition_1)
    (hM : 0 < M) (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    level_matrix_condition M (fromBlocks U 0 0 (U⁻¹)ᵀ) := by
  have hUV : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  have hdet' : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ)).det = ((U⁻¹).det : ℂ) := by
    rw [← Matrix.det_transpose (U⁻¹)]
    exact ((Int.castRingHom ℂ).map_det _).symm
  have dif_105 : ‖(((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ)).det‖ = 1 := by
    rw [hdet']
    rcases Int.isUnit_iff.mp (Matrix.isUnit_nonsing_inv_det U hU) with h | h <;> simp [h]
  obtain ⟨w, hw, hw1⟩ := exists_unit_norm_square_root _ dif_105
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw1
  have hden : ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_action (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      ((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ) := by
    intro τ
    simp [period_matrix_action]
  have h_loc_15908 : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ))⁻¹ = (U.map (Int.cast : ℤ → ℂ))ᵀ := by
    apply Matrix.inv_eq_left_inv
    rw [← Matrix.transpose_map, ← map_int_cast_mul_2, ← Matrix.transpose_mul, hVU,
      Matrix.transpose_one, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have hact : ∀ τ : Matrix (Fin g) (Fin g) ℂ, siegel_transform (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      U.map (Int.cast : ℤ → ℂ) * τ * (U.map (Int.cast : ℤ → ℂ))ᵀ := by
    intro τ
    rw [siegel_transform, hden, h_loc_15908]
    simp [siegel_matrix_transform]
  have h_loc_15546 : (U.map (Int.cast : ℤ → ℝ))⁻¹ = (U⁻¹).map (Int.cast : ℤ → ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [← map_int_cast_mul_2, hUV, Matrix.map_one _ Int.cast_zero Int.cast_one]
  refine derivation_rank_of_injective_residues hS hM _ (fun c => Uᵀ *ᵥ fun j => ((c.1 j : ℕ) : ℤ))
    (fun c => U⁻¹ *ᵥ fun j => ((c.2 j : ℕ) : ℤ)) (fun c c' h1 h2 => ?_) (fun _ => w⁻¹)
    (fun _ => by rw [norm_inv, hw1, inv_one])
    (fun τ hτ => ⟨w, by rw [hw, hden], fun c => ?_⟩)
  · refine Prod.ext (remainder_unique_of_dvd_sub (dvd_sub_of_unimodular_mul_vec Uᵀ (U⁻¹)ᵀ ?_ _ _ h1))
      (remainder_unique_of_dvd_sub (dvd_sub_of_unimodular_mul_vec U⁻¹ U hUV _ _ h2))
    rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one]
  · have e1 : ∀ a : Fin g → Fin M, (fun j => ((a j : ℕ) : ℝ) / M) =
        fun j => ((((a j : ℕ) : ℤ)) : ℝ) / M := by
      intro a
      funext j
      simp
    rw [hact, (hS g).2.2, h_loc_14801 g τ hτ U hU, h_loc_15546, ← Matrix.transpose_map, e1, e1,
      cast_matrix_mul_vec_div, cast_matrix_mul_vec_div, mul_inv_cancel₀ hw0, one_mul]

public theorem finite_matrix_polynomial_condition : polynomial_family_condition_30 := by
  intro hInv h_loc_8922 h_loc_14801 hS h_loc_8050 h_arg_4449 g M hM2 hM γ hγ
  suffices key : ∀ x : symplecticGroup (Fin g) ℤ, level_matrix_condition M x.1 from key ⟨γ, hγ⟩
  intro x
  have hx := (Subgroup.eq_top_iff' _).mp (h_loc_8050 g) x
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hy | ⟨B, hB, hy⟩ | ⟨U, hU, hy⟩
    · rw [hy]
      exact theta_transformation_symplectic_unit hInv hS hM
    · rw [hy]
      exact theta_transformation_translation h_loc_8922 hS hM2 hM B hB
    · rw [hy]
      exact theta_transformation_unimodular h_loc_14801 hS hM U hU
  | one => exact theta_transformation_one
  | mul y z _ _ hy hz => exact theta_transformation_mul h_arg_4449 y.2 z.2 hy hz
  | inv y _ hy =>
    have h_loc_7969 : (y : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) *
        ((y⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1 := by
      rw [← MulMemClass.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
    exact theta_transformation_of_right_inverse h_arg_4449 y.2 (y⁻¹).2 h_loc_7969 hy

end w_arith.AbelianHeights_1
