import Mathlib
import P.AlgebraicRatioApproximation_M81238
import P.ScaledMulMemFiltration_M32929

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix finite_scale_index.indexed_polynomial_row
open finite_scale_index.Lie (ProductFieldAutomorphism exists_integral_commutator_expansion)

section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K]

theorem exists_integral_weight_eigenbasis (h : complex_coordinate_condition n K) (hfx : ⨆ i : ℤ, Module.End.eigenspace (ad L K h).mulVecLin (i : K) = ⊤) :
    ∃ (v : Module.Basis (Fin n) K (complex_coordinate_condition n K)) (w : Fin n → ℤ),
      ∀ b, v b ∈ Module.End.eigenspace (ad L K h).mulVecLin (w b : K) := by
  classical
  set S0 : Set (complex_coordinate_condition n K) := ⋃ i : ℤ, (Module.End.eigenspace (ad L K h).mulVecLin (i : K) : Set (complex_coordinate_condition n K)) with hS0
  obtain ⟨b, h_le_3715, hlo_136, hli⟩ := exists_linearIndependent K S0
  have htop : Submodule.span K S0 = ⊤ := by
    rw [hS0, ← Submodule.iSup_eq_span]; exact hfx
  have hle : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → complex_coordinate_condition n K)) := by
    rw [Subtype.range_coe, hlo_136, htop]
  let v0 := Module.Basis.mk hli hle
  let v := v0.reindex (v0.indexEquiv (Pi.basisFun K (Fin n)))
  have wed_100 : ∀ c, v c ∈ S0 := fun c => by
    simp only [v, Module.Basis.reindex_apply, v0, Module.Basis.mk_apply]
    exact h_le_3715 (Subtype.mem _)
  choose w hw using fun c => Set.mem_iUnion.1 (wed_100 c)
  exact ⟨v, w, hw⟩

theorem adjoint_smul_3 (c : K) (x : complex_coordinate_condition n K) : ad L K (c • x) = c • ad L K x := by
  rw [finite_scale_index.L.ad_eq_structure_matrix, finite_scale_index.L.ad_eq_structure_matrix, map_smul]

theorem ad_add_9 (x y : complex_coordinate_condition n K) : ad L K (x + y) = ad L K x + ad L K y := by
  rw [finite_scale_index.L.ad_eq_structure_matrix, finite_scale_index.L.ad_eq_structure_matrix, finite_scale_index.L.ad_eq_structure_matrix, map_add]

theorem ite_eq_of_true {α : Type} {p : Prop} [Decidable p] {x y : α} (h : p) : (if p then x else y) = x := by simp [h]
theorem ite_of_not {α : Type} {p : Prop} [Decidable p] {x y : α} (h : ¬ p) : (if p then x else y) = y := by simp [h]

def matrix_weight_condition_1 (w : Fin n → ℤ) (M : transform_compatible n K) : Prop := ∀ a b, w a < w b → M a b = 0

def weight_transform (w : Fin n → ℤ) (M : transform_compatible n K) : transform_compatible n K := Matrix.of fun a b => if w a = w b then M a b else 0

theorem weight_compatible_mul {w : Fin n → ℤ} {M N : transform_compatible n K} (hM : matrix_weight_condition_1 w M) (hN : matrix_weight_condition_1 w N) :
    matrix_weight_condition_1 w (M * N) := by
  intro a b hab
  rw [mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rcases lt_or_ge (w a) (w c) with h | h
  · rw [hM a c h, zero_mul]
  · rw [hN c b (lt_of_le_of_lt h hab), mul_zero]

theorem weight_transform_mul {w : Fin n → ℤ} {M N : transform_compatible n K} (hM : matrix_weight_condition_1 w M) (hN : matrix_weight_condition_1 w N) :
    weight_transform w (M * N) = weight_transform w M * weight_transform w N := by
  ext a b
  simp only [weight_transform, of_apply, mul_apply]
  by_cases hab : w a = w b
  · rw [ite_eq_of_true hab]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases lt_trichotomy (w a) (w c) with h | h | h
    · rw [hM a c h, zero_mul, ite_of_not h.ne, zero_mul]
    · rw [ite_eq_of_true h, ite_eq_of_true (h.symm.trans hab)]
    · rw [hN c b (h.trans_eq hab), mul_zero, ite_of_not (h.trans_eq hab).ne, mul_zero]
  · rw [ite_of_not hab]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : w a = w c
    · by_cases h2 : w c = w b
      · exact absurd (h1.trans h2) hab
      · rw [ite_of_not h2, mul_zero]
    · rw [ite_of_not h1, zero_mul]

theorem weight_transform_add (w : Fin n → ℤ) (M N : transform_compatible n K) : weight_transform w (M + N) = weight_transform w M + weight_transform w N := by
  ext a b; simp only [weight_transform, of_apply, Matrix.add_apply]; split_ifs <;> simp

theorem weight_transform_scalar_matrix (w : Fin n → ℤ) (c : K) : weight_transform w (c • (1 : transform_compatible n K)) = c • 1 := by
  ext a b; simp only [weight_transform, of_apply, Matrix.smul_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

theorem scalar_identity_weight_condition (w : Fin n → ℤ) (c : K) : matrix_weight_condition_1 w (c • (1 : transform_compatible n K)) := by
  intro a b hab
  have : a ≠ b := fun e => by subst e; exact lt_irrefl _ hab
  simp [Matrix.smul_apply, one_apply, this]

theorem matrix_sandwich_mul {Q degree_filtration_ideal : transform_compatible n K} (hQ : Q * degree_filtration_ideal = 1) (X Y : transform_compatible n K) :
    degree_filtration_ideal * (X * Y) * Q = (degree_filtration_ideal * X * Q) * (degree_filtration_ideal * Y * Q) := by
  calc degree_filtration_ideal * (X * Y) * Q = degree_filtration_ideal * X * (Q * degree_filtration_ideal) * Y * Q := by rw [hQ, mul_one]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

theorem conjugation_cancel {Q degree_filtration_ideal : transform_compatible n K} (hQ : Q * degree_filtration_ideal = 1) (X : transform_compatible n K) : Q * (degree_filtration_ideal * X * Q) * degree_filtration_ideal = X := by
  calc Q * (degree_filtration_ideal * X * Q) * degree_filtration_ideal = (Q * degree_filtration_ideal) * X * (Q * degree_filtration_ideal) := by simp only [mul_assoc]
    _ = X := by rw [hQ, one_mul, mul_one]

def subspace_preserving_algebra {Q degree_filtration_ideal : transform_compatible n K} (hQ : Q * degree_filtration_ideal = 1) (hQ' : degree_filtration_ideal * Q = 1) (w : Fin n → ℤ)
    (s : Submodule K (complex_coordinate_condition n K)) : Subalgebra K (transform_compatible n K) where
  carrier := {X | matrix_weight_condition_1 w (degree_filtration_ideal * X * Q) ∧ ∀ v ∈ s, (Q * weight_transform w (degree_filtration_ideal * X * Q) * degree_filtration_ideal) *ᵥ v ∈ s}
  mul_mem' := by
    intro X Y hX hY
    refine ⟨?_, fun v wed_100 => ?_⟩
    · rw [matrix_sandwich_mul hQ]; exact weight_compatible_mul hX.1 hY.1
    · rw [matrix_sandwich_mul hQ, weight_transform_mul hX.1 hY.1]
      have e : Q * (weight_transform w (degree_filtration_ideal * X * Q) * weight_transform w (degree_filtration_ideal * Y * Q)) * degree_filtration_ideal =
          (Q * weight_transform w (degree_filtration_ideal * X * Q) * degree_filtration_ideal) * (Q * weight_transform w (degree_filtration_ideal * Y * Q) * degree_filtration_ideal) := by
        calc _ = Q * weight_transform w (degree_filtration_ideal * X * Q) * (degree_filtration_ideal * Q) * weight_transform w (degree_filtration_ideal * Y * Q) * degree_filtration_ideal := by
                rw [hQ', mul_one]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]
      rw [e, ← mulVec_mulVec]
      exact hX.2 _ (hY.2 v wed_100)
  add_mem' := by
    intro X Y hX hY
    have e : degree_filtration_ideal * (X + Y) * Q = degree_filtration_ideal * X * Q + degree_filtration_ideal * Y * Q := by rw [mul_add, add_mul]
    refine ⟨?_, fun v wed_100 => ?_⟩
    · intro a b hab; rw [e, Matrix.add_apply, hX.1 a b hab, hY.1 a b hab, add_zero]
    · rw [e, weight_transform_add, mul_add, add_mul, add_mulVec]
      exact s.add_mem (hX.2 v wed_100) (hY.2 v wed_100)
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    have e : degree_filtration_ideal * (c • (1 : transform_compatible n K)) * Q = c • 1 := by
      rw [mul_smul_comm, mul_one, smul_mul_assoc, hQ']
    refine ⟨?_, fun v wed_100 => ?_⟩
    · rw [e]; exact scalar_identity_weight_condition w c
    · rw [e, weight_transform_scalar_matrix, mul_smul_comm, mul_one, smul_mul_assoc, hQ, smul_mulVec, one_mulVec]
      exact s.smul_mem c wed_100

theorem diagonalization_of_eigenvector_columns {Q degree_filtration_ideal : transform_compatible n K} (hQ' : degree_filtration_ideal * Q = 1) (A : transform_compatible n K) (c : Fin n → K)
    (h : ∀ b, A *ᵥ (fun i => Q i b) = c b • fun i => Q i b) : degree_filtration_ideal * A * Q = diagonal c := by
  have e : A * Q = Q * diagonal c := by
    ext i b
    have := congrFun (h b) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_apply, this, mul_diagonal, mul_comm]
  rw [mul_assoc, e, ← mul_assoc, hQ', one_mul]

theorem ad_eigenvector_polynomial_action [CharZero K] {Q degree_filtration_ideal : transform_compatible n K} (hQ : Q * degree_filtration_ideal = 1) (w : Fin n → ℤ) (h : complex_coordinate_condition n K)
    (hD : degree_filtration_ideal * ad L K h * Q = diagonal fun b => (w b : K)) (i : ℤ) (x : complex_coordinate_condition n K)
    (hx : ad L K h *ᵥ x = (i : K) • x) :
    ∀ a b, (degree_filtration_ideal * ad L K x * Q) a b ≠ 0 → w a = w b + i := by
  have e := finite_scale_index.L.ad_mul_vec_eq_commutator (L := L) h x
  rw [hx, adjoint_smul_3] at e
  have e' := congrArg (fun X => degree_filtration_ideal * X * Q) e
  simp only [mul_sub, sub_mul, matrix_sandwich_mul hQ, hD, smul_mul_assoc, mul_smul_comm] at e'
  intro a b eva_108
  by_contra hc
  apply eva_108
  have := congrFun (congrFun e' a) b
  simp only [Matrix.smul_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, smul_eq_mul] at this
  have h0 : ((w a - w b - i : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have h1 : ((w a - w b - i : ℤ) : K) * (degree_filtration_ideal * ad L K x * Q) a b = 0 := by
    push_cast; linear_combination -this
  exact (mul_eq_zero.1 h1).resolve_left h0

end

section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K]

def transform_compatible_continuity_condition (X : transform_compatible n K) : Prop := ∀ x, X * ad L K x = ad L K (X *ᵥ x) * X

theorem matrix_condition_mul_2 {X Y : transform_compatible n K} (hX : transform_compatible_continuity_condition L X) (hY : transform_compatible_continuity_condition L Y) : transform_compatible_continuity_condition L (X * Y) := by
  intro x
  rw [mul_assoc, hY x, ← mul_assoc, hX, mul_assoc, mulVec_mulVec]

theorem identity_action_condition : transform_compatible_continuity_condition L (1 : transform_compatible n K) := fun x => by rw [one_mul, one_mulVec, mul_one]

theorem matrix_condition_pow {X : transform_compatible n K} (hX : transform_compatible_continuity_condition L X) (m : ℕ) : transform_compatible_continuity_condition L (X ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact identity_action_condition L
  | succ m ih => rw [pow_succ]; exact matrix_condition_mul_2 L ih hX

theorem matrix_condition_inverse_1 {X Y : transform_compatible n K} (hX : transform_compatible_continuity_condition L X) (h1 : X * Y = 1) (h2 : Y * X = 1) : transform_compatible_continuity_condition L Y := by
  intro x
  have e : X *ᵥ (Y *ᵥ x) = x := by rw [mulVec_mulVec, h1, one_mulVec]
  calc Y * ad L K x = Y * (ad L K (X *ᵥ (Y *ᵥ x)) * X) * Y := by
          rw [e]; simp only [mul_assoc, h1, mul_one]
    _ = Y * (X * ad L K (Y *ᵥ x)) * Y := by rw [hX]
    _ = ad L K (Y *ᵥ x) * Y := by rw [← mul_assoc Y X, h2, one_mul]

theorem exists_invertible_basis_matrix (v : Module.Basis (Fin n) K (complex_coordinate_condition n K)) :
    ∃ Q degree_filtration_ideal : transform_compatible n K, Q * degree_filtration_ideal = 1 ∧ degree_filtration_ideal * Q = 1 ∧ ∀ b, (fun i => Q i b) = v b :=
  ⟨(Pi.basisFun K (Fin n)).toMatrix v, v.toMatrix (Pi.basisFun K (Fin n)),
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _,
    fun b => by ext i; simp [Module.Basis.toMatrix_apply]⟩

theorem change_basis_cancel {Q degree_filtration_ideal : transform_compatible n K} (hQ' : degree_filtration_ideal * Q = 1) (D : transform_compatible n K) : degree_filtration_ideal * (Q * D * degree_filtration_ideal) * Q = D := by
  rw [show degree_filtration_ideal * (Q * D * degree_filtration_ideal) * Q = (degree_filtration_ideal * Q) * D * (degree_filtration_ideal * Q) by simp only [mul_assoc], hQ', one_mul, mul_one]

theorem diagonal_action_of_weight_basis [CharZero K] (v : Module.Basis (Fin n) K (complex_coordinate_condition n K)) (w : Fin n → ℤ) (h : complex_coordinate_condition n K)
    (wed_100 : ∀ b, ad L K h *ᵥ v b = (w b : K) • v b) (t : K) (ht : t ≠ 0) (lm : transform_compatible n K)
    (hlm : ∀ b, lm *ᵥ v b = (t ^ (w b)) • v b) : transform_compatible_continuity_condition L lm := by
  obtain ⟨Q, degree_filtration_ideal, hQ, hQ', hcol⟩ := exists_invertible_basis_matrix v
  have hD : degree_filtration_ideal * ad L K h * Q = diagonal fun b => (w b : K) :=
    diagonalization_of_eigenvector_columns hQ' _ _ fun b => by rw [hcol]; exact wed_100 b
  have hL : degree_filtration_ideal * lm * Q = diagonal fun b => t ^ (w b) :=
    diagonalization_of_eigenvector_columns hQ' _ _ fun b => by rw [hcol]; exact hlm b
  have key : ∀ c, lm * ad L K (v c) = ad L K (lm *ᵥ v c) * lm := by
    intro c
    rw [hlm c, adjoint_smul_3, ← conjugation_cancel hQ (lm * ad L K (v c)), ← conjugation_cancel hQ ((t ^ w c • ad L K (v c)) * lm)]
    congr 2
    rw [matrix_sandwich_mul hQ, matrix_sandwich_mul hQ, hL]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    have exists_weighted_homogeneous_monic_relation := ad_eigenvector_polynomial_action L hQ w h hD (w c) (v c) (wed_100 c)
    ext a b
    simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases hM : (degree_filtration_ideal * ad L K (v c) * Q) a b = 0
    · simp [hM]
    · rw [exists_weighted_homogeneous_monic_relation a b hM, zpow_add₀ ht]; ring
  let f : complex_coordinate_condition n K →ₗ[K] transform_compatible n K := LinearMap.mulLeft K lm ∘ₗ finite_scale_index.L.matrix_to_derivation_polynomial L K -
    (LinearMap.mulRight K lm ∘ₗ finite_scale_index.L.matrix_to_derivation_polynomial L K) ∘ₗ lm.mulVecLin
  have hf : f = 0 := v.ext fun c => by
    simp only [f, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mulVecLin_apply, ← finite_scale_index.L.ad_eq_structure_matrix, key c, sub_self, LinearMap.zero_apply]
  intro x
  have := LinearMap.congr_fun hf x
  simp only [f, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mulVecLin_apply, ← finite_scale_index.L.ad_eq_structure_matrix, LinearMap.zero_apply] at this
  exact sub_eq_zero.1 this

end

section
open Filter Topology
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [NormedField K]

theorem continuous_adjoint_mul_vec (x : complex_coordinate_condition n K) : Continuous fun M : transform_compatible n K => ad L K (M *ᵥ x) := by
  have e : ∀ v : complex_coordinate_condition n K, ad L K v = ∑ i, v i • (L.c i).map (Int.cast : ℤ → K) := fun v => rfl
  simp only [e]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)).smul continuous_const

theorem action_condition_of_diagonalization {Q degree_filtration_ideal : transform_compatible n K} (hQ : Q * degree_filtration_ideal = 1) (hQ' : degree_filtration_ideal * Q = 1) (w : Fin n → ℤ) (t : K) (ht : t ≠ 0)
    (mem_base_of_mem_dvr_localizations : ‖t‖ < 1) (lm : transform_compatible n K) (hL : degree_filtration_ideal * lm * Q = diagonal fun b => t ^ (w b)) (hlm : transform_compatible_continuity_condition L lm)
    (Y : transform_compatible n K) (hY : transform_compatible_continuity_condition L Y) (height_linear_forms_le : matrix_weight_condition_1 w (degree_filtration_ideal * Y * Q)) :
    transform_compatible_continuity_condition L (Q * weight_transform w (degree_filtration_ideal * Y * Q) * degree_filtration_ideal) := by
  set d : Fin n → K := fun b => t ^ (w b) with hd
  have has_matrix_derivative_at_ratio : ∀ b, d b ≠ 0 := fun b => zpow_ne_zero _ ht
  let Λ : ℕ → transform_compatible n K := fun m => Q * diagonal (fun b => (d b ^ m)⁻¹) * degree_filtration_ideal
  have h_loc_20746 : lm = Q * diagonal d * degree_filtration_ideal := by rw [← hL, conjugation_cancel hQ]
  have h_loc_22623 : ∀ D1 D2 : Fin n → K, Q * diagonal D1 * degree_filtration_ideal * (Q * diagonal D2 * degree_filtration_ideal) = Q * diagonal (D1 * D2) * degree_filtration_ideal := by
    intro D1 D2
    rw [show Q * diagonal D1 * degree_filtration_ideal * (Q * diagonal D2 * degree_filtration_ideal) = Q * (diagonal D1 * (degree_filtration_ideal * Q) * diagonal D2) * degree_filtration_ideal by
      simp only [mul_assoc], hQ', mul_one, diagonal_mul_diagonal]
    rfl
  have ten_101 : ∀ m : ℕ, lm ^ m = Q * diagonal (fun b => d b ^ m) * degree_filtration_ideal := by
    intro m
    induction m with
    | zero => simp [hQ]
    | succ m ih =>
      rw [pow_succ, ih, h_loc_20746, h_loc_22623]
      have e : ((fun b => d b ^ m) * d) = fun b => d b ^ (m + 1) := by
        funext b; simp only [Pi.mul_apply, pow_succ]
      rw [e]
  have h1 : ∀ m, lm ^ m * Λ m = 1 := by
    intro m
    rw [ten_101, h_loc_22623]
    have : ((fun b => d b ^ m) * fun b => (d b ^ m)⁻¹) = fun _ => (1 : K) := by
      funext b; exact mul_inv_cancel₀ (pow_ne_zero _ (has_matrix_derivative_at_ratio b))
    rw [this, diagonal_one, mul_one, hQ]
  have h2 : ∀ m, Λ m * lm ^ m = 1 := by
    intro m
    rw [ten_101, h_loc_22623]
    have : ((fun b => (d b ^ m)⁻¹) * fun b => d b ^ m) = fun _ => (1 : K) := by
      funext b; exact inv_mul_cancel₀ (pow_ne_zero _ (has_matrix_derivative_at_ratio b))
    rw [this, diagonal_one, mul_one, hQ]
  have hX : ∀ m, transform_compatible_continuity_condition L (lm ^ m * Y * Λ m) := fun m =>
    matrix_condition_mul_2 L (matrix_condition_mul_2 L (matrix_condition_pow L hlm m) hY) (matrix_condition_inverse_1 L (matrix_condition_pow L hlm m) (h1 m) (h2 m))
  have hpr : ∀ m, degree_filtration_ideal * (lm ^ m * Y * Λ m) * Q =
      diagonal (fun b => d b ^ m) * (degree_filtration_ideal * Y * Q) * diagonal (fun b => (d b ^ m)⁻¹) := by
    intro m
    rw [matrix_sandwich_mul hQ, matrix_sandwich_mul hQ, ten_101, change_basis_cancel hQ']
    simp only [Λ]
    rw [change_basis_cancel hQ']
  have hT : Tendsto (fun m => degree_filtration_ideal * (lm ^ m * Y * Λ m) * Q) atTop (𝓝 (weight_transform w (degree_filtration_ideal * Y * Q))) := by
    simp only [hpr]
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    simp only [diagonal_mul, mul_diagonal, weight_transform, of_apply]
    rcases lt_trichotomy (w a) (w b) with hab | hab | hab
    · rw [ite_of_not hab.ne, height_linear_forms_le a b hab]
      simp only [mul_zero, zero_mul]
      exact tendsto_const_nhds
    · rw [ite_eq_of_true hab]
      have e : ∀ m : ℕ, d a ^ m * (degree_filtration_ideal * Y * Q) a b * (d b ^ m)⁻¹ = (degree_filtration_ideal * Y * Q) a b := by
        intro m
        have : d a = d b := by simp only [hd, hab]
        rw [this, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (has_matrix_derivative_at_ratio b)), one_mul]
      simp only [e]
      exact tendsto_const_nhds
    · rw [ite_of_not hab.ne']
      obtain ⟨k, hk⟩ : ∃ k : ℕ, w a = w b + ((k + 1 : ℕ) : ℤ) := ⟨(w a - w b - 1).toNat, by omega⟩
      have e : ∀ m : ℕ, d a ^ m * (degree_filtration_ideal * Y * Q) a b * (d b ^ m)⁻¹ = (t ^ (k + 1)) ^ m * (degree_filtration_ideal * Y * Q) a b := by
        intro m
        have : d a = d b * t ^ (k + 1) := by simp only [hd, hk, zpow_add₀ ht, zpow_natCast]
        rw [this, mul_pow]
        field_simp [pow_ne_zero m (has_matrix_derivative_at_ratio b)]
      simp only [e]
      have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := t ^ (k + 1))
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) mem_base_of_mem_dvr_localizations (Nat.succ_ne_zero k))).mul_const ((degree_filtration_ideal * Y * Q) a b)
      simpa using this
  have hc : Continuous fun M : transform_compatible n K => Q * M * degree_filtration_ideal :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hX' : Tendsto (fun m => lm ^ m * Y * Λ m) atTop (𝓝 (Q * weight_transform w (degree_filtration_ideal * Y * Q) * degree_filtration_ideal)) := by
    have := (hc.tendsto _).comp hT
    simpa only [Function.comp_def, conjugation_cancel hQ] using this
  intro x
  have hFc : Continuous fun M : transform_compatible n K => M * ad L K x - ad L K (M *ᵥ x) * M :=
    (continuous_id.matrix_mul continuous_const).sub ((continuous_adjoint_mul_vec L x).matrix_mul continuous_id)
  have h_ne_77 := (hFc.tendsto _).comp hX'
  have h_loc_15268 : Tendsto (fun m => (lm ^ m * Y * Λ m) * ad L K x - ad L K ((lm ^ m * Y * Λ m) *ᵥ x) * (lm ^ m * Y * Λ m))
      atTop (𝓝 0) := by
    simp only [fun m => sub_eq_zero.2 (hX m x)]
    exact tendsto_const_nhds
  exact sub_eq_zero.1 (tendsto_nhds_unique h_ne_77 h_loc_15268)

end

section
variable {n : ℕ} {K : Type} [NormedField K]

theorem nat_cast_mul_product_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ (n : ℝ) * (a * b) :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ha hb)

theorem recursive_degree_bound_mul_1 {a b : ℝ} {X Y : transform_compatible n K} (ha : 0 ≤ a) (hX : recursive_degree_bound_1 a X) (hY : recursive_degree_bound_1 b Y) :
    recursive_degree_bound_1 ((n : ℝ) * (a * b)) (X * Y) := by
  intro i j
  rw [mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖X i k * Y k j‖ ≤ ∑ _k : Fin n, a * b := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]; exact mul_le_mul (hX i k) (hY k j) (norm_nonneg _) ha
    _ = (n : ℝ) * (a * b) := by simp

theorem matrix_bound_add_1 {a b : ℝ} {X Y : transform_compatible n K} (hX : recursive_degree_bound_1 a X) (hY : recursive_degree_bound_1 b Y) : recursive_degree_bound_1 (a + b) (X + Y) := fun i j => by
  rw [Matrix.add_apply]; exact (norm_add_le _ _).trans (add_le_add (hX i j) (hY i j))

theorem matrix_bound_mono_2 {a b : ℝ} {X : transform_compatible n K} (hX : recursive_degree_bound_1 a X) (hab : a ≤ b) : recursive_degree_bound_1 b X := fun i j => (hX i j).trans hab

theorem matrix_bound_sum_norms (X : transform_compatible n K) : recursive_degree_bound_1 (∑ i, ∑ j, ‖X i j‖) X := fun i j =>
  (Finset.single_le_sum (f := fun j => ‖X i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖X i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i))

theorem sum_matrix_entry_norms_nonneg (X : transform_compatible n K) : 0 ≤ ∑ i, ∑ j, ‖X i j‖ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem matrix_bound_weight_transform (w : Fin n → ℤ) {c : ℝ} {M : transform_compatible n K} (hc : 0 ≤ c) (hM : recursive_degree_bound_1 c M) : recursive_degree_bound_1 c (weight_transform w M) := fun a b => by
  simp only [weight_transform, of_apply]
  split_ifs with h
  · exact hM a b
  · simpa using hc

theorem matrix_bound_sum {ι : Type} (s : Finset ι) (c : ι → ℝ) (X : ι → transform_compatible n K) (h : ∀ i ∈ s, recursive_degree_bound_1 (c i) (X i)) :
    recursive_degree_bound_1 (∑ i ∈ s, c i) (∑ i ∈ s, X i) := fun a b => by
  rw [Matrix.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => h i hi a b)

theorem nilpotent_pow_dimension_eq_zero {F : Type} [Field F] (A : transform_compatible n F) (hA : IsNilpotent A) : A ^ n = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA
  have h2 : A.charpoly = Polynomial.X ^ Fintype.card (Fin n) := sub_eq_zero.1 h1.eq_zero
  have h3 := Matrix.aeval_self_charpoly A
  rw [h2, map_pow, Polynomial.aeval_X, Fintype.card_fin] at h3
  exact h3

theorem matrix_bound_nilpotent_exp [CharZero K] (A : transform_compatible n K) (hA : A ^ n = 0) : ∃ extend_local_section : ℝ, 0 ≤ extend_local_section ∧ ∀ (R : ℝ) (s : K), 1 ≤ R →
    ‖s‖ ≤ R → recursive_degree_bound_1 (extend_local_section * R ^ n) (IsNilpotent.exp (s • A)) := by
  let c : ℕ → ℝ := fun i => ‖(((i.factorial : ℚ)⁻¹ : ℚ) : K)‖ * ∑ p, ∑ q, ‖(A ^ i) p q‖
  have hc : ∀ i, 0 ≤ c i := fun i => mul_nonneg (norm_nonneg _) (sum_matrix_entry_norms_nonneg _)
  refine ⟨∑ i ∈ Finset.range n, c i, Finset.sum_nonneg fun i _ => hc i, fun R s hR hs => ?_⟩
  have hsn : (s • A) ^ n = 0 := by rw [smul_pow, hA, smul_zero]
  rw [IsNilpotent.exp_eq_sum hsn, Finset.sum_mul]
  refine matrix_bound_sum _ _ _ fun i hi => ?_
  intro p q
  rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, Rat.smul_def, smul_eq_mul, norm_mul, norm_mul, norm_pow]
  have hi' : i ≤ n := (Finset.mem_range.1 hi).le
  have h1 : ‖s‖ ^ i ≤ R ^ n :=
    (pow_le_pow_left₀ (norm_nonneg _) hs i).trans (pow_le_pow_right₀ hR hi')
  have h2 : ‖(A ^ i) p q‖ ≤ ∑ p, ∑ q, ‖(A ^ i) p q‖ := matrix_bound_sum_norms _ p q
  calc ‖(((i.factorial : ℚ)⁻¹ : ℚ) : K)‖ * (‖s‖ ^ i * ‖(A ^ i) p q‖)
      ≤ ‖(((i.factorial : ℚ)⁻¹ : ℚ) : K)‖ * (R ^ n * ∑ p, ∑ q, ‖(A ^ i) p q‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg (zero_le_one.trans hR) _))
          (norm_nonneg _)
    _ = c i * R ^ n := by simp only [c]; ring

theorem matrix_bound_diagonal_conjugation (w : Fin n → ℤ) (t : K) (ht : t ≠ 0) (mem_base_of_mem_dvr_localizations : ‖t‖ ≤ 1) (M : transform_compatible n K) (height_linear_forms_le : matrix_weight_condition_1 w M) (c : ℝ)
    (hc : recursive_degree_bound_1 c M) (m : ℕ) :
    recursive_degree_bound_1 (‖t‖ ^ m * c) (diagonal (fun b => (t ^ (w b)) ^ m) * M * diagonal (fun b => ((t ^ (w b)) ^ m)⁻¹) -
      weight_transform w M) := by
  intro a b
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc a b)
  have hm0 : 0 ≤ ‖t‖ ^ m * c := mul_nonneg (pow_nonneg (norm_nonneg _) _) hc0
  simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, weight_transform, of_apply]
  rcases lt_trichotomy (w a) (w b) with hab | hab | hab
  · rw [ite_of_not hab.ne, height_linear_forms_le a b hab]; simpa using hm0
  · rw [ite_eq_of_true hab, hab, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (zpow_ne_zero _ ht)), one_mul,
      sub_self, norm_zero]
    exact hm0
  · rw [ite_of_not hab.ne']
    obtain ⟨k, hk⟩ : ∃ k : ℕ, w a = w b + ((k + 1 : ℕ) : ℤ) := ⟨(w a - w b - 1).toNat, by omega⟩
    have e : (t ^ w a) ^ m * M a b * ((t ^ w b) ^ m)⁻¹ = (t ^ (k + 1)) ^ m * M a b := by
      rw [hk, zpow_add₀ ht, zpow_natCast, mul_pow]
      field_simp [pow_ne_zero m (zpow_ne_zero (w b) ht)]
    rw [e, sub_zero, norm_mul, norm_pow, norm_pow, ← pow_mul]
    exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) mem_base_of_mem_dvr_localizations (Nat.le_mul_of_pos_left m (Nat.succ_pos k)))
      (hc a b) (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)

end

section
variable {n : ℕ} (L : IntegralLieBracket n)

theorem weight_decomposition_of_inverse_basis {l : ℕ} [Fact l.Prime] (h Z : complex_coordinate_condition n ℚ_[l]) (𝔰 : Submodule ℚ_[l] (complex_coordinate_condition n ℚ_[l])) (T lam : transform_compatible n ℚ_[l])
    (e : ℕ) (he : 0 < e) {Q degree_filtration_ideal : transform_compatible n ℚ_[l]} (hQ : Q * degree_filtration_ideal = 1) (hQ' : degree_filtration_ideal * Q = 1) (w : Fin n → ℤ)
    (hD : degree_filtration_ideal * ad L ℚ_[l] h * Q = diagonal fun b => (w b : ℚ_[l]))
    (hL : degree_filtration_ideal * lam * Q = diagonal fun b => ((l : ℚ_[l]) ^ e) ^ (w b)) (homogeneous_pred : transform_compatible_continuity_condition L lam)
    (hT : ProductFieldAutomorphism L T) (h_loc_2794 : T *ᵥ h = h) (hTs : ∀ a ∈ 𝔰, T *ᵥ a = a) (int_109 : Z ∈ 𝔰)
    (h_loc_2587 : IsNilpotent (ad L ℚ_[l] Z)) :
    ∃ C : ℝ, ∀ ϑ : transform_compatible n ℚ_[l], ProductFieldAutomorphism L ϑ → recursive_degree_bound_1 1 ϑ → recursive_degree_bound_1 1 ϑ⁻¹ → ϑ ∈ subspace_preserving_algebra hQ hQ' w 𝔰 →
      ϑ⁻¹ ∈ subspace_preserving_algebra hQ hQ' w 𝔰 → ∀ (B : ℕ) (s : ℚ_[l]), ‖s‖ ≤ (l : ℝ) ^ B →
      recursive_degree_bound_1 C ((IsNilpotent.exp (s • ad L ℚ_[l] Z) * lam ^ (2 * n * B) * ϑ) * T *
        (IsNilpotent.exp (s • ad L ℚ_[l] Z) * lam ^ (2 * n * B) * ϑ)⁻¹) := by
  set t : ℚ_[l] := (l : ℚ_[l]) ^ e with h_arg_10601
  have level_ne_one : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hlo_200 : (0 : ℝ) < l := zero_lt_one.trans level_ne_one
  have hnl : ‖(l : ℚ_[l])‖ = (l : ℝ)⁻¹ := Padic.norm_p
  have hnt : ‖t‖ = ((l : ℝ)⁻¹) ^ e := by rw [h_arg_10601, norm_pow, hnl]
  have exc_101 : t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have h_loc_456 : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ level_ne_one
  have mem_base_of_mem_dvr_localizations : ‖t‖ < 1 := by rw [hnt]; exact pow_lt_one₀ (inv_nonneg.2 hlo_200.le) h_loc_456 he.ne'
  have core_of_structural_hypotheses : ‖t‖ ≤ (l : ℝ)⁻¹ := by
    rw [hnt]; exact pow_le_of_le_one (inv_nonneg.2 hlo_200.le) h_loc_456.le he.ne'
  have differential_condition : T * ad L ℚ_[l] h = ad L ℚ_[l] h * T := by have := hT.2 h; rwa [h_loc_2794] at this
  have h_loc_24393 : ∀ a b, w a ≠ w b → (degree_filtration_ideal * T * Q) a b = 0 := by
    intro a b hab
    have e1 := congrArg (fun X => degree_filtration_ideal * X * Q) differential_condition
    simp only [matrix_sandwich_mul hQ, hD] at e1
    have e2 := congrFun (congrFun e1 a) b
    simp only [mul_diagonal, diagonal_mul] at e2
    have h0 : ((w a : ℚ_[l]) - w b) ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hab
    have spe_100 : ((w a : ℚ_[l]) - w b) * (degree_filtration_ideal * T * Q) a b = 0 := by linear_combination -e2
    exact (mul_eq_zero.1 spe_100).resolve_left h0
  have h_mem_1251 : matrix_weight_condition_1 w (degree_filtration_ideal * T * Q) := fun a b hab => h_loc_24393 a b hab.ne
  have h_loc_11922 : weight_transform w (degree_filtration_ideal * T * Q) = degree_filtration_ideal * T * Q := by
    ext a b; simp only [weight_transform, of_apply]
    split_ifs with hab
    · rfl
    · exact (h_loc_24393 a b hab).symm
  obtain ⟨extend_local_section, hCE, hE⟩ := matrix_bound_nilpotent_exp (ad L ℚ_[l] Z) (nilpotent_pow_dimension_eq_zero _ h_loc_2587)
  have h_loc_16318 := sum_matrix_entry_norms_nonneg Q
  have h_loc_21667 := sum_matrix_entry_norms_nonneg degree_filtration_ideal
  have h_loc_6340 := sum_matrix_entry_norms_nonneg T
  set differential_coefficient_eval := ∑ i, ∑ j, ‖Q i j‖
  set h_loc_10032 := ∑ i, ∑ j, ‖degree_filtration_ideal i j‖
  set eq_zero_of_forall_lie_eq_zero := ∑ i, ∑ j, ‖T i j‖
  have hc1 : 0 ≤ (n : ℝ) * (n * (n * (h_loc_10032 * 1) * eq_zero_of_forall_lie_eq_zero) * 1) :=
    nat_cast_mul_product_nonneg (nat_cast_mul_product_nonneg (nat_cast_mul_product_nonneg h_loc_21667 zero_le_one) h_loc_6340) zero_le_one
  set weierstrass_coordinate_data : ℝ := (n : ℝ) * ((n : ℝ) * ((n : ℝ) * ((n : ℝ) * (h_loc_10032 * 1) * eq_zero_of_forall_lie_eq_zero) * 1) * differential_coefficient_eval)
  have h_le_7130 : 0 ≤ weierstrass_coordinate_data := nat_cast_mul_product_nonneg hc1 h_loc_16318
  set K1 : ℝ := (n : ℝ) * ((n : ℝ) * (differential_coefficient_eval * weierstrass_coordinate_data) * h_loc_10032)
  have hK1 : 0 ≤ K1 := nat_cast_mul_product_nonneg (nat_cast_mul_product_nonneg h_loc_16318 h_le_7130) h_loc_21667
  refine ⟨K1 + (n : ℝ) * ((n : ℝ) * (extend_local_section * K1) * extend_local_section), ?_⟩
  intro ϑ theta_pos_1 hb1 hb2 h_mem_627 h_arg_5680 B s hs
  set R : ℝ := (l : ℝ) ^ B with h_loc_18331
  have hR : 1 ≤ R := one_le_pow₀ level_ne_one.le
  set m := 2 * n * B with hm
  set A := ad L ℚ_[l] Z
  have hAn : A ^ n = 0 := nilpotent_pow_dimension_eq_zero _ h_loc_2587
  have hnil : IsNilpotent (s • A) := ⟨n, by rw [smul_pow, hAn, smul_zero]⟩
  set E := IsNilpotent.exp (s • A)
  set E' := IsNilpotent.exp (-(s • A))
  have h_loc_108 : E * E' = 1 := IsNilpotent.exp_mul_exp_neg_self hnil
  have h_loc_3752 : recursive_degree_bound_1 (extend_local_section * R ^ n) E := hE R s hR hs
  have h_loc_5138 : recursive_degree_bound_1 (extend_local_section * R ^ n) E' := by
    show recursive_degree_bound_1 _ (IsNilpotent.exp (-(s • A)))
    rw [← neg_smul]; exact hE R (-s) hR (by rwa [norm_neg])
  have h_loc_1012 : IsUnit ϑ.det := (Matrix.isUnit_iff_isUnit_det ϑ).1 theta_pos_1.1
  have h_loc_519 : ϑ * ϑ⁻¹ = 1 := Matrix.mul_nonsing_inv ϑ h_loc_1012
  have h_loc_18122 : ϑ⁻¹ * ϑ = 1 := Matrix.nonsing_inv_mul ϑ h_loc_1012
  set d : Fin n → ℚ_[l] := fun b => t ^ (w b) with hd
  have has_matrix_derivative_at_ratio : ∀ b, d b ≠ 0 := fun b => zpow_ne_zero _ exc_101
  have h_loc_20746 : lam = Q * diagonal d * degree_filtration_ideal := by rw [← hL, conjugation_cancel hQ]
  have h_loc_22623 : ∀ D1 D2 : Fin n → ℚ_[l], Q * diagonal D1 * degree_filtration_ideal * (Q * diagonal D2 * degree_filtration_ideal) = Q * diagonal (D1 * D2) * degree_filtration_ideal := by
    intro D1 D2
    rw [show Q * diagonal D1 * degree_filtration_ideal * (Q * diagonal D2 * degree_filtration_ideal) = Q * (diagonal D1 * (degree_filtration_ideal * Q) * diagonal D2) * degree_filtration_ideal by
      simp only [mul_assoc], hQ', mul_one, diagonal_mul_diagonal]
    rfl
  have ten_101 : lam ^ m = Q * diagonal (fun b => d b ^ m) * degree_filtration_ideal := by
    induction m with
    | zero => simp [hQ]
    | succ k ih =>
      rw [pow_succ, ih, h_loc_20746, h_loc_22623]
      have finite_prime_condition_of_max_valuation_diff : ((fun b => d b ^ k) * d) = fun b => d b ^ (k + 1) := by
        funext b; simp only [Pi.mul_apply, pow_succ]
      rw [finite_prime_condition_of_max_valuation_diff]
  set Λ := Q * diagonal (fun b => (d b ^ m)⁻¹) * degree_filtration_ideal
  have h1 : lam ^ m * Λ = 1 := by
    rw [ten_101, h_loc_22623]
    have integral_polynomial_hypothesis_of_aux_conditions : ((fun b => d b ^ m) * fun b => (d b ^ m)⁻¹) = fun _ => (1 : ℚ_[l]) := by
      funext b; exact mul_inv_cancel₀ (pow_ne_zero _ (has_matrix_derivative_at_ratio b))
    rw [integral_polynomial_hypothesis_of_aux_conditions, diagonal_one, mul_one, hQ]
  have h_le_4874 : (E * lam ^ m * ϑ)⁻¹ = ϑ⁻¹ * (Λ * E') := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv h1, Matrix.inv_eq_right_inv h_loc_108]
  rw [h_le_4874]
  set Y := ϑ * T * ϑ⁻¹ with h_loc_21456
  have e1 : E * lam ^ m * ϑ * T * (ϑ⁻¹ * (Λ * E')) = E * (lam ^ m * Y * Λ) * E' := by
    simp only [h_loc_21456, mul_assoc]
  rw [e1]
  have h_loc_3247 : transform_compatible_continuity_condition L ϑ := theta_pos_1.2
  have h_loc_4002 : transform_compatible_continuity_condition L ϑ⁻¹ := matrix_condition_inverse_1 L h_loc_3247 h_loc_519 h_loc_18122
  have h_loc_4738 : transform_compatible_continuity_condition L Y := matrix_condition_mul_2 L (matrix_condition_mul_2 L h_loc_3247 hT.2) h_loc_4002
  have h_loc_22653 : degree_filtration_ideal * Y * Q = (degree_filtration_ideal * ϑ * Q) * (degree_filtration_ideal * T * Q) * (degree_filtration_ideal * ϑ⁻¹ * Q) := by
    simp only [h_loc_21456, matrix_sandwich_mul hQ]
  have h_loc_1468 : matrix_weight_condition_1 w (degree_filtration_ideal * Y * Q) := by
    rw [h_loc_22653]; exact weight_compatible_mul (weight_compatible_mul h_mem_627.1 h_mem_1251) h_arg_5680.1
  set pol_105 := Q * weight_transform w (degree_filtration_ideal * Y * Q) * degree_filtration_ideal with h_arg_2106
  have h_loc_14701 : transform_compatible_continuity_condition L pol_105 := action_condition_of_diagonalization L hQ hQ' w t exc_101 mem_base_of_mem_dvr_localizations lam hL homogeneous_pred Y h_loc_4738 h_loc_1468
  set z := Q * weight_transform w (degree_filtration_ideal * ϑ * Q) * degree_filtration_ideal
  set z' := Q * weight_transform w (degree_filtration_ideal * ϑ⁻¹ * Q) * degree_filtration_ideal
  have h_loc_5956 : pol_105 = z * T * z' := by
    have eval_zero_combination_eq_sq : z * T * z' = Q * (weight_transform w (degree_filtration_ideal * ϑ * Q) * (degree_filtration_ideal * T * Q) * weight_transform w (degree_filtration_ideal * ϑ⁻¹ * Q)) * degree_filtration_ideal := by
      simp only [z, z', mul_assoc]
    rw [eval_zero_combination_eq_sq, h_arg_2106, h_loc_22653, weight_transform_mul (weight_compatible_mul h_mem_627.1 h_mem_1251) h_arg_5680.1, weight_transform_mul h_mem_627.1 h_mem_1251, h_loc_11922]
  have h_loc_20426 : z * z' = 1 := by
    have h_loc_14860 : z * z' = Q * (weight_transform w (degree_filtration_ideal * ϑ * Q) * weight_transform w (degree_filtration_ideal * ϑ⁻¹ * Q)) * degree_filtration_ideal := by
      calc z * z' = Q * weight_transform w (degree_filtration_ideal * ϑ * Q) * (degree_filtration_ideal * Q) * weight_transform w (degree_filtration_ideal * ϑ⁻¹ * Q) * degree_filtration_ideal := by
            simp only [z, z', mul_assoc]
        _ = _ := by rw [hQ', mul_one]; simp only [mul_assoc]
    have differential_control_of_integrality := weight_transform_scalar_matrix w (1 : ℚ_[l])
    rw [one_smul] at differential_control_of_integrality
    rw [h_loc_14860, ← weight_transform_mul h_mem_627.1 h_arg_5680.1, ← matrix_sandwich_mul hQ, h_loc_519, mul_one, hQ', differential_control_of_integrality, mul_one, hQ]
  have h_loc_10629 : pol_105 *ᵥ Z = Z := by
    have h_mem_182 : z' *ᵥ Z ∈ 𝔰 := h_arg_5680.2 Z int_109
    rw [h_loc_5956, ← mulVec_mulVec, ← mulVec_mulVec, hTs _ h_mem_182, mulVec_mulVec, h_loc_20426, one_mulVec]
  have hcomm : Commute pol_105 A := by
    show pol_105 * A = A * pol_105
    rw [h_loc_14701 Z, h_loc_10629]
  have h_loc_2421 : Commute pol_105 E := by
    show Commute pol_105 (IsNilpotent.exp (s • A))
    rw [IsNilpotent.exp_eq_sum (k := n) (by rw [smul_pow, hAn, smul_zero])]
    exact Commute.sum_right _ _ _ fun i _ => ((hcomm.smul_right s).pow_right i).smul_right _
  set h_loc_8093 := lam ^ m * Y * Λ with h_arg_7685
  have hXm : h_loc_8093 = pol_105 + Q * (degree_filtration_ideal * h_loc_8093 * Q - weight_transform w (degree_filtration_ideal * Y * Q)) * degree_filtration_ideal := by
    rw [mul_sub, sub_mul, conjugation_cancel hQ]; exact (add_sub_cancel _ _).symm
  have hsplit : E * h_loc_8093 * E' = pol_105 + E * (Q * (degree_filtration_ideal * h_loc_8093 * Q - weight_transform w (degree_filtration_ideal * Y * Q)) * degree_filtration_ideal) * E' := by
    conv_lhs => rw [hXm]
    rw [mul_add, add_mul, ← h_loc_2421.eq, mul_assoc pol_105, h_loc_108, mul_one]
  rw [hsplit]
  have h_loc_4612 : recursive_degree_bound_1 weierstrass_coordinate_data (degree_filtration_ideal * Y * Q) := by
    rw [show degree_filtration_ideal * Y * Q = degree_filtration_ideal * ϑ * T * ϑ⁻¹ * Q by simp only [h_loc_21456, mul_assoc]]
    exact recursive_degree_bound_mul_1 hc1 (recursive_degree_bound_mul_1 (nat_cast_mul_product_nonneg (nat_cast_mul_product_nonneg h_loc_21667 zero_le_one) h_loc_6340)
      (recursive_degree_bound_mul_1 (nat_cast_mul_product_nonneg h_loc_21667 zero_le_one) (recursive_degree_bound_mul_1 h_loc_21667 (matrix_bound_sum_norms degree_filtration_ideal) hb1) (matrix_bound_sum_norms T)) hb2) (matrix_bound_sum_norms Q)
  have h_loc_22318 : recursive_degree_bound_1 K1 pol_105 :=
    recursive_degree_bound_mul_1 (nat_cast_mul_product_nonneg h_loc_16318 h_le_7130) (recursive_degree_bound_mul_1 h_loc_16318 (matrix_bound_sum_norms Q) (matrix_bound_weight_transform w h_le_7130 h_loc_4612)) (matrix_bound_sum_norms degree_filtration_ideal)
  have h_lt_505 : 0 ≤ ‖t‖ ^ m := pow_nonneg (norm_nonneg _) _
  have hpr : degree_filtration_ideal * h_loc_8093 * Q = diagonal (fun b => d b ^ m) * (degree_filtration_ideal * Y * Q) * diagonal (fun b => (d b ^ m)⁻¹) := by
    rw [h_arg_7685, matrix_sandwich_mul hQ, matrix_sandwich_mul hQ, ten_101, change_basis_cancel hQ', change_basis_cancel hQ']
  have h_loc_20842 : recursive_degree_bound_1 (‖t‖ ^ m * weierstrass_coordinate_data) (degree_filtration_ideal * h_loc_8093 * Q - weight_transform w (degree_filtration_ideal * Y * Q)) := by
    rw [hpr]; exact matrix_bound_diagonal_conjugation w t exc_101 mem_base_of_mem_dvr_localizations.le _ h_loc_1468 weierstrass_coordinate_data h_loc_4612 m
  have h_le_6269 := recursive_degree_bound_mul_1 (nat_cast_mul_product_nonneg h_loc_16318 (mul_nonneg h_lt_505 h_le_7130)) (recursive_degree_bound_mul_1 h_loc_16318 (matrix_bound_sum_norms Q) h_loc_20842) (matrix_bound_sum_norms degree_filtration_ideal)
  have h_ne_zero_699 : 0 ≤ (n : ℝ) * ((n : ℝ) * (differential_coefficient_eval * (‖t‖ ^ m * weierstrass_coordinate_data)) * h_loc_10032) :=
    nat_cast_mul_product_nonneg (nat_cast_mul_product_nonneg h_loc_16318 (mul_nonneg h_lt_505 h_le_7130)) h_loc_21667
  have h_le_6110 : 0 ≤ extend_local_section * R ^ n := mul_nonneg hCE (pow_nonneg (zero_le_one.trans hR) _)
  have h_loc_12639 := recursive_degree_bound_mul_1 (nat_cast_mul_product_nonneg h_le_6110 h_ne_zero_699) (recursive_degree_bound_mul_1 h_le_6110 h_loc_3752 h_le_6269) h_loc_5138
  refine matrix_bound_mono_2 (matrix_bound_add_1 h_loc_22318 h_loc_12639) (add_le_add le_rfl ?_)
  have h_loc_4634 : R ^ n * R ^ n = (l : ℝ) ^ m := by
    rw [h_loc_18331, ← pow_mul, ← pow_add, hm]; congr 1; ring
  have hρ : ‖t‖ ^ m * (R ^ n * R ^ n) ≤ 1 := by
    rw [h_loc_4634]
    calc ‖t‖ ^ m * (l : ℝ) ^ m ≤ ((l : ℝ)⁻¹) ^ m * (l : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) core_of_structural_hypotheses m) (pow_nonneg hlo_200.le _)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hlo_200.ne', one_pow]
  have hfac : 0 ≤ (n : ℝ) * ((n : ℝ) * (extend_local_section * K1) * extend_local_section) := nat_cast_mul_product_nonneg (nat_cast_mul_product_nonneg hCE hK1) hCE
  calc (n : ℝ) * ((n : ℝ) * (extend_local_section * R ^ n * ((n : ℝ) * ((n : ℝ) * (differential_coefficient_eval * (‖t‖ ^ m * weierstrass_coordinate_data)) * h_loc_10032))) * (extend_local_section * R ^ n))
      = (n : ℝ) * ((n : ℝ) * (extend_local_section * K1) * extend_local_section) * (‖t‖ ^ m * (R ^ n * R ^ n)) := by simp only [K1]; ring
    _ ≤ (n : ℝ) * ((n : ℝ) * (extend_local_section * K1) * extend_local_section) * 1 := mul_le_mul_of_nonneg_left hρ hfac
    _ = _ := mul_one _

end

section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] [CharZero K]

theorem exists_adapted_weight_basis {Q degree_filtration_ideal : transform_compatible n K} (hQ : Q * degree_filtration_ideal = 1) (hQ' : degree_filtration_ideal * Q = 1) (w : Fin n → ℤ)
    (s : Submodule K (complex_coordinate_condition n K)) (X : transform_compatible n K) :
    X ∈ subspace_preserving_algebra hQ hQ' w s ↔ (matrix_weight_condition_1 w (degree_filtration_ideal * X * Q) ∧ ∀ v ∈ s, (Q * weight_transform w (degree_filtration_ideal * X * Q) * degree_filtration_ideal) *ᵥ v ∈ s) :=
  Iff.rfl

theorem weight_component_of_vector {Q degree_filtration_ideal : transform_compatible n K} (hQ : Q * degree_filtration_ideal = 1) (hQ' : degree_filtration_ideal * Q = 1) (w : Fin n → ℤ) (h : complex_coordinate_condition n K)
    (hD : degree_filtration_ideal * ad L K h * Q = diagonal fun b => (w b : K)) (s : Submodule K (complex_coordinate_condition n K)) (x : complex_coordinate_condition n K)
    (hx : ad L K h *ᵥ x = ((0 : ℤ) : K) • x) (hxn : ∀ b ∈ s, ad L K b *ᵥ x ∈ s) :
    ad L K x ∈ subspace_preserving_algebra hQ hQ' w s := by
  have exists_weighted_homogeneous_monic_relation := ad_eigenvector_polynomial_action L hQ w h hD 0 x hx
  have hm : weight_transform w (degree_filtration_ideal * ad L K x * Q) = degree_filtration_ideal * ad L K x * Q := by
    ext a b; simp only [weight_transform, of_apply]
    split_ifs with hab
    · rfl
    · by_contra eva_108
      exact hab (by have := exists_weighted_homogeneous_monic_relation a b (Ne.symm eva_108); omega)
  rw [exists_adapted_weight_basis]
  refine ⟨fun a b hab => ?_, fun v wed_100 => ?_⟩
  · by_contra eva_108
    have := exists_weighted_homogeneous_monic_relation a b eva_108
    omega
  · rw [hm, conjugation_cancel hQ, finite_scale_index.L.ad_mul_vec_eq_neg_swap]
    exact s.neg_mem (hxn v wed_100)

theorem positive_weight_subspace_condition {Q degree_filtration_ideal : transform_compatible n K} (hQ : Q * degree_filtration_ideal = 1) (hQ' : degree_filtration_ideal * Q = 1) (w : Fin n → ℤ) (h : complex_coordinate_condition n K)
    (hD : degree_filtration_ideal * ad L K h * Q = diagonal fun b => (w b : K)) (s : Submodule K (complex_coordinate_condition n K)) (i : ℤ) (hi : 0 < i)
    (x : complex_coordinate_condition n K) (hx : ad L K h *ᵥ x = (i : K) • x) : ad L K x ∈ subspace_preserving_algebra hQ hQ' w s := by
  have exists_weighted_homogeneous_monic_relation := ad_eigenvector_polynomial_action L hQ w h hD i x hx
  have hm : weight_transform w (degree_filtration_ideal * ad L K x * Q) = 0 := by
    ext a b; simp only [weight_transform, of_apply, Matrix.zero_apply]
    split_ifs with hab
    · by_contra eva_108
      have := exists_weighted_homogeneous_monic_relation a b eva_108
      omega
    · rfl
  rw [exists_adapted_weight_basis]
  refine ⟨fun a b hab => ?_, fun v _ => ?_⟩
  · by_contra eva_108
    have := exists_weighted_homogeneous_monic_relation a b eva_108
    omega
  · rw [hm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec]
    exact s.zero_mem

end

theorem analytic_continuation_bound : iterate_continuity_condition := by
  intro n L l _ h Z 𝔰 T lam e he hfx homogeneous_pred hT hTs int_109 h_loc_2587
  obtain ⟨v, w, hw⟩ := exists_integral_weight_eigenbasis L h hfx
  have wed_100 : ∀ b, ad L ℚ_[l] h *ᵥ v b = (w b : ℚ_[l]) • v b := fun b => Module.End.mem_eigenspace_iff.1 (hw b)
  obtain ⟨Q, degree_filtration_ideal, hQ, hQ', hcol⟩ := exists_invertible_basis_matrix v
  have hD : degree_filtration_ideal * ad L ℚ_[l] h * Q = diagonal fun b => (w b : ℚ_[l]) :=
    diagonalization_of_eigenvector_columns hQ' _ _ fun b => by rw [hcol]; exact wed_100 b
  have hlv : ∀ b, lam *ᵥ v b = ((l : ℚ_[l]) ^ e) ^ (w b) • v b := fun b => homogeneous_pred (w b) (v b) (hw b)
  have hL : degree_filtration_ideal * lam * Q = diagonal fun b => ((l : ℚ_[l]) ^ e) ^ (w b) :=
    diagonalization_of_eigenvector_columns hQ' _ _ fun b => by rw [hcol]; exact hlv b
  have h_loc_18703 : transform_compatible_continuity_condition L lam :=
    diagonal_action_of_weight_basis L v w h wed_100 _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) lam hlv
  have h_loc_2794 : T *ᵥ h = h := hTs h (Set.mem_insert _ _)
  have h_lt_319 : ∀ a ∈ 𝔰, T *ᵥ a = a := fun a ha => hTs a (Set.mem_insert_of_mem _ ha)
  obtain ⟨C, hC⟩ := weight_decomposition_of_inverse_basis L h Z 𝔰 T lam e he hQ hQ' w hD hL h_loc_18703 hT h_loc_2794 h_lt_319 int_109 h_loc_2587
  have hS : (wt L h 0 ⊓ exists_spanning_field_generators L 𝔰 ⊔ ⨆ i > 0, wt L h i) ≤
      (Subalgebra.toSubmodule (subspace_preserving_algebra hQ hQ' w 𝔰)).comap (finite_scale_index.L.matrix_to_derivation_polynomial L ℚ_[l]) := by
    refine sup_le ?_ (iSup₂_le fun i hi => ?_)
    · intro x hx
      rw [Submodule.mem_inf] at hx
      have hx0 : ad L ℚ_[l] h *ᵥ x = ((0 : ℤ) : ℚ_[l]) • x := Module.End.mem_eigenspace_iff.1 hx.1
      have hxn : ∀ b ∈ 𝔰, ad L ℚ_[l] b *ᵥ x ∈ 𝔰 := by
        intro b hb
        have h2 := hx.2
        simp only [exists_spanning_field_generators, Submodule.mem_iInf] at h2
        exact h2 b hb
      show finite_scale_index.L.matrix_to_derivation_polynomial L ℚ_[l] x ∈ subspace_preserving_algebra hQ hQ' w 𝔰
      rw [← finite_scale_index.L.ad_eq_structure_matrix]
      exact weight_component_of_vector L hQ hQ' w h hD 𝔰 x hx0 hxn
    · intro x hx
      have hxi : ad L ℚ_[l] h *ᵥ x = (i : ℚ_[l]) • x := Module.End.mem_eigenspace_iff.1 hx
      show finite_scale_index.L.matrix_to_derivation_polynomial L ℚ_[l] x ∈ subspace_preserving_algebra hQ hQ' w 𝔰
      rw [← finite_scale_index.L.ad_eq_structure_matrix]
      exact positive_weight_subspace_condition L hQ hQ' w h hD 𝔰 i hi x hxi
  have hsub : Algebra.adjoin ℚ_[l] (ad L ℚ_[l] '' ↑(wt L h 0 ⊓ exists_spanning_field_generators L 𝔰 ⊔ ⨆ i > 0, wt L h i)) ≤
      subspace_preserving_algebra hQ hQ' w 𝔰 := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩
    have h3 := hS hx
    rw [Submodule.mem_comap, ← finite_scale_index.L.ad_eq_structure_matrix] at h3
    exact h3
  refine ⟨C, fun ϑ hK hadj B s hs => ?_⟩
  exact hC ϑ hK.1 hK.2.1 hK.2.2 (hsub (hadj ϑ (Set.mem_insert _ _)))
    (hsub (hadj ϑ⁻¹ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) B s (by exact_mod_cast hs)

end finite_scale_index.E7
