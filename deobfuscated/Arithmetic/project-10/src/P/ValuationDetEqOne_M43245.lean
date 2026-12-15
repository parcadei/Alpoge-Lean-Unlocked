module
public import P.ModularMatrix_M26446

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace level_slash_stabilizer_condition

open EisensteinSeries Filter Topology Matrix

abbrev finite_pattern_type (M : ℕ) : Type :=
  {v : Fin 2 → ℤ // v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}

theorem mod_eq_sign_iff_zmod (M : ℕ) (x : ℤ) :
    (x ≡ 1 [ZMOD M] ∨ x ≡ -1 [ZMOD M]) ↔ ((x : ZMod M) = 1 ∨ (x : ZMod M) = -1) := by
  simp [← ZMod.intCast_eq_intCast_iff]

theorem slash_level_eq_eisenstein_sum (M : ℕ) (σ : SL(2, ℤ)) (τ : ℍ) :
    (level_modular_function M ∣[(4 : ℤ)] σ) τ = ∑' v : finite_pattern_type M, eisSummand 4 (v.1 ᵥ* σ) τ := by
  rw [ModularForm.SL_slash_apply, level_modular_function, ← tsum_mul_right]
  congr 1
  ext v
  have h := zpow_ne_zero (4 : ℤ) (denom_ne_zero σ τ)
  rw [eisSummand_SL2_apply, mul_comm _ (eisSummand 4 _ τ), mul_assoc, ← zpow_add₀ (denom_ne_zero σ τ)]
  simp

def upper_half_plane_point_2 (n : ℕ) : ℍ :=
  UpperHalfPlane.mk (((n : ℂ) + 1) * Complex.I) (by simp; positivity)

theorem norm_eisenstein_summand_four (w : Fin 2 → ℤ) (τ : ℍ) :
    ‖eisSummand 4 w τ‖ = (Complex.normSq ((w 0 : ℂ) * τ + w 1) ^ 2)⁻¹ := by
  rw [eisSummand, norm_zpow, Complex.normSq_eq_norm_sq, _root_.zpow_neg]
  congr 1
  norm_cast
  ring

theorem norm_sq_imaginary_lattice_point (w : Fin 2 → ℤ) (n : ℕ) :
    Complex.normSq ((w 0 : ℂ) * upper_half_plane_point_2 n + w 1) = (w 1 : ℝ) ^ 2 + ((w 0 : ℝ) * (n + 1)) ^ 2 := by
  simp [upper_half_plane_point_2, Complex.normSq_apply]
  ring

theorem eis_summand_norm_le_initial (w : Fin 2 → ℤ) (n : ℕ) :
    ‖eisSummand 4 w (upper_half_plane_point_2 n)‖ ≤ ‖eisSummand 4 w (upper_half_plane_point_2 0)‖ := by
  rw [norm_eisenstein_summand_four, norm_eisenstein_summand_four, norm_sq_imaginary_lattice_point, norm_sq_imaginary_lattice_point]
  simp only [Nat.cast_zero, zero_add, mul_one]
  by_cases h : w = 0
  · simp [h]
  have hw : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra! hw
    exact h (funext fun i => by fin_cases i <;> simp [hw.1, hw.2])
  have hpos : 0 < (w 1 : ℝ) ^ 2 + (w 0 : ℝ) ^ 2 := by
    rcases hw with hw | hw
    · have : (0 : ℝ) < (w 0 : ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg (w 1 : ℝ)]
    · have : (0 : ℝ) < (w 1 : ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg (w 0 : ℝ)]
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_left₀ hpos.le
  have : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp
  nlinarith [sq_nonneg (w 0 : ℝ), mul_le_mul_of_nonneg_left this (sq_nonneg (w 0 : ℝ))]

noncomputable def frame_evaluation_point (w : Fin 2 → ℤ) : ℝ :=
  if w 0 = 0 then ((w 1 : ℝ) ^ 4)⁻¹ else 0

theorem eis_summand_tendsto_frame_value (w : Fin 2 → ℤ) :
    Tendsto (fun n => eisSummand 4 w (upper_half_plane_point_2 n)) atTop (𝓝 (frame_evaluation_point w : ℂ)) := by
  by_cases h : w 0 = 0
  · simp [eisSummand, frame_evaluation_point, h, _root_.zpow_neg]
  simp only [frame_evaluation_point, h, ↓reduceIte, Complex.ofReal_zero]
  apply squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [norm_eisenstein_summand_four, norm_sq_imaginary_lattice_point]
  have h1 : (1 : ℝ) ≤ (w 0 : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ w 0 ^ 2 := by nlinarith [Int.one_le_abs h, sq_abs (w 0)]
    exact_mod_cast this
  have h2 : (n : ℝ) + 1 ≤ (w 1 : ℝ) ^ 2 + ((w 0 : ℝ) * (n + 1)) ^ 2 := by
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith [sq_nonneg (w 1 : ℝ), mul_le_mul_of_nonneg_right h1 (sq_nonneg ((n : ℝ) + 1))]
  rw [one_div]
  apply inv_anti₀ (by positivity)
  nlinarith [sq_nonneg ((w 1 : ℝ) ^ 2 + ((w 0 : ℝ) * (n + 1)) ^ 2)]

theorem vec_mul_sl_injective (σ : SL(2, ℤ)) :
    Function.Injective fun w : Fin 2 → ℤ => w ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro a b h
  have := congrArg (fun w => w ᵥ* ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) h
  simp only [Matrix.vecMul_vecMul] at this
  rwa [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.vecMul_one, Matrix.vecMul_one] at this

theorem summable_norm_eisenstein_transform (M : ℕ) (σ : SL(2, ℤ)) :
    Summable fun v : finite_pattern_type M => ‖eisSummand 4 (v.1 ᵥ* σ) (upper_half_plane_point_2 0)‖ :=
  (summable_norm_eisSummand (k := 4) (by norm_num) (upper_half_plane_point_2 0)).comp_injective
    ((vec_mul_sl_injective σ).comp Subtype.val_injective)

theorem frame_value_le_initial_norm (w : Fin 2 → ℤ) : frame_evaluation_point w ≤ ‖eisSummand 4 w (upper_half_plane_point_2 0)‖ := by
  rw [frame_evaluation_point]
  split_ifs with h
  · rw [norm_eisenstein_summand_four, norm_sq_imaginary_lattice_point, h]
    apply le_of_eq
    push_cast
    ring
  · exact norm_nonneg _

theorem frame_evaluation_nonneg (w : Fin 2 → ℤ) : 0 ≤ frame_evaluation_point w := by
  rw [frame_evaluation_point]
  split_ifs <;> positivity

noncomputable def modular_matrix_weight (M : ℕ) (σ : SL(2, ℤ)) : ℝ :=
  ∑' v : finite_pattern_type M, frame_evaluation_point (v.1 ᵥ* σ)

theorem summable_frame_values (M : ℕ) (σ : SL(2, ℤ)) :
    Summable fun v : finite_pattern_type M => frame_evaluation_point (v.1 ᵥ* σ) :=
  (summable_norm_eisenstein_transform M σ).of_nonneg_of_le (fun _ => frame_evaluation_nonneg _) (fun _ => frame_value_le_initial_norm _)

theorem tendsto_slash_level (M : ℕ) (σ : SL(2, ℤ)) :
    Tendsto (fun n => (level_modular_function M ∣[(4 : ℤ)] σ) (upper_half_plane_point_2 n)) atTop
      (𝓝 (modular_matrix_weight M σ : ℂ)) := by
  simp_rw [slash_level_eq_eisenstein_sum, modular_matrix_weight, Complex.ofReal_tsum]
  exact tendsto_tsum_of_dominated_convergence (summable_norm_eisenstein_transform M σ)
    (fun v => eis_summand_tendsto_frame_value _)
    (Eventually.of_forall fun n v => eis_summand_norm_le_initial _ n)


theorem valuation_det_eq_one (σ : SL(2, ℤ)) : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
  have := σ.2
  rwa [Matrix.det_fin_two] at this

theorem neg_congr_plus_minus_one_iff (M : ℕ) (x : ℤ) :
    (-x ≡ 1 [ZMOD M] ∨ -x ≡ -1 [ZMOD M]) ↔ (x ≡ 1 [ZMOD M] ∨ x ≡ -1 [ZMOD M]) := by
  rw [mod_eq_sign_iff_zmod, mod_eq_sign_iff_zmod]
  push_cast
  rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg, or_comm]

def modular_vector (σ : SL(2, ℤ)) : Fin 2 → ℤ := ![-σ 1 0, σ 0 0]

theorem smul_modular_vector_mul (σ : SL(2, ℤ)) (t : ℤ) :
    (t • modular_vector σ) ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = ![0, t] := by
  ext i
  fin_cases i
  · simp [modular_vector, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  · simp [modular_vector, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination t * valuation_det_eq_one σ

theorem frame_vertical_eq_inv_fourth (t : ℤ) : frame_evaluation_point ![0, t] = ((t : ℝ) ^ 4)⁻¹ := by
  simp [frame_evaluation_point]

theorem eq_smul_modular_vector_of_fst_zero (σ : SL(2, ℤ)) (v : Fin 2 → ℤ)
    (h : (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) 0 = 0) :
    v = (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) 1 • modular_vector σ := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h ⊢
  have dif_105 := valuation_det_eq_one σ
  ext i
  fin_cases i
  · simp [modular_vector]
    linear_combination σ 1 1 * h - v 0 * dif_105
  · simp [modular_vector]
    linear_combination -(σ 0 1) * h - v 1 * dif_105

theorem two_le_frame_sum_of_congruence (M : ℕ) (σ : SL(2, ℤ)) (h : σ 1 0 ≡ 1 [ZMOD M] ∨ σ 1 0 ≡ -1 [ZMOD M]) :
    2 ≤ modular_matrix_weight M σ := by
  have hu : modular_vector σ 0 ≡ 1 [ZMOD M] ∨ modular_vector σ 0 ≡ -1 [ZMOD M] := by
    rw [show modular_vector σ 0 = -σ 1 0 from rfl, neg_congr_plus_minus_one_iff]
    exact h
  have wed_100 : (-modular_vector σ) 0 ≡ 1 [ZMOD M] ∨ (-modular_vector σ) 0 ≡ -1 [ZMOD M] := by
    rw [show (-modular_vector σ) 0 = σ 1 0 by simp [modular_vector]]
    exact h
  have hpq : (⟨modular_vector σ, hu⟩ : finite_pattern_type M) ≠ ⟨-modular_vector σ, wed_100⟩ := by
    intro hpq
    have h0 := congrArg (fun x : finite_pattern_type M => x.1 0) hpq
    have h1 := congrArg (fun x : finite_pattern_type M => x.1 1) hpq
    simp only [modular_vector, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hlo_156 : σ 1 0 = 0 := by omega
    have h_loc_19828 : σ 0 0 = 0 := by omega
    have := valuation_det_eq_one σ
    rw [hlo_156, h_loc_19828] at this
    simp at this
  have hsum := (summable_frame_values M σ).sum_le_tsum {⟨modular_vector σ, hu⟩, ⟨-modular_vector σ, wed_100⟩}
    (fun _ _ => frame_evaluation_nonneg _)
  rw [Finset.sum_pair hpq] at hsum
  have e1 : modular_vector σ ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = ![0, 1] := by
    simpa using smul_modular_vector_mul σ 1
  have e2 : (-modular_vector σ) ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = ![0, -1] := by
    simpa using smul_modular_vector_mul σ (-1)
  simp only [e1, e2, frame_vertical_eq_inv_fourth] at hsum
  norm_num at hsum
  exact hsum

theorem has_sum_int_inv_fourth :
    HasSum (fun t : ℤ => ((t : ℝ) ^ 4)⁻¹) (π ^ 4 / 45) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  have h' : HasSum (fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹) (π ^ 4 / 90) := by
    convert h using 1
    · funext n
      push_cast
      rw [one_div]
    · simp
  have h_loc_4174 : (fun n : ℕ => ((((n : ℤ) + 1 : ℤ) : ℝ) ^ 4)⁻¹) = fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹ := by
    funext n
    push_cast
    ring
  have h_loc_11923 : (fun n : ℕ => (((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 4)⁻¹) =
      fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹ := by
    funext n
    push_cast
    congr 1
    ring
  have hpos : HasSum (fun n : ℕ => ((((n : ℤ) + 1 : ℤ) : ℝ) ^ 4)⁻¹) (π ^ 4 / 90) := by
    rw [h_loc_4174]
    exact h'
  have hneg : HasSum (fun n : ℕ => (((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 4)⁻¹) (π ^ 4 / 90) := by
    rw [h_loc_11923]
    exact h'
  convert HasSum.of_add_one_of_neg_add_one (f := fun t : ℤ => ((t : ℝ) ^ 4)⁻¹) hpos hneg using 1
  simp
  ring

theorem frame_sum_lt_two_of_not_congruent (M : ℕ) (σ : SL(2, ℤ))
    (h : ¬(σ 1 0 ≡ 1 [ZMOD M] ∨ σ 1 0 ≡ -1 [ZMOD M])) : modular_matrix_weight M σ < 2 := by
  set F : (Fin 2 → ℤ) → ℝ := {v : Fin 2 → ℤ | v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}.indicator
    (fun v => frame_evaluation_point (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ))) with hF
  have h1 : modular_matrix_weight M σ = ∑' v, F v :=
    tsum_subtype {v : Fin 2 → ℤ | v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}
      (fun v => frame_evaluation_point (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)))
  have hu0 : modular_vector σ ≠ 0 := by
    intro hu
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    simp only [modular_vector, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, neg_eq_zero] at h0 h1
    have := valuation_det_eq_one σ
    rw [h0, h1] at this
    simp at this
  have hinj : Function.Injective fun t : ℤ => t • modular_vector σ := smul_left_injective ℤ hu0
  have hsupp : Function.support F ⊆ Set.range fun t : ℤ => t • modular_vector σ := by
    intro v wed_100
    rw [Function.mem_support, hF, Set.indicator_apply] at wed_100
    split_ifs at wed_100 with hmem
    · have h0 : (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) 0 = 0 := by
        by_contra h0
        exact wed_100 (by simp [frame_evaluation_point, h0])
      exact ⟨_, (eq_smul_modular_vector_of_fst_zero σ v h0).symm⟩
    · exact absurd rfl wed_100
  have h2 : ∑' v, F v = ∑' t : ℤ, F (t • modular_vector σ) := (hinj.tsum_eq hsupp).symm
  set k : ℤ → ℝ := fun t => ((t : ℝ) ^ 4)⁻¹ with hk
  have galois_compatibility_of_surjective_hom : Summable k := has_sum_int_inv_fourth.summable
  set shifted_commutator_sandwich_eq_zero : ℤ → ℝ := fun t => if t = 1 then 0 else k t with val_151
  set mul_106 : ℤ → ℝ := fun t => if t = -1 then 0 else shifted_commutator_sandwich_eq_zero t with valuation_condition_of_analytic_hypotheses
  have h_loc_2544 : Summable shifted_commutator_sandwich_eq_zero := galois_compatibility_of_surjective_hom.of_nonneg_of_le (fun t => by simp only [val_151, hk]; split_ifs <;> positivity)
    (fun t => by simp only [val_151, hk]; split_ifs <;> first | positivity | exact le_rfl)
  have h_loc_7273 : Summable mul_106 := h_loc_2544.of_nonneg_of_le
    (fun t => by simp only [valuation_condition_of_analytic_hypotheses, val_151, hk]; split_ifs <;> positivity)
    (fun t => by simp only [valuation_condition_of_analytic_hypotheses, val_151, hk]; split_ifs <;> first | positivity | exact le_rfl)
  have h_loc_5629 : ∀ t : ℤ, F (t • modular_vector σ) ≤ mul_106 t := by
    intro t
    rw [hF, Set.indicator_apply]
    split_ifs with hmem
    · rw [smul_modular_vector_mul, frame_vertical_eq_inv_fourth]
      simp only [Set.mem_ofPred_eq, Pi.smul_apply, modular_vector, Matrix.cons_val_zero,
        smul_eq_mul] at hmem
      simp only [valuation_condition_of_analytic_hypotheses, val_151, hk]
      split_ifs with mem_base_of_mem_dvr_localizations height_pair_one
      · subst mem_base_of_mem_dvr_localizations
        rw [neg_one_mul, neg_neg] at hmem
        exact absurd hmem h
      · subst height_pair_one
        rw [one_mul, neg_congr_plus_minus_one_iff] at hmem
        exact absurd hmem h
      · exact le_rfl
    · simp only [valuation_condition_of_analytic_hypotheses, val_151, hk]
      split_ifs <;> positivity
  have hFs : Summable fun t : ℤ => F (t • modular_vector σ) := h_loc_7273.of_nonneg_of_le
    (fun t => Set.indicator_nonneg (fun _ _ => frame_evaluation_nonneg _) _) h_loc_5629
  have hle : modular_matrix_weight M σ ≤ ∑' t, mul_106 t := by
    rw [h1, h2]
    exact hFs.tsum_le_tsum h_loc_5629 h_loc_7273
  have e1 := galois_compatibility_of_surjective_hom.tsum_eq_add_tsum_ite 1
  have e2 := h_loc_2544.tsum_eq_add_tsum_ite (-1)
  have h_loc_1512 : k 1 = 1 := by simp [hk]
  have h_loc_20482 : shifted_commutator_sandwich_eq_zero (-1) = 1 := by norm_num [val_151, hk]
  have h_loc_3859 : (fun n => if n = (1 : ℤ) then 0 else k n) = shifted_commutator_sandwich_eq_zero := rfl
  have h_loc_24329 : (fun n => if n = (-1 : ℤ) then 0 else shifted_commutator_sandwich_eq_zero n) = mul_106 := rfl
  rw [h_loc_3859] at e1
  rw [h_loc_24329] at e2
  rw [has_sum_int_inv_fourth.tsum_eq, h_loc_1512] at e1
  rw [h_loc_20482] at e2
  have hpi : π ^ 4 < 3.15 ^ 4 := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num)
  norm_num at hpi
  linarith

theorem modular_row_congruence (M : ℕ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) {v : Fin 2 → ℤ}
    (wed_100 : v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]) :
    (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 ≡ 1 [ZMOD M] ∨
      (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 ≡ -1 [ZMOD M] := by
  rw [mod_eq_sign_iff_zmod] at wed_100 ⊢
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  push_cast
  rcases hγ with hγ | hγ
  · rw [Gamma1_mem] at hγ
    rw [hγ.1, hγ.2.2]
    simpa using wed_100
  · rw [Gamma1_mem] at hγ
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg] at hγ
    have h0 : (γ 0 0 : ZMod M) = -1 := by linear_combination -hγ.1
    have h1 : (γ 1 0 : ZMod M) = 0 := by linear_combination -hγ.2.2
    rw [h0, h1]
    rcases wed_100 with wed_100 | wed_100 <;> simp [wed_100]

theorem signed_gamma_one_inv_mem {M : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) :
    γ⁻¹ ∈ Gamma1 M ∨ -γ⁻¹ ∈ Gamma1 M :=
  hγ.imp (Subgroup.inv_mem _) fun h => by
    rw [neg_inv]
    exact Subgroup.inv_mem _ h

def signed_gamma_one_pattern_equiv (M : ℕ) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) :
    finite_pattern_type M ≃ finite_pattern_type M where
  toFun v := ⟨v.1 ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ), modular_row_congruence M hγ v.2⟩
  invFun v := ⟨v.1 ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ), modular_row_congruence M (signed_gamma_one_inv_mem hγ) v.2⟩
  left_inv v := Subtype.ext <| by
    simp only [Matrix.vecMul_vecMul]
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.vecMul_one]
  right_inv v := Subtype.ext <| by
    simp only [Matrix.vecMul_vecMul]
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.vecMul_one]

end level_slash_stabilizer_condition

open level_slash_stabilizer_condition in
theorem slash_stabilizer_equivalence : level_slash_stabilizer_condition := by
  intro M hM γ
  constructor
  · intro hγ
    have key : ∀ σ : SL(2, ℤ), modular_matrix_weight M (γ * σ) = modular_matrix_weight M σ := fun σ => by
      have h1 := tendsto_slash_level M (γ * σ)
      rw [SlashAction.slash_mul, hγ] at h1
      exact_mod_cast tendsto_nhds_unique h1 (tendsto_slash_level M σ)
    have height_bihomogeneous_le : ∀ d : ℤ,
        γ 1 0 * d + γ 1 1 ≡ 1 [ZMOD M] ∨ γ 1 0 * d + γ 1 1 ≡ -1 [ZMOD M] := by
      intro d
      let σ : SL(2, ℤ) := ⟨!![d, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
      have hσ : σ 1 0 = 1 := by simp [σ]
      have h2 : 2 ≤ modular_matrix_weight M σ := two_le_frame_sum_of_congruence M σ (Or.inl (by rw [hσ]))
      have h_loc_22061 : (γ * σ) 1 0 = γ 1 0 * d + γ 1 1 := by
        rw [Matrix.SpecialLinearGroup.coe_mul]
        simp [σ, Matrix.mul_apply, Fin.sum_univ_two]
      by_contra eva_108
      rw [← h_loc_22061] at eva_108
      have := frame_sum_lt_two_of_not_congruent M (γ * σ) eva_108
      rw [key] at this
      linarith
    have hA := height_bihomogeneous_le 0
    have hB := height_bihomogeneous_le 1
    have hC := height_bihomogeneous_le 2
    rw [mod_eq_sign_iff_zmod] at hA hB hC
    push_cast at hA hB hC
    simp only [mul_zero, zero_add, mul_one] at hA hB
    have dif_105 := congrArg (Int.cast : ℤ → ZMod M) (valuation_det_eq_one γ)
    push_cast at dif_105
    have h2 : (2 : ZMod M) ≠ 0 := by
      have : ((2 : ℕ) : ZMod M) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h
        have := Nat.le_of_dvd (by norm_num) h
        omega
      exact_mod_cast this
    have h4 : (4 : ZMod M) ≠ 0 := by
      have : ((4 : ℕ) : ZMod M) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h
        have := Nat.le_of_dvd (by norm_num) h
        omega
      exact_mod_cast this
    rw [Gamma1_mem, Gamma1_mem]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC
    all_goals first
      | exact (h2 (by linear_combination hC - 2 * hB + hA)).elim
      | exact (h2 (by linear_combination -(hC - 2 * hB + hA))).elim
      | exact (h4 (by linear_combination hC - 2 * hB + hA)).elim
      | exact (h4 (by linear_combination -(hC - 2 * hB + hA))).elim
      | skip
    all_goals
      have hc : (γ 1 0 : ZMod M) = 0 := by linear_combination hB - hA
    · exact Or.inl ⟨by linear_combination dif_105 - (γ 0 0 : ZMod M) * hA + (γ 0 1 : ZMod M) * hc,
        hA, hc⟩
    · exact Or.inr ⟨by linear_combination dif_105 - (γ 0 0 : ZMod M) * hA + (γ 0 1 : ZMod M) * hc,
        by linear_combination -hA, by linear_combination -hc⟩
  · intro hγ
    funext τ
    rw [slash_level_eq_eisenstein_sum, level_modular_function]
    exact (signed_gamma_one_pattern_equiv M γ hγ).tsum_eq (fun v => EisensteinSeries.eisSummand 4 v.1 τ)

end Corollaries_1
