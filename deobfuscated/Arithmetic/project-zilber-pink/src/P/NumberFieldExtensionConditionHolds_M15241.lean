module
public import P.ThetaCoordinatePair_M33885

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private lemma eval_homogeneous_smul_left {L : Type} [CommSemiring L] (s : L →+* ℂ)
    (P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) L) {d : ℕ}
    (hP : P.IsWeightedHomogeneous (paired_derivation_degree g M) d) (κ : ℂ)
    (u v : Der_100 g M → ℂ) :
    eval₂ s (Sum.elim (κ • u) v) P = κ ^ d * eval₂ s (Sum.elim u v) P := by
  classical
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← hP (mem_support_iff.mp hn)]
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fintype.sum_sum_type, paired_derivation_degree]
  ring

private lemma twisted_theta_evaluation_of_bounds {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (y : Der_100 g M → L)
    (P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) L) (z : Fin g → ℂ) :
    twisted_theta_evaluation s τ σ ε (specialize_variable_block y P) z =
      eval₂ s (Sum.elim (s ∘ y) fun c => ε c * the_102 M τ z (σ c)) P := by
  unfold twisted_theta_evaluation specialize_variable_block
  rw [aeval_def, ← coe_eval₂Hom, eval₂_comp_left]
  congr 1
  · ext a; simp [MvPolynomial.algebraMap_eq]
  · ext (c | c) <;> simp

private lemma differentiable_at_const_mul_theta (hAn : matrix_function_bound_1)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (a : ℂ) (c : Der_100 g M)
    (z : Fin g → ℂ) : DifferentiableAt ℂ (fun w => a * the_102 M τ w c) z :=
  ((hAn g M τ hτ c z (Set.mem_univ _)).differentiableAt).const_mul a

private lemma theta_augmented_matrix_identity (hAn : matrix_function_bound_1) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ)
    (I : Option (Fin g) → Der_100 g M) (z : Fin g → ℂ) :
    (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * the_102 M τ z (σ (I s))) fun k =>
          fderiv ℂ (fun w => ε (I s) * the_102 M τ w (σ (I s))) z (Pi.single k 1)).det =
      (∏ t, ε (I t)) * period_frame_value M τ z (σ ∘ I) := by
  have h_loc_21243 : (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * the_102 M τ z (σ (I s))) fun k =>
          fderiv ℂ (fun w => ε (I s) * the_102 M τ w (σ (I s))) z (Pi.single k 1)) =
      Matrix.diagonal (fun s => ε (I s)) * Matrix.of fun s t : Option (Fin g) =>
        t.elim (the_102 M τ z ((σ ∘ I) s)) fun k =>
          fderiv ℂ (fun w => the_102 M τ w ((σ ∘ I) s)) z (Pi.single k 1) := by
    ext s t
    rw [Matrix.diagonal_mul]
    cases t with
    | none => simp
    | some k =>
      simp only [Matrix.of_apply, Option.elim_some, Function.comp_apply]
      rw [fderiv_const_mul ((hAn g M τ hτ _ z (Set.mem_univ _)).differentiableAt)]
      simp
  rw [h_loc_21243, Matrix.det_mul, Matrix.det_diagonal]
  rfl

theorem number_field_extension_condition_holds_8 : number_field_extension_condition_46 := by
  intro hR hWr hAn g M hM L _ y F _ _ ρ m I b A B d e s τ' σ ε κ hA hB hyb hκ h_le_5125 h_loc_21845 h_loc_18213
    hcoeff hτ hε exists_det_difference_representation hconst local_valuation_transfer_of_variable_family
  have h_loc_6304 : ∀ z, theta_coordinate_pair M τ' σ ε z =
      Sum.elim (κ • (s ∘ y)) fun c => ε c * the_102 M τ' z (σ c) := by
    intro z
    unfold theta_coordinate_pair
    rw [← hconst]
  have com_102 : ∀ P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) L,
      P.IsWeightedHomogeneous (paired_derivation_degree g M) d → ∀ z,
      eval (theta_coordinate_pair M τ' σ ε z) (P.map s) =
        κ ^ d * twisted_theta_evaluation s τ' σ ε (specialize_variable_block y P) z := by
    intro P hP z
    rw [eval_map, h_loc_6304, eval_homogeneous_smul_left s P hP, twisted_theta_evaluation_of_bounds]
  have hb : ε b * theta_value_at_level M τ' (σ b) = κ * s (y b) := by
    simpa using congrFun hconst b
  have h_loc_10500 : ρ (specialize_variable_block y A * C (y b ^ 2)) =
      ρ (specialize_variable_block y A) * algebraMap L F (y b ^ 2) := by
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have h_ne_zero_610 : ρ (specialize_variable_block y A * C (y b ^ 2)) ≠ 0 := by
    rw [h_loc_10500]
    exact mul_ne_zero h_le_5125 ((map_ne_zero _).mpr (pow_ne_zero 2 hyb))
  obtain ⟨h_ne_zero_983, h_arg_1527, -⟩ := hR g M L F ρ s τ' σ ε hτ hε exists_det_difference_representation (specialize_variable_block y B)
    (specialize_variable_block y A * C (y b ^ 2)) h_ne_zero_610
  obtain ⟨h_ne_zero_587, -, -⟩ := hR g M L F ρ s τ' σ ε hτ hε exists_det_difference_representation (X (I none)) (X (I none)) h_loc_21845
  have has_deriv_at_radial_eval : ∀ᵐ z, ∀ j : Fin g,
      fderiv ℂ (twisted_period_evaluation s τ' σ ε ρ (ρ (X (I (some j))) / ρ (X (I none)))) z =
        fderiv ℂ (fun w => twisted_theta_evaluation s τ' σ ε (X (I (some j))) w /
          twisted_theta_evaluation s τ' σ ε (X (I none)) w) z :=
    ae_all_iff.mpr fun j => (hR g M L F ρ s τ' σ ε hτ hε exists_det_difference_representation _ _ h_loc_21845).2.2
  filter_upwards [h_ne_zero_983, h_arg_1527, h_ne_zero_587, has_deriv_at_radial_eval] with z hQz twisted_real_part_cosine_bound h_arg_14480 h_lt_573
  have h_loc_5654 : ((m.coeff : evaluation_field hM ρ) : F) =
      ρ (specialize_variable_block y B) / ρ (specialize_variable_block y A * C (y b ^ 2)) := by
    rw [hcoeff, h_loc_10500]
  rw [twisted_theta_evaluation, eval₂_X] at h_arg_14480
  have hW := hWr g (fun t w => ε (I t) * the_102 M τ' w (σ (I t))) z
    (fun t => differentiable_at_const_mul_theta hAn hτ _ _ z) h_arg_14480
  rw [theta_augmented_matrix_identity hAn hτ σ ε I z] at hW
  have hD : (Matrix.of fun j k : Fin g =>
      fderiv ℂ (twisted_period_evaluation s τ' σ ε ρ ((m.coord j : evaluation_field hM ρ) : F)) z
        (Pi.single k 1)).det =
      (Matrix.of fun j k : Fin g => fderiv ℂ (fun w =>
        ε (I (some j)) * the_102 M τ' w (σ (I (some j))) /
          (ε (I none) * the_102 M τ' w (σ (I none)))) z (Pi.single k 1)).det := by
    congr 1
    ext j k
    simp only [Matrix.of_apply]
    rw [h_loc_18213 j, h_lt_573 j]
    simp [twisted_theta_evaluation]
  have h_loc_18077 : twisted_theta_evaluation s τ' σ ε (specialize_variable_block y A * C (y b ^ 2)) z =
      twisted_theta_evaluation s τ' σ ε (specialize_variable_block y A) z * s (y b) ^ 2 := by
    simp [twisted_theta_evaluation, eval₂_mul]
  have hI := local_valuation_transfer_of_variable_family z
  rw [com_102 B hB.1 z, com_102 A hA.1 z, hb] at hI
  unfold evaluation_field_comparison
  rw [h_loc_5654, twisted_real_part_cosine_bound, hD, h_loc_18077]
  rw [h_loc_18077] at hQz
  rw [div_mul_eq_mul_div, div_eq_iff hQz]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero d hκ) (pow_ne_zero (g + 1) h_arg_14480))
  linear_combination (κ ^ d * twisted_theta_evaluation s τ' σ ε (specialize_variable_block y B) z) * hW + hI

end w_arith.AbelianHeights_1
