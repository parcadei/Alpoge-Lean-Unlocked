import P.RelationCountingBound_M57774

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion

open MvPolynomial Matrix NumberFieldEmbeddings_1

namespace number_field_polynomial_height_bound_1

variable {g M : ℕ}

def phase_action_perm (S : CharacteristicPhaseAction g M) : Equiv.Perm (Der_100 g M) :=
  Equiv.ofBijective S.map ⟨Finite.injective_iff_surjective.mpr S.surjective, S.surjective⟩

def permute_rank_indices (σ : Equiv.Perm (Der_100 g M)) (π : Equiv.Perm (rank_condition_space g M)) (n D : ℕ) :
    Equiv.Perm ((Fin n → Der_100 g M × Der_100 g M) ×
      (Fin D → Fin n × (Fin g → rank_condition_space g M) × Fin g)) :=
  Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) (Equiv.prodCongr σ σ))
    (Equiv.arrowCongr (Equiv.refl _)
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) π) (Equiv.refl _))))

def phase_product_erase_mul_det (S : CharacteristicPhaseAction g M) (κ : ℂ) (A : Matrix (Fin g) (Fin g) ℂ)
    (q : (Fin g → rank_condition_space g M) × Fin g) : ℂ :=
  (∏ i ∈ Finset.univ.erase q.2, κ * S.phase (q.1 i).1) * A.det

def characteristic_phase (S : CharacteristicPhaseAction g M) (q : (Fin g → rank_condition_space g M) × Fin g) : ℂ :=
  ∏ i ∈ Finset.univ.erase q.2, S.phase (q.1 i).1

def characteristic_phase_product (S : CharacteristicPhaseAction g M) {n D : ℕ} (q : (Fin n → Der_100 g M × Der_100 g M) ×
    (Fin D → Fin n × (Fin g → rank_condition_space g M) × Fin g)) : ℂ :=
  (∏ j, (S.phase (q.1 j).1 * S.phase (q.1 j).2)) * ∏ i, characteristic_phase S (q.2 i).2

variable {S : CharacteristicPhaseAction g M} {Ω W : Matrix (Fin g) (Fin g) ℂ} {κ : ℂ} {A : Matrix (Fin g) (Fin g) ℂ}
  {π : Equiv.Perm (rank_condition_space g M)}

theorem theta_gradient_matrix_transform (h : ThetaTransformationLaw_1 S Ω W κ A) (E : Fin g → Der_100 g M) :
    (of fun i j => theta_partial_derivative {j} M Ω 0 (E i)) =
      diagonal (fun i => κ * S.phase (E i)) * (of fun i j => theta_partial_derivative {j} M W 0 (S.map (E i))) * A := by
  rw [Matrix.mul_assoc]
  ext i j
  rw [diagonal_mul]
  simp only [of_apply, h.gradient, mul_apply, Finset.mul_sum, mul_assoc]

theorem theta_det_fourth_power_transform (h : ThetaTransformationLaw_1 S Ω W κ A) (hπ : ∀ e, (π e).1 = S.map e.1)
    (E : Fin g → rank_condition_space g M) :
    period_rank_value M Ω E ^ 4 =
      κ ^ (4 * (g + 2)) * ((∏ i, S.phase (E i).1) * period_rank_value M W (π ∘ E)) ^ 4 := by
  have hW : period_rank_value M W (π ∘ E) = (of fun i j => theta_partial_derivative {j} M W 0 (S.map (E i).1)).det := by
    simp only [period_rank_value, theta_matrix_value, Function.comp_apply, hπ]
  have h_mem_2487 : period_rank_value M Ω E = (of fun i j => theta_partial_derivative {j} M Ω 0 (E i).1).det := rfl
  rw [hW, h_mem_2487, theta_gradient_matrix_transform h fun i => (E i).1, det_mul, det_mul, det_diagonal, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  linear_combination (κ ^ g * (∏ i, S.phase (E i).1) *
    (of fun i j => theta_partial_derivative {j} M W 0 (S.map (E i).1)).det) ^ 4 * h.det

theorem theta_polynomial_transform (h : ThetaTransformationLaw_1 S Ω W κ A) (hπ : ∀ e, (π e).1 = S.map e.1)
    (q : (Fin g → rank_condition_space g M) × Fin g) :
    aeval (fun j => ∑ i, X i * C (A i j)) (theta_coordinate_polynomial Ω q) =
      C (phase_product_erase_mul_det S κ A q) * theta_coordinate_polynomial W (π ∘ q.1, q.2) := by
  obtain ⟨E, r⟩ := q
  have h_loc_21243 : (aeval (R := ℂ) fun j => ∑ i, X i * C (A i j)).mapMatrix
      ((of fun i l => C (period_polynomial_coordinate Ω (E i) l)).updateRow r fun l => X l) =
      diagonal (Function.update (fun i => C (κ * S.phase (E i).1)) r 1) *
        (of fun i l => C (period_polynomial_coordinate W ((π ∘ E) i) l)).updateRow r (fun l => X l) * A.map C := by
    rw [Matrix.mul_assoc]
    refine Matrix.ext fun i l => ?_
    rw [diagonal_mul]
    rcases eq_or_ne i r with rfl | hi
    · simp [updateRow_self, mul_apply]
    · simp [updateRow_ne hi, mul_apply, Function.update_of_ne hi, period_polynomial_coordinate, h.gradient, hπ,
        map_sum, Finset.mul_sum, mul_assoc]
  simp only [theta_coordinate_polynomial]
  rw [AlgHom.map_det, h_loc_21243, det_mul, det_mul, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ r),
    Finset.sdiff_singleton_eq_erase, ← RingHom.mapMatrix_apply, ← RingHom.map_det, phase_product_erase_mul_det, map_mul,
    map_prod]
  ring

theorem theta_multiplier_fourth_power (h : ThetaTransformationLaw_1 S Ω W κ A) (q : (Fin g → rank_condition_space g M) × Fin g) :
    phase_product_erase_mul_det S κ A q ^ 4 = κ ^ (4 * (g + 1)) * characteristic_phase S q ^ 4 := by
  have hg : g = (g - 1) + 1 := by have := q.2.isLt; omega
  have hcard : (Finset.univ.erase q.2).card = g - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [phase_product_erase_mul_det, characteristic_phase, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have h_loc_9582 : κ ^ (4 * (g + 1)) = κ ^ (4 * (g - 1)) * κ ^ 8 := by
    rw [← pow_add]
    congr 1
    omega
  rw [h_loc_9582]
  linear_combination (κ ^ (g - 1) * ∏ i ∈ Finset.univ.erase q.2, S.phase (q.1 i).1) ^ 4 * h.det

theorem theta_product_transform_1 (coefficient_linear_map_3 : ∀ c : Der_100 g M × Der_100 g M, IsLinearMap ℂ (theta_polynomial_value W c)) (h : ThetaTransformationLaw_1 S Ω W κ A)
    (hπ : ∀ e, (π e).1 = S.map e.1) (c : Der_100 g M × Der_100 g M) {ι : Type} (t : Finset ι)
    (F : ι → (Fin g → rank_condition_space g M) × Fin g) :
    theta_polynomial_value Ω c (∏ i ∈ t, theta_coordinate_polynomial Ω (F i)) =
      κ ^ 2 * (S.phase c.1 * S.phase c.2) * (∏ i ∈ t, phase_product_erase_mul_det S κ A (F i)) *
        theta_polynomial_value W (S.map c.1, S.map c.2) (∏ i ∈ t, theta_coordinate_polynomial W (π ∘ (F i).1, (F i).2)) := by
  rw [h.harmonic, map_prod]
  simp only [theta_polynomial_transform h hπ]
  rw [Finset.prod_mul_distrib, ← map_prod, ← smul_eq_C_mul, (coefficient_linear_map_3 _).map_smul, smul_eq_mul]
  ring

theorem theta_monomial_transform (coefficient_linear_map_3 : ∀ c : Der_100 g M × Der_100 g M, IsLinearMap ℂ (theta_polynomial_value W c)) (h : ThetaTransformationLaw_1 S Ω W κ A)
    (hπ : ∀ e, (π e).1 = S.map e.1) {n D : ℕ} (q : (Fin n → Der_100 g M × Der_100 g M) ×
      (Fin D → Fin n × (Fin g → rank_condition_space g M) × Fin g)) :
    theta_derivative_coefficient Ω q ^ 4 = κ ^ (4 * (D * (g + 1) + 2 * n)) *
      (characteristic_phase_product S q * theta_derivative_coefficient W (permute_rank_indices (phase_action_perm S) π n D q)) ^ 4 := by
  have hW : theta_derivative_coefficient W (permute_rank_indices (phase_action_perm S) π n D q) = ∏ j, theta_polynomial_value W
      (S.map (q.1 j).1, S.map (q.1 j).2) (∏ i with (q.2 i).1 = j, theta_coordinate_polynomial W (π ∘ (q.2 i).2.1, (q.2 i).2.2)) := by
    rfl
  rw [hW, theta_derivative_coefficient, Finset.prod_congr rfl fun j _ => theta_product_transform_1 coefficient_linear_map_3 h hπ (q.1 j)
    (Finset.univ.filter fun i => (q.2 i).1 = j) fun i => (q.2 i).2, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_fiberwise]
  have hA : (∏ j : Fin n, κ ^ 2 * (S.phase (q.1 j).1 * S.phase (q.1 j).2)) ^ 4 =
      κ ^ (8 * n) * (∏ j, (S.phase (q.1 j).1 * S.phase (q.1 j).2)) ^ 4 := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hB : (∏ i, phase_product_erase_mul_det S κ A (q.2 i).2) ^ 4 = κ ^ (4 * (g + 1) * D) * (∏ i, characteristic_phase S (q.2 i).2) ^ 4 := by
    rw [← Finset.prod_pow, Finset.prod_congr rfl fun i _ => theta_multiplier_fourth_power h (q.2 i).2,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
    ring
  rw [characteristic_phase_product, mul_pow, mul_pow, hA, hB]
  ring

end number_field_polynomial_height_bound_1

open number_field_polynomial_height_bound_1 in
theorem theta_polynomial_height_bound : number_field_polynomial_height_bound_1 := by
  intro h_loc_19450 h_arg_3716 g M hM h4
  refine ⟨fun T => ?_, fun n D T => ?_⟩
  · obtain ⟨S, π, hπ, hT⟩ := h_loc_19450 g M hM h4 T
    refine ⟨S, Equiv.arrowCongr (Equiv.refl _) π, fun E => ∏ i, S.phase (E i).1, fun E => ?_,
      fun Ω W κ h_mem_2487 hW hG => ?_⟩
    · simp [← Finset.prod_pow, S.phase_pow_eq_one]
    · obtain ⟨A, hA⟩ := hT Ω W κ h_mem_2487 hW hG
      exact ⟨hA.null, fun E => theta_det_fourth_power_transform hA hπ E⟩
  · obtain ⟨S, π, hπ, hT⟩ := h_loc_19450 g M hM h4 T
    refine ⟨S, permute_rank_indices (phase_action_perm S) π n D, characteristic_phase_product S, fun q => ?_, fun Ω W κ h_mem_2487 hW hG => ?_⟩
    · simp [characteristic_phase_product, characteristic_phase, mul_pow, ← Finset.prod_pow, S.phase_pow_eq_one]
    · obtain ⟨A, hA⟩ := hT Ω W κ h_mem_2487 hW hG
      exact ⟨hA.null, fun q => theta_monomial_transform (fun c => (h_arg_3716 g M W c hW).1) hA hπ q⟩

end w_arith.AbelianHeights_1.GradedOperatorExpansion
