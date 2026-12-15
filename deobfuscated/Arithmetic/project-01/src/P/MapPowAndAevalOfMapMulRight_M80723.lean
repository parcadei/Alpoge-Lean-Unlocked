import P.ExistsAlgEquivOfFixedValues_M76435
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace AlgebraicCoordinates_1.MarkedFrame
open MvPolynomial hiding funext
open IntermediateField Matrix ValuedFieldExtensions_6
noncomputable section

variable {k ι Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {d : ℕ} {F : ι → MvPolynomial ι k}
omit [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] in
theorem homogeneous_component_eq_self {P : MvPolynomial ι k} {n : ℕ} (h : P.IsHomogeneous n) : homogeneousComponent n P = P :=
  (homogeneousComponent_of_mem ((mem_homogeneousSubmodule n P).2 h)).trans (if_pos rfl)
omit [IsAlgClosed k] [CharZero k] [DecidableEq ι] in
theorem exists_matrix_differential_correction {n : ℕ} (h : DifferentialLieComparison (n + 1) F) (B w : Matrix ι ι (MvPolynomial ι k)) (c : k) (exists_residue_unit_generator : w ∈ PermutationTripleEncoding X)
    (hB : ∀ i j, (B i j).IsHomogeneous ((n + 1) * 2)) (e : w.map (bind₁ F) = B + c • (wei_130 F * w * (wei_130 F)ᵀ)) :
    ∃ w : Matrix ι ι (MvPolynomial ι k), (∀ i j, (w i j).IsHomogeneous 2) ∧ w ∈ PermutationTripleEncoding X ∧
      w.map (bind₁ F) = B + c • (wei_130 F * w * (wei_130 F)ᵀ) := by
  have aeval_homogeneous_map_mul : ∀ i j, (wei_130 F i j).IsHomogeneous n := fun i j => (h.hom i).pderiv
  refine ⟨of fun i j => homogeneousComponent 2 (w i j), fun i j => homogeneousComponent_isHomogeneous _ _,
    ⟨fun i j => ?_, fun i j l => ?_⟩, Matrix.ext fun i j => ?_⟩
  · rw [of_apply, of_apply, exists_residue_unit_generator.1 i j, map_neg]
  · have : homogeneousComponent (1 + 2) (X i * w j l + X l * w i j) = homogeneousComponent (1 + 2) (X j * w i l) := by
      rw [exists_residue_unit_generator.2 i j l]
    rw [map_add, homogeneous_component_rename_mul_pow (isHomogeneous_X k i), homogeneous_component_rename_mul_pow (isHomogeneous_X k l), homogeneous_component_rename_mul_pow (isHomogeneous_X k j)] at this
    exact this
  · have e1 : bind₁ F (w i j) = _ := (congrFun₂ e i j).trans (exists_uniform_residue_bound c _ _ _ i j)
    rw [exists_uniform_residue_bound, Matrix.map_apply, of_apply, ← h.corrected_block_apply, e1, map_add, homogeneous_component_eq_self (hB i j), map_smul, map_sum]
    refine congrArg (fun t => B i j + c • t) (Finset.sum_congr rfl fun b _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (n + 1) * 2 = n + n + 2 by ring]
    exact homogeneous_component_rename_mul_pow ((aeval_homogeneous_map_mul i a).mul (aeval_homogeneous_map_mul j b)) _ 2
omit [IsAlgClosed k] in
theorem exists_linear_skew_representation [Nonempty ι] (w : Matrix ι ι (MvPolynomial ι k)) (exists_compatible_valuation_family : ∀ i j, (w i j).IsHomogeneous 2) (exists_residue_unit_generator : w ∈ PermutationTripleEncoding X) :
    ∃ η : ι → MvPolynomial ι k, (∀ i, (η i).IsHomogeneous 1) ∧ w = max_le_norm_shift_add X η := by
  have n0 : (Fintype.card ι : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have shifted_commutator_sandwich_eq_zero : ∀ (a : ι) (u : ι → MvPolynomial ι k), ∑ i, pderiv i (X a * u i) = X a * ∑ i, pderiv i (u i) + u a := fun a u => by
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, pderiv_X, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  refine ⟨fun j => (Fintype.card ι : k)⁻¹ • ∑ i, pderiv i (w i j), fun j => (homogeneousSubmodule ι k 1).smul_mem _
    (Submodule.sum_mem _ fun i _ => (exists_compatible_valuation_family i j).pderiv), Matrix.ext fun j l => ?_⟩
  have mul_106 : ∑ i, pderiv i (X i * w j l) = 2 * w j l + (Fintype.card ι : MvPolynomial ι k) * w j l := by
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, pderiv_X_self, mul_one, (exists_compatible_valuation_family j l).sum_X_mul_pderiv,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_ofNat]
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∑ i, pderiv i (X i * w j l) + ∑ i, pderiv i (X l * w i j) = ∑ i, pderiv i (X j * w i l) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← map_add, exists_residue_unit_generator.2 i j l]
  rw [mul_106, shifted_commutator_sandwich_eq_zero l fun i => w i j, shifted_commutator_sandwich_eq_zero j fun i => w i l] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have scaled_product_le_scaled_sq : w l j = -w j l := exists_residue_unit_generator.1 j l
  rw [minor_eq_cross_difference, mul_smul_comm, smul_mul_assoc, ← smul_sub, eq_inv_smul_iff₀ n0, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  linear_combination ad_mul_vec_eq_inclusion_mul_ad_mul_projection - scaled_product_le_scaled_sq
theorem exists_homogeneous_differential_correction [Nontrivial ι] {n : ℕ} (h : DifferentialLieComparison (n + 1) F) (B η : ι → MvPolynomial ι k) (hB : ∀ i, (B i).IsHomogeneous (n + 1))
    (h1 : ∀ i, (η i).IsHomogeneous 1) (e : (max_le_norm_shift_add X η).map (bind₁ F) = max_le_norm_shift_add F (B + wei_130 F *ᵥ η)) :
    ∃ η : ι → MvPolynomial ι k, (∀ i, (η i).IsHomogeneous 1) ∧ ∀ i, B i + (wei_130 F *ᵥ η) i = bind₁ F (η i) := by
  have aeval_homogeneous_map_mul : ∀ i j, (wei_130 F i j).IsHomogeneous n := fun i j => (h.hom i).pderiv
  obtain ⟨G, hG⟩ : ∃ G : ι → MvPolynomial ι k, ∀ i, G i = B i + (wei_130 F *ᵥ η) i - bind₁ F (η i) := ⟨_, fun _ => rfl⟩
  have g1 : ∀ i j, F i * G j = G i * F j := fun i j => by
    have := congrFun₂ e i j
    simp only [Matrix.map_apply, minor_eq_cross_difference, map_sub, map_mul, bind₁_X_right, Pi.add_apply] at this
    rw [hG, hG]
    linear_combination -this
  obtain ⟨i, j, weighted_polynomial_degree⟩ := exists_pair_ne ι
  have c := h.eventually_distance_bound_of_rationality (a := X i) (b := X j) ((X_prime (i := i)).irreducible.isRelPrime_iff_not_dvd.2 (mt X_dvd_X.1 weighted_polynomial_degree))
  rw [bind₁_X_right, bind₁_X_right] at c
  obtain ⟨r, hr⟩ : F i ∣ G i := c.dvd_of_dvd_mul_right ⟨_, (g1 i j).symm⟩
  have weierstrass_polynomial : (G i).IsHomogeneous (n + 1 + 0) := by
    have a1 : ((wei_130 F *ᵥ η) i).IsHomogeneous (n + 1) :=
      IsHomogeneous.sum Finset.univ (fun l => wei_130 F i l * η l) _ fun l _ => (aeval_homogeneous_map_mul i l).mul (h1 l)
    have a2 := (h1 i).aeval F h.hom
    rw [mul_one] at a2
    rw [hG]
    exact ((hB i).add a1).sub a2
  have g2 := homogeneous_component_rename_mul_pow (h.hom i) r 0
  rw [← hr, homogeneous_component_eq_self weierstrass_polynomial, homogeneousComponent_zero] at g2
  have n1 : (n : k) ≠ 0 := Nat.cast_ne_zero.2 (by have := h.two; omega)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : k, r.coeff 0 = ρ * n := ⟨r.coeff 0 / n, (div_mul_cancel₀ _ n1).symm⟩
  rw [hρ] at g2
  have pair_eq_code_of_equality : F i ≠ 0 := by
    have := h.eval_ne_zero_iff_eventually (X_ne_zero i)
    rwa [bind₁_X_right] at this
  refine ⟨η - ρ • (X : ι → MvPolynomial ι k), fun l => (homogeneousSubmodule ι k 1).sub_mem (h1 l)
    (Submodule.smul_mem _ _ (isHomogeneous_X k l)), fun l => ?_⟩
  have lift_compatibility_of_intertwining : G l = C (ρ * n) * F l := mul_left_cancel₀ pair_eq_code_of_equality (by rw [g1 i l, g2, mul_assoc])
  rw [hG] at lift_compatibility_of_intertwining
  rw [mulVec_sub, mulVec_smul, homogeneous_jacobian_mul_vec h.hom]
  simp only [Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, bind₁_X_right]
  simp only [smul_eq_C_mul, map_mul, map_add, map_one, Nat.cast_succ] at lift_compatibility_of_intertwining ⊢
  linear_combination lift_compatibility_of_intertwining
theorem DifferentialLieComparison.map_pow_and_aeval_of_map_mul_right [Nontrivial ι] (h : DifferentialLieComparison d F) (B : ι → MvPolynomial ι k) (hB : ∀ i, (B i).IsHomogeneous d)
    (w : Matrix ι ι (MvPolynomial ι k)) (exists_residue_unit_generator : w ∈ PermutationTripleEncoding X) (e : w.map (bind₁ F) = max_le_norm_shift_add F B + (d : k)⁻¹ • (wei_130 F * w * (wei_130 F)ᵀ)) :
    ∃ η : ι → MvPolynomial ι k, (∀ i, (η i).IsHomogeneous 1) ∧ ∀ i, B i + (wei_130 F *ᵥ η) i = bind₁ F (η i) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := h.two; omega⟩
  obtain ⟨w, exists_compatible_valuation_family, exists_residue_unit_generator, e⟩ := exists_matrix_differential_correction h _ w _ exists_residue_unit_generator (fun i j => by
    rw [mul_two, minor_eq_cross_difference]
    exact ((h.hom i).mul (hB j)).sub ((hB i).mul (h.hom j))) e
  obtain ⟨η, h1, rfl⟩ := exists_linear_skew_representation w exists_compatible_valuation_family exists_residue_unit_generator
  exact exists_homogeneous_differential_correction h B η hB h1 (e.trans (matrix_congruence_identity n.succ_ne_zero (homogeneous_jacobian_mul_vec h.hom) B η))

end
end AlgebraicCoordinates_1.MarkedFrame
