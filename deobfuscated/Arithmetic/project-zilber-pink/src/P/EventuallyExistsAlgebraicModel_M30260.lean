import P.ArithmeticFunctionFamilyOfIntertwining_M43175
import P.NormalizedWeightCoordinates_M67296

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.bounded_affine_hypersurface_realization
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : coefficient_family_condition_1 r} {s : Finset (coefficient_family_condition_1 r)} {col I : Finset (Fin r)}

theorem card_even_complement {π : ℤ} : #(bounded_lattice_pairs_of_mem s I π) = #{m ∈ s | Even (sum_109 I m + π)} := by
  rw [card_filter, bounded_lattice_pairs_of_mem, card_filter]
  exact sum_coe_sort s fun m => if Even (sum_109 I m + π) then 1 else 0
section
variable {R : Type} [Ring R] {K K' S T Z : R} (i : K * K' = 1) (a : S * K = K' * S ∧ S * K' = K * S) (b : T * K = K' * T ∧ T * K' = K * T)
  (c : S * T = T * S)
include i a b c
theorem exists_admissible_scale_index [IsDedekindFiniteMonoid R] (s : S * S = 1) (t : T * T = 1) (d : S * Z = -(Z * S))
    (e : T * (K' * Z * K) = -(K' * Z * K * T)) : K ^ 4 * Z = Z * K ^ 4 := by
  have j := mul_eq_one_comm.1 i
  have f : T * Z * T = -(K' * K' * Z * K * K) := by
    linear_combination (norm := noncomm_ring) K' * e * T * K - K' * b.2 * Z * K * T * K - j * T * Z * K * T * K -
      T * Z * K * b.1 - T * Z * i * T - K' * K' * Z * K * t * K
  have g : S * (K' * K' * Z * K * K) = -(K * K * Z * K' * K' * S) := by
    linear_combination (norm := noncomm_ring) a.2 * K' * Z * K * K + K * a.2 * Z * K * K + K * K * d * K * K -
      K * K * Z * a.1 * K - K * K * Z * K' * a.1
  have h : K * K * Z * K' * K' = K' * K' * Z * K * K := by
    linear_combination (norm := noncomm_ring) g * S - S * f * S + c * Z * T * S + T * d * T * S - T * Z * c * S -
      T * Z * T * s - f - K * K * Z * K' * K' * s
  linear_combination (norm := noncomm_ring) K * K * h * K * K - K ^ 4 * Z * K' * j * K - K ^ 4 * Z * j +
    K * i * K' * Z * K ^ 4 + i * Z * K ^ 4
theorem fourth_power_mul_eq [IsDedekindFiniteMonoid R] (d : S * Z = -Z) (e : T * (K' * Z) = K' * Z) : K ^ 4 * Z = Z := by
  have j := mul_eq_one_comm.1 i
  have f : T * Z = K' * K' * Z := by linear_combination (norm := noncomm_ring) K' * e - K' * b.2 * Z - j * T * Z
  have h : K * K * Z = K' * K' * Z := by
    linear_combination (norm := noncomm_ring) S * f + a.2 * K' * Z + K * a.2 * Z + K * K * d - c * Z - T * d + f
  linear_combination (norm := noncomm_ring) K * K * h + K * i * K' * Z + i * Z
end

theorem prod_neg_one_zpow {ι : Type} (s : Finset ι) (a : ι → ℤ) : ∏ i ∈ s, (-1 : ℝ) ^ a i = (-1) ^ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s m ih => rw [prod_insert m, sum_insert m, ih, zpow_add₀ (by norm_num)]
set_option maxHeartbeats 1000000 in
theorem eventually_exists_algebraic_model : period_isogeny_of_orthogonal_parity := by
  intro r A ϖ s col E η μ w hη norm_sq_mul_pow_le_sum_of_squares I I' β π t
  classical
  have eta_pos : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  let c : coefficient_family_condition_1 r → ℝ := fun b => (∏ i, η i ^ b i)⁻¹
  let Y := fun b => complex_vector_action A ϖ s col b - (c b : ℂ) • (complex_vector_action A ϖ s col b)ᵀ
  have c0 : ∀ b ∈ β, 0 < c b := fun b m => inv_pos.2 (by
    have := prod_pos (s := univ) fun i _ => zpow_pos (hη i).2 (b i)
    simp only [mul_zpow, prod_mul_distrib, ← _root_.zpow_mul] at this
    rwa [prod_neg_one_zpow, show ∑ i, _ = _ from (dotProduct_comm _ _).trans
      ((t.eventually_exists_algebraic_model b m).2.1 _ ⟨_, rfl⟩), zpow_zero, mul_one] at this)
  have x1 := fun b m => w.action_transpose_projectors (t.eventually_exists_algebraic_model b m).1
  have deformed_anticommutator : ∀ b ∈ β, complex_vector_action A ϖ s col b * ((complex_vector_action A ϖ s col b)ᵀ * complex_vector_action A ϖ s col b) = complex_vector_action A ϖ s col b := fun b m => by
    rw [← mul_assoc, (x1 b m).1, weighted_derivative_sequence, deriv_coordinate_ratio (d' := fun _ => 1) fun p q e => if_pos (by
      simpa using (w.up (t.eventually_exists_algebraic_model b m).1 p.2).1.1 (e ▸ q.2)), diagonal_one, mul_one]
  have cubic_parameter_bound : ∀ b ∈ β, (complex_vector_action A ϖ s col b)ᵀ * (complex_vector_action A ϖ s col b)ᵀ = 0 := fun b m => by rw [← transpose_mul, (x1 b m).2.2, transpose_zero]
  have y2 : ∀ b ∈ β, Y b * Y b = -(c b : ℂ) • coefficient_bound_of_algebraic_independence fun p : s => (b ⬝ᵥ wt A ϖ p) ^ 2 := fun b m => by
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, x1 b m, cubic_parameter_bound b m, smul_zero, zero_sub, sub_zero, neg_smul]
    rw [← neg_add', ← smul_add, weighted_derivative_sequence, weighted_derivative_sequence, diagonal_add]
    refine congrArg (fun d => -((c b : ℂ) • diagonal d)) (funext fun p => ?_)
    obtain ⟨-, a, b⟩ := w.up (t.eventually_exists_algebraic_model b m).1 p.2
    simp only [mem_filter, mem_univ, true_and]
    generalize _ ⬝ᵥ wt A ϖ p.1 = x at a b
    interval_cases x <;> simp
  have h_le_4472 : ∀ b ∈ β, Y b * (Y b * Y b) = -(c b : ℂ) • Y b := fun b m => by
    have a := (x1 b m).2.2
    have d := congrArg transpose (deformed_anticommutator b m)
    simp only [transpose_mul, transpose_transpose, mul_assoc] at d
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, a, deformed_anticommutator b m, cubic_parameter_bound b m, d, ← mul_assoc (complex_vector_action A ϖ s col b) (complex_vector_action A ϖ s col b),
      ← mul_assoc (complex_vector_action A ϖ s col b)ᵀ (complex_vector_action A ϖ s col b)ᵀ, zero_mul, mul_zero]
    module
  have derivation_expansion_with_integral_remainder : ∀ b ∈ β, ∀ b' ∈ β, b ≠ b' → Y b * Y b' = Y b' * Y b := fun b m b' m' n => by
    have k : ∀ u v, ArithmeticProjectorData A I u → ArithmeticProjectorData A I v → u ⬝ᵥ A *ᵥ v = 0 → Commute (complex_vector_action A ϖ s col u) (complex_vector_action A ϖ s col v) := fun u v a a' e =>
      sub_eq_zero.1 ((w.exists_integral_commutator_expansion a a' (by omega)).trans (by simp [e]))
    have e := (t.eventually_exists_algebraic_model b m).2.2.2 b' m' n
    have a := (t.eventually_exists_algebraic_model b m).1
    have a' := (t.eventually_exists_algebraic_model b' m').1
    simp only [Y, w.IntegralMatrixLift]
    exact ((k _ _ a a' e).sub_right (((k _ _ a a'.exi_106 (by simp [mulVec_neg, e])).smul_right _).smul_right _)).sub_left
      ((((k _ _ a.exi_106 a' (by simp [e])).sub_right (((k _ _ a.exi_106 a'.exi_106 (by simp [mulVec_neg, e])).smul_right _).smul_right
        _)).smul_left _).smul_left _)
  have analytic_condition_on_extension : ∀ {M N : InvolutionPreservingRepresentation s}, complex_matrix_condition_9 E M → complex_matrix_condition_9 E N → complex_matrix_condition_9 E (M * N) := fun a b p q => sum_mem fun k _ => mul_mem (a p k) (b k q)
  have h_loc_19584 : complex_matrix_condition_9 E (1 : InvolutionPreservingRepresentation s) := fun p q => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  obtain ⟨K, K', ⟨com_109, shifted_commutator_sandwich_eq_zero⟩, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison⟩ : ∃ K K' : InvolutionPreservingRepresentation s, (K * K' = 1 ∧ complex_matrix_condition_9 E K ∧ complex_matrix_condition_9 E K' ∧ Kᴴ * diagonal (fun p : s =>
      ∏ i, (η i : ℂ) ^ p.1 i) * K = diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) ∧
      (∀ I₁, I ⊆ I₁ → NormalizedWeightCoordinates (local_number_field_estimate A ϖ s col I₁) K K' ∧ NormalizedWeightCoordinates (local_number_field_estimate A ϖ s col I₁) K' K) ∧
      (∀ T, ((∀ b ∈ β, T * Y b = Y b * T) → T * K = K * T) ∧ ((∀ b ∈ β, T * Y b = -Y b * T) → T * K = K' * T)) ∧
      (∀ Z, K ^ 4 * Z = Z * K ^ 4 → ∀ b ∈ β, Y b * Z = Z * Y b) ∧ ∀ Z : InvolutionPreservingRepresentation s, K ^ 4 * Z = Z → K * Z = Z ∧ ∀ b ∈ β, Y b * Z = 0 := by
    have definable_coordinate_bounds := fun b m => (t.eventually_exists_algebraic_model b m).1
    clear y2
    replace x1 := fun b m => (x1 b m).2.2
    clear t
    induction β using Finset.induction with
    | empty => exact ⟨1, 1, ⟨by simp, h_loc_19584, h_loc_19584, by simp⟩, by simp [NormalizedWeightCoordinates], by simp⟩
    | insert b β n ih =>
      simp only [forall_mem_insert] at c0 x1 deformed_anticommutator cubic_parameter_bound h_le_4472 definable_coordinate_bounds ⊢
      obtain ⟨G, G', ⟨symmetric_shear_conjugation, g1, g2, lift_compatibility_of_intertwining⟩, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, continuous_polynomial_of_lie_reduction⟩ := ih c0.2 deformed_anticommutator.2 cubic_parameter_bound.2 h_le_4472.2
        (fun a m a' m' => derivation_expansion_with_integral_remainder a (mem_insert_of_mem m) a' (mem_insert_of_mem m')) definable_coordinate_bounds.2 x1.2
      have cg : Commute (Y b) G := (polynomial_bound_of_joint_filtration _).1 fun a m => derivation_expansion_with_integral_remainder b (mem_insert_self _ _) a (mem_insert_of_mem m) fun e => n (e ▸ m)
      obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := gen c0.1 h_le_4472.1 symmetric_shear_conjugation cg
      have i := transfer_mul_neg_eq_one c0.1 h_le_4472.1 u
      have block_matrix_complexity_bound : (c b : ℂ) ∈ E := by simp only [c]; push_cast; exact inv_mem (prod_mem fun i _ => zpow_mem (hη i).1 _)
      have successor_subspace : (u : ℂ) ∈ E := SubfieldClass.ratCast_mem E u
      have exists_kernel_vector_detecting_rows : ∀ Y : InvolutionPreservingRepresentation s, complex_matrix_condition_9 E Y → complex_matrix_condition_9 E (transfer_of_algebraic_independent_images (c b) u Y) := fun Y a p q => add_mem (h_loc_19584 p q) (mul_mem (div_mem
        (mul_mem (ofNat_mem E 2) successor_subspace) (add_mem (one_mem _) (mul_mem block_matrix_complexity_bound (pow_mem successor_subspace 2)))) (add_mem (a p q) (mul_mem successor_subspace (analytic_condition_on_extension a a p q))))
      have specialized_y_eq_d : complex_matrix_condition_9 E (Y b) := fun p q => sub_mem (coordinate_action_field_condition E p q) (mul_mem block_matrix_complexity_bound (coordinate_action_field_condition E q p))
      have c1 : Commute G (transfer_of_algebraic_independent_images (c b) u (Y b)) := transfer_intertwines u cg.symm
      have c2 : G' * transfer_of_algebraic_independent_images (c b) u (-Y b) = transfer_of_algebraic_independent_images (c b) u (-Y b) * G' := transfer_intertwines u (by
        rw [← mul_one (G' * _), ← symmetric_shear_conjugation, ← mul_assoc, mul_assoc G', cg.neg_left.eq, ← mul_assoc, mul_eq_one_comm.1 symmetric_shear_conjugation, one_mul])
      refine ⟨G * transfer_of_algebraic_independent_images (c b) u (Y b), transfer_of_algebraic_independent_images (c b) u (-Y b) * G', ⟨by rw [mul_assoc, ← mul_assoc _ _ G', i, one_mul, symmetric_shear_conjugation], analytic_condition_on_extension g1 (exists_kernel_vector_detecting_rows _ specialized_y_eq_d),
        analytic_condition_on_extension (exists_kernel_vector_detecting_rows _ fun p q => neg_mem (specialized_y_eq_d p q)) g2, ?_⟩, fun I₁ l => ?_, fun T => ⟨fun a => ?_, fun a => ?_⟩, fun Z e => ?_, fun Z e => ?_⟩
      · have a := transpose_action_diagonal (A := A) (ϖ := ϖ) (s := s) (col := col) (v := b) eta_pos
        have a' := congrArg transpose a
        rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose] at a'
        have z : ∏ i, (η i : ℂ) ^ b i ≠ 0 := prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (eta_pos i)
        rw [conjTranspose_mul, mul_assoc _ Gᴴ, mul_assoc, ← mul_assoc _ G, lift_compatibility_of_intertwining, ← mul_assoc,
          show (transfer_of_algebraic_independent_images (c b) u (Y b))ᴴ = transfer_of_algebraic_independent_images (c b) u (Y b)ᴴ by simp [transfer_of_algebraic_independent_images], ← transfer_intertwines (Y := -Y b) u (by
            simp [Y, c, mul_sub, sub_mul, a, a', smul_smul, z, coordinate_action_adjoint_eq_transpose, show (complex_vector_action A ϖ s col b)ᵀᴴ = complex_vector_action A ϖ s col b by rw [← coordinate_action_adjoint_eq_transpose, conjTranspose_conjTranspose]]), mul_assoc,
          mul_eq_one_comm.1 i, mul_one]
      · have a := normalized_weights_shift c0.1 (w.exists_simple_lie_retract _ (variable_mem_neg_weight (definable_coordinate_bounds.1.mono l))) (w.exists_simple_lie_retract _ (w.transpose_action_mem_lattice (definable_coordinate_bounds.1.mono l))) x1.1 cubic_parameter_bound.1 deformed_anticommutator.1 u
        exact ⟨(level_subgroup_of_matrix_and_polynomial I₁ l).1.mul a.1, a.2.mul (level_subgroup_of_matrix_and_polynomial I₁ l).2⟩
      · rw [← mul_assoc, (polynomial_bound_of_joint_filtration T).1 a.2, mul_assoc, transfer_intertwines u a.1, mul_assoc]
      · rw [← mul_assoc, (polynomial_bound_of_joint_filtration T).2 a.2, mul_assoc, transfer_intertwines u a.1, ← mul_assoc, c2]
      · refine ⟨u1 Z e, determinant_bounds_of_local_subgroups Z (((IsUnit.of_mul_eq_one _ i).pow 4).mul_right_cancel ?_)⟩
        rwa [mul_assoc, mul_assoc, (Commute.pow_right (transfer_intertwines u (u1 Z e).symm) 4).eq, ← mul_assoc, ← c1.mul_pow]
      · have a : transfer_of_algebraic_independent_images (c b) u (Y b) * Z = Z := by simp [transfer_of_algebraic_independent_images, add_mul, mul_assoc, mem_subfield_of_algebraic_sequence Z e]
        have := continuous_polynomial_of_lie_reduction Z (by simpa only [c1.mul_pow, pow_succ (transfer_of_algebraic_independent_images (c b) u (Y b)), pow_zero, one_mul, mul_assoc, a] using e)
        exact ⟨by rw [mul_assoc, a, this.1], mem_subfield_of_algebraic_sequence Z e, this.2⟩
  have h_loc_20332 := mul_eq_one_comm.1 com_109
  have integer_matrix_certificate_spec : ∀ i π, valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s (I' i) π) * K = K' * valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s (I' i) π) ∧ valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s (I' i) π) * K' = K * valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s (I' i) π) := fun i π => by
    refine (fun a => ⟨a, ?_⟩) ((ad_mul_vec_eq_inclusion_mul_ad_mul_projection _).2 fun b m => ?_)
    swap
    · rw [← one_mul (_ * K'), ← com_109, mul_assoc, ← mul_assoc K', ← a, mul_assoc _ K, com_109, mul_one]
    · have a := (t.eventually_exists_algebraic_model b m).2.2.1 i
      have a' : Odd (sum_109 (I' i) (-b)) := by simpa [sum_109] using a
      simp only [Y, w.IntegralMatrixLift, mul_sub, mul_smul_comm, weighted_family_product_bound, a.neg_one_zpow, a'.neg_one_zpow, neg_mul, sub_mul, smul_mul_assoc]
      module
  have tt : ∀ U V : Finset s, valuation_bound_weighted_family U * valuation_bound_weighted_family V = valuation_bound_weighted_family V * valuation_bound_weighted_family U := fun _ _ => exists_continuous_polynomial_divided_difference _ _
  have sq : ∀ b ∈ β, (-c b : ℂ) ≠ 0 := fun b m => neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (c0 b m).ne')
  refine ⟨K, K', fun I₁ l => ⟨⟨com_109, shifted_commutator_sandwich_eq_zero⟩, fun σ => ((ad_mul_vec_eq_inclusion_mul_ad_mul_projection _).1 fun b m => ?_).symm, fun X m => ⟨(mul_106 I₁ l).1 X m, (mul_106 I₁ l).2 X m⟩⟩,
    fun C h => (ad_mul_vec_eq_inclusion_mul_ad_mul_projection C).1 fun b m => h _ (sub_mem (variable_mem_neg_weight (t.eventually_exists_algebraic_model b m).1) (Submodule.smul_mem _ _ (w.transpose_action_mem_lattice (t.eventually_exists_algebraic_model b m).1))),
    fun σ Z m pp a0 a1 => Matrix.ext fun p q => by_contra fun n => ?_, fun _ tb => ⟨?_, fun V hV => ?_⟩⟩
  · have k : ∀ b : coefficient_family_condition_1 r, b ⬝ᵥ μ σ = 0 → Commute (complex_vector_action A ϖ s col b) (coefficient_bound_of_algebraic_independence fun p : s => p.1 ⬝ᵥ μ σ) := fun b e =>
      sub_eq_zero.1 ((action_eigenvector _).trans (by rw [e, zero_smul]))
    have e := (t.eventually_exists_algebraic_model b m).2.1 _ ⟨σ, rfl⟩
    simp only [Y, w.IntegralMatrixLift]
    exact ((k b e).sub_left (((k _ (by simp [e])).smul_left _).smul_left _)).symm
  · have e := scaled_product_le_scaled_sq Z (exists_admissible_scale_index com_109 (integer_matrix_certificate_spec 0 _) (integer_matrix_certificate_spec 1 _) (tt _ _) (weight_involution_sq _) (weight_involution_sq _) a0 a1)
    rw [mul_assoc K', (ad_mul_vec_eq_inclusion_mul_ad_mul_projection Z).1 fun b m => (e b m).symm, ← mul_assoc K', h_loc_20332, one_mul] at a1
    obtain ⟨r1, -, add_le_mul_add_div⟩ := exists_separating_difference m pp n
    obtain ⟨i, v⟩ := t.tr _ _ ⟨σ, rfl⟩ add_le_mul_add_div r1 fun b k => by
      have c1 : Z * (Y b * Y b) = Y b * Y b * Z := (Commute.mul_left (e b k) (e b k)).symm
      rw [y2 b k, mul_smul_comm, smul_mul_assoc] at c1
      have c2 := sq_eq_sq_iff_eq_or_eq_neg.1 (diagonal_eq_of_commute (smul_right_injective _ (sq b k) c1) n)
      have z := (t.eventually_exists_algebraic_model b k).2.1 _ ⟨σ, rfl⟩
      have curve_point_vanishing_of_fiber_hypotheses := w.pos (q.1 - p.1 + b) fun e => r1 (by rw [eq_neg_of_add_eq_zero_left e, neg_dotProduct, z, neg_zero])
      have integer_ring_criterion_of_saturation := w.pos (q.1 - p.1 + -b) fun e => r1 (by rw [add_neg_eq_zero.1 e, z])
      rw [w.sq_le_sum_norm_pow_sq, add_le_mul_add_div.1, (t.eventually_exists_algebraic_model b k).1.1] at curve_point_vanishing_of_fiber_hypotheses
      rw [w.sq_le_sum_norm_pow_sq, add_le_mul_add_div.1, (t.eventually_exists_algebraic_model b k).1.exi_106.1, mulVec_neg, dotProduct_neg] at integer_ring_criterion_of_saturation
      rw [w.bounded_polynomial_projection, ← w.det_scaled_evaluations_eq_smul] at curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation ⊢
      omega
    have := congrFun₂ (Fin.forall_fin_two (p := fun i => valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s (I' i) (π i)) * Z = -(Z * valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s (I' i) (π i)))).2 ⟨a0, a1⟩ i) p q
    simp only [valuation_bound_weighted_family, diagonal_mul, Matrix.neg_apply, mul_diagonal, map_mem_up_iff] at this
    rw [← sub_add_cancel q.1 p.1, sum_compl_coordinates_add] at this
    simp only [add_assoc, Int.even_add (m := sum_109 (I' i) (q.1 - p.1)), v, true_iff] at this
    refine n (?_ : Z p q = 0)
    split_ifs at this
    exacts [by linear_combination -this / 2, by linear_combination this / 2]
  · simpa only [card_even_complement] using tb.cd
  obtain ⟨π', e⟩ : ∃ π' : Fin 2 → ℤ, ∀ i, V i = bounded_lattice_pairs_of_mem s (I' i) (π' i) := (Classical.skolem (p := fun i t => V i = bounded_lattice_pairs_of_mem s (I' i) t)).1
    fun i => (hV i).elim (⟨_, ·⟩) fun e =>
    ⟨π i + 1, e.1.trans (Finset.ext fun p => by simp only [mem_compl, map_mem_up_iff]; grind)⟩
  obtain ⟨p₀, h₀⟩ : ∃ p₀ : s, ∀ p ∈ V 0, p ∉ V 1 → (∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0) → p = p₀ := by
    by_cases x : ∃ p ∈ V 0, p ∉ V 1 ∧ ∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0
    swap
    · exact ⟨⟨0, w.z.1⟩, fun p a b c => absurd ⟨p, a, b, c⟩ x⟩
    obtain ⟨q, a', b', c'⟩ := x
    refine ⟨q, fun p a b c => tb.cr.elim (fun ⟨pair_eq_code_of_equality, f1, f2⟩ => absurd ?_ b) fun f => Subtype.ext (f _ p.2 _ q.2
      (fun b m => ⟨c b m, c' b m⟩) (Fin.forall_fin_two.2 (by simp only [e, map_mem_up_iff] at a b a' b'; grind)))⟩
    have k : ∀ W : Finset s, ¬ (W = (bounded_lattice_pairs_of_mem s (I' 0) (π 0))ᶜ ∧ #W = #(bounded_lattice_pairs_of_mem s (I' 0) (π 0))) := fun W ⟨u, v⟩ => f2 (by
      rw [← card_even_complement, two_mul, ← Fintype.card_coe s, ← card_add_card_compl (bounded_lattice_pairs_of_mem s (I' 0) (π 0)), ← u, v])
    have v1 := hV 1
    simp only [← pair_eq_code_of_equality, ← f1] at v1
    exact (((hV 0).resolve_right (k _)).trans (v1.resolve_right (k _)).symm).le a
  refine le_of_eq_of_le ?_ (exi_111 _ _ (LinearMap.proj p₀) fun x a b => funext fun p => by_contra fun n => ?_)
  · rw [weighted_derivative_sequence, rank_diagonal, Fintype.card_subtype]
    simpa [-univ_eq_attach] using ((hV 0).elim (congrArg card) And.right).symm
  have pair_eq_code_of_equality : ∀ p ∉ V 0, (weighted_derivative_sequence (V 0) *ᵥ x) p = 0 := fun p h => by simp [weighted_derivative_sequence, mulVec_diagonal, h]
  generalize weighted_derivative_sequence (V 0) *ᵥ x = x at a b n pair_eq_code_of_equality
  have f1 : ∀ p ∈ V 1, ∀ q, (K' * of fun p (_ : s) => x p) p q = 0 := fun p h q => show (K' *ᵥ x) p = 0 by
    simpa [← mulVec_mulVec, weighted_derivative_sequence, mulVec_diagonal, h] using congrFun a p
  obtain ⟨symmetric_shear_conjugation, g1⟩ := connected_invariant_open_comparison (of fun p _ => x p) (fourth_power_mul_eq com_109 (integer_matrix_certificate_spec 0 (π' 0)) (integer_matrix_certificate_spec 1 (π' 1)) (tt _ _) (Matrix.ext fun p q => by
    by_cases h : p ∈ V 0 <;> simp [← e, valuation_bound_weighted_family, h, pair_eq_code_of_equality]) (Matrix.ext fun p q => by by_cases h : p ∈ V 1 <;> simp [← e, valuation_bound_weighted_family, h, f1]))
  rw [← symmetric_shear_conjugation, ← mul_assoc, h_loc_20332, one_mul] at f1
  refine n (h₀ p (by_contra fun h => n (pair_eq_code_of_equality p h)) (fun h => n (f1 p h p)) (fun b m => ?_) ▸ b)
  have := congrFun₂ ((mul_assoc (Y b) _ _).trans ((congrArg _ (g1 b m)).trans (mul_zero _))) p p
  rw [y2 b m, smul_mul_assoc, coefficient_bound_of_algebraic_independence, Matrix.smul_apply, diagonal_mul] at this
  exact_mod_cast pow_eq_zero_iff two_ne_zero |>.1 (Int.cast_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (sq b m))).resolve_right n))

end finite_scale_index.bounded_affine_hypersurface_realization
