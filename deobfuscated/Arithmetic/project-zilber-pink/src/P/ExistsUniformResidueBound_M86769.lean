import P.ExistsBoundedIntegralRealization_M83157
import P.FiniteRelationWitnesses_M97051

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.G.I
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.U Filter Topology
open W (BoundedCentralizerWitness isi_100 valuative_differential_condition)
open NormedSpace (exp)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix summand_witt_lift)
open scoped N.monodromy_comparison_condition
open Complex hiding exp
open P (exists_bounded_polynomial_coefficients local_parameter_action_1)
open B (prime_transform_condition FiniteRelationWitnesses int_cast_matrix_mul strict_valuation_product_bounds)
variable {D : IsHypersurfacePresentation} {T : ℝ} {x : complex_coordinate_condition D.n ℝ} {P : matrix_transformation_group D.n} {F F' : transform_compatible D.n ℝ}
theorem matrix_bound_mul_1 (t : 2 ≤ T) {p q r : Type} [Fintype q] {A : Matrix p q ℝ} {B : Matrix q r ℝ} {ν i : ℕ} {β : ℝ} (l : Fintype.card q ≤ ν)
    (a : recursive_degree_bound_1 A (T ^ i)) (b : recursive_degree_bound_1 B β) (z : 0 ≤ β) : recursive_degree_bound_1 (A * B) (T ^ (ν + i) * β) := fun j k =>
  (a.mul b j k).trans (mul_le_mul_of_nonneg_right (zero_free_polydisc_mul t (nat_cast_le_pow_of_le l t) le_rfl (by positivity)) z)
theorem representation_power_bound (t : 2 ≤ T) {p q : Type} {A : Matrix p q ℝ} {N n i : ℕ} (l : N ≤ n) (a : recursive_degree_bound_1 A (T ^ i)) :
    recursive_degree_bound_1 (lie_representation_of_adjoint_generation (Fin N) A) (T ^ (i * n)) := fun j k => (a.lie_representation_of_adjoint_generation j k).trans (by
  rw [← pow_mul, Fintype.card_fin]
  exact pow_le_restrict_scalars t (Nat.mul_le_mul_left _ l))
theorem exists_uniform_residue_bound (A : transform_compatible D.n ℝ) (i j : Fin D.n) : (exists_congruent_lift_of_small_coordinates ℝ P⁻¹ * A) i j = (exists_common_pullback_ring P).repr (A *ᵥ Pi.single j 1) i := by
  rw [repr_eq_inv_mul_vec, mulVec_mulVec, mulVec_single_one]
  rfl
theorem finite_type_of_open_fiber_point (e : D.exists_exponential_summability x = F'ᵀ * F') (v : complex_coordinate_condition D.n ℝ) : 𝐐[D, x] v v = (F' *ᵥ v) ⬝ᵥ F' *ᵥ v := by
  rw [N.monodromy_comparison_condition.quotient_mk_eq_of_eventually_eq, e, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem quadratic_form_column_eq_one (u : F * F' = 1) (e : D.exists_exponential_summability x = F'ᵀ * F') (j : Fin D.n) : 𝐐[D, x] (F *ᵥ Pi.single j 1) (F *ᵥ Pi.single j 1) = 1 := by
  rw [finite_type_of_open_fiber_point e, mulVec_mulVec, mul_eq_one_comm.1 u, one_mulVec, single_dotProduct, one_mul, Pi.single_eq_same]
theorem integral_extension_of_valuation_gap (s : matrix_action_bound D x P T) (e : D.exists_exponential_summability x = F'ᵀ * F') : recursive_degree_bound_1 (F' * exists_congruent_lift_of_small_coordinates ℝ P) (T ^ 1) := fun i j => norm_bound_operator_action s.2.1 (le_trans (by
  rw [finite_type_of_open_fiber_point e, column_eq_mul_single, mulVec_mulVec, mulVec_single_one, sq]
  exact Finset.single_le_sum (f := fun i => (F' * exists_congruent_lift_of_small_coordinates ℝ P) i j * (F' * exists_congruent_lift_of_small_coordinates ℝ P) i j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
    (s.tendsto_of_flat_valuation_transfer j)) le_rfl
theorem representation_mul_inv (R : Type) [CommRing R] (N : ℕ) (γ : matrix_transformation_group D.n) : lie_representation_of_adjoint_generation (Fin N) (γ.1.map (Int.castRingHom R)) *
    lie_representation_of_adjoint_generation (Fin N) (γ⁻¹.1.map (Int.castRingHom R)) = 1 := (matrix_map_mul_2 _ _).symm.trans ((congrArg _ (lift_mul_inv_and_inv_mul γ).1).trans point_representation_one)
theorem vec_mul_injective_mul_representation {d N : ℕ} {W : Matrix (Fin d) (Fin N → Fin D.n) ℤ} (h : Function.Injective (W.map (Int.castRingHom ℂ)).vecMul)
    (γ : matrix_transformation_group D.n) : Function.Injective ((W * lie_representation_of_adjoint_generation (Fin N) γ.1).map (Int.castRingHom ℂ)).vecMul := fun u v e => h (by
  simpa only [Matrix.map_mul, map_binary_specialization, vecMul_vecMul, Matrix.mul_assoc, representation_mul_inv, Matrix.mul_one] using
    congrArg (· ᵥ* lie_representation_of_adjoint_generation (Fin N) (γ⁻¹.1.map (Int.castRingHom ℂ))) e)
theorem exists_uniform_quadratic_action_bound (D : IsHypersurfacePresentation) : ∃ C : ℝ, 1 ≤ C ∧ ∀ u ∈ D.X, matrix_action_bound D u 1 (C * (1 + ‖u‖) ^ 2) ∧ 1 + deriv_div_sub_of_eigenvectors D D.y₀ u ≤ C * (1 + ‖u‖) ^ 2 := by
  have C := matrix_reduction_of_auxiliary_bounds (exists_bounded_polynomial_coefficients (D := D))
  obtain ⟨A, exists_preimage_of_mem_degree_zero, hA⟩ : ∃ A, 0 ≤ A ∧ ∀ i, 𝐐[D, D.y₀] (exists_common_pullback_ring 1 i) (exists_common_pullback_ring 1 i) ≤ A := ⟨_, Finset.sum_nonneg fun _ _ => C.dot_mul_vec_nonneg_of_mem _, fun i =>
    Finset.single_le_sum (f := fun i => 𝐐[D, D.y₀] (exists_common_pullback_ring 1 i) (exists_common_pullback_ring 1 i)) (fun _ _ => C.dot_mul_vec_nonneg_of_mem _) (Finset.mem_univ i)⟩
  obtain ⟨α, a1, a2, a3, le_one_sub_inv_mul⟩ : ∃ α : ℝ, 1 ≤ α ∧ A ≤ α ∧ D.n ≤ α ∧ D.n ^ 2 * A ≤ α :=
    ⟨max (max 1 A) (max D.n (D.n ^ 2 * A)), by simp, by simp, by simp, by simp⟩
  refine ⟨5 * α ^ 2, by nlinarith, fun u m => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (1 + ‖u‖) ^ 2 := ⟨_, rfl⟩
  have s1 : 1 ≤ s := hs ▸ one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  have k := conjugate_diagonal_quadratic_le (P := 1) (v := u) (A := s * A) exists_bounded_polynomial_coefficients fun i => mul_le_mul (by
    rw [repr_eq_inv_mul_vec, inv_one, show exists_congruent_lift_of_small_coordinates ℝ (1 : matrix_transformation_group D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec, hs, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm u i).trans (le_add_of_nonneg_left zero_le_one)) 2) (hA i) (C.dot_mul_vec_nonneg_of_mem _)
      (by linarith)
  replace k := k.trans ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left le_one_sub_inv_mul (by linarith)))
  have shifted_commutator_sandwich_eq_zero : α ≤ s * α := le_mul_of_one_le_left (by linarith) s1
  have mul_106 : s * α ≤ s * α * α := le_mul_of_one_le_right (by linarith) a1
  rw [← hs, deriv_div_sub_of_eigenvectors, quadratic_form_eq_neg_dot_product]
  exact ⟨⟨m, by linarith, fun i => (power_series_map_of_derivations C u _).trans ((mul_le_mul (show _ ≤ 1 + 2 * (s * α) by linarith) ((hA i).trans a2)
    (C.dot_mul_vec_nonneg_of_mem _) (by linarith)).trans (by linarith))⟩, by linarith [C.quadratic_sub_le u D.y₀, quadratic_value_le_dimension D.mem]⟩

theorem uniform_height_bound_of_matrix_action (z : power_series_evaluation_valuation_condition) (n ν j : ℕ) : ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) (T N m : ℕ) x P (u : Fin m → complex_coordinate_condition D.n ℤ), D.n ≤ n → N ≤ n →
    Fintype.card (Fin N → Fin D.n) ≤ ν → matrix_action_bound D x P T → (∀ i, quadratic_forms_eq_sum_embeddings D x (projective_line_zero_count (u i)) ≤ T ^ j) →
    ∃ (d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℤ), d ≤ ν ∧ recursive_degree_bound_1 (W.map (Int.castRingHom ℝ) * lie_representation_of_adjoint_generation (Fin N) (exists_congruent_lift_of_small_coordinates ℝ P)) (T ^ c) ∧
      (∀ e : Fin m × complex_coordinate_condition D.n ℤ, W * bilinear_indexed_matrix D.L (Fin N) ℤ (u e.1) e.2 = 0) ∧ Function.Injective (W.map (Int.castRingHom ℂ)).vecMul ∧
      ∀ w, (∀ e : Fin m × complex_coordinate_condition D.n ℤ, w ᵥ* (bilinear_indexed_matrix D.L (Fin N) ℤ (u e.1) e.2).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ) := by
  obtain ⟨c, z⟩ := exists_bounded_integer_matrix z ν
  refine ⟨(n + (j + 1 + 1 + eval_product_coeff_relation n) + 1 + 1 + 1) * c, fun D T N m x P u l l' l'' s q => ?_⟩
  have t := s.2.1
  have C := matrix_reduction_of_auxiliary_bounds s.1
  obtain ⟨d, W, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient, h_le_6298⟩ := z _ _ (fun e : Fin m × Fin D.n => lie_representation_of_adjoint_generation (Fin N) P⁻¹.1 *
      (bilinear_indexed_matrix D.L (Fin N) ℤ (u e.1) (P.1ᵀ e.2) * lie_representation_of_adjoint_generation (Fin N) P.1)) (T ^ (n + (j + 1 + 1 + eval_product_coeff_relation n) + 1 + 1)) l'' fun e I J => by
    have k := zero_free_polydisc_mul t (quadratic_form_eq_neg_dot_product x _ ▸ q e.1) (s.tendsto_of_flat_valuation_transfer e.2) (C.dot_mul_vec_nonneg_of_mem _)
    have shifted_commutator_sandwich_eq_zero := tensor_action_degree_bound (κ := Fin N) (X := exists_congruent_lift_of_small_coordinates ℝ P⁻¹ * (ad D.L ℝ ⁅projective_line_zero_count (u e.1), exists_common_pullback_ring P e.2⁆ * exists_congruent_lift_of_small_coordinates ℝ P)) (fun a b => norm_bound_operator_action t (by
      rw [exists_uniform_residue_bound, ← mulVec_mulVec, ← column_eq_mul_single]
      exact s.scalar_tower_polynomial_comparison l ((C.power_series_lift_of_generators _ _).trans (zero_free_polydisc_mul t ((C.power_series_lift_of_generators _ _).trans k) (s.tendsto_of_flat_valuation_transfer b) (C.dot_mul_vec_nonneg_of_mem _))) a) le_rfl) I J
    replace shifted_commutator_sandwich_eq_zero := shifted_commutator_sandwich_eq_zero.trans (zero_free_polydisc_mul t (nat_cast_le_pow_of_le ((Fintype.card_fin N).trans_le l') t) le_rfl (by positivity))
    have mul_106 := (mul_le_of_le_one_right (abs_nonneg _) (identity_matrix_bound I J)).trans (norm_bound_operator_action t (j := n + (j + 1 + 1 + eval_product_coeff_relation n) + 1) ((C.triple_iterate_le_of_ack_bound _ _).trans k)
      (by omega))
    have r : ∀ v : complex_coordinate_condition D.n ℤ, Int.castRingHom ℝ ∘ v = projective_line_zero_count v := fun v => funext fun i => (cast_vector_apply v i).symm
    rw [← Int.cast_le (R := ℝ), Int.cast_abs, Int.cast_natCast, Nat.cast_pow]
    change |(Matrix.map _ (Int.castRingHom ℝ)) I J| ≤ _
    rw [Matrix.map_mul, Matrix.map_mul, map_binary_specialization, map_binary_specialization, map_bilinear_indexed_matrix, r, r, ← pullback_eq_cast_transpose_row, bilinear_indexed_matrix, LinearMap.mk₂_apply, add_mul, smul_mul_assoc,
      smul_mul_assoc, one_mul, ← tensor_action_intertwining (g := P.1.map (Int.castRingHom ℝ)) (x' := ad D.L ℝ (_ *ᵥ _)) ((mul_assoc _ _ _).symm.trans
        ((congrArg (· * _) (lift_mul_inv_and_inv_mul P).1).trans (one_mul _))), mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc,
      mul_eq_one_comm.1 (representation_mul_inv ℝ N P), one_mul, two_smul]
    exact (abs_add_le _ _).trans (zero_free_polydisc_add t ((abs_add_le _ _).trans (zero_free_polydisc_add t shifted_commutator_sandwich_eq_zero shifted_commutator_sandwich_eq_zero)) ((abs_mul _ _).trans_le mul_106))
  have ist_101 : lie_representation_of_adjoint_generation (Fin N) P.1 * lie_representation_of_adjoint_generation (Fin N) P⁻¹.1 = 1 := by rw [← matrix_map_mul_2, P.mul_inv, point_representation_one]
  refine ⟨d, W * lie_representation_of_adjoint_generation (Fin N) P⁻¹.1, tez_100, fun a b => ?_, fun e => ?_, vec_mul_injective_mul_representation invariant_period_coefficient _, fun w k => ?_⟩
  · rw [Matrix.map_mul, map_binary_specialization, Matrix.mul_assoc, show _ * lie_representation_of_adjoint_generation (Fin N) (exists_congruent_lift_of_small_coordinates ℝ P) = 1 from representation_mul_inv ℝ N P⁻¹, Matrix.mul_one, pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (zero_free_polydisc_add t le_rfl (t.trans (le_self_pow₀ (by linarith) (by omega)))) c)
    rw [map_apply, eq_intCast]
    exact_mod_cast twm_100 a b
  · rw [← one_mulVec e.2, ← P.mul_inv, ← mulVec_mulVec, ← vecMul_transpose, vecMul_eq_sum, map_sum, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrArg (· * lie_representation_of_adjoint_generation (Fin N) P⁻¹.1) (analytic_tensor_entry (e.1, i))
    simp only [Matrix.mul_assoc, ist_101, mul_one, Matrix.zero_mul] at this
    rw [map_smul, Matrix.mul_smul, Matrix.mul_assoc, this, smul_zero]
  obtain ⟨v, wed_100⟩ := h_le_6298 (w ᵥ* lie_representation_of_adjoint_generation (Fin N) (P.1.map (Int.castRingHom ℂ))) fun e => by
    rw [Matrix.map_mul, Matrix.map_mul, map_binary_specialization, vecMul_vecMul, ← mul_assoc, representation_mul_inv, one_mul, ← vecMul_vecMul, k (e.1, _), zero_vecMul]
  exact ⟨v, by rw [Matrix.map_mul, map_binary_specialization, ← vecMul_vecMul, ← wed_100, vecMul_vecMul, representation_mul_inv, vecMul_one]⟩

theorem exists_quartic_duplication_matrix (nu : finite_fiber_closure) (n ν c : ℕ) : ∃ a e : ℕ, ∀ (D : IsHypersurfacePresentation) (T : ℝ) x P (N d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℝ),
    D.n ≤ n → N ≤ n → Fintype.card (Fin N → Fin D.n) ≤ ν → d ≤ ν → d ≠ 0 → matrix_action_bound D x P T → recursive_degree_bound_1 (W * lie_representation_of_adjoint_generation (Fin N) (exists_congruent_lift_of_small_coordinates ℝ P)) (T ^ c) →
    ∀ (Z : Matrix (Fin d) (Fin N → Fin D.n) ℤ) (F p k : transform_compatible D.n ℝ) (L : Matrix (Fin N → Fin D.n) (Fin N → Fin D.n) ℝ) (R : transform_compatible d ℂ) (ℓ σ j G : ℝ), ∀ y ∈ D.X,
      (∀ j, 𝐐[D, y] (F *ᵥ Pi.single j 1) (F *ᵥ Pi.single j 1) = 1) → recursive_degree_bound_1 L ℓ → 0 ≤ ℓ → 0 < G → 0 < σ → differential_height_family_condition D p → differential_height_family_condition D k → k *ᵥ y = x →
      R.det ^ 2 = 1 → Function.Injective (Z.map (Int.castRingHom ℂ)).vecMul →
      Z.map (Int.castRingHom ℝ) = σ • (W * lie_representation_of_adjoint_generation (Fin N) p * lie_representation_of_adjoint_generation (Fin N) F * L) →
      Z.map (Int.castRingHom ℂ) = (σ : ℂ) • (R * Matrix.map (W * lie_representation_of_adjoint_generation (Fin N) k * lie_representation_of_adjoint_generation (Fin N) F * L) ofRealHom) →
      j ^ 2 * polynomial_differentiation_condition_1.lie_representation_of_adjoint_generation D (p *ᵥ y) x = σ ^ 2 * G →
        T ≤ T ^ a * ℓ ^ 2 / G * j ^ 2 ∧ recursive_degree_bound_1 (Z.map (Int.castRingHom ℝ)) ((T ^ a * ℓ ^ 2 / G * j ^ 2) ^ (e + 1)) := by
  obtain ⟨c₀, c0, nu⟩ := nu n
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, b = fun i => ν + (ν + c + i * n) := ⟨_, rfl⟩
  refine ⟨ν + b (eval_product_coeff_relation n) + b (eval_product_coeff_relation n) + ν.factorial + 1, b ((c₀ + 1 + 1) * c₀ + eval_product_coeff_relation n),
    fun D T x P N d W l l1 exists_square_decomposition_of_quartic exi_119 d0 s w Z F p k L R ℓ σ j G y m hF hL analytic_at_of_local_condition period_function_space h_loc_2974 exists_finite_level_representatives rk prime_bound_of_valuation_reduction hR sum_imaginary_smul_eq e1 e2 spe_100 => ?_⟩
  have t := s.2.1
  have exists_uniform_lattice_bound_1 : ∀ g (u : ℝ) i, differential_height_family_condition D g → T ≤ u → (∀ j, 𝐐[D, g *ᵥ y] (derivation_eq_on_transcendence_basis P j) (derivation_eq_on_transcendence_basis P j) ≤ u ^ i) →
      recursive_degree_bound_1 (W * lie_representation_of_adjoint_generation (Fin N) g * lie_representation_of_adjoint_generation (Fin N) F * L) (u ^ b i * ℓ) := fun g u i r v q => by
    have mem_subfield_of_algebraic_sequence := t.trans v
    have := matrix_bound_mul_1 mem_subfield_of_algebraic_sequence exists_square_decomposition_of_quartic (fun a b => (w a b).trans (pow_le_pow_left₀ (by linarith) v c)) (representation_power_bound mem_subfield_of_algebraic_sequence l1 (A := exists_congruent_lift_of_small_coordinates ℝ P⁻¹ * (g * F))
      fun a b => norm_bound_operator_action mem_subfield_of_algebraic_sequence (by
        rw [exists_uniform_residue_bound, ← mulVec_mulVec]
        exact (scalar_tower_polynomial_comparison (r.2 y m) _ a).trans (by rw [quadratic_form_map_mul_vec r.1, hF, one_mul]; exact q a)) le_rfl) (by positivity)
    rw [← pow_add, Matrix.mul_assoc, ← matrix_map_mul_2, ← mul_assoc, (lift_mul_inv_and_inv_mul P).1, one_mul, matrix_map_mul_2, ← Matrix.mul_assoc] at this
    exact hb ▸ matrix_bound_mul_1 mem_subfield_of_algebraic_sequence exists_square_decomposition_of_quartic this hL analytic_at_of_local_condition
  have shifted_commutator_sandwich_eq_zero := matrix_bound_of_det_sq_eq_one d0 Z sum_imaginary_smul_eq hR (exists_uniform_lattice_bound_1 k T _ rk le_rfl (prime_bound_of_valuation_reduction ▸ (s.exists_dual_coordinate_expansion l).2)) e2
  have mul_106 := mul_le_mul_of_nonneg_left (zero_free_polydisc_mul t (zero_free_polydisc_mul t (zero_free_polydisc_mul t (nat_cast_le_pow_of_le exists_square_decomposition_of_quartic t) (le_refl (T ^ b (eval_product_coeff_relation n))) (by positivity))
    (le_refl (T ^ b (eval_product_coeff_relation n))) (by positivity)) (nat_cast_le_pow_of_le (Nat.factorial_le exi_119) t) (by positivity)) (sq_nonneg (σ * ℓ))
  replace mul_106 := (shifted_commutator_sandwich_eq_zero.trans_eq (by ring)).trans mul_106
  obtain ⟨tendsto_inv_pow_at_top_zero, r1, -, r2, -⟩ := nu D l _ (exists_finite_level_representatives.2 y m) x s.1
  have q0 : 0 ≤ deriv_div_sub_of_eigenvectors D x (p *ᵥ y) := (quadratic_form_eq_neg_dot_product _ _).ge.trans' ((matrix_reduction_of_auxiliary_bounds s.1).dot_mul_vec_nonneg_of_mem _)
  have a1 : 1 ≤ T ^ (ν + b (eval_product_coeff_relation n) + b (eval_product_coeff_relation n) + ν.factorial) := one_le_pow₀ (by linarith)
  rw [pow_succ T]
  generalize T ^ (ν + b (eval_product_coeff_relation n) + b (eval_product_coeff_relation n) + ν.factorial) = A, polynomial_differentiation_condition_1.lie_representation_of_adjoint_generation D (p *ᵥ y) x = ρ, deriv_div_sub_of_eigenvectors D x (p *ᵥ y) = δ at *
  obtain ⟨u, hu⟩ : ∃ u, u = A * T * ℓ ^ 2 / G * j ^ 2 := ⟨_, rfl⟩
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : u * ρ = T * ((σ * ℓ) ^ 2 * A) := by rw [hu, mul_assoc, spe_100]; field_simp
  have scaled_product_le_scaled_sq : u * ρ ≤ u := mul_le_of_le_one_right (by rw [hu]; positivity) ((le_mul_of_one_le_right tendsto_inv_pow_at_top_zero.le
    (le_add_of_nonneg_right (by positivity))).trans r1)
  have connected_invariant_open_comparison : T ≤ u * ρ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection ▸ le_mul_of_one_le_right (by linarith) mul_106
  have v := connected_invariant_open_comparison.trans scaled_product_le_scaled_sq
  have mem_subfield_of_algebraic_sequence := t.trans v
  have card_orthogonal_set_le : (σ * ℓ) ^ 2 ≤ u ^ 1 := by nlinarith [le_mul_of_one_le_right (sq_nonneg (σ * ℓ)) a1]
  have differential_generating_system_seven : δ / c₀ ≤ u ^ 1 := le_of_mul_le_mul_left (by linarith) tendsto_inv_pow_at_top_zero
  rw [div_le_iff₀' (Nat.cast_pos.2 c0)] at differential_generating_system_seven
  have differential_generating_system_2 := zero_free_polydisc_add mem_subfield_of_algebraic_sequence (one_le_pow₀ (by linarith)) ((le_abs_self _).trans (norm_bound_operator_action mem_subfield_of_algebraic_sequence ((Real.sq_sqrt q0).trans_le (differential_generating_system_seven.trans
    (zero_free_polydisc_mul mem_subfield_of_algebraic_sequence (nat_cast_le_pow_of_le le_rfl mem_subfield_of_algebraic_sequence) le_rfl (by positivity)))) le_rfl))
  rw [← hu, e1]
  refine ⟨v, fun a i => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos h_loc_2974]
  refine (mul_le_mul_of_nonneg_left (exists_uniform_lattice_bound_1 p u _ exists_finite_level_representatives v (fun j => (quadratic_form_eq_neg_dot_product _ _).ge.trans ((r2 _).trans (zero_free_polydisc_mul mem_subfield_of_algebraic_sequence ((pow_le_pow_left₀
    (by positivity) differential_generating_system_2 _).trans_eq (pow_mul _ _ _).symm) ((quadratic_form_eq_neg_dot_product _ _).trans_le (((s.exists_dual_coordinate_expansion l).2 j).trans (pow_le_pow_left₀ (by linarith) v _)))
      ((quadratic_form_eq_neg_dot_product _ _).ge.trans' ((matrix_reduction_of_auxiliary_bounds s.1).dot_mul_vec_nonneg_of_mem _))))) a i) h_loc_2974.le).trans ((mul_left_comm _ _ _).trans_le ?_)
  exact zero_free_polydisc_mul mem_subfield_of_algebraic_sequence le_rfl ((le_abs_self _).trans (norm_bound_operator_action mem_subfield_of_algebraic_sequence card_orthogonal_set_le le_rfl)) (by positivity)

theorem exists_etale_chart_auxiliary (cn : smooth_continuity_condition_2) (cont_diff_at_smul_fderiv_apply : analytic_matrix_condition_2) (M : ℕ) {g : transform_compatible D.n ℂ} {C : ℝ} {c k : ℕ} (h : prime_transform_condition g C c) (hk : 2 * c + 2 ≤ k) :
    ∃ (ι : Type) (γ : ι → matrix_transformation_group D.n) (i₁ : ι), (∀ i, γ i ∈ D.norm_kronecker_eq_mul M) ∧ (∀ i j, D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D (γ i)) = D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D (γ j)) → i = j) ∧
      D.OrthogonalTripotentDecomposition M k (fun y => ∑' i, 1 / D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D (γ i)) y ^ k) ∧ ∀ y ∈ D.X, D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D (γ i₁)) y = D.automorphy_factor_pow_ne_zero_and_continuous g y ∧
        Summable fun i => ‖1 / D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D (γ i)) y ^ k‖ := by
  choose γ hγ eγ using fun φ : FiniteRelationWitnesses M g => φ.2
  have ia := fun δ (h : δ ∈ D.norm_kronecker_eq_mul M) => (((canonical_heights D M).1 δ).1 h).1
  have ev : ∀ i y (hy : y ∈ D.X), D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D (γ i)) y = i.1 ⟨y, hy⟩ := fun i y hy => (congrFun (eγ i) ⟨y, hy⟩).symm
  have co := fun δ h y hy => (cn D).1 _ (local_parameter_action_1 (ia δ h)).1 y hy _ ((local_parameter_action_1 (ia δ h)).2.2 y hy)
  have am := fun δ h y hy => ((local_parameter_action_1 (ia δ h)).2.2 y hy).1
  obtain ⟨s1, s2⟩ := cont_diff_at_smul_fderiv_apply D _ (fun i => g * local_parameter D (γ i)) (fun _ _ => 1) (max C 1) c
    (fun _ => ⟨fun _ => 1, differentiableOn_const _, fun _ _ => rfl⟩) (fun y hy => ⟨fun i =>
      ⟨((h y hy).1 _ (ia _ (hγ i))).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (norm_nonneg _)), norm_one.le.trans (one_le_mul_of_one_le_of_one_le (le_max_right _ _)
          (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _))
            (le_add_of_nonneg_right (norm_nonneg _)))))⟩, fun T hT s hs => by
      have := (h y hy).2 T hT (s.map (Function.Embedding.subtype _)) fun φ hφ => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hφ
        exact ⟨_, ia _ (hγ i), eγ i, hs i hi⟩
      rw [Finset.card_map] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩) k hk
  refine ⟨_, γ, ⟨_, 1, one_mem _, rfl⟩, hγ, fun i j e => Subtype.ext (funext fun x => by rw [← ev _ x.1 x.2, ← ev _ x.1 x.2, e]),
    ⟨s1, fun δ hδ y hy => ?_⟩, fun y hy => ⟨(ev _ y hy).trans (congrArg (D.automorphy_factor_pow_ne_zero_and_continuous · y) (by rw [strict_valuation_product_bounds, mul_one])),
      (s2 {y} (Set.singleton_subset_iff.2 hy) isCompact_singleton 1 one_pos).elim fun _ h => (h y rfl).1⟩⟩
  obtain ⟨r, is_analytic_over_of_involution_preserving⟩ : ∃ r : ∀ δ ∈ D.norm_kronecker_eq_mul M, FiniteRelationWitnesses M g → FiniteRelationWitnesses M g, ∀ δ h i, ∀ x ∈ D.X,
      D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D (γ (r δ h i))) x = D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D (γ i * δ)) x :=
    ⟨fun δ h i => ⟨_, γ i * δ, mul_mem (hγ i) h, rfl⟩, fun δ h i x hx => ev _ x hx⟩
  have rr : ∀ δ δ' h h', δ * δ' = 1 → ∀ i, r δ' h' (r δ h i) = i := fun δ δ' h h' e i => Subtype.ext (funext fun x => by
    rw [← ev _ x.1 x.2, ← ev _ x.1 x.2, is_analytic_over_of_involution_preserving _ _ _ _ x.2, int_cast_matrix_mul, ← mul_assoc, (co δ' h' _ x.2).2.1, is_analytic_over_of_involution_preserving _ _ _ _ (am δ' h' _ x.2),
      ← (co δ' h' _ x.2).2.1, mul_assoc, ← int_cast_matrix_mul, mul_assoc, e, mul_one])
  show ∑' i, 1 / D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D (γ i)) (arithmeticAction_1 δ y) ^ k = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D δ) y ^ k * ∑' i, 1 / D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D (γ i)) y ^ k
  rw [← (Equiv.mk (r δ hδ) (r δ⁻¹ (inv_mem hδ)) (rr _ _ _ _ (mul_inv_cancel _)) (rr _ _ _ _ (inv_mul_cancel _))).tsum_eq
    fun i => 1 / D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D (γ i)) y ^ k, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [Equiv.coe_fn_mk, is_analytic_over_of_involution_preserving _ _ _ _ hy, int_cast_matrix_mul, ← mul_assoc, (co δ hδ y hy).2.1, mul_pow, one_div, one_div, mul_inv,
    mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ (co δ hδ y hy).1), mul_one]

end finite_scale_index.analytic_on_complex_ball.G.I
