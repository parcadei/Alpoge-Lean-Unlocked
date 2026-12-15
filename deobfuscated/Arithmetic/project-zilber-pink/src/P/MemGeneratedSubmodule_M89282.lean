import P.BlockDiagonalAdjoint_M55655
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.G
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem mem_generated_submodule {Λ : Set (HomogeneousDerivationPolynomial g ℤ)} {y : HomogeneousDerivationPolynomial g ℤ} (h : y ∈ Λ) : etale_solution_span_pow y ∈ real_span_of_lattice Λ := Submodule.subset_span ⟨y, h, rfl⟩
theorem map_span_mem_of_generators {W : Type} [AddCommGroup W] [Module ℝ W] {Λ : Set (HomogeneousDerivationPolynomial g ℤ)} (f : HomogeneousDerivationPolynomial g ℝ →ₗ[ℝ] W) (U : Submodule ℝ W)
    (h : ∀ y ∈ Λ, f (etale_solution_span_pow y) ∈ U) : ∀ y ∈ real_span_of_lattice Λ, f y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem lattice_span_mul_mem {Λ Λ' : Set (HomogeneousDerivationPolynomial g ℤ)} {P Q : HomogeneousDerivationPolynomial g ℤ} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ') :
    ∀ y ∈ real_span_of_lattice Λ, etale_solution_span_pow P * y * etale_solution_span_pow Q ∈ real_span_of_lattice Λ' :=
  map_span_mem_of_generators (LinearMap.mulRight ℝ (etale_solution_span_pow Q) ∘ₗ LinearMap.mulLeft ℝ (etale_solution_span_pow P)) _ fun y hy => by
    have := mem_generated_submodule (h y hy)
    rwa [homogeneous_eval_mul, homogeneous_eval_mul] at this
theorem etale_derivation_pairing (y z : HomogeneousDerivationPolynomial g ℤ) : ((derivation_pairing y z : ℤ) : ℝ) = derivation_pairing (etale_solution_span_pow y) (etale_solution_span_pow z) := by
  have blo_104 : ∀ i j, ((J (Fin g) ℤ i j : ℤ) : ℝ) = J (Fin g) ℝ i j := by
    rintro (i | i) (j | j) <;> simp [J, one_apply]
  have hW : etale_solution_span_pow (FiniteVariableFamily g ℤ) = FiniteVariableFamily g ℝ := by ext p q; simp [etale_solution_span_pow, FiniteVariableFamily, kroneckerMap_apply, blo_104]
  have e : derivation_pairing (etale_solution_span_pow y) (etale_solution_span_pow z) = (etale_solution_span_pow (y * FiniteVariableFamily g ℤ * zᵀ * FiniteVariableFamily g ℤ)).trace := by
    rw [homogeneous_eval_mul, homogeneous_eval_mul, homogeneous_eval_mul, hW]; rfl
  rw [e]; simp [derivation_pairing, trace, etale_solution_span_pow]
theorem abs_trace_le_card_mul_1 {n : Type} [Fintype n] {b : ℝ} {x : Matrix n n ℝ} (h : has_normalized_inverse_data b x) : |x.trace| ≤ Fintype.card n * b :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun c _ => h c c).trans (by simp))
theorem normalized_inverse_for_real_variables : has_normalized_inverse_data 1 (FiniteVariableFamily g ℝ) := by
  have h : has_normalized_inverse_data 1 (J (Fin g) ℝ) := by simpa using normalized_inverse_symplectic (g := g) bounded_one
  exact normalized_inverse_mono (normalized_inverse_data_kronecker h h) (by norm_num)

theorem absolute_value_polynomial_bound_1 : polynomial_fiber_condition_3 := fun symplectic_phase_eq t2 matrix_submodule_bound_combined g => by
  obtain ⟨-, -, t2⟩ := t2 g
  obtain ⟨_, -, matrix_submodule_bound_combined⟩ := matrix_submodule_bound_combined g
  set P : ℕ := Fintype.card (power_series_order_ideal g × power_series_order_ideal g) with hP
  obtain ⟨c, hc⟩ := exists_pow_bound ((P * P : ℕ) * 4 * ((P * P).factorial * ((P : ℝ) ^ 4 + 1) ^ (P * P))) (2 + 2 * (P * P))
  refine ⟨c, fun 𝔩 τ N v n x B hn hp hB hN hx li st => ?_⟩
  obtain ⟨H, hH, bracket_quadratic_form_le, -⟩ := t2 τ hn.1
  obtain ⟨d0, d1, -⟩ := matrix_submodule_bound_combined 𝔩 τ N v hn hp
  let φ : Module.End ℝ (HomogeneousDerivationPolynomial g ℝ) := LinearMap.mulRight ℝ (etale_solution_span_pow v) - LinearMap.mulLeft ℝ (etale_solution_span_pow v)
  have hφ : ∀ y, φ y = y * etale_solution_span_pow v - etale_solution_span_pow v * y := fun _ => rfl
  have hφ' : ∀ y, φ (etale_solution_span_pow y) = etale_solution_span_pow (y * v - v * y) := fun y => by rw [etale_solution_span_sub, homogeneous_eval_mul, homogeneous_eval_mul, hφ]
  have cm : Commute (DomainScaleBound (complex_of_rooted_direction_system τ) (complex_of_rooted_direction_system τ)) φ := by
    ext1 y
    rw [domain_scale_eq_ad_sub] at d0
    simp only [Module.End.mul_apply, domain_scale_eq_ad_sub, hφ]
    linear_combination (norm := noncomm_ring) y * d0 - d0 * y
  have hs : real_span_of_lattice (Set.range x) = Submodule.span ℝ (Set.range fun i => etale_solution_span_pow (x i)) := by
    rw [real_span_of_lattice, ← Set.range_comp]; rfl
  let local_subgroup_bound : Matrix (Fin n) (Fin n) ℤ := of fun i j => derivation_pairing (x i) (x j)
  let h_loc_4988 : Matrix (Fin n) (Fin n) ℤ := of fun i j => derivation_pairing (x i * v - v * x i) (x j * v - v * x j)
  have := symplectic_phase_eq _ (block_diagonal_adjoint (FiniteVariableFamily g ℝ) (FiniteVariableFamily g ℝ)) (lattice_theta_summand (complex_of_rooted_direction_system τ)) φ n (fun i => etale_solution_span_pow (x i)) (4 * N ^ 2)
    ((Int.castRingHom ℝ).mapMatrix local_subgroup_bound) ((Int.castRingHom ℝ).mapMatrix h_loc_4988)
    (fun u w => (bracket_quadratic_form_le u w).trans ((trace_pairing_symmetric (transpose_eq_of_positive_semidefinite hH.inv.posSemidef) (transpose_eq_of_positive_semidefinite hH.posSemidef) _ _).trans (bracket_quadratic_form_le w u).symm))
    (fun u hu => (trace_transpose_mul_pos_1 hH.inv hH hu).trans_eq (bracket_quadratic_form_le u u).symm)
    ((Commute.one_left φ).add_left (((cm.pow_left 2).mul_left
      ((cm.pow_left 2).add_left (Commute.ofNat_left 16 φ))).smul_left _)) d1 li
    (fun i => by
      have m := mem_generated_submodule (Set.mem_range_self (f := x) i)
      rw [← hs]
      simp only [lattice_theta_summand, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, pow_two,
        Module.End.ofNat_apply, Module.End.one_apply]
      exact add_mem m (Submodule.smul_mem _ _ (st _ (st _ (add_mem (st _ (st _ m)) (nsmul_mem m _))))))
    (fun i j => ⟨etale_derivation_pairing _ _, by rw [hφ', hφ']; exact etale_derivation_pairing _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · refine Or.inl fun y hy => sub_eq_zero.1 ?_
    exact map_span_mem_of_generators φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) y hy
  have e : (((Int.castRingHom ℝ).mapMatrix local_subgroup_bound).adjugate * (Int.castRingHom ℝ).mapMatrix h_loc_4988).trace =
      ((local_subgroup_bound.adjugate * h_loc_4988).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e] at h1 h2
  refine Or.inr ⟨(local_subgroup_bound.adjugate * h_loc_4988).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn' : n ≤ P * P := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at this
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix local_subgroup_bound i j| ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := fun i j => by
      have := abs_trace_le_card_mul_1 (normalized_inverse_data_mul_2 (normalized_inverse_data_mul_2 (normalized_inverse_data_mul_2 (normalized_inverse_cast_iff.2 (hx i)) normalized_inverse_for_real_variables) (normalized_inverse_transpose (normalized_inverse_cast_iff.2 (hx j)))) normalized_inverse_for_real_variables)
      refine ((congrArg abs (etale_derivation_pairing (x i) (x j))).trans_le this).trans ?_
      rw [← hP]; nlinarith [sq_nonneg B]
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := by
      have : (0 : ℝ) ≤ (P : ℝ) ^ 4 := by positivity
      nlinarith [mul_nonneg this (sq_nonneg B)]
    calc _ ≤ ((P * P : ℕ) : ℝ) * (4 * B ^ 2) * ((P * P).factorial * (((P : ℝ) ^ 4 + 1) * B ^ 2) ^ (P * P)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · refine Int.natCast_dvd.1 (Finset.dvd_sum fun i _ => relative_derivation_mul_left _ (fun i j => ?_) i i)
    exact Finset.dvd_sum fun p _ => relative_derivation_mul_right (relative_derivation_mul_right (relative_derivation_mul_right (hl i) _) _) _ p p

theorem period_eq_of_valuation_comparison (l1 : coefficientNorm_1) {τ τ' : WittCoordinateLift g} (h : τ ∈ exi_130 g) (h' : τ' ∈ exi_130 g) (e : complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ' = complex_of_rooted_direction_system τ' * complex_of_rooted_direction_system τ) :
    τ = τ' := by
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ h
  obtain ⟨evr_100, -, def_100, -⟩ := (l1 g).1 τ' h'
  refine (l1 g).2.1 h h' (sub_eq_zero.1 ((a3.add def_100).isUnit.mul_left_cancel ?_))
  unfold finite_type_of_open_fiber_point
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * evr_100 - J (Fin g) ℝ * a1 + J (Fin g) ℝ * e

theorem conjugate_mem_real_lattice_span : polynomial_elimination_of_matrix_nondegeneracy := fun l1 exists_square_decomposition_of_quartic _ g => ⟨fun _ h _ h' => period_eq_of_valuation_comparison l1 h h', fun G _ ρ 𝒯 F => by
  have vanishing_of_monomial_relations : ∀ {X : Type} [TopologicalSpace X] (f : (Bool → WittCoordinateLift g) → X) (C : Set X),
      ContinuousOn f {τ | ∀ j, τ j ∈ exi_130 g} → Set.MapsTo f 𝒯 C →
      ∀ τ ∈ closure 𝒯 ∩ {τ | ∀ j, τ j ∈ exi_130 g}, f τ ∈ closure C :=
    fun f C hf hm τ hτ => ((hf τ hτ.2).mono F.mem).mem_closure hτ.1 hm
  have cc : ∀ j, ContinuousOn (fun τ : Bool → WittCoordinateLift g => complex_of_rooted_direction_system (τ j)) {τ | ∀ j, τ j ∈ exi_130 g} := fun j =>
    (l1 g).2.2.1.comp (continuous_apply j).continuousOn fun τ h => h j
  have coeff_add_2 : Continuous (is_term_add : upper_half_plane_relation g ℝ → HomogeneousDerivationPolynomial g ℝ) := (matrix_to_derivation_polynomial ℝ).continuous_of_finiteDimensional
  refine ⟨⟨fun τ h => h.2, fun γ τ h => ⟨?_, fun j => (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic _ (h.2 j)).1⟩,
    F.conn.subset_closure (fun τ h => ⟨subset_closure h, F.mem τ h⟩) Set.inter_subset_left, F.four,
    fun i j Λ hΛ τ h τ' h' y hy => ?_, fun j => ?_⟩, fun i j Λ hΛ τ h y hy hD γ => ?_⟩
  · refine vanishing_of_monomial_relations (fun τ j => arithmeticAction_1 (ρ j γ).1 (τ j)) 𝒯 (continuousOn_pi.2 fun j => ?_) (F.trace_span_of_paired_scalars γ) τ h
    simp only [(exists_square_decomposition_of_quartic g).1]
    exact ((exists_square_decomposition_of_quartic g).2.2.2 _ ((exists_square_decomposition_of_quartic g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
  · obtain ⟨τ₁, h₁⟩ := closure_nonempty_iff.1 ⟨τ, h.1⟩
    have k : ∀ τ ∈ closure 𝒯 ∩ {τ | ∀ j, τ j ∈ exi_130 g},
        DomainScaleBound (complex_of_rooted_direction_system (τ j) - complex_of_rooted_direction_system (τ₁ j)) (complex_of_rooted_direction_system (τ i) - complex_of_rooted_direction_system (τ₁ i)) y ∈ real_span_of_lattice Λ := fun τ h => by
      have := vanishing_of_monomial_relations (fun τ => is_term_add (complex_of_rooted_direction_system (τ j) - complex_of_rooted_direction_system (τ₁ j)) * y - y * is_term_add (complex_of_rooted_direction_system (τ i) - complex_of_rooted_direction_system (τ₁ i))) (real_span_of_lattice Λ)
        (((coeff_add_2.comp_continuousOn ((cc j).sub continuousOn_const)).mul continuousOn_const).sub
          (continuousOn_const.mul (coeff_add_2.comp_continuousOn ((cc i).sub continuousOn_const))))
        (fun τ h => F.key i j Λ hΛ τ h τ₁ h₁ y hy) τ h
      rwa [(real_span_of_lattice Λ).closed_of_finiteDimensional.closure_eq] at this
    have := sub_mem (k τ h) (k τ' h')
    rwa [← LinearMap.sub_apply, ← domain_scale_sub_add, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at this
  · obtain ⟨Z, h1, h2⟩ := F.split j
    refine ⟨Z, h1, fun U hU τ h x hx => ?_⟩
    have := vanishing_of_monomial_relations (fun τ => (complex_of_rooted_direction_system (τ j) - Z) * x - x * (complex_of_rooted_direction_system (τ j) - Z)) U
      ((((cc j).sub continuousOn_const).mul continuousOn_const).sub
        (continuousOn_const.mul ((cc j).sub continuousOn_const))) (fun τ h => h2 U hU τ h x hx) τ h
    rwa [U.closed_of_finiteDimensional.closure_eq] at this
  · have k := add_mem (F.key i j Λ hΛ _ (F.trace_span_of_paired_scalars γ⁻¹ τ h) τ h _ (mem_generated_submodule hy)) hD
    rw [domain_scale_sub_add, LinearMap.sub_apply, sub_add_cancel, (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic _ (F.mem τ h j)).2, (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic _ (F.mem τ h i)).2,
      map_inv, map_inv] at k
    have := lattice_span_mul_mem (hΛ γ) _ k
    rwa [← domain_scale_bound_transform, period_action_inv_cancel, period_action_inv_cancel, ← homogeneous_eval_mul, ← homogeneous_eval_mul] at this⟩

end SiegelGeometry.weighted_degree_sequence_condition.G
