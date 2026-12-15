import P.PresentationSupportRestriction_M14432
import P.ValuationCoverOfFiniteData_M23791
import P.GaloisPrimeSetEstimate_M16011

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticBounds
namespace NumberFieldEmbeddings_1

open Matrix

section
variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
    {j' : Matrix κ' κ' ℝ}
  {E : Matrix κ κ ℤ} {g h d k t : ℕ} {P : Matrix (Fin g) κ ℂ} {P' : Matrix (Fin h) κ' ℂ}

omit [DecidableEq κ] in
theorem FlatGradedFrame.frame_mul_injective (p : FlatGradedFrame P j) {ι : Type} {X Y : Matrix κ ι ℤ}
    (e : P * X.map ((↑) : ℤ → ℂ) = P * Y.map ((↑) : ℤ → ℂ)) : X = Y :=
  Matrix.map_injective (Int.cast_injective (α := ℝ)) (p.presentation_support_restriction (by
    change _ * Matrix.map (Matrix.map _ _) _ = _ * Matrix.map (Matrix.map _ _) _
    rwa [map_int_cast_real_complex, map_int_cast_real_complex]))

omit [DecidableEq κ'] in
theorem FlatGradedFrame.projective_matrix_descent (p : FlatGradedFrame P j) (p' : FlatGradedFrame P' j')
    {T : Matrix (Fin h) (Fin g) ℂ}
    (hT : ∀ m : κ → ℤ, ∃ m' : κ' → ℤ, P' *ᵥ (fun i => (m' i : ℂ)) = T *ᵥ P *ᵥ fun i => (m i : ℂ)) :
    ∃ a : Matrix κ' κ ℤ, P' * a.map ((↑) : ℤ → ℂ) = T * P ∧
      a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ) := by
  choose m hm using fun a => hT (Pi.single a 1)
  have he : P' * (Matrix.of fun a b => m b a).map ((↑) : ℤ → ℂ) = T * P := by
    ext a b
    have := congrFun (hm b) a
    rw [mulVec_mulVec] at this
    simpa [mulVec, dotProduct, Pi.single_apply, Matrix.mul_apply] using this
  refine ⟨_, he, p'.presentation_support_restriction ?_⟩
  rw [of_real_matrix_mul, of_real_matrix_mul, map_int_cast_real_complex, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    he, p'.1,
    Matrix.smul_mul, he, Matrix.mul_assoc, p.1, Matrix.mul_smul]

theorem IsInvariantCoveringOn.graded_frame_lattice_transfer (hE : IsInvariantCoveringOn j E) (hκ : Fintype.card κ ≤ t)
    (hS : integral_matrix_compatibility_1 j E t) :
    complex_structure_condition j (LinearIndependenceBounds.matrix_growth_bound_2 (t * t)) := fun φ => by
  obtain ⟨F, adjoint, norm⟩ := hE.positive_definite_adjoint_identity
  have matrix_condition_of_level_bound : F.frame_index_condition (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀,
      (AddSubgroup.mem_map_iff_mem (f := (integral_matrix_subring j).subtype.toAddMonoidHom)
      Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_),
      rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans
      (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨χ, hχ⟩ :=
    matrix_condition_of_level_bound.exists_integral_trace_denominator (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) φ
  refine ⟨F.adjoint χ, fun a => ?_⟩
  have inv : (E⁻¹)ᵀ = -E⁻¹ := by
    rw [transpose_nonsing_inv, hE.alternating]
    exact inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ hE.matrix_sum_identity])
  have symm : ((χ : Matrix κ κ ℤ) * (E⁻¹ * (a : Matrix κ κ ℤ)ᵀ * E)).trace =
      ((a : Matrix κ κ ℤ) * (E⁻¹ * (χ : Matrix κ κ ℤ)ᵀ * E)).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, inv,
      hE.alternating,
      mul_neg, neg_mul_neg, mul_assoc, trace_mul_comm]
    simp only [mul_assoc]
  have polar := norm_add_sq_real (F.embed a) (F.embed χ)
  rw [← map_add, norm, norm, norm, hχ] at polar
  simp only [trace_mul_inverse_mul_transpose_mul, Subring.coe_add, transpose_add, mul_add, add_mul, trace_add, symm] at polar
  rw [adjoint]
  refine Int.cast_injective (α := ℝ) ?_
  push_cast at polar ⊢
  linarith

private theorem complex_structure_condition.complex_structure_criterion (H : complex_structure_condition j' d) {A : Matrix κ κ' ℤ} {B : Matrix κ' κ ℤ}
    (AB : A * B = 1)
    (hA : A.map ((↑) : ℤ → ℝ) * j' = j * A.map ((↑) : ℤ → ℝ)) (hB : B.map ((↑) : ℤ →
      ℝ) * j = j' * B.map ((↑) : ℤ → ℝ)) :
    complex_structure_condition j d := fun φ => by
  have down : ∀ x : integral_matrix_subring j', A * x.1 * B ∈ integral_matrix_subring j := fun x => matrix_correspondence_self.1 <| by
    rw [matrix_correspondence, map_int_cast_mul_2, map_int_cast_mul_2, Matrix.mul_assoc, hB, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ j',
      matrix_correspondence_self.2 x.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA]
    simp only [Matrix.mul_assoc]
  have up : ∀ x : integral_matrix_subring j, B * x.1 * A ∈ integral_matrix_subring j' := fun x => matrix_correspondence_self.1 <| by
    rw [matrix_correspondence, map_int_cast_mul_2, map_int_cast_mul_2, Matrix.mul_assoc, hA, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ j,
      matrix_correspondence_self.2 x.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB]
    simp only [Matrix.mul_assoc]
  obtain ⟨b, hb⟩ := H (φ.comp (AddMonoidHom.mk' (fun x => ⟨_, down x⟩) fun x y =>
    Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])))
  refine ⟨⟨_, down b⟩, fun a => ?_⟩
  have e : (⟨_, down ⟨_, up a⟩⟩ : integral_matrix_subring j) = a := Subtype.ext <| by
    simp only [Matrix.mul_assoc, AB, Matrix.mul_one]
    rw [← Matrix.mul_assoc, AB, Matrix.one_mul]
  refine Eq.trans ?_ ((hb ⟨_, up a⟩).trans (congrArg (fun x => (d : ℤ) * φ x) e))
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm B]
  simp only [Matrix.mul_assoc]

private theorem IsInvariantCoveringOn.torus_approximation_of_linear_maps {j' : Matrix κ κ ℝ} (hE : IsInvariantCoveringOn j' E)
    {C D : Matrix κ κ ℤ} (k₀ : k ≠ 0)
    (bounded_automorphy_condition : D * C = k • 1) (lie_filtration_condition : C * D = k • 1) (hC : C.map (↑) * j = j' * C.map (↑)) :
    IsPolarizationOfExponent j (Cᵀ * E * C) (k * k) := by
  refine ⟨?_, ?_, D * E⁻¹ * Dᵀ, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, hE.alternating, neg_mul, mul_neg,
      mul_assoc]
  · have inj : Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y e => by
      have e' := congrArg (D.map ((↑) : ℤ → ℝ) *ᵥ ·) e
      have c : (k • (1 : Matrix κ κ ℤ)).map ((↑) : ℤ → ℝ) = k • 1 :=
        (map_nsmul (Int.castRingHom ℝ).mapMatrix k 1).trans (by rw [map_one])
      simp only [mulVec_mulVec, ← map_int_cast_mul_2, bounded_automorphy_condition, c, smul_mulVec, one_mulVec] at e'
      exact nsmul_right_injective k₀ e'
    have := hE.positive.conjTranspose_mul_mul_same inj
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← hC, transpose_mul,
      ← transpose_map,
      mul_assoc, mul_assoc, ← map_int_cast_mul_2, ← map_int_cast_mul_2, ← mul_assoc] at this
  · rw [mul_assoc Cᵀ, mul_assoc _ Dᵀ, ← mul_assoc Dᵀ, ← transpose_mul, lie_filtration_condition, transpose_smul,
      transpose_one, smul_one_mul,
      mul_smul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ hE.matrix_sum_identity, bounded_automorphy_condition, smul_smul]

theorem period_subgroup_matrix_condition.graded_frame_lattice_transfer {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ}
    (f : period_subgroup_matrix_condition Λ Ω)
    (p : FlatGradedFrame P j) (exists_kernel_vector_or_bounded_multiplier : ∀ z, z ∈ Λ ↔ ∃ m : κ → ℤ, z = P *ᵥ fun i => (m i : ℂ)) {j'}
    (p' : FlatGradedFrame (period_matrix_1 Ω) j') (H : complex_structure_condition j' d) : complex_structure_condition j d := by
  obtain ⟨-, N, Q, h_arg_12067, hQ, hN⟩ := f
  obtain ⟨A, hA, legendre_parameter⟩ := p'.projective_matrix_descent p (T := Q) fun m =>
    ((exists_kernel_vector_or_bounded_multiplier _).1 (hQ _ (mem_period_lattice_iff.2 ⟨m, rfl⟩))).imp fun _ => Eq.symm
  obtain ⟨B, hB, h_le_5680⟩ :=
    p.projective_matrix_descent p' (T := N) fun m => mem_period_lattice_iff.1 ((hN _).1 ((exists_kernel_vector_or_bounded_multiplier _).2 ⟨m, rfl⟩))
  refine H.complex_structure_criterion (p.frame_mul_injective ?_) legendre_parameter h_le_5680
  rw [map_int_cast_mul_2, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, h_arg_12067,
    Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mul, Matrix.mul_one]

theorem lattice_rank_condition.integral_period_pairing {Λ : AddSubgroup (Fin g → ℂ)} (c : lattice_rank_condition Λ k)
    (k₀ : k ≠ 0)
    {P : Matrix (Fin g) (polynomial_map_family_condition g) ℂ} {j} (p : FlatGradedFrame P j)
    (exists_kernel_vector_or_bounded_multiplier : ∀ z, z ∈ Λ ↔ ∃ m : polynomial_map_family_condition g → ℤ, z = P *ᵥ fun i => (m i : ℂ)) :
      ∃ E, IsPolarizationOfExponent j E (k * k) := by
  obtain ⟨Ω, N, h_mem_2487, N₀, h₁, h₂⟩ := c
  obtain ⟨j', p', pr⟩ := exists_flat_frame_of_orbit_approximation h_mem_2487
  have u : IsUnit N.det := isUnit_iff_ne_zero.2 N₀
  obtain ⟨C, hC, h_le_120⟩ := p.projective_matrix_descent p' (T := N⁻¹) fun m => mem_period_lattice_iff.1 (h₁ _ ((exists_kernel_vector_or_bounded_multiplier _).2
    ⟨m, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩))
  obtain ⟨D, hD, -⟩ := p'.projective_matrix_descent p (T := k • N) fun m =>
    ((exists_kernel_vector_or_bounded_multiplier _).1 (h₂ _ (mem_period_lattice_iff.2 ⟨m, rfl⟩))).imp fun _ e =>
      e.symm.trans (smul_mulVec _ _ _).symm
  have c : (k • (1 : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ)).map ((↑) : ℤ → ℂ) = k • 1 :=
    (map_nsmul (Int.castRingHom ℂ).mapMatrix k 1).trans (by rw [map_one])
  refine ⟨_, pr.torus_approximation_of_linear_maps (D := D) k₀ (p.frame_mul_injective ?_) (p'.frame_mul_injective ?_) h_le_120⟩
  · rw [map_int_cast_mul_2, ← Matrix.mul_assoc, hD, Matrix.mul_assoc, hC, c, Matrix.smul_mul,
      mul_nonsing_inv_cancel_left _ _ u, Matrix.mul_smul, Matrix.mul_one]
  · rw [map_int_cast_mul_2, ← Matrix.mul_assoc, hC, Matrix.mul_assoc, hD, c, Matrix.smul_mul,
      Matrix.mul_smul,
      nonsing_inv_mul_cancel_left _ _ u, Matrix.mul_smul, Matrix.mul_one]

end

end NumberFieldEmbeddings_1
