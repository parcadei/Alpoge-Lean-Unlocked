import P.SmoothMollifierCommutatorDerivBound_M20521

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding.AnalyticLinearMaps
open Matrix Complex BinaryPolynomial_1 finite_scale_index.L
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal complex_of_rooted_direction_system finite_type_of_open_fiber_point exi_130)

section
variable {V A A' B B' : Type} [AddCommGroup V] [Module ℚ V] [Ring A] [Algebra ℚ A] [Ring A'] [Algebra ℚ A'] [Ring B] [Algebra ℂ B]
  [Ring B'] [Algebra ℂ B'] {U : Submodule ℚ V} {t : A →+* B} {t' : A' →+* B'} {ρ : V → A} {ρ' : V → A'} {i : A} {i' : A'}
theorem complex_projection_mul_eq_zero {j P Q : B} {s : ℂ} (a : j * j = -1) (b : s * s = -1) (e : P + j * Q = 0) : (1 + s • j) * (P - s • Q) = 0 := by
  have u : (1 + s • j) * j = -(s • (1 + s • j)) := by
    rw [add_mul, smul_mul_assoc, a, smul_add, smul_smul, b, one_mul]; module
  rw [eq_neg_of_add_eq_zero_left e, mul_sub, mul_neg, ← mul_assoc, u, neg_mul, neg_neg, smul_mul_assoc, mul_smul_comm, sub_self]
theorem both_zero_of_signed_imaginary_relations {P Q : B} (k : ∀ ε : ℤˣ, (ε • I) * (ε • I) = -1 → P - (ε • I) • Q = 0) : P = 0 ∧ Q = 0 := by
  have a := k 1 (by simp)
  have b := k (-1) (by simp)
  rw [one_smul] at a
  rw [Units.neg_smul, one_smul, neg_smul, sub_neg_eq_add] at b
  have p0 : P = 0 := (smul_eq_zero_iff_right (two_ne_zero (α := ℂ))).1 (by
    rw [two_smul]; linear_combination (norm := abel) a + b)
  rw [p0, zero_add] at b
  exact ⟨p0, (smul_eq_zero_iff_right I_ne_zero).1 b⟩
abbrev Λ (U : Submodule ℚ V) (t : A →+* B) (ρ : V → A) : FreeAlgebra ℂ U →ₐ[ℂ] B := FreeAlgebra.lift ℂ fun x : U => t (ρ x)
omit [Algebra ℚ A] in
theorem algebra_image_commutes_with_scalar (c : ∀ x ∈ U, i * ρ x = ρ x * i) (p : FreeAlgebra ℂ U) : Λ U t ρ p * t i = t i * Λ U t ρ p := by
  induction p using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, Algebra.commutes]
  | grade1 x => rw [FreeAlgebra.lift_ι_apply, ← map_mul, ← map_mul, c x x.2]
  | mul a b p q => rw [map_mul, mul_assoc, q, ← mul_assoc, p, mul_assoc]
  | add a b p q => rw [map_add, add_mul, mul_add, p, q]
omit [Algebra ℚ A] in
theorem complex_pair_mul (j : i * i = -1) (c : ∀ x ∈ U, i * ρ x = ρ x * i) (p q p' q' : FreeAlgebra ℂ U) :
    (Λ U t ρ p + t i * Λ U t ρ q) * (Λ U t ρ p' + t i * Λ U t ρ q') =
      Λ U t ρ (p * p' - q * q') + t i * Λ U t ρ (p * q' + q * p') := by
  have j' : t i * t i = -1 := by rw [← map_mul, j, map_neg, map_one]
  simp only [map_sub, map_add, map_mul]
  linear_combination (norm := noncomm_ring) algebra_image_commutes_with_scalar (t := t) c p * Λ U t ρ q' + t i * algebra_image_commutes_with_scalar (t := t) c q * Λ U t ρ q' +
    j' * (Λ U t ρ q * Λ U t ρ q')
theorem lattice_product_comparison (s : ∀ (c : ℚ) x, t (c • x) = (c : ℂ) • t x) (s' : ∀ (c : ℚ) x, t' (c • x) = (c : ℂ) • t' x)
    (n : Function.Injective t') (j : i * i = -1) (c : ∀ x ∈ U, i * ρ x = ρ x * i) (j' : i' * i' = -1)
    (c' : ∀ x ∈ U, i' * ρ' x = ρ' x * i') (h : ∀ p q, Λ U t ρ p + t i * Λ U t ρ q = 0 → Λ U t' ρ' p = 0 ∧ Λ U t' ρ' q = 0) :
    ∃ α : A →ₗ[ℚ] A', α 1 = 1 ∧ α i = i' ∧ (∀ x ∈ U, α (ρ x) = ρ' x) ∧
      (∀ a ∈ Algebra.adjoin ℚ (insert i (ρ '' U)), ∀ b ∈ Algebra.adjoin ℚ (insert i (ρ '' U)), α (a * b) = α a * α b) ∧
      ∀ a', a' ∈ Algebra.adjoin ℚ (insert i' (ρ' '' U)) ↔ ∃ a ∈ Algebra.adjoin ℚ (insert i (ρ '' U)), α a = a' := by
  let S := Algebra.adjoin ℚ (insert (i, i') ((fun x => (ρ x, ρ' x)) '' U))
  have w : ∀ z ∈ S, ∃ p q, t z.1 = Λ U t ρ p + t i * Λ U t ρ q ∧ t' z.2 = Λ U t' ρ' p + t' i' * Λ U t' ρ' q := fun z m => by
    induction m using Algebra.adjoin_induction with
    | mem z m =>
      rcases m with rfl | ⟨x, a, rfl⟩
      · exact ⟨0, 1, by simp only [map_zero, map_one, zero_add, mul_one, and_self]⟩
      · exact ⟨FreeAlgebra.ι ℂ ⟨x, a⟩, 0, by simp only [map_zero, mul_zero, add_zero, FreeAlgebra.lift_ι_apply, and_self]⟩
    | algebraMap r =>
      exact ⟨(r : ℂ) • 1, 0, by
        simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_one, Prod.snd_one, s, s', map_zero,
          map_one, map_smul, mul_zero, add_zero, and_self]⟩
    | add _ _ _ _ a b =>
      obtain ⟨p, q, a, a'⟩ := a
      obtain ⟨p', q', b, b'⟩ := b
      refine ⟨p + p', q + q', ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, map_add, a, a', b, b', mul_add] <;> abel
    | mul _ _ _ _ a b =>
      obtain ⟨p, q, a, a'⟩ := a
      obtain ⟨p', q', b, b'⟩ := b
      exact ⟨_, _, by rw [Prod.fst_mul, map_mul, a, b, complex_pair_mul j c], by rw [Prod.snd_mul, map_mul, a', b', complex_pair_mul j' c']⟩
  obtain ⟨f, e⟩ := (LinearMap.fst ℚ _ _ ∘ₗ S.toSubmodule.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun z o => by
      obtain ⟨p, q, a, b⟩ := w z.1 z.2
      have o : z.1.1 = 0 := o
      rw [o, map_zero] at a
      obtain ⟨p0, q0⟩ := h _ _ a.symm
      rw [p0, q0, mul_zero, add_zero, ← map_zero t'] at b
      exact Subtype.ext (Prod.ext o (n b)))
  have k : ∀ z ∈ S, (LinearMap.snd ℚ _ _ ∘ₗ S.toSubmodule.subtype ∘ₗ f) z.1 = z.2 := fun z m =>
    congrArg (fun t : S.toSubmodule => t.1.2) (LinearMap.congr_fun e ⟨z, m⟩)
  have u : Algebra.adjoin ℚ (insert i (ρ '' U)) = S.map (AlgHom.fst ℚ _ _) := by
    rw [AlgHom.map_adjoin, Set.image_insert_eq, Set.image_image]; rfl
  have u' : Algebra.adjoin ℚ (insert i' (ρ' '' U)) = S.map (AlgHom.snd ℚ _ _) := by
    rw [AlgHom.map_adjoin, Set.image_insert_eq, Set.image_image]; rfl
  refine ⟨LinearMap.snd ℚ _ _ ∘ₗ S.toSubmodule.subtype ∘ₗ f, k 1 (one_mem _), k (i, i') (Algebra.subset_adjoin (.inl rfl)),
    fun x a => k (ρ x, ρ' x) (Algebra.subset_adjoin (.inr ⟨x, a, rfl⟩)), ?_, fun a' => ?_⟩
  · rw [u]
    rintro _ ⟨z, a, rfl⟩ _ ⟨z', b, rfl⟩
    exact (k _ (mul_mem a b)).trans (congrArg₂ (· * ·) (k z a).symm (k z' b).symm)
  · rw [u, u']
    exact ⟨by rintro ⟨z, a, rfl⟩; exact ⟨_, ⟨z, a, rfl⟩, k z a⟩, by rintro ⟨_, ⟨z, a, rfl⟩, rfl⟩; exact ⟨z, a, (k z a).symm⟩⟩
end

variable {D : IsHypersurfacePresentation} {g g' : ℕ} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {τ : WittCoordinateLift g} {i : upper_half_plane_relation g ℚ}
  {ρ' : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g' ℚ} {τ' : WittCoordinateLift g'} {i' : upper_half_plane_relation g' ℚ}
theorem representation_composition_intertwines {m : ℕ} (Φ : upper_half_plane_relation g ℂ →ₐ[ℂ] transform_compatible m ℂ) :
    FreeAlgebra.lift ℂ (fun x : U => (Φ.toLinearMap ∘ₗ matrix_lattice_of_coprime_level ρ ℂ) (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x))) = Φ.comp (Λ U (skew_adjoint_of_hermitian_contraction ℂ) ρ) :=
  FreeAlgebra.hom_ext (funext fun x => by
    show FreeAlgebra.lift ℂ _ (FreeAlgebra.ι ℂ x) = Φ (FreeAlgebra.lift ℂ _ (FreeAlgebra.ι ℂ x))
    rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, complex_coordinates_of_rat]
    exact congrArg Φ (matrix_extension_rat_cast ρ ℂ x))
theorem coefficient_property_of_finite_expansion (l1 : SiegelGeometry.coefficientNorm_1) (h : PeriodIsogenyData y U ρ τ i) (h' : Real D U ρ' y τ') (p q : FreeAlgebra ℂ U)
    (e : Λ U (skew_adjoint_of_hermitian_contraction ℂ) ρ p + skew_adjoint_of_hermitian_contraction ℂ i * Λ U (skew_adjoint_of_hermitian_contraction ℂ) ρ q = 0) : Λ U (skew_adjoint_of_hermitian_contraction ℂ) ρ' p = 0 ∧ Λ U (skew_adjoint_of_hermitian_contraction ℂ) ρ' q = 0 := both_zero_of_signed_imaginary_relations fun ε s => by
  obtain ⟨Φ, n⟩ : ∃ Φ : upper_half_plane_relation g' ℂ →ₐ[ℂ] transform_compatible (Fintype.card (power_series_order_ideal g')) ℂ, Function.Injective Φ :=
    ⟨(Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin (power_series_order_ideal g'))).toAlgHom,
      (Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin (power_series_order_ideal g'))).injective⟩
  have k := complex_projection_mul_eq_zero (by rw [← map_mul, h.im.1, map_neg, map_one]) s e
  rw [← map_smul (Λ U (skew_adjoint_of_hermitian_contraction ℂ) ρ), ← map_sub (Λ U (skew_adjoint_of_hermitian_contraction ℂ) ρ)] at k
  rw [← map_smul (Λ U (skew_adjoint_of_hermitian_contraction ℂ) ρ'), ← map_sub (Λ U (skew_adjoint_of_hermitian_contraction ℂ) ρ')]
  have := h.un _ _ (exists_nonzero_specialization_factor l1 h' Φ) ε _ k
  rw [representation_composition_intertwines] at this
  exact n (this.trans (map_zero Φ).symm)
theorem exists_rational_isomorphism_preserving_generators (l1 : SiegelGeometry.coefficientNorm_1) (h : PeriodIsogenyData y U ρ τ i) (h' : Real D U ρ' y τ') (j : i' * i' = -1) (c : ∀ x ∈ U, i' * ρ' x = ρ' x * i') :
    ∃ α : upper_half_plane_relation g ℚ →ₗ[ℚ] upper_half_plane_relation g' ℚ, α 1 = 1 ∧ α i = i' ∧ (∀ x ∈ U, α (ρ x) = ρ' x) ∧
      (∀ a ∈ local_transform_compatibility U ρ i, ∀ b ∈ local_transform_compatibility U ρ i, α (a * b) = α a * α b) ∧ ∀ a', a' ∈ local_transform_compatibility U ρ' i' ↔ ∃ a ∈ local_transform_compatibility U ρ i, α a = a' :=
  lattice_product_comparison rational_matrix_lift_nat_smul rational_matrix_lift_nat_smul modulus_inj h.im.1 h.im.2.2 j c (coefficient_property_of_finite_expansion l1 h h')
theorem finite_evaluation_model (l1 : SiegelGeometry.coefficientNorm_1) : period_lattice_shift_condition := fun _ _ => ⟨0, fun _ _ _ _ _ h _ _ _ h' j c =>
  (exists_rational_isomorphism_preserving_generators l1 h h' j c).imp fun _ a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1⟩⟩

end finite_scale_index.ClosedProjectiveEmbedding.AnalyticLinearMaps
