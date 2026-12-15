import P.TaggedMatrixPreservation_M38515

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.PolynomialSubstitution_15
open Matrix Complex finite_scale_index PeriodDomainRepresentation
open SiegelGeometry (power_series_order_ideal upper_half_plane_relation WittCoordinateLift PlaceSpecialization derivation_to_triples stacked_period_matrix)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound is_projective_tensor_power IteratedIdealBounds block_coordinate_linearity_and_recovery matrix_translation_half_bound exists_action_period_matrix_bound upper_half_plane_action_laws spe_100 exists_nonzero_twisted_power_sum)

section
variable {A B V P Q : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A] [AddCommGroup B] [Module ℂ B]
  [FiniteDimensional ℂ B] [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
theorem det_block_triangular (f : A × B →ₗ[ℂ] A × B) (a : A →ₗ[ℂ] A) (h : ∀ x y, (f (x, y)).1 = a x) :
    LinearMap.det f = LinearMap.det a * LinearMap.det (LinearMap.snd ℂ A B ∘ₗ f ∘ₗ LinearMap.inr ℂ A B) := by
  let u := Module.finBasis ℂ A
  let w := Module.finBasis ℂ B
  rw [← LinearMap.det_toMatrix (u.prod w), ← LinearMap.det_toMatrix u, ← LinearMap.det_toMatrix w,
    ← det_fromBlocks_zero₁₂ _ (LinearMap.toMatrix u w (LinearMap.snd ℂ A B ∘ₗ f ∘ₗ LinearMap.inl ℂ A B))]
  congr 1
  ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply, h]
theorem exists_linear_equiv_det_comparison (hat : V →ₗ[ℂ] P) (N : V →ₗ[ℂ] A) (C : A →ₗ[ℂ] V) (o : Function.Surjective hat) (k : ∀ x, N x = 0 ↔ hat x = 0)
    (d : LinearMap.det (N ∘ₗ C) ≠ 0) : Nonempty (P ≃ₗ[ℂ] A) ∧ ∀ κ : P ≃ₗ[ℂ] A, ∃ c, ∀ Γ : V →ₗ[ℂ] V,
      LinearMap.det (N ∘ₗ Γ ∘ₗ C) = c * LinearMap.det (hat ∘ₗ Γ ∘ₗ C ∘ₗ κ.toLinearMap) := by
  have b : Function.Bijective (N ∘ₗ C) := (LinearMap.equivOfDetNeZero _ d).bijective
  have s : ∀ x, ∃ y, N (C y) = N x ∧ hat (C y) = hat x := fun x => (b.2 (N x)).imp fun y e =>
    ⟨e, sub_eq_zero.1 (by rw [← map_sub, ← k, map_sub]; exact sub_eq_zero.2 e)⟩
  let θ := LinearEquiv.ofBijective (hat ∘ₗ C) ⟨(injective_iff_map_eq_zero _).2 fun y e =>
    (injective_iff_map_eq_zero _).1 b.1 y ((k _).2 e), fun p => by
      obtain ⟨x, rfl⟩ := o p; exact (s x).imp fun _ h => h.2⟩
  refine ⟨⟨θ.symm⟩, fun κ => ⟨LinearMap.det (κ.symm.toLinearMap ∘ₗ N ∘ₗ C ∘ₗ θ.symm.toLinearMap), fun Γ => ?_⟩⟩
  rw [← LinearMap.det_conj _ κ.symm, ← LinearMap.det_comp]
  refine congrArg _ (LinearMap.ext fun p => ?_)
  obtain ⟨y, e1, e2⟩ := s (Γ (C (κ p)))
  change κ.symm (N (Γ (C (κ p)))) = κ.symm (N (C (θ.symm (hat (Γ (C (κ p)))))))
  rw [← e2, show hat (C y) = θ y from rfl, θ.symm_apply_apply, e1]
theorem factorial_mem_prime_of_log_norm_bound (f : V →ₗ[ℂ] P) (g : V →ₗ[ℂ] Q) (h : ∀ x, g x = 0 → f x = 0) : ∃ k : Q →ₗ[ℂ] P, ∀ x, f x = k (g x) := by
  obtain ⟨s, e⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  obtain ⟨p, e'⟩ := (LinearMap.range g).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨f ∘ₗ s ∘ₗ p, fun x => sub_eq_zero.1 ?_⟩
  have : p (g x) = g.rangeRestrict x := LinearMap.congr_fun e' (g.rangeRestrict x)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, this, ← map_sub]
  exact h _ (by rw [map_sub]; exact sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun e (g.rangeRestrict x))).symm)
end
section
variable {a b c κ : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
theorem representation_mul_inv {K : Type} [Field K] {M : Matrix a b K} (h : M.rank = Fintype.card a) : ∃ R : Matrix b a K, M * R = 1 := by
  obtain ⟨s, e⟩ := (toLin' M).exists_rightInverse_of_surjective
    (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fintype_fun_eq_card K).symm))
  exact ⟨LinearMap.toMatrix' s, by rw [← LinearMap.toMatrix'_toLin' M, ← LinearMap.toMatrix'_comp, e, LinearMap.toMatrix'_id]⟩
def exists_computable_bound (q : ℕ) (M : Matrix a b ℂ) : (Fin q → b → ℂ) →ₗ[ℂ] Fin q → a → ℂ :=
  LinearMap.pi fun t => (toLin' M).comp (LinearMap.proj t)
theorem matrix_family_apply (q : ℕ) (M : Matrix a b ℂ) (x : Fin q → b → ℂ) (t : Fin q) : exists_computable_bound q M x t = M *ᵥ x t := rfl
theorem det_restriction_mul (q : ℕ) (M : Matrix a a ℂ) : LinearMap.det (exists_computable_bound q M) = M.det ^ q := by
  rw [exists_computable_bound, LinearMap.det_pi]; simp
theorem matrix_action_mul_eq_comp [Fintype c] [DecidableEq c] (q : ℕ) (M : Matrix a b ℂ) (N : Matrix b c ℂ) : exists_computable_bound q (M * N) = exists_computable_bound q M ∘ₗ exists_computable_bound q N :=
  LinearMap.ext fun _ => funext fun _ => (mulVec_mulVec _ _ _).symm
end
section
variable {a b c κ : Type}
def theta_conjugation_relation (F : (κ → ℂ) → Matrix a b ℂ) : Prop := ∃ L : Matrix a b (MvPolynomial κ ℂ), ∀ x, L.map (MvPolynomial.eval x) = F x
variable {F F' : (κ → ℂ) → Matrix a b ℂ}
theorem theta_conjugation_relation.exists_uniform_residue_bound (h : ∀ i j, ∃ p, ∀ x, MvPolynomial.eval x p = F x i j) : theta_conjugation_relation F := by
  choose p h using h; exact ⟨of p, fun x => Matrix.ext fun i j => h i j x⟩
theorem theta_conjugation_relation.exists_polynomial_entry (h : theta_conjugation_relation F) (i : a) (j : b) : ∃ p, ∀ x, MvPolynomial.eval x p = F x i j :=
  h.elim fun L e => ⟨L i j, fun x => congrFun (congrFun (e x) i) j⟩
theorem theta_conjugation_relation.k (A : Matrix a b ℂ) : theta_conjugation_relation fun _ : κ → ℂ => A := .exists_uniform_residue_bound fun i j => ⟨.C (A i j), fun _ => MvPolynomial.eval_C _⟩
theorem theta_conjugation_relation.add (h : theta_conjugation_relation F) (h' : theta_conjugation_relation F') : theta_conjugation_relation fun x => F x + F' x :=
  h.elim fun L e => h'.elim fun L' e' => ⟨L + L', fun x => by rw [Matrix.map_add _ (map_add _), e, e']⟩
theorem theta_conjugation_relation.mul [Fintype b] {F' : (κ → ℂ) → Matrix b c ℂ} (h : theta_conjugation_relation F) (h' : theta_conjugation_relation F') : theta_conjugation_relation fun x => F x * F' x :=
  h.elim fun L e => h'.elim fun L' e' => ⟨L * L', fun x => by rw [Matrix.map_mul, e, e']⟩
theorem theta_conjugation_relation.congr (h : theta_conjugation_relation F) (e : ∀ x, F x = F' x) : theta_conjugation_relation F' := funext e ▸ h
theorem theta_conjugation_relation.trdeg_of_independent_coordinate_polynomials (h : theta_conjugation_relation F) : theta_conjugation_relation fun x => (F x)ᵀ := .exists_uniform_residue_bound fun i j => h.exists_polynomial_entry j i
theorem theta_conjugation_relation.polynomial_expression_bound_map_of_monomials [Fintype κ] [DecidableEq κ] (Φ : (κ → ℂ) →ₗ[ℂ] Matrix a b ℂ) : theta_conjugation_relation Φ := .exists_uniform_residue_bound fun i j =>
  ⟨∑ k, .X k * .C (Φ (Pi.single k 1) i j), fun x => by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp [Matrix.sum_apply]⟩
theorem cont_diff_and_polynomial_of_linear_generators {P : Type} [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P] [Fintype κ] [DecidableEq κ]
    (Φ : (κ → ℂ) →ₗ[ℂ] P →ₗ[ℂ] P) : ∃ s, ∀ x, MvPolynomial.eval x s = LinearMap.det (Φ x) := by
  let u := Module.finBasis ℂ P
  obtain ⟨L, e⟩ := theta_conjugation_relation.polynomial_expression_bound_map_of_monomials ((LinearMap.toMatrix u u).toLinearMap ∘ₗ Φ)
  exact ⟨L.det, fun x => by rw [RingHom.map_det, ← LinearMap.det_toMatrix u]; exact congrArg _ (e x)⟩
end
section
variable {G g r : ℕ} {T T' : WittCoordinateLift G} {X Z : upper_half_plane_relation G ℂ}
theorem period_derivation_eq_transpose_mul_symplectic (h : T.IsSymm) : derivation_to_triples T = (stacked_period_matrix T)ᵀ * J (Fin G) ℂ := by
  rw [derivation_to_triples, stacked_period_matrix, transpose_fromRows, J, fromCols_mul_fromBlocks, h.eq]; simp
theorem derivation_matrix_mul_eq_neg_transpose (h : T.IsSymm) (s : PlaceSpecialization X) : derivation_to_triples T * X = -((X * stacked_period_matrix T)ᵀ * J (Fin G) ℂ) := by
  rw [period_derivation_eq_transpose_mul_symplectic h, Matrix.mul_assoc, eq_neg_of_add_eq_zero_right s, transpose_mul, Matrix.mul_neg, Matrix.mul_assoc]
theorem imaginary_eigenvector_eq_zero_of_kernel (h : X * stacked_period_matrix T = I • stacked_period_matrix T) {z : power_series_order_ideal G → ℂ} (a : X *ᵥ z = -I • z) (b : derivation_to_triples T *ᵥ z = 0) : z = 0 := by
  have e : z = stacked_period_matrix T *ᵥ (z ∘ Sum.inr) := by
    rw [derivation_to_triples, fromCols_mulVec, one_mulVec, neg_mulVec, add_neg_eq_zero] at b
    rw [stacked_period_matrix, fromRows_mulVec, ← b, one_mulVec, Sum.elim_comp_inl_inr]
  have : X *ᵥ z = I • z := by rw [e, mulVec_mulVec, h, smul_mulVec]
  refine (smul_eq_zero.1 (show (2 * I) • z = 0 from ?_)).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
  rw [two_mul, add_smul, ← this, add_eq_zero_iff_eq_neg]; nth_rw 1 [a]; rw [this, neg_smul]
theorem stacked_period_matrix_transform {γ : upper_half_plane_relation G ℤ} (h : (SiegelGeometry.den γ T).det ≠ 0) :
    γ.map (Int.cast : ℤ → ℂ) * stacked_period_matrix T = stacked_period_matrix (SiegelGeometry.arithmeticAction_1 γ T) * SiegelGeometry.den γ T := by
  conv_lhs => rw [← fromBlocks_toBlocks (γ.map _), stacked_period_matrix, fromBlocks_mul_fromRows]
  rw [stacked_period_matrix, fromRows_mul, SiegelGeometry.arithmeticAction_1, Matrix.mul_assoc, nonsing_inv_mul _ h.isUnit]
  simp [SiegelGeometry.den]
theorem cast_mem_symplectic_group (γ : SiegelGeometry.GermExpressionBound G) : γ.1.map (Int.cast : ℤ → ℂ) ∈ symplecticGroup (Fin G) ℂ := by
  have := congrArg (Int.castRingHom ℂ).mapMatrix (SymplecticGroup.mem_iff'.1 γ.2)
  rw [map_mul, map_mul] at this
  rw [SymplecticGroup.mem_iff', ← Matrix.map_J _ (Int.castRingHom ℂ)]; exact this
theorem det_block_column_product (γ : SiegelGeometry.GermExpressionBound G) (h : (SiegelGeometry.den γ.1 T).det ≠ 0) (s : T.IsSymm) (s' : (SiegelGeometry.arithmeticAction_1 γ.1 T).IsSymm) :
    (derivation_to_triples (SiegelGeometry.arithmeticAction_1 γ.1 T) * γ.1.map (Int.cast : ℤ → ℂ) * fromRows (1 : WittCoordinateLift G) (0 : WittCoordinateLift G)).det * (SiegelGeometry.den γ.1 T).det = 1 := by
  rw [mul_comm, ← det_transpose (SiegelGeometry.den _ _), ← det_mul, period_derivation_eq_transpose_mul_symplectic s', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← transpose_mul, ← stacked_period_matrix_transform h, transpose_mul, Matrix.mul_assoc (stacked_period_matrix T)ᵀ, Matrix.mul_assoc (stacked_period_matrix T)ᵀ,
    SymplecticGroup.mem_iff'.1 (cast_mem_symplectic_group γ), ← period_derivation_eq_transpose_mul_symplectic s, derivation_to_triples, fromCols_mul_fromRows]
  simp
theorem finite_span_of_bounded_images {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] (f : R →+* R') {A : upper_half_plane_relation G R} (h : PlaceSpecialization A) :
    PlaceSpecialization (A.map f) := by
  have := congrArg f.mapMatrix h
  rw [map_add, map_mul, map_mul, map_zero] at this
  rw [PlaceSpecialization, ← Matrix.map_J _ f]; exact this
theorem span_products_eq_prod_span : PlaceSpecialization (0 : upper_half_plane_relation G ℂ) := by simp [PlaceSpecialization]
variable (c : ℂ) (a : upper_half_plane_relation g ℂ) (v : is_projective_tensor_power g r ℂ) (S : IteratedIdealBounds r ℂ) (T : WittCoordinateLift (g + r))
theorem specialize_rename_apply (i : power_series_order_ideal g) (j : Fin r) : bounded_aeval_of_common_denominator c a v S (spe_100 g r (.inl i)) (spe_100 g r (.inr (.inr j))) = v i j := by simp [bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul]
theorem zero_tensor_bound : bounded_aeval_of_common_denominator 0 0 (0 : is_projective_tensor_power g r ℂ) 0 = 0 := by simp [bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul]
theorem scale_common_denominator (M : block_coordinate_linearity_and_recovery) (t : ℂ) : t • bounded_aeval_of_common_denominator c a v S = bounded_aeval_of_common_denominator (t * c) (t • a) (t • v) (t • S) := by
  simpa only [zero_tensor_bound, zero_add] using ((M g r).1 ℂ 0 c t 0 a 0 v 0 S).1
theorem common_denominator_add (M : block_coordinate_linearity_and_recovery) (c' : ℂ) (a' : upper_half_plane_relation g ℂ) (v' : is_projective_tensor_power g r ℂ) (S' : IteratedIdealBounds r ℂ) :
    bounded_aeval_of_common_denominator c a v S + bounded_aeval_of_common_denominator c' a' v' S' = bounded_aeval_of_common_denominator (c + c') (a + a') (v + v') (S + S') := by
  simpa only [one_smul, one_mul] using ((M g r).1 ℂ c c' 1 a a' v v' S S').1
theorem nat_cast_add_one_ne_zero (i : Fin g) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd g j := fun h => by
  have := congrArg Fin.val h; simp at this; omega
theorem lifting_product_apply (i : Fin g) (j : Fin r) :
    (derivation_to_triples T * bounded_aeval_of_common_denominator 0 0 v S * stacked_period_matrix T) (Fin.castAdd r i) (Fin.natAdd g j) = (derivation_to_triples (is_admissible_matrix.local_component_lifting T) * v) i j := by
  simp [mul_apply, ← (spe_100 g r).sum_comp, bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul]
  simp [spe_100, derivation_to_triples, stacked_period_matrix, one_apply, is_admissible_matrix.local_component_lifting, nat_cast_add_one_ne_zero]
theorem period_matrix_lower_block_entry (i j : Fin r) : (derivation_to_triples T * bounded_aeval_of_common_denominator 0 0 (0 : is_projective_tensor_power g r ℂ) S * stacked_period_matrix T) (Fin.natAdd g i) (Fin.natAdd g j) = S i j := by
  simp [mul_apply, ← (spe_100 g r).sum_comp, bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul]
  simp [spe_100, derivation_to_triples, stacked_period_matrix, one_apply]
end
end ArithmeticMatrix.PolynomialSubstitution_15
