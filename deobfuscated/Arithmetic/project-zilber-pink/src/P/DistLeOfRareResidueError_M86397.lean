import P.ExistsRightInverseMinorBound_M98117
import P.InvariantSiegelFamily_M33622

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open Matrix
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l p N M : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : transform_compatible n A} {Z : complex_coordinate_condition n A} {φ : A →+* A}

theorem adic_complete_prime_lifting {Q : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieBasis n l → (Fin l → ℤ) → growth_subalgebra.IntegralLieBracketBasis l → ℕ → Prop}
    (h : ∀ p n l (H : WeightedLieBasis n l) μ Λ c, p.Prime → 3 < p →
      (∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → PairedRepresentationBounds H μ A) → Q p H μ Λ c) : uniform_paired_coordinate_condition Q :=
  fun n l H s => (lie_word_functional_of_index_bounds s).imp fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c hp (a.2 p μ hp b w).1 (a.2 p μ hp b w).2⟩
theorem exists_section_derivative_matrix (h : comm_ring_condition p A) : (p : A) ∈ Ideal.jacobson ⊥ :=
  have := h.2
  IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)
theorem map_coordinate_pow (M : transform_compatible n A) (N : ℕ) : (M.map (φ ^ N : A →+* A)).map φ = M.map (φ ^ (N + 1) : A →+* A) := by
  rw [pow_succ']; rfl
theorem twisted_product_intertwines (h : com_120 φ G G' c) (N : ℕ) : twisted_matrix_product φ G' N * c = c.map (φ ^ N : A →+* A) * twisted_matrix_product φ G N := by
  induction N with
  | zero => exact (one_mul c).trans (mul_one c).symm
  | succ N ih => rw [twisted_matrix_product, twisted_matrix_product, mul_assoc, h, ← mul_assoc, ← Matrix.map_mul, ih, Matrix.map_mul, map_coordinate_pow, mul_assoc]
theorem twisted_matrix_product_succ (N : ℕ) : twisted_matrix_product φ G (N + 1) = G.map (φ ^ N : A →+* A) * twisted_matrix_product φ G N := by
  induction N with
  | zero => exact ((congrArg (· * G) (Matrix.map_one _ (map_zero φ) (map_one φ))).trans (one_mul G)).trans (mul_one G).symm
  | succ N ih => rw [← map_coordinate_pow]; exact (congrArg (·.map φ * G) ih).trans ((congrArg (· * G) Matrix.map_mul).trans (mul_assoc _ _ _))
theorem coeff_mul_sub_extremes_mem {G'' c' : transform_compatible n A} (a : com_120 φ G G' c) (b : com_120 φ G' G'' c') : com_120 φ G G'' (c' * c) := by
  rw [com_120, ← mul_assoc, b, mul_assoc, a, Matrix.map_mul, mul_assoc]
theorem continuous_at_period_matrix (a : com_120 φ G G' c) (u : IsUnit c.det) : com_120 φ G' G c⁻¹ := by
  rw [com_120, ← mul_nonsing_inv_cancel_right c G' u, a, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ u,
    Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
theorem map_of_intertwining {ψ : B →+* B} (a : com_120 φ G G' c) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : com_120 ψ (G.map τ) (G'.map τ) (c.map τ) := by
  rw [com_120, ← Matrix.map_mul, a, Matrix.map_mul]
  exact congrArg (· * _) (Matrix.ext fun i j => (DFunLike.congr_fun e _).symm)
theorem eventually_comap_eq (a : differential_family_bound p H μ Λ G) (τ : A →+* B) : differential_family_bound p H μ Λ (G.map τ) :=
  let ⟨_, a, e⟩ := a; ⟨_, map_aeval_matrix a τ, by rw [e, Matrix.map_mul, map_canonical_polynomial]⟩
theorem valuation_eq_one_of_mul_eq_one (a : bounded_lattice_pairs_of_mem p H Λ N Γ) (b : bounded_lattice_pairs_of_mem p H Λ M Γ') : bounded_lattice_pairs_of_mem p H Λ (N + M) (Γ * Γ') := by
  obtain ⟨a1, ⟨u, a2⟩, a3⟩ := a
  obtain ⟨evr_100, ⟨v, blm_100⟩, def_100⟩ := b
  refine ⟨fun x => ?_, ⟨v * u, ?_⟩, GermExpressionBound.mul (H := H) (S := Λ) (T := Λ) (U := Λ) a3 def_100 fun _ s _ t => Λ.add_mem s t⟩
  · rw [pow_add, mul_smul, mul_assoc, ← mul_smul_comm, evr_100, ← mul_assoc, ← smul_mul_assoc, a1, mulVec_mulVec, mul_assoc]
  · rw [mul_assoc, ← mul_assoc Γ', blm_100, smul_mul_assoc, one_mul, mul_smul_comm, a2, smul_smul, ← pow_add, mul_add, add_comm]
theorem padic_subfield_map (a : bounded_lattice_pairs_of_mem p H Λ N Γ) (τ : A →+* B) : bounded_lattice_pairs_of_mem p H Λ N (Γ.map τ) := by
  obtain ⟨a1, ⟨u, a2⟩, a3⟩ := a
  refine ⟨fun x => by simpa using matrix_relation_change_basis τ a1 x, ⟨u.map τ, ?_⟩, GermExpressionBound.map (H := H) (S := Λ) a3 τ⟩
  rw [← Matrix.map_mul, a2]
  ext i j
  simp [one_apply, apply_ite τ]
theorem padic_subfield_at_zero (a : valuation_transform_condition H Λ g) : bounded_lattice_pairs_of_mem p H Λ 0 g :=
  ⟨fun x => by rw [pow_zero, one_smul, a.1.2], ⟨g⁻¹, by rw [mul_nonsing_inv _ (analytic_at_det_of_entries a), pow_zero, one_smul]⟩, a.2⟩
theorem padic_subfield_mul_transform (a : valuation_transform_condition H Λ g) (b : bounded_lattice_pairs_of_mem p H Λ N Γ) (d : valuation_transform_condition H Λ g') : bounded_lattice_pairs_of_mem p H Λ N (g * Γ * g') := by
  simpa using valuation_eq_one_of_mul_eq_one (valuation_eq_one_of_mul_eq_one (padic_subfield_at_zero a) b) (padic_subfield_at_zero (p := p) d)
theorem is_regular_det_of_prime_regular (r : IsRegular (p : A)) (a : bounded_lattice_pairs_of_mem p H Λ N Γ) : IsRegular Γ.det := by
  obtain ⟨u, e⟩ := a.2.1
  have := congrArg det e
  rw [det_mul, det_smul, det_one, mul_one] at this
  exact (isRegular_mul_iff.1 (this ▸ (r.pow _).pow _)).1
theorem dist_le_of_rare_residue_error (l : Lift p φ) (r : nat_comm_ring_condition p A) {a : A} (h : (p : A) ∣ φ a) : (p : A) ∣ a :=
  r a ((dvd_sub_right h).1 (Ideal.mem_span_singleton.1 (l a)))
theorem constant_coeff_comp_frobenius (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) (hp : p.Prime) {m : ℕ} {ψ : BasePointFreeForms m A →+* BasePointFreeForms m A} (w : is_frobenius_lift p φ ψ) :
    MvPowerSeries.constantCoeff.comp ψ = φ.comp MvPowerSeries.constantCoeff :=
  ((zero_free_polydisc_iff_ring_bifiltration p m A φ hp w.1 w.2.1).2.2.2.2.1 A ⊥ inferInstance φ 0 fun _ => zero_mem _).unique
    ⟨RingHom.ext fun a => congrArg MvPowerSeries.constantCoeff (w.2.2.2 a), fun i => by simp [w.2.2.1, hp.ne_zero]⟩
    ⟨rfl, fun i => by simp⟩

end finite_scale_index.RankedValueSpace.BoundedLieFiltration
