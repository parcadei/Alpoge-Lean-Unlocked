import P.CoordinatePowMemOfHomogeneousSystem_M91000
import P.CubicSplittingBound_M23170

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.MatrixPolynomial_1
open Matrix BoundedLieFiltration
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)

section NumberFieldApproximationData
variable {W K : Type} [CommRing W] [Field K] {n : ℕ} {ι : W →+* K} {σ₀ : W →+* W} {σ : K →+* K} {π z : K} {Δ γ : FiniteEvaluationScheme n W} {μ η : (FiniteEvaluationScheme n K)ˣ}
variable (n K) in
def evaluation_unit_subgroup : Subgroup (FiniteEvaluationScheme n K)ˣ where
  carrier := {g | ∃ d, g.1 = diagonal d}
  one_mem' := ⟨_, rfl⟩
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [Units.val_mul, a, b, diagonal_mul_diagonal]⟩
  inv_mem' := fun ⟨_, a⟩ => ⟨_, by rw [coe_units_inv, a, inv_diagonal]⟩
theorem map_mem_evaluation_unit_subgroup (x) (h : x ∈ evaluation_unit_subgroup K n) : lattice_span_locus_mono σ x ∈ evaluation_unit_subgroup K n := let ⟨_, a⟩ := h; ⟨_, by rw [map_unit_val, a, diagonal_map (map_zero σ)]⟩
theorem residue_factors_through_zmod (ϖ : Kˣ) {w : ℤ} (h : |w| ≤ 1) : ϖ.1 ^ (1 - w).toNat = ϖ.1 * (ϖ ^ (-w)).1 := by
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 h).2), sub_eq_add_neg, _root_.zpow_one_add, Units.val_mul]
theorem twisted_conjugation_cancel {h x : (FiniteEvaluationScheme n K)ˣ} {b : FiniteEvaluationScheme n K} (e : h.1⁻¹ * b * h.1.map σ = x.1) : (h * x * (lattice_span_locus_mono σ h)⁻¹).1 = b := by
  rw [Units.val_mul, Units.val_mul, ← e, ← map_unit_val, ← coe_units_inv, mul_assoc, Units.mul_inv_cancel_right, Units.mul_inv_cancel_left]
theorem smul_iff_twisted_conjugacy (hμ : Δ.map ι = π • μ⁻¹.1) (p0 : π ≠ 0) (b h : (FiniteEvaluationScheme n K)ˣ) (g : (FiniteEvaluationScheme n W)ˣ) :
    b.1 * h.1.map σ * (Δ * g.1).map ι = π • h.1 ↔ h⁻¹ * b * lattice_span_locus_mono σ h = (lattice_span_locus_mono ι g)⁻¹ * μ := by
  rw [Matrix.map_mul, hμ, smul_mul_assoc, mul_smul_comm, (smul_right_injective _ p0).eq_iff, ← map_unit_val, ← map_unit_val, ← Units.val_mul, ← Units.val_mul,
    ← Units.val_mul, Units.val_inj, mul_assoc h⁻¹, inv_mul_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq, _root_.mul_inv_rev, inv_inv]
theorem twisted_conjugacy_transport (hι : Function.Injective ι) (hσ : σ.comp ι = ι.comp σ₀) (hμ : Δ.map ι = π • μ⁻¹.1) (hγ : γ.map ι = z • η⁻¹.1) (hz : σ z = z)
    {g g' : (FiniteEvaluationScheme n W)ˣ} (E : η⁻¹ * ((lattice_span_locus_mono ι g)⁻¹ * μ) * lattice_span_locus_mono σ η = (lattice_span_locus_mono ι g')⁻¹ * μ) : Δ * g'.1 * γ = γ.map σ₀ * (Δ * g.1) :=
  Matrix.map_injective hι (by
    simp only [Matrix.map_mul, ← local_number_field_estimate hσ, hμ, hγ, map_sum_smul_matrix, hz, smul_mul_assoc, mul_smul_comm, smul_comm z π]
    exact congrArg (fun x : (FiniteEvaluationScheme n K)ˣ => π • z • x.1) (show μ⁻¹ * lattice_span_locus_mono ι g' * η⁻¹ = lattice_span_locus_mono σ η⁻¹ * (μ⁻¹ * lattice_span_locus_mono ι g) by
      rw [← inv_inv (lattice_span_locus_mono ι g'), ← _root_.mul_inv_rev, ← E, map_inv]; group))
theorem map_equiv_map_symm (τ : K ≃+* K) (x : (FiniteEvaluationScheme n K)ˣ) : lattice_span_locus_mono τ.toRingHom (lattice_span_locus_mono τ.symm.toRingHom x) = x :=
  Units.ext (Matrix.ext fun _ _ => τ.apply_symm_apply _)
end NumberFieldApproximationData

variable {n l p N : ℕ} {H : WeightedLieBasis n l} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {R R' : Type} [CommRing R] [CommRing R'] {A : Subring R} {A' : Subring R'}
theorem map_mem_generated_group (φ : R →+* R') (h2 : IsUnit (2 : R)) (h : ∀ a ∈ A, φ a ∈ A') {g : transform_compatible n R} (hg : g ∈ growth_subalgebra.G H Λ A) : g.map φ ∈ growth_subalgebra.G H Λ A' :=
  (sup_le (growth_subalgebra.cubic_splitting_bound fun ν u a b => Submonoid.mem_comap.2 (by
      rw [growth_subalgebra.map_end_pow_apply]; exact growth_subalgebra.mem_group_of_mem_torus (growth_subalgebra.unit_image_mem ν (h _ a) (h _ b))))
    (growth_subalgebra.root_submonoid_le fun i a b c d => Submonoid.mem_comap.2 (by rw [growth_subalgebra.map_matrix_generator φ h2]; exact growth_subalgebra.root_element_mem_1 a b (h _ d))) :
      _ ≤ (growth_subalgebra.G H Λ A').comap φ.mapMatrix) hg
theorem product_automorphism_of_fixed_vectors (γ : growth_subalgebra.PairedRepresentationBounds H R) {g : transform_compatible n R} (hg : g ∈ growth_subalgebra.G H Λ A) : valuation_transform_condition H Λ g :=
  ⟨γ.product_automorphism_of_fixed_vectors hg, fun i j e => by_contra fun z => e ((γ.generated_le_weight_submonoid hg).2 i j z)⟩
theorem exists_unit_lifting_transform {φ : R →+* R'} (hφ : Function.Injective φ) (γ : growth_subalgebra.PairedRepresentationBounds H R) (h : ∀ a ∈ A', ∃ b, φ b = a) {g : (transform_compatible n R')ˣ}
    (hg : g.1 ∈ growth_subalgebra.G H Λ A') : ∃ k : (transform_compatible n R)ˣ, valuation_transform_condition H Λ k.1 ∧ lattice_span_locus_mono φ k = g := by
  have : growth_subalgebra.G H Λ A' ≤ (growth_subalgebra.G H Λ ⊤).map φ.mapMatrix := sup_le (growth_subalgebra.cubic_splitting_bound fun ν u a b => by
    obtain ⟨x, hx⟩ := h _ a
    obtain ⟨y, hy⟩ := h _ b
    exact ⟨H.exists_uniform_valuation_bound_of_is_algebraic ν (Units.mkOfMulEqOne x y (hφ (by rw [map_mul, hx, hy, map_one, u.mul_inv]))), growth_subalgebra.mem_group_of_mem_torus (growth_subalgebra.unit_image_mem ν trivial trivial),
      (growth_subalgebra.map_end_pow_apply φ ν _).trans (congrArg _ (Units.ext hx))⟩) (growth_subalgebra.root_submonoid_le fun i a b c d => by
    obtain ⟨x, rfl⟩ := h _ d
    exact ⟨_, growth_subalgebra.root_element_mem_1 a b trivial, growth_subalgebra.map_matrix_generator φ γ.two i x⟩)
  obtain ⟨k, a, e⟩ := this hg
  obtain ⟨k, rfl⟩ := (γ.product_automorphism_of_fixed_vectors a).1
  exact ⟨k, product_automorphism_of_fixed_vectors γ a, Units.ext e⟩
variable (Λ A) in
def representation_unit_subgroup (γ : growth_subalgebra.PairedRepresentationBounds H R) : Subgroup (transform_compatible n R)ˣ where
  carrier := {g | g.1 ∈ growth_subalgebra.G H Λ A}
  one_mem' := (growth_subalgebra.G H Λ A).one_mem
  mul_mem' := (growth_subalgebra.G H Λ A).mul_mem
  inv_mem' := fun h => let ⟨_, a, b, _⟩ := γ.exists_right_inverse_mem h; Eq.mpr (congrArg (· ∈ growth_subalgebra.G H Λ A) (Units.inv_eq_of_mul_eq_one_right b)) a
variable (H) in
def monomial_unit (ν : Fin l → ℤ) (u : Rˣ) : (transform_compatible n R)ˣ :=
  ⟨H.exists_uniform_valuation_bound_of_is_algebraic ν u, H.exists_uniform_valuation_bound_of_is_algebraic (-ν) u, by rw [growth_subalgebra.matrix_pow_prod_add_single]; simp [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic], by rw [growth_subalgebra.matrix_pow_prod_add_single]; simp [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic]⟩
theorem monomial_unit_add (ν μ) (u : Rˣ) : monomial_unit H (ν + μ) u = monomial_unit H ν u * monomial_unit H μ u := Units.ext (growth_subalgebra.matrix_pow_prod_add_single ν μ u).symm
theorem map_monomial_unit_1 (φ : R →+* R') (ν) (u : Rˣ) : lattice_span_locus_mono φ (monomial_unit H ν u) = monomial_unit H ν (Units.map φ u) := Units.ext (growth_subalgebra.map_end_pow_apply φ ν u)
theorem padic_subfield_transport {φ : R →+* R'} (hφ : Function.Injective φ) (k : IsUnit (scaled_mul_mem_filtration H.L R).det) {η : (transform_compatible n R')ˣ} (a : valuation_transform_condition H Λ η.1) {γ' : transform_compatible n R}
    (e' : γ'.map φ = (p : R') ^ N • η.1) : ∃ γ : transform_compatible n R, γ.map φ = (p : R') ^ N • η⁻¹.1 ∧ bounded_lattice_pairs_of_mem p H Λ N γ := by
  obtain ⟨γ, e⟩ : ∃ γ : transform_compatible n R, γ.map φ = (p : R') ^ N • η⁻¹.1 := ⟨(scaled_mul_mem_filtration H.L R)⁻¹ * (γ'ᵀ * scaled_mul_mem_filtration H.L R), by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, e', map_scaled_matrix, transpose_smul, smul_mul_assoc, transpose_mul_form_eq_form_mul_inv a, mul_smul_comm, ← mul_assoc,
      ← map_scaled_matrix φ, ← Matrix.map_mul, nonsing_inv_mul _ k, Matrix.map_one _ (map_zero φ) (map_one φ), one_mul, coe_units_inv]⟩
  have b := eval_fixed_of_mem a
  rw [← coe_units_inv] at b
  refine ⟨γ, e, fun x => Matrix.map_injective hφ ?_, ⟨γ', Matrix.map_injective hφ ?_⟩, fun i j z => b.2 i j fun t => z (hφ ?_)⟩
  · simp only [map_sum_smul_matrix, Matrix.map_mul, ← map_matrix_ad, ← map_mul_vec_comp_eq_comp_mul_vec, e, smul_mulVec, L.ad_smul_of_comm_ring, smul_mul_assoc, mul_smul_comm, b.1.2, map_pow, map_natCast]
  · simp only [map_sum_smul_matrix, Matrix.map_mul, e, e', smul_mul_smul_comm, Units.inv_mul, map_pow, map_natCast, two_mul, pow_add, map_mul,
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  · rw [map_zero, ← map_apply (f := φ), e, Matrix.smul_apply, t, smul_zero]
theorem sigma_mem_subring (e : Loc p) (a : e.K) : e.σ a ∈ e.W ↔ a ∈ e.W :=
  (e.valuation_le_pow_of_mem_pow _).trans ((iff_of_eq (congrArg (· ≤ 1) ((congrArg e.v.ν (e.hK.1 a)).trans (e.v.fr _).1))).trans (e.valuation_le_pow_of_mem_pow _).symm)
theorem diagonal_eq_weight_matrix (e : Loc p) : (bounded_bilinear_relation_complexity p e.H e.μ e.W).map e.W.subtype = (p : e.K) • (monomial_unit e.H e.μ e.ϖ)⁻¹.1 := by
  rw [map_canonical_polynomial, bounded_bilinear_relation_complexity, ← e.hϖ]
  refine (congrArg diagonal (funext fun i => ?_)).trans (diagonal_smul _ _)
  rw [residue_factors_through_zmod _ (weight_add_degree_le e.toHomogeneousMonomialCircuit i), ← dotProduct_neg]; rfl
theorem map_monomial_unit (e : Loc p) (ν) : lattice_span_locus_mono e.σ.toRingHom (monomial_unit e.H ν e.ϖ) = monomial_unit e.H ν e.ϖ :=
  (map_monomial_unit_1 _ ν _).trans (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))

end finite_scale_index.RankedValueSpace.MatrixPolynomial_1
