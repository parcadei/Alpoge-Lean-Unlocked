import P.ArithmeticAction_M96474
import P.TrdegOfIndependentCoordinatePolynomial_M43630

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.Adj_101
open Matrix Polynomial
open L (SurjectiveParabolicLieEndomorphism)
open E (Equ_100)
open polynomial_differentiation_condition_1 (com_124)

abbrev InvariantTensorStabilizer := ℂ ≃+* ℂ
section
variable {F : Equ_100} {σ τ ρ : InvariantTensorStabilizer} {a c : Type}
theorem map_eq_of_agree_on_coordinates {A : Matrix a c ℂ} (h : matrix_defined_over_coordinates F A) (e : characters_agree_on_domain F σ τ) : A.map σ = A.map τ := Matrix.ext fun i j => e _ (h i j)
theorem characters_agree_refl : characters_agree_on_domain F σ σ := fun _ _ => rfl
theorem characters_agree_symm (e : characters_agree_on_domain F σ τ) : characters_agree_on_domain F τ σ := fun z m => (e z m).symm
theorem characters_agree_trans (e : characters_agree_on_domain F σ τ) (e' : characters_agree_on_domain F τ ρ) : characters_agree_on_domain F σ ρ := fun z m => (e z m).trans (e' z m)
theorem characters_agree_trans_symm_iff : characters_agree_on_domain F (σ.trans τ.symm) (.refl ℂ) ↔ characters_agree_on_domain F σ τ := forall₂_congr fun _ _ => τ.symm_apply_eq
theorem matrix_condition_mul_3 {b : Type} [Fintype b] {A : Matrix a b ℂ} {B : Matrix b c ℂ} (p : matrix_defined_over_coordinates F A) (q : matrix_defined_over_coordinates F B) : matrix_defined_over_coordinates F (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (p i k) (q k j)
theorem stabilizer_comp_symm (σ : InvariantTensorStabilizer) (x : a → ℂ) : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem exists_polynomial_period_bound (σ : InvariantTensorStabilizer) (A : Matrix a c ℂ) : (A.map σ.symm).map σ = A := Matrix.ext fun _ _ => σ.apply_symm_apply _
theorem associated_subspace_eq_span_orbit (σ ρ : InvariantTensorStabilizer) (A : Matrix a c ℂ) : (A.map (σ.trans ρ.symm)).map ρ = A.map σ := exists_polynomial_period_bound ρ (A.map σ)
theorem complexify_map_aut (σ : InvariantTensorStabilizer) (A : Matrix a c ℚ) : (com_124 A).map σ = com_124 A := Matrix.ext fun _ _ => map_ratCast σ _
theorem mul_vec_mem_of_span {n : ℕ} {U : RootCorootAxioms n} (σ : InvariantTensorStabilizer) {x : complex_coordinate_condition n ℂ} (m : x ∈ exists_uniform_bound_of_small_sq_integral U) : σ ∘ x ∈ exists_uniform_bound_of_small_sq_integral U := by
  refine Submodule.span_induction (p := fun x _ => σ ∘ x ∈ exists_uniform_bound_of_small_sq_integral U) ?_ (by simp [torsion_valuation_of_unit_order]) (fun x y _ _ p q => comp_add_pointwise σ x y ▸ add_mem p q)
    (fun t x _ p => valuation_subring_smul σ t x ▸ Submodule.smul_mem _ _ p) m
  rintro _ ⟨y, p, rfl⟩
  exact Submodule.subset_span ⟨y, p, funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field]⟩
variable {l : ℕ} [Fact l.Prime] {v : PadicComplexValuation l}
theorem direct_sum_refl : v.DirectSumDecomposition (.refl ℂ) := fun _ => rfl
theorem direct_sum_symm (h : v.DirectSumDecomposition ρ) : v.DirectSumDecomposition ρ.symm := fun a => ρ.symm_apply_eq.2 (h a).symm
theorem direct_sum_trans (h : v.DirectSumDecomposition ρ) (h' : v.DirectSumDecomposition τ) : v.DirectSumDecomposition (ρ.trans τ) := fun a => (congrArg τ (h a)).trans (h' a)
theorem projection_comp_embedding_eq_embedding (h : v.DirectSumDecomposition ρ) (y : a → ℚ_[l]) : ρ ∘ v.κ ∘ y = v.κ ∘ y := funext fun _ => h _
theorem bounded_automorphy_mono_3 (h : v.DirectSumDecomposition ρ) (A : Matrix a c ℚ_[l]) : (A.map v.κ).map ρ = A.map v.κ := Matrix.ext fun _ _ => h _
theorem arithmetic_family_comp_iff (h : v.DirectSumDecomposition ρ) {r : ℝ} {y : a → ℂ} : Ari_100 v.toVal r (ρ ∘ y) ↔ Ari_100 v.toVal r y :=
  forall_congr' fun i => by rw [Function.comp_apply, v.iso ρ h]
theorem separating_coordinates_map_iff (h : v.DirectSumDecomposition ρ) {r : ℝ} {A : Matrix a c ℂ} : SeparatingLevelCoordinates v.toVal r (A.map ρ) ↔ SeparatingLevelCoordinates v.toVal r A := forall_congr' fun _ => arithmetic_family_comp_iff h
theorem valuation_iff_arithmetic_family {r : ℝ} {y : a → ℚ_[l]} : Ari_100 v.toVal r (v.κ ∘ y) ↔ Ari_100 (exists_homogeneous_polynomial_over_algebra l) r y :=
  forall_congr' fun i => by rw [Function.comp_apply, v.nm]; rfl
theorem separating_coordinates_cast_iff {r : ℝ} {A : Matrix a c ℚ_[l]} : SeparatingLevelCoordinates v.toVal r (A.map v.κ) ↔ SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) r A := forall_congr' fun _ => valuation_iff_arithmetic_family
theorem map_admissible_matrix {n : ℕ} (g : growth_subalgebra n) : (admissible_polynomial_family_estimate l g).1.map v.κ = com_124 g.1 := Matrix.ext fun _ _ => map_ratCast v.κ _
abbrev power_series_evaluation_condition (v : PadicComplexValuation l) (F : Equ_100) (σ : InvariantTensorStabilizer) : Prop := ∃ ρ, v.DirectSumDecomposition ρ ∧ characters_agree_on_domain F σ ρ
theorem evaluation_iff_of_agree (e : characters_agree_on_domain F σ τ) : power_series_evaluation_condition v F σ ↔ power_series_evaluation_condition v F τ :=
  exists_congr fun _ => and_congr_right' ⟨characters_agree_trans (characters_agree_symm e), characters_agree_trans e⟩
theorem evaluation_comp_iff (h : v.DirectSumDecomposition ρ) : power_series_evaluation_condition v F (σ.trans ρ) ↔ power_series_evaluation_condition v F σ :=
  ⟨fun ⟨τ, p, q⟩ => ⟨τ.trans ρ.symm, direct_sum_trans p (direct_sum_symm h), fun z m => ρ.eq_symm_apply.2 (q z m)⟩,
    fun ⟨τ, p, q⟩ => ⟨τ.trans ρ, direct_sum_trans p h, fun z m => congrArg ρ (q z m)⟩⟩
end

variable {D D₁ : IsHypersurfacePresentation} {F : Equ_100} {ε : transform_compatible D.n ℂ} {q : ℕ} (b : Int_101 D D₁ F ε q) {a : Type}
theorem sec_103 (σ : InvariantTensorStabilizer) : b.J'.map σ * b.J.map σ = ε.map σ := by rw [← local_number_field_estimate, b.sec_103.1]
theorem map_mul_epsilon_eq (σ : InvariantTensorStabilizer) : b.J.map σ * ε.map σ = b.J.map σ := by rw [← local_number_field_estimate, b.sec_103.2.1]
theorem period_pairing_sequence (σ : InvariantTensorStabilizer) : ε.map σ * b.J'.map σ = b.J'.map σ := by rw [← local_number_field_estimate, b.sec_103.2.2.1]
theorem eval_complexity_bound (σ : InvariantTensorStabilizer) : b.J.map σ * b.J'.map σ ∈ exists_common_valuation_denominator D₁.L ℂ := local_number_field_estimate σ b.J b.J' ▸ valuation_compatible_homogeneous σ b.sec_103.2.2.2.2.1
theorem ske_100 {σ τ : InvariantTensorStabilizer} (h : ¬ characters_agree_on_domain F τ σ) : b.J'.map σ * b.J.map τ = 0 := by
  rw [← associated_subspace_eq_span_orbit τ σ, ← local_number_field_estimate, (b.rat.2.2.2.2.1 _).1 (mt characters_agree_trans_symm_iff.1 h), local_matrix_mul_vec_mem]
theorem sum_inv_sq_le : ∑ σ ∈ b.s, b.J.map σ * b.J'.map σ = 1 := by simpa only [local_number_field_estimate] using b.rat.2.2.2.2.2
theorem matrix_eq_sum_conjugate_projections (A : Matrix (Fin D₁.n) a ℂ) : A = ∑ σ ∈ b.s, b.J.map σ * (b.J'.map σ * A) := by
  simp only [← Matrix.mul_assoc]; rw [← Matrix.sum_mul, sum_inv_sq_le, Matrix.one_mul]
theorem combine_residue_maps (y : complex_coordinate_condition D₁.n ℂ) : y = ∑ σ ∈ b.s, b.J.map σ *ᵥ b.J'.map σ *ᵥ y := by
  simp only [mulVec_mulVec]; rw [← sum_mulVec, sum_inv_sq_le, one_mulVec]
theorem matrix_eq_of_conjugate_products {A B : Matrix (Fin D₁.n) a ℂ} (h : ∀ σ : InvariantTensorStabilizer, b.J'.map σ * A = b.J'.map σ * B) : A = B := by
  rw [matrix_eq_sum_conjugate_projections b A, matrix_eq_sum_conjugate_projections b B]; simp only [h]
theorem vec_eq_of_conjugate_products {x y : complex_coordinate_condition D₁.n ℂ} (h : ∀ σ : InvariantTensorStabilizer, b.J'.map σ *ᵥ x = b.J'.map σ *ᵥ y) : x = y := by
  rw [combine_residue_maps b x, combine_residue_maps b y]; simp only [h]
theorem ad_map_eq_conjugate (σ : InvariantTensorStabilizer) (x : complex_coordinate_condition D.n ℂ) : ad D₁.L ℂ (b.J.map σ *ᵥ x) = b.J.map σ * ad D.L ℂ x * b.J'.map σ := by
  rw [← stabilizer_comp_symm σ x, ← aeval_preserves_congruence, ← valuation_bound_of_canonical_data, ← valuation_bound_of_canonical_data, ← local_number_field_estimate, ← local_number_field_estimate, b.sec_103.2.2.2.2.2.2]
theorem power_series_map_of_derivations {A : transform_compatible D₁.n ℂ} (σ : InvariantTensorStabilizer) (h : b.J.map σ * b.J'.map σ * A = A * (b.J.map σ * b.J'.map σ)) :
    b.J'.map σ * A = b.J'.map σ * A * b.J.map σ * b.J'.map σ := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sec_103, period_pairing_sequence]
theorem up {A : growth_subalgebra D₁.n} {A₀ : transform_compatible D.n ℂ} (h : b.bounded_lattice_pairs_of_mem A A₀) (σ : InvariantTensorStabilizer) : b.J'.map σ * com_124 A.1 = A₀.map σ * b.J'.map σ := by
  rw [← complexify_map_aut σ, ← local_number_field_estimate, h.2, local_number_field_estimate]
section
variable (hε : ε ∈ exists_common_valuation_denominator D.L ℂ)
include hε
theorem hom (σ : InvariantTensorStabilizer) (y : complex_coordinate_condition D₁.n ℂ) : b.J'.map σ * ad D₁.L ℂ y = ad D.L ℂ (b.J'.map σ *ᵥ y) * b.J'.map σ := by
  have := congrArg (b.J'.map σ * ·) (ad_map_eq_conjugate b σ (b.J'.map σ *ᵥ y))
  simp only [mulVec_mulVec, transport_operator_add (eval_complexity_bound b σ), ← Matrix.mul_assoc, sec_103, period_pairing_sequence] at this
  rw [this, valuation_compatible_homogeneous σ hε, Matrix.mul_assoc, period_pairing_sequence]
theorem hom' (σ : InvariantTensorStabilizer) (y : complex_coordinate_condition D₁.n ℂ) : b.J.map σ * ad D.L ℂ (b.J'.map σ *ᵥ y) = ad D₁.L ℂ y * b.J.map σ := by
  have := congrArg (· * b.J.map σ) (ad_map_eq_conjugate b σ (b.J'.map σ *ᵥ y))
  simp only [mulVec_mulVec, transport_operator_add (eval_complexity_bound b σ), eval_complexity_bound b σ y, Matrix.mul_assoc, sec_103, map_mul_epsilon_eq] at this
  rw [this, ← valuation_compatible_homogeneous σ hε, ← Matrix.mul_assoc, map_mul_epsilon_eq]
theorem killing_matrix_eq_sum_congruences : scaled_mul_mem_filtration D₁.L ℂ = ∑ σ ∈ b.s, (b.J'.map σ)ᵀ * scaled_mul_mem_filtration D.L ℂ * b.J'.map σ := finite_scale_index.L.exists_endomorphism_of_transcendence_basis fun x y => by
  rw [finite_scale_index.L.dot_killing_mul_vec_eq_trace_2, matrix_eq_sum_conjugate_projections b (_ * _), trace_sum, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, finite_scale_index.L.dot_killing_mul_vec_eq_trace_2, trace_mul_comm, ← Matrix.mul_assoc,
    hom b hε, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (b.J.map σ), hom b hε, Matrix.mul_assoc, sec_103, ← valuation_compatible_homogeneous σ hε,
    ← transport_operator_add (valuation_compatible_homogeneous σ hε), mulVec_mulVec, period_pairing_sequence]
theorem self_adjoint_of_intertwining_projections {A : transform_compatible D₁.n ℂ} (h : ∀ σ : InvariantTensorStabilizer, ∃ B, b.J'.map σ * A = B * b.J'.map σ ∧ Bᵀ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * B) :
    Aᵀ * scaled_mul_mem_filtration D₁.L ℂ = scaled_mul_mem_filtration D₁.L ℂ * A := by
  rw [killing_matrix_eq_sum_congruences b hε, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  obtain ⟨B, p, r⟩ := h σ
  rw [Matrix.mul_assoc _ _ A, p, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, p, transpose_mul, Matrix.mul_assoc _ Bᵀ, r]
  simp only [Matrix.mul_assoc]
theorem integral_realization_of_conjugate_projections {c : ℕ} {y : complex_coordinate_condition D₁.n ℂ} (h : ∀ σ : InvariantTensorStabilizer, IntegralMatrixRealization D.L c (b.J'.map σ *ᵥ y)) : IntegralMatrixRealization D₁.L c y := integral_realization_iff_aeval_zero.2 <| matrix_eq_of_conjugate_products b fun σ => by
  rw [exists_ring_maps_with_nilpotent_images (hom b hε σ y), integral_realization_iff_aeval_zero.1 (h σ), Matrix.zero_mul, Matrix.mul_zero]
end

variable {l : ℕ} [Fact l.Prime] {v : PadicComplexValuation l}
theorem separating_level_coordinates_of_factorization {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 ≤ r) {A : Matrix (Fin D₁.n) a ℂ} (h : ∀ σ : InvariantTensorStabilizer, SeparatingLevelCoordinates v.toVal r (b.J'.map σ * A)) :
    SeparatingLevelCoordinates v.toVal (l ^ q.factorization l * r) A := fun i j => by
  rw [matrix_eq_sum_conjugate_projections b A, Matrix.sum_apply]
  exact log_sum_le_weighted_fibre_sum _ (by positivity) fun σ _ => (separating_coordinates_map_automorphism v b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1 b.rat.2.2.1 σ).mul (h σ) (by positivity) tendsto_inv_pow_at_top_zero i j
theorem arithmetic_family_of_stabilizer_bounds {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 ≤ r) {y : complex_coordinate_condition D₁.n ℂ} (h : ∀ σ : InvariantTensorStabilizer, Ari_100 v.toVal r (b.J'.map σ *ᵥ y)) :
    Ari_100 v.toVal (l ^ q.factorization l * r) y := fun i => separating_level_coordinates_of_factorization b tendsto_inv_pow_at_top_zero (A := of fun i (_ : Unit) => y i) (fun σ i _ => h σ i) i ()
theorem map_matrix_mul_compat {σ ρ : InvariantTensorStabilizer} (h : v.DirectSumDecomposition ρ) (e : characters_agree_on_domain F σ ρ) (A : Matrix (Fin D₁.n) a ℚ_[l]) :
    b.J'.map σ * A.map v.κ = (b.J' * A.map v.κ).map ρ := by rw [local_number_field_estimate, bounded_automorphy_mono_3 h, map_eq_of_agree_on_coordinates b.rat.2.1 e]
theorem mapped_matrix_mul_vec_eq_projection {σ ρ : InvariantTensorStabilizer} (h : v.DirectSumDecomposition ρ) (e : characters_agree_on_domain F σ ρ) (y : complex_coordinate_condition D₁.n ℚ_[l]) :
    b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ (b.J' *ᵥ (v.κ ∘ y)) := by rw [aeval_preserves_congruence, projection_comp_embedding_eq_embedding h, map_eq_of_agree_on_coordinates b.rat.2.1 e]
theorem bounded_generated_family_transfer (φ : InvariantTensorStabilizer → complex_coordinate_condition D.n ℂ) (h1 : ∀ σ τ, characters_agree_on_domain F σ τ → φ σ = φ τ) (h2 : ∀ σ ρ, v.DirectSumDecomposition ρ → φ (σ.trans ρ) = ρ ∘ φ σ)
    (h3 : ∀ σ : InvariantTensorStabilizer, ε.map σ *ᵥ φ σ = φ σ) : ∃ y : complex_coordinate_condition D₁.n ℚ_[l], ∀ σ : InvariantTensorStabilizer, b.J'.map σ *ᵥ (v.κ ∘ y) = φ σ := by
  have p (σ : InvariantTensorStabilizer) : b.J'.map σ *ᵥ ∑ τ ∈ b.s, b.J.map τ *ᵥ φ τ = φ σ := by
    obtain ⟨τ, ⟨m, e⟩, u⟩ := (b.rat.2.2.2.2.1 σ).2
    rw [mulVec_sum, Finset.sum_eq_single_of_mem τ m fun μ m' n => by
      rw [mulVec_mulVec, ske_100 b fun e' => n (u μ ⟨m', characters_agree_symm e'⟩), zero_mulVec], ← h1 σ τ e, ← map_eq_of_agree_on_coordinates b.rat.1 e, mulVec_mulVec, sec_103, h3]
  generalize ∑ τ ∈ b.s, b.J.map τ *ᵥ φ τ = Y at p
  have r (ρ : InvariantTensorStabilizer) (h : v.DirectSumDecomposition ρ) : ρ ∘ Y = Y := vec_eq_of_conjugate_products b fun σ => by
    rw [p, ← associated_subspace_eq_span_orbit σ ρ, ← aeval_preserves_congruence, p, h2 _ _ (direct_sum_symm h), stabilizer_comp_symm]
  choose y hy using fun i => v.fix (Y i) fun ρ h => congrFun (r ρ h) i
  exact ⟨y, fun σ => by rw [show v.κ ∘ y = Y from funext hy, p]⟩
theorem lift (F₀ : Equ_100) (A : InvariantTensorStabilizer → Prop) (le : F₀ ≤ F) (i : matrix_defined_over_coordinates F₀ ε) (a1 : ∀ σ τ, characters_agree_on_domain F σ τ → (A σ ↔ A τ))
    (a2 : ∀ σ ρ, v.DirectSumDecomposition ρ → (A (σ.trans ρ) ↔ A σ)) (a3 : ∀ σ, A σ → power_series_evaluation_condition v F₀ σ) {y₀ : complex_coordinate_condition D.n ℂ} (e : ε *ᵥ y₀ = y₀)
    (f : ∀ ρ, v.DirectSumDecomposition ρ → characters_agree_on_domain F₀ ρ (.refl ℂ) → ρ ∘ y₀ = y₀) : ∃ y : complex_coordinate_condition D₁.n ℚ_[l], ∀ σ : InvariantTensorStabilizer,
      (A σ → ∀ ρ, v.DirectSumDecomposition ρ → characters_agree_on_domain F₀ σ ρ → b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ y₀) ∧ (¬ A σ → b.J'.map σ *ᵥ (v.κ ∘ y) = 0) := by
  classical
  have : ∀ σ, ∃ z : complex_coordinate_condition D.n ℂ, (A σ → ∀ ρ, v.DirectSumDecomposition ρ → characters_agree_on_domain F₀ σ ρ → z = ρ ∘ y₀) ∧ (¬ A σ → z = 0) := fun σ => by
    by_cases h : A σ
    · obtain ⟨τ, p, r⟩ := a3 σ h
      refine ⟨τ ∘ y₀, fun _ ρ p' r' => ?_, fun n => absurd h n⟩
      conv_rhs => rw [← f _ (direct_sum_trans p (direct_sum_symm p')) (characters_agree_trans_symm_iff.2 (characters_agree_trans (characters_agree_symm r) r'))]
      exact (stabilizer_comp_symm ρ _).symm
    · exact ⟨0, fun n => absurd n h, fun _ => rfl⟩
  choose φ p r using this
  refine Exists.elim (bounded_generated_family_transfer b (v := v) φ (fun σ τ g => ?_) (fun σ ρ g => ?_) fun σ => ?_) fun y hy =>
    ⟨y, fun σ => by rw [hy σ]; exact ⟨p σ, r σ⟩⟩
  all_goals by_cases h : A σ
  · obtain ⟨ρ, s, t⟩ := a3 σ h
    rw [p σ h ρ s t, p τ ((a1 σ τ g).1 h) ρ s (characters_agree_trans (fun z m => (g z (le m)).symm) t)]
  · rw [r σ h, r τ (mt (a1 σ τ g).2 h)]
  · obtain ⟨τ, s, t⟩ := a3 σ h
    rw [p σ h τ s t, p _ ((a2 σ ρ g).2 h) (τ.trans ρ) (direct_sum_trans s g) fun z m => congrArg ρ (t z m)]; rfl
  · rw [r σ h, r _ (mt (a2 σ ρ g).1 h), torsion_valuation_of_unit_order]
  · obtain ⟨ρ, s, t⟩ := a3 σ h
    rw [p σ h ρ s t, map_eq_of_agree_on_coordinates i t, ← aeval_preserves_congruence, e]
  · rw [r σ h, mulVec_zero]
theorem exists_padic_lift_of_invariant {y₀ : complex_coordinate_condition D.n ℂ} (e : ε *ᵥ y₀ = y₀) (f : ∀ ρ, v.DirectSumDecomposition ρ → characters_agree_on_domain F ρ (.refl ℂ) → ρ ∘ y₀ = y₀) : ∃ y : complex_coordinate_condition D₁.n ℚ_[l],
    b.J' *ᵥ (v.κ ∘ y) = y₀ ∧ ∀ σ, ¬ power_series_evaluation_condition v F σ → b.J'.map σ *ᵥ (v.κ ∘ y) = 0 := by
  obtain ⟨y, h⟩ := lift b F (power_series_evaluation_condition v F) le_rfl (b.sec_103.1 ▸ matrix_condition_mul_3 b.rat.2.1 b.rat.1) (fun _ _ => evaluation_iff_of_agree) (fun _ _ => evaluation_comp_iff) (fun _ => id) e f
  exact ⟨y, (h _).1 ⟨_, direct_sum_refl, characters_agree_refl⟩ _ direct_sum_refl characters_agree_refl, fun σ => (h σ).2⟩
theorem conjugate_product_vanishes {A₀ : Matrix (Fin D.n) a ℂ} (e : ε * A₀ = A₀) (f : matrix_defined_over_coordinates F A₀) : ∃ A : Matrix (Fin D₁.n) a ℚ_[l],
    b.J' * A.map v.κ = A₀ ∧ ∀ σ, ¬ power_series_evaluation_condition v F σ → b.J'.map σ * A.map v.κ = 0 := by
  choose y p r using fun j => exists_padic_lift_of_invariant b (v := v) (y₀ := fun i => A₀ i j) (funext fun i => congrFun (congrFun e i) j)
    fun ρ _ g => funext fun i => g _ (f i j)
  exact ⟨of fun i j => y j i, Matrix.ext fun i j => congrFun (p j) i, fun σ n => Matrix.ext fun i j => congrFun (r j σ n) i⟩

def OrthogonalParitySystem (v : PadicComplexValuation l) (e₁ : transform_compatible D₁.n ℚ_[l]) : Prop := b.J' * e₁.map v.κ = b.J' ∧ ∀ σ, ¬ power_series_evaluation_condition v F σ → b.J'.map σ * e₁.map v.κ = 0
variable {b} {e₁ : transform_compatible D₁.n ℚ_[l]} (t : OrthogonalParitySystem b v e₁)
include t
theorem OrthogonalParitySystem.on {σ : InvariantTensorStabilizer} (h : power_series_evaluation_condition v F σ) : b.J'.map σ * e₁.map v.κ = b.J'.map σ := by
  obtain ⟨ρ, p, r⟩ := h
  rw [map_matrix_mul_compat b p r, t.1, map_eq_of_agree_on_coordinates b.rat.2.1 r]
theorem OrthogonalParitySystem.projection_fixed_iff {A : Matrix (Fin D₁.n) a ℚ_[l]} : e₁ * A = A ↔ ∀ σ, ¬ power_series_evaluation_condition v F σ → b.J'.map σ * A.map v.κ = 0 :=
  ⟨fun h σ n => by rw [← h, local_number_field_estimate, ← Matrix.mul_assoc, t.2 σ n, Matrix.zero_mul], fun h => matrix_map_injective v.κ <| matrix_eq_of_conjugate_products b fun σ => by
    rw [local_number_field_estimate, ← Matrix.mul_assoc]
    by_cases n : power_series_evaluation_condition v F σ
    · rw [t.on n]
    · rw [t.2 σ n, h σ n, Matrix.zero_mul]⟩
theorem OrthogonalParitySystem.jacobian_mul_vec_eq_zero_of_not_eval {y : complex_coordinate_condition D₁.n ℚ_[l]} : e₁ *ᵥ y = y ↔ ∀ σ, ¬ power_series_evaluation_condition v F σ → b.J'.map σ *ᵥ (v.κ ∘ y) = 0 :=
  ⟨fun h σ n => by rw [← h, aeval_preserves_congruence, mulVec_mulVec, t.2 σ n, zero_mulVec], fun h => sub_mem_of_equal_images v.κ <| vec_eq_of_conjugate_products b fun σ => by
    rw [aeval_preserves_congruence, mulVec_mulVec]
    by_cases n : power_series_evaluation_condition v F σ
    · rw [t.on n]
    · rw [t.2 σ n, h σ n, zero_mulVec]⟩
theorem OrthogonalParitySystem.projection_mul_eq {A B : Matrix (Fin D₁.n) a ℚ_[l]} (h : b.J' * A.map v.κ = b.J' * B.map v.κ) : e₁ * A = e₁ * B :=
  matrix_map_injective v.κ <| matrix_eq_of_conjugate_products b fun σ => by
    rw [local_number_field_estimate, local_number_field_estimate, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    by_cases n : power_series_evaluation_condition v F σ
    · rw [t.on n]; obtain ⟨ρ, p, r⟩ := n; rw [map_matrix_mul_compat b p r, map_matrix_mul_compat b p r, h]
    · rw [t.2 σ n, Matrix.zero_mul, Matrix.zero_mul]
theorem OrthogonalParitySystem.projection_mul_vec_eq {x y : complex_coordinate_condition D₁.n ℚ_[l]} (h : b.J' *ᵥ (v.κ ∘ x) = b.J' *ᵥ (v.κ ∘ y)) : e₁ *ᵥ x = e₁ *ᵥ y := funext fun i =>
  congrFun (congrFun (t.projection_mul_eq (A := of fun i (_ : Unit) => x i) (B := of fun i (_ : Unit) => y i)
    (Matrix.ext fun i _ => congrFun h i)) i) ()
theorem OrthogonalParitySystem.common_zero_iff_of_span_eq (hε : ε ∈ exists_common_valuation_denominator D.L ℂ) : e₁ ∈ exists_common_valuation_denominator D₁.L ℚ_[l] := fun x => matrix_map_injective v.κ <| matrix_eq_of_conjugate_products b fun σ => by
  rw [local_number_field_estimate, local_number_field_estimate, valuation_bound_of_canonical_data, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hom b hε, Matrix.mul_assoc (ad _ _ _)]
  by_cases n : power_series_evaluation_condition v F σ
  · rw [t.on n, hom b hε]
  · rw [t.2 σ n, Matrix.zero_mul, Matrix.mul_zero]
theorem OrthogonalParitySystem.cases {y : complex_coordinate_condition D₁.n ℚ_[l]} (h : e₁ *ᵥ y = y) (σ : InvariantTensorStabilizer) :
    b.J'.map σ *ᵥ (v.κ ∘ y) = 0 ∨ ∃ ρ, v.DirectSumDecomposition ρ ∧ characters_agree_on_domain F σ ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ (b.J' *ᵥ (v.κ ∘ y)) :=
  (em (power_series_evaluation_condition v F σ)).symm.imp (t.jacobian_mul_vec_eq_zero_of_not_eval.1 h σ) fun ⟨ρ, p, r⟩ => ⟨ρ, p, r, mapped_matrix_mul_vec_eq_projection b p r y⟩
end finite_scale_index.finitary_prime_condition.Adj_101
