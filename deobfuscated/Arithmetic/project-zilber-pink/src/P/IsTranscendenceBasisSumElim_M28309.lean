import P.ExistsPositiveTraceRatio_M89343
import P.DifferentialHeightData_M96404
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.BoundedLieFiltration
open Matrix Set finite_scale_index.growth_subalgebra.coordinate_relation_set Filter Topology
open IsNilpotent (exp)
open E (PeriodIsogenyData rational_matrix_point_condition complex_linear_map_of_rational)
variable {n : ℕ}
section
variable {K : Type} [Field K] [CharZero K] {A A' : OrbitChartFamily n K} {B B' g ω ε T : transform_compatible n K} {h s y : complex_coordinate_condition n K}
theorem is_transcendence_basis_sum_elim {κ : Type} {W : κ → Submodule K (complex_coordinate_condition n K)} (t : ⨆ k, W k = ⊤) : ∃ B B' : transform_compatible n K, B * B' = 1 ∧ ∀ b, ∃ k, B *ᵥ Pi.single b 1 ∈ W k := by
  rw [Submodule.iSup_eq_span] at t
  obtain ⟨f, f1, -, f2⟩ := Submodule.exists_fun_fin_finrank_span_eq K (⋃ k, (W k : Set (complex_coordinate_condition n K)))
  have e : n = Module.finrank K (Submodule.span K (⋃ k, (W k : Set (complex_coordinate_condition n K)))) := by rw [t]; simp
  obtain ⟨B', q⟩ := (linearIndependent_cols_iff_isUnit (A := (of (f ∘ Fin.cast e))ᵀ).1 (f2.comp _ (Fin.cast_injective e))).exists_right_inv
  exact ⟨_, B', q, fun b => by rw [mulVec_single_one]; exact mem_iUnion.1 (f1 (Fin.cast e b))⟩
theorem exists_independent_test_columns (k : ∀ b, ∃ c : ℤ, T *ᵥ B *ᵥ Pi.single b 1 = (c : K) • B *ᵥ Pi.single b 1) : ∃ c, B * derivation_eq_on_transcendence_basis K c = T * B := by
  choose c hc using k
  exact ⟨c, Matrix.ext_of_mulVec_single fun b => by rw [← mulVec_mulVec, ← mulVec_mulVec, hc, derivation_eq_on_transcendence_basis, diagonal_mul_vec_single, mulVec_smul]⟩
theorem LocalConjugateCompatibility.bracket_eq_zero_of_fixed_by_pow (t : LocalConjugateCompatibility T) : ∃ B B' c, B * B' = 1 ∧ B * derivation_eq_on_transcendence_basis K c = T * B :=
  let ⟨B, B', e, k⟩ := is_transcendence_basis_sum_elim t; let ⟨c, f⟩ := exists_independent_test_columns fun b => (k b).imp fun _ => Module.End.mem_eigenspace_iff.1; ⟨B, B', c, e, f⟩
theorem LocalConjugateCompatibility.gen (t : LocalConjugateCompatibility T) {μ : K} (a : y ∈ Module.End.maxGenEigenspace T.mulVecLin μ) : ∃ c : ℤ, T *ᵥ y = (c : K) • y := by
  obtain ⟨B, B', c, e, f⟩ := t.bracket_eq_zero_of_fixed_by_pow
  obtain ⟨k, a⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 a
  obtain ⟨w, rfl⟩ : ∃ w, y = B *ᵥ w := ⟨B' *ᵥ y, by rw [mulVec_mulVec, e, one_mulVec]⟩
  have : ∀ k : ℕ, ((T.mulVecLin - μ • 1 : Module.End K _) ^ k) (B *ᵥ w) = B *ᵥ fun b => (c b - μ) ^ k * w b := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, LinearMap.sub_apply, mulVecLin_apply, mulVec_mulVec, ← f, ← mulVec_mulVec, LinearMap.smul_apply,
        Module.End.one_apply, ← mulVec_smul, ← mulVec_sub]
      congr 1; funext b
      rw [Pi.sub_apply, derivation_eq_on_transcendence_basis, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]; ring
  have z := congrArg (B' *ᵥ ·) ((this k).symm.trans a)
  simp only [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec, mulVec_zero] at z
  have q : ∀ b, w b ≠ 0 → (c b : K) = μ := fun b p => sub_eq_zero.1 (pow_eq_zero_iff'.1 ((mul_eq_zero.1 (congrFun z b)).resolve_right p)).1
  by_cases wei_121 : w = 0
  · exact ⟨0, by simp [wei_121]⟩
  obtain ⟨b, p⟩ := Function.ne_iff.1 wei_121
  exact ⟨c b, by rw [mulVec_mulVec, ← f, ← mulVec_mulVec, mem_singleton_weight_iff.1 (show w ∈ valuation_tuple_equivalent K c {c b} from fun a r => by_contra fun t =>
    r (Int.cast_injective ((q a t).trans (q b p).symm))), mulVec_smul]⟩
theorem NondegenerateAdjointRepresentation.exists_simultaneous_intertwining_basis (l : NondegenerateAdjointRepresentation A) (h : complex_coordinate_condition n K) : ∃ B B' : transform_compatible n K, B * B' = 1 ∧ ∀ s, IndependentResidueFamily A h s → ∃ c, B * derivation_eq_on_transcendence_basis K c = A s * B := by
  have hh : A h *ᵥ h = 0 := funext fun a => self_eq_neg.1 (congrFun (l.alt h h) a)
  obtain ⟨B, B', e, k⟩ := is_transcendence_basis_sum_elim (Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo
    (fun s : {s // IndependentResidueFamily A h s} => (A s.1).mulVecLin) (fun s t μ => Module.End.mapsTo_maxGenEigenspace_of_comm (LinearMap.ext fun v => by
      show A t.1 *ᵥ A s.1 *ᵥ v = A s.1 *ᵥ A t.1 *ᵥ v
      rw [mulVec_mulVec, mulVec_mulVec, sub_eq_zero.1 ((l.exists_integral_commutator_expansion _ _).symm.trans (by
        rw [t.2.2 s.1 (by rw [l.alt, s.2.2 h hh, neg_zero]), map_zero]))]) μ)
    fun s => eq_top_iff.2 (s.2.1.ge.trans (iSup_le fun i => le_iSup_of_le (i : K) Module.End.eigenspace_le_maxGenEigenspace)))
  exact ⟨B, B', e, fun s p => exists_independent_test_columns fun b => let ⟨_, q⟩ := k b; p.1.gen ((Submodule.mem_iInf _).1 q ⟨s, p⟩)⟩
def exists_alg_equiv_of_fixed_values (e : B * B' = 1) : transform_compatible n K →+* transform_compatible n K where
  toFun g := B' * g * B
  map_one' := by rw [mul_one, mul_eq_one_comm.1 e]
  map_mul' a b := by rw [mul_assoc (B' * a), ← mul_assoc B, ← mul_assoc B, e, one_mul, mul_assoc, mul_assoc, mul_assoc]
  map_zero' := by simp
  map_add' a b := by rw [mul_add, add_mul]
section
variable {e : B * B' = 1}
theorem weighted_conjugation_apply_1 (g) : exists_alg_equiv_of_fixed_values e g = B' * g * B := rfl
theorem representation_intertwines_mul_vec (g y) : exists_alg_equiv_of_fixed_values e g *ᵥ B' *ᵥ y = B' *ᵥ g *ᵥ y := by rw [weighted_conjugation_apply_1, mulVec_mulVec, mul_assoc, e, mul_one, mulVec_mulVec]
theorem subspace_image_inverse {e' : B' * B = 1} (g) : exists_alg_equiv_of_fixed_values e' (exists_alg_equiv_of_fixed_values e g) = g := by rw [weighted_conjugation_apply_1, weighted_conjugation_apply_1, ← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc, e, mul_one]
variable (e)
include e
theorem adjoin_generator_comparison (y : complex_coordinate_condition n K) : B *ᵥ B' *ᵥ y = y := by rw [mulVec_mulVec, e, one_mulVec]
theorem lie_bracket_intertwining (x : complex_coordinate_condition n K) : ∃ y, x = B' *ᵥ y := ⟨_, (adjoin_generator_comparison (mul_eq_one_comm.1 e) x).symm⟩
theorem inj {y' : complex_coordinate_condition n K} (z : B' *ᵥ y = B' *ᵥ y') : y = y' := by rw [← adjoin_generator_comparison e y, z, adjoin_generator_comparison e]
theorem exp_continuous_at_zero_and_local_left_inv (z : B' *ᵥ y = 0) : y = 0 := inj e (z.trans (mulVec_zero _).symm)
variable (A A') in
def CanonicalAnticommutationRelations : Prop := ∀ y, A' (B' *ᵥ y) = exists_alg_equiv_of_fixed_values e (A y)
theorem exists_linear_relation_witness (A : OrbitChartFamily n K) : ∃ A', CanonicalAnticommutationRelations A A' e := ⟨left_mul_linear_map B' (mem_theta_addition_law_iff B (ad_commutes_with_local_operators B A)), fun y => by rw [left_mul_apply, right_mul_apply, matrix_pullback_apply, adjoin_generator_comparison e, weighted_conjugation_apply_1, mul_assoc]⟩
variable {e} (ρ : CanonicalAnticommutationRelations A A' e)
include ρ
theorem CanonicalAnticommutationRelations.symm (e' : B' * B = 1) : CanonicalAnticommutationRelations A' A e' := fun x => by rw [← adjoin_generator_comparison e' x, ρ, subspace_image_inverse, adjoin_generator_comparison e']
theorem CanonicalAnticommutationRelations.rational_matrix_bound_base (a : SurjectiveParabolicLieEndomorphism A g) : SurjectiveParabolicLieEndomorphism A' (exists_alg_equiv_of_fixed_values e g) := fun x => by
  obtain ⟨y, rfl⟩ := lie_bracket_intertwining e x; rw [representation_intertwines_mul_vec, ρ, ρ, ← map_mul, ← map_mul, a]
theorem CanonicalAnticommutationRelations.eval_two_relation_of_algebraic_coefficients (a : ω ∈ ChainMatrixConditions A) : exists_alg_equiv_of_fixed_values e ω ∈ ChainMatrixConditions A' := chain_matrix_conditions_iff_descends.2 fun x => by
  obtain ⟨y, rfl⟩ := lie_bracket_intertwining e x; rw [ρ, ← map_mul, ← map_mul, chain_matrix_conditions_iff_descends.1 a]
theorem CanonicalAnticommutationRelations.exists_map_of_cone_preserving (a : g ∈ ThetaOrbitSeparation A ε) : exists_alg_equiv_of_fixed_values e g ∈ ThetaOrbitSeparation A' (exists_alg_equiv_of_fixed_values e ε) := ⟨generated_exponential_group_induction (P := fun g => exists_alg_equiv_of_fixed_values e g ∈ filtered_power_submodule A') (by rw [map_one]; exact one_mem _)
  (fun z p => Submonoid.subset_closure ⟨B' *ᵥ z, by rw [ρ]; exact ⟨p.map _, p.map_exp _⟩⟩) (fun _ _ p q => by rw [map_mul]; exact mul_mem p q) a.1,
  by rw [← map_one (exists_alg_equiv_of_fixed_values e), ← map_sub, ← map_mul, a.2]⟩
theorem CanonicalAnticommutationRelations.integral_and_residue_independent (a : IndependentResidueFamily A h s) : IndependentResidueFamily A' (B' *ᵥ h) (B' *ᵥ s) := by
  obtain ⟨C, C', c, p, q⟩ := a.1.bracket_eq_zero_of_fixed_by_pow
  refine ⟨local_conjugate_compatible (g := B' * C) (g' := C' * B) (c := c) (by rw [mul_assoc, ← mul_assoc C, p, one_mul, mul_eq_one_comm.1 e]) (by
    rw [ρ, weighted_conjugation_apply_1, mul_assoc, q, mul_assoc, ← mul_assoc B, e, one_mul, mul_assoc]), fun x z => ?_⟩
  obtain ⟨y, rfl⟩ := lie_bracket_intertwining e x
  rw [ρ, representation_intertwines_mul_vec] at z ⊢
  rw [a.2 y (exp_continuous_at_zero_and_local_left_inv e z), mulVec_zero]
theorem CanonicalAnticommutationRelations.la (l : NondegenerateAdjointRepresentation A) : NondegenerateAdjointRepresentation A' := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x z => ?_⟩ <;> obtain ⟨x, rfl⟩ := lie_bracket_intertwining e x
  · obtain ⟨y, rfl⟩ := lie_bracket_intertwining e y; rw [ρ, ρ, representation_intertwines_mul_vec, representation_intertwines_mul_vec, l.alt, mulVec_neg]
  · obtain ⟨y, rfl⟩ := lie_bracket_intertwining e y; rw [ρ, representation_intertwines_mul_vec, ρ, ρ, l.exists_integral_commutator_expansion, map_sub (exists_alg_equiv_of_fixed_values e), map_mul (exists_alg_equiv_of_fixed_values e), map_mul (exists_alg_equiv_of_fixed_values e)]
  · rw [l.nd x fun y => by rw [← z (B' *ᵥ y), ρ, ρ, ← map_mul (exists_alg_equiv_of_fixed_values e), weighted_conjugation_apply_1, trace_mul_cycle, e, one_mul], mulVec_zero]
end
theorem commute_of_chain_matrix {Λ : IntegralLieBracket n} (a : ∀ α : transform_compatible n ℚ, (∀ z, α * ad Λ ℚ z = ad Λ ℚ z * α) → g * α.map Rat.cast = α.map Rat.cast * g)
    (w : ω ∈ ChainMatrixConditions (L.matrix_to_derivation_polynomial Λ K)) : Commute ω g := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ K
  have m : ∀ (φ : K →ₗ[ℚ] ℚ) (q : ℚ) x, φ (q * x) = q * φ x := fun φ q x => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
  rw [show ω = ∑ i ∈ Finset.univ.biUnion fun p : Fin n × Fin n => (b.repr (ω p.1 p.2)).support, b i • (ω.map (b.coord i)).map Rat.cast from
    Matrix.ext fun s t => by
      rw [Matrix.sum_apply, ← b.linearCombination_repr (ω s t), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun p : Fin n × Fin n => (b.repr (ω p.1 p.2)).support) (Finset.mem_univ (s, t))) _ (by simp)]
      exact Finset.sum_congr rfl fun i _ => (Rat.smul_def _ _).trans (mul_comm _ _)]
  refine Commute.sum_left _ _ _ fun i _ => Commute.smul_left (a _ fun z => Matrix.ext fun s t => ?_).symm _
  have e : L.matrix_to_derivation_polynomial Λ K (fun i => (z i : K)) = (ad Λ ℚ z).map Rat.cast := Matrix.ext fun s t => by
    rw [← L.ad_eq_structure_matrix]; simp [ad, Matrix.sum_apply]
  have := congrArg (b.coord i) (exists_uniform_residue_bound (e ▸ chain_matrix_conditions_iff_descends.1 w fun i => (z i : K)) s t)
  simp only [Matrix.mul_apply, map_sum, map_apply, mul_comm (ω _ _), m] at this ⊢
  rw [this]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
end

variable {p : ℕ} [Fact p.Prime]
theorem universal_height_bound (ex : polynomial_differentiation_condition_1.torus_action_on_weight_vectors) (fx : nonvanishing_and_subspace_selection) {A : OrbitChartFamily n ℚ_[p]} {ε : transform_compatible n ℚ_[p]} {h : complex_coordinate_condition n ℚ_[p]} (l : NondegenerateAdjointRepresentation A) (t : LocalConjugateCompatibility (A h)) (exists_common_valuation_denominator : ε ∈ ChainMatrixConditions A)
    (idem : ε * ε = ε) (fix : ε *ᵥ h = h) (exists_bounded_conjugate_fields : ∀ ω ∈ ChainMatrixConditions A, ∀ y, ε *ᵥ y = y → y ≠ 0 → ω *ᵥ y = 0 → ω * ε = 0)
    (weighted_monomial_mem : ∀ b, ε *ᵥ b = b → A h *ᵥ b = 0 → b ∈ Submodule.span ℚ_[p] {v | ∃ ω ∈ ChainMatrixConditions A, ∃ s, IndependentResidueFamily A h s ∧ v = ω *ᵥ s})
    (G : Subgroup (transform_compatible n ℚ_[p])ˣ) (g1 : ∀ g ∈ G, SurjectiveParabolicLieEndomorphism A g.1 ∧ ∀ ω ∈ ChainMatrixConditions A, Commute ω g.1)
    (g2 : ∀ g : (transform_compatible n ℚ_[p])ˣ, g.1 ∈ ThetaOrbitSeparation A ε → g ∈ G) (lift_compatibility_of_intertwining : ∀ g ∈ G, recursive_degree_bound_1 1 ((1 - ε) * g.1)) :
    ∃ C : ℝ, ∀ Δ ≤ G, (∃ R, ∀ g ∈ Δ, recursive_degree_bound_1 R g.1) → ∃ x ∈ ThetaOrbitSeparation A ε, ∃ x', x * x' = 1 ∧ ∀ g ∈ Δ, recursive_degree_bound_1 C (x * g.1 * x') := by
  obtain ⟨B, B', e, k⟩ := l.exists_simultaneous_intertwining_basis h
  have e' := mul_eq_one_comm.1 e
  obtain ⟨A', ρ⟩ := exists_linear_relation_witness e A
  have ρ' := ρ.symm e'
  have differential_system_pairing : ∀ s, IndependentResidueFamily A h s → ∃ c, A' (B' *ᵥ s) = derivation_eq_on_transcendence_basis _ c := fun s q => (k s q).imp fun c f => by
    rw [ρ, weighted_conjugation_apply_1, mul_assoc, ← f, ← mul_assoc, e', one_mul]
  obtain ⟨d, hd⟩ := differential_system_pairing h ⟨t, fun _ => id⟩
  have σ : GermExpressionBound A' (exists_alg_equiv_of_fixed_values e ε) (B' *ᵥ h) d := by
    refine ⟨ρ.la l, hd, ρ.eval_two_relation_of_algebraic_coefficients exists_common_valuation_denominator, by rw [← map_mul, idem], by rw [representation_intertwines_mul_vec, fix], fun ω w y a b c => ?_, fun y a b => ?_, fun y a => ?_⟩ <;>
      obtain ⟨y, rfl⟩ := lie_bracket_intertwining e y
    · rw [← subspace_image_inverse (e := e') (e' := e) ω] at c ⊢
      rw [representation_intertwines_mul_vec] at a c
      rw [← map_mul, exists_bounded_conjugate_fields _ (ρ'.eval_two_relation_of_algebraic_coefficients w) y (inj e a) (fun z => b (by rw [z, mulVec_zero])) (exp_continuous_at_zero_and_local_left_inv e c), map_zero]
    · rw [ρ] at b
      rw [representation_intertwines_mul_vec] at a b
      refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span B'.mulVecLin (weighted_monomial_mem y (inj e a) (exp_continuous_at_zero_and_local_left_inv e b)))
      rintro _ ⟨_, ⟨ω, w, s, q, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨_, ρ.eval_two_relation_of_algebraic_coefficients w, _, ρ.integral_and_residue_independent q, (representation_intertwines_mul_vec ω s).symm⟩
    · exact differential_system_pairing y (by simpa only [adjoin_generator_comparison e] using ρ'.integral_and_residue_independent a)
  obtain ⟨c, b⟩ := matrix_family_iff_uniform_entry_bound.1 (entries_mem_product_coordinate_model.const (ι := Unit) B)
  obtain ⟨c', b'⟩ := matrix_family_iff_uniform_entry_bound.1 (entries_mem_product_coordinate_model.const (ι := Unit) B')
  obtain ⟨φ, p1⟩ : ∃ φ : (transform_compatible n ℚ_[p])ˣ →* (transform_compatible n ℚ_[p])ˣ, ∀ g, (φ g).1 = exists_alg_equiv_of_fixed_values e' g.1 := ⟨Units.map (exists_alg_equiv_of_fixed_values e').toMonoidHom, fun _ => rfl⟩
  obtain ⟨ψ, projection_eq_of_bracket_eq_zero⟩ : ∃ φ : (transform_compatible n ℚ_[p])ˣ →* (transform_compatible n ℚ_[p])ˣ, ∀ g, (φ g).1 = exists_alg_equiv_of_fixed_values e g.1 := ⟨Units.map (exists_alg_equiv_of_fixed_values e).toMonoidHom, fun _ => rfl⟩
  have p2 : ∀ g, g.1 = exists_alg_equiv_of_fixed_values e (φ g).1 := fun g => by rw [p1, subspace_image_inverse]
  have combine_algebra_blocks : ∀ x ∈ ThetaOrbitSeparation A' (exists_alg_equiv_of_fixed_values e ε), exists_alg_equiv_of_fixed_values e' x ∈ ThetaOrbitSeparation A ε := fun x q => by have := ρ'.exists_map_of_cone_preserving q; rwa [subspace_image_inverse] at this
  have eval_eq_zero_of_aeval_eq_zero_of_indep : ∀ {R g}, recursive_degree_bound_1 R g → recursive_degree_bound_1 (n * (n * (c' * R) * c)) (exists_alg_equiv_of_fixed_values e g) := fun q => degree_bound_mul_1 (degree_bound_mul_1 (b' ()) q) (b ())
  obtain ⟨C, hC⟩ := σ.exists_quartic_duplication_matrix ex fx (G.comap φ) (fun g q => by
      rw [p2 g]
      refine ⟨ρ.rational_matrix_bound_base (g1 _ q).1, fun ω w => ?_⟩
      rw [← subspace_image_inverse (e := e') (e' := e) ω]
      exact ((g1 _ q).2 _ (ρ'.eval_two_relation_of_algebraic_coefficients w)).map (exists_alg_equiv_of_fixed_values e))
    (fun g q => g2 (φ g) (by rw [p1]; exact combine_algebra_blocks _ q)) (matrix_family_iff_uniform_entry_bound.2 ⟨n * (n * (c' * 1) * c), fun g => by
      rw [p2 g.1, ← map_one (exists_alg_equiv_of_fixed_values e), ← map_sub, ← map_mul]
      exact eval_eq_zero_of_aeval_eq_zero_of_indep (lift_compatibility_of_intertwining _ g.2)⟩)
  refine ⟨n * (n * (c * C) * c'), fun Δ q ⟨R, r⟩ => ?_⟩
  obtain ⟨x, x1, x', deformed_anticommutator, cubic_parameter_bound⟩ := hC (Δ.comap φ) (Subgroup.comap_mono q) ⟨n * (n * (c' * R) * c), fun g a => by rw [p2 g]; exact eval_eq_zero_of_aeval_eq_zero_of_indep (r _ a)⟩
  refine ⟨exists_alg_equiv_of_fixed_values e' x, combine_algebra_blocks x x1, exists_alg_equiv_of_fixed_values e' x', by rw [← map_mul, deformed_anticommutator, map_one], fun g a => ?_⟩
  rw [← subspace_image_inverse (e := e) (e' := e') g.1, ← map_mul, ← map_mul, ← projection_eq_of_bracket_eq_zero]
  exact degree_bound_mul_1 (degree_bound_mul_1 (b ()) (cubic_parameter_bound (ψ g) (by
    rwa [Subgroup.mem_comap, show φ (ψ g) = g from Units.ext (by rw [p1, projection_eq_of_bracket_eq_zero, subspace_image_inverse])]))) (b' ())
theorem unit_bound_mul {a b : transform_compatible n ℚ_[p]} (s : recursive_degree_bound_1 1 a) (t : recursive_degree_bound_1 1 b) : recursive_degree_bound_1 1 (a * b) := matrix_mul_entry_mem (S := PadicInt.subring p) s t
theorem degree_bound_add {a b : transform_compatible n ℚ_[p]} (s : recursive_degree_bound_1 1 a) (t : recursive_degree_bound_1 1 b) : recursive_degree_bound_1 1 (a + b) := fun i j => (PadicInt.subring p).add_mem (s i j) (t i j)
theorem identity_degree_bound : recursive_degree_bound_1 1 (1 : transform_compatible n ℚ_[p]) := fun i j => by rw [one_apply]; split_ifs <;> simp
theorem eventually_sub_le_one_of_continuous_at {F : transform_compatible n ℚ_[p] → transform_compatible n ℚ_[p]} {x} (c : ContinuousAt F x) : ∀ᶠ g in 𝓝 x, recursive_degree_bound_1 1 (F g - F x) :=
  eventually_all.2 fun i => eventually_all.2 fun j => (Metric.tendsto_nhds.1 (((continuous_apply_apply i j).tendsto _).comp c) 1
    one_pos).mono fun _ q => ((dist_eq_norm _ _).symm.trans_lt q).le
theorem unit_ratio_of_valuative_differentials (weighted_monomial_mem : fib_100.tagged_matrix_inverse_separation_condition) {D : IsHypersurfacePresentation} (s : W.valuative_differential_condition D) : E.UnitRatioConditions D := fun a z => by
  obtain ⟨⟨U, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩, -⟩ := weighted_monomial_mem D
  obtain ⟨t, y, -⟩ := curve_point_vanishing_of_fiber_hypotheses _ (mem_connectedComponentIn D.mem)
  rcases s.2 U fun x v q => by
    obtain ⟨u, p, w, r, rfl⟩ := Submodule.mem_sup.1 (show x ∈ U ⊔ D.exists_common_valuation_denominator U by rw [c1.sup_eq_top]; trivial)
    rw [L.ad_add_3, add_mulVec, L.ad_mul_vec_eq_neg_swap w, L.mem_matrix_centralizer_iff.1 r v q, neg_zero, add_zero]
    exact t.1.2.1 u p v q with rfl | rfl
  · exact (s.1 ((L.mul_vec_mem_of_generators (W := ⊥)).2 (fun x q => by rw [(Submodule.mem_bot ℚ).1 q]; exact funext fun _ => Rat.cast_zero) y)).elim
  · exact (Submodule.eq_bot_iff _).1 (eq_bot_of_top_isCompl c1) a ((c2 a).2 z)

theorem ad_single_1 {Λ : IntegralLieBracket n} {R : Type} [CommRing R] (i) : ad Λ R (Pi.single i 1) = (Λ.c i).map (Int.cast : ℤ → R) := by simp [ad, Pi.single_apply]
theorem minpoly_condition_of_field_condition (ex : polynomial_differentiation_condition_1.torus_action_on_weight_vectors) (fx : nonvanishing_and_subspace_selection) (analytic_polynomial_of_matrix_bounds : E.graded_fraction_analytic_polynomial_bound) (weighted_monomial_mem : fib_100.tagged_matrix_inverse_separation_condition) : prime_minpoly_condition := by
  intro D p _ M ε cont_diff_at_smul_fderiv_apply lie_word_functional_list cp _ ⟨⟨idem, exists_common_valuation_denominator, exi_136⟩, be⟩ _ ⟨h, fix, t, sp⟩
  have l : NondegenerateAdjointRepresentation (L.matrix_to_derivation_polynomial D.L ℚ_[p]) := ⟨L.ad_mul_vec_eq_neg_swap, L.ad_mul_vec_eq_commutator, fun y z => faithful_killing_representation (L.killing_det_ne_zero D.mem) fun x => (L.dot_killing_mul_vec_eq_trace_2 x y).trans (z x)⟩
  have ce : ε ∈ ChainMatrixConditions (L.matrix_to_derivation_polynomial D.L ℚ_[p]) := chain_matrix_conditions_iff_descends.2 fun x => (exists_common_valuation_denominator x).symm
  have c1 := sub_mem (one_mem _) ce
  have spe_100 : (1 - ε) * (1 - ε) = 1 - ε := by rw [mul_sub, mul_one, sub_mul, idem, one_mul, sub_self, sub_zero]
  have exi_122 : recursive_degree_bound_1 1 (1 - ε) := fun i j => (PadicInt.subring p).sub_mem (identity_degree_bound i j) (be i j)
  have bounded_rename_monomial_mul_var : ∀ {a b : transform_compatible D.n ℚ_[p]}, Commute (1 - ε) a → recursive_degree_bound_1 1 ((1 - ε) * a) → recursive_degree_bound_1 1 ((1 - ε) * b) → recursive_degree_bound_1 1 ((1 - ε) * (a * b)) := fun c s t => by
    have := unit_bound_mul s t
    rwa [mul_assoc, ← mul_assoc _ (1 - ε), ← c.eq, ← mul_assoc, ← mul_assoc, spe_100, mul_assoc] at this
  have m768693 : ∀ {x x' : transform_compatible D.n ℚ_[p]}, (1 - ε) * x = 1 - ε → x * x' = 1 → (1 - ε) * x' = 1 - ε := fun a b => by
    conv_lhs => rw [← a, mul_assoc, b, mul_one]
  let G : Subgroup (transform_compatible D.n ℚ_[p])ˣ :=
    { carrier := {g | (SurjectiveParabolicLieEndomorphism (L.matrix_to_derivation_polynomial D.L ℚ_[p]) g.1 ∧ ∀ ω ∈ ChainMatrixConditions (L.matrix_to_derivation_polynomial D.L ℚ_[p]), Commute ω g.1) ∧ recursive_degree_bound_1 1 ((1 - ε) * g.1) ∧ recursive_degree_bound_1 1 ((1 - ε) * g⁻¹.1)}
      one_mem' := ⟨⟨l.exists_bounded_conjugate_cocharacter (one_mem _), fun ω _ => .one_right ω⟩, unit_bound_mul exi_122 identity_degree_bound, unit_bound_mul exi_122 identity_degree_bound⟩
      mul_mem' := fun a b => ⟨⟨a.1.1.mul b.1.1, fun ω w => (a.1.2 ω w).mul_right (b.1.2 ω w)⟩, bounded_rename_monomial_mul_var (a.1.2 _ c1) a.2.1 b.2.1,
        bounded_rename_monomial_mul_var (b.1.2 _ c1).units_inv_right b.2.2 a.2.2⟩
      inv_mem' := fun {g} a => ⟨⟨a.1.1.exi_104 g.mul_inv, fun ω w => (a.1.2 ω w).units_inv_right⟩, a.2.2, a.2.1⟩ }
  obtain ⟨C, hC⟩ := universal_height_bound ex fx l t ce idem fix (fun ω w y a b c => Matrix.ext_of_mulVec_single fun j => by
      rw [← mulVec_mulVec, zero_mulVec]
      refine (exi_136.2 (y := LinearMap.ker ω.mulVecLin ⊓ LinearMap.range ε.mulVecLin) ⟨fun z => b ((Submodule.eq_bot_iff _).1 z y ⟨c, y, a⟩),
        eq_top_iff.2 (le_iInf₂ ?_)⟩ inf_le_right ⟨_, rfl⟩).1
      rintro _ ⟨q, v, rfl⟩ x -
      refine ⟨?_, ad D.L _ v *ᵥ x, (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x) (l.ad_rat_cast ce v).symm)⟩
      show ω *ᵥ L.matrix_to_derivation_polynomial D.L ℚ_[p] (ε *ᵥ v) *ᵥ x = 0
      rw [mulVec_mulVec, ← l.ad_rat_cast w, show ω *ᵥ ε *ᵥ v = 0 from q, map_zero, zero_mulVec])
    (fun b x y => Submodule.span_mono (by
      rintro _ ⟨ω, w, s, s1, -, s2, rfl⟩
      refine ⟨_, chain_matrix_conditions_iff_descends.2 fun x => ?_, s, ⟨s1, s2⟩, rfl⟩
      rw [map_eq_sum_single, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, show L.matrix_to_derivation_polynomial D.L ℚ_[p] (Pi.single i 1) = E.comm_ring_condition.intermediate_field_of_polynomial_hypotheses _ (ad D.L ℚ (Pi.single i 1)) by
        rw [← L.ad_eq_structure_matrix, ad_single_1, ad_single_1]; ext; simp]
      exact congrArg _ ((map_mul (E.comm_ring_condition.intermediate_field_of_polynomial_hypotheses _) _ ω).symm.trans ((congrArg _ (w _).symm).trans (map_mul (E.comm_ring_condition.intermediate_field_of_polynomial_hypotheses _) ω _)))) (sp b x y))
    G (fun _ a => a.1) (fun g a => ⟨⟨l.exists_bounded_conjugate_cocharacter a.1, fun ω => chain_matrix_commutes_with_filtered_element a.1⟩, a.2.symm ▸ exi_122, (m768693 a.2 g.mul_inv).symm ▸ exi_122⟩) fun _ a => a.2.1
  refine ⟨D.n * (D.n * (1 * C) * 1), fun 𝒞 R a => ?_⟩
  obtain ⟨x, x1, x', deformed_anticommutator, cubic_parameter_bound⟩ := hC 𝒞 (fun g q => ⟨⟨(a g q).1.2, fun ω => commute_of_chain_matrix (a g q).2.1⟩, (a g q).2.2, (a _ (inv_mem q)).2.2⟩) R
  have cl : x ∈ (E.comm_ring_condition.bounded_doubled_coordinates p D M).topologicalClosure := generated_exponential_group_induction (P := (· ∈ (E.comm_ring_condition.bounded_doubled_coordinates p D M).topologicalClosure)) (one_mem _)
    (fun z k => (Metric.mem_closure_iff (α := Fin D.n → Fin D.n → ℚ_[p])).2 fun η q => by
      obtain ⟨α, s, r⟩ := analytic_polynomial_of_matrix_bounds D p M z (unit_ratio_of_valuative_differentials weighted_monomial_mem cont_diff_at_smul_fderiv_apply) (by omega) cp k η q
      exact ⟨_, ⟨α, s, rfl⟩, (dist_pi_lt_iff q).2 fun i => (dist_pi_lt_iff q).2 fun j => (dist_eq_norm' _ _).trans_lt (r i j)⟩)
    (fun _ _ => mul_mem) x1.1
  have ci : ContinuousAt Inv.inv x := continuousAt_matrix_inv x (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (isUnit_det_of_right_inverse deformed_anticommutator).ne_zero)
  obtain ⟨_, ⟨β, s, rfl⟩, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ := ((mem_closure_iff_frequently.1 cl).and_eventually ((eventually_sub_le_one_of_continuous_at continuousAt_id).and ((eventually_sub_le_one_of_continuous_at ci).and
    ((eventually_sub_le_one_of_continuous_at (F := (· * x')) (continuousAt_id.mul continuousAt_const)).and (eventually_sub_le_one_of_continuous_at (F := fun g => x * g⁻¹) (continuousAt_const.mul ci)))))).exists
  obtain ⟨-, β', -, i, -⟩ := (E.comm_ring_condition.exists_generated_affine_relation (Fact.out : p.Prime).pos).1 s
  have iq : (E.comm_ring_condition.intermediate_field_of_polynomial_hypotheses ℚ_[p] β)⁻¹ = complex_linear_map_of_rational β⁻¹ := by
    rw [inv_eq_right_inv i]; exact inv_eq_right_inv ((map_mul (E.comm_ring_condition.intermediate_field_of_polynomial_hypotheses _) β β').symm.trans (by rw [i, map_one]))
  simp only [iq, inv_eq_right_inv deformed_anticommutator, deformed_anticommutator, id] at r1 r2 add_le_mul_add_div mul_pow_add_sq_le
  have valuation_eq_of_uniformization : ∀ {a b : transform_compatible D.n ℚ_[p]}, (1 - ε) * b = 1 - ε → recursive_degree_bound_1 1 (a - b) → recursive_degree_bound_1 1 (ε + (1 - ε) * a) := fun q r => by
    convert degree_bound_add identity_degree_bound (unit_bound_mul exi_122 r) using 1; rw [mul_sub, q]; abel
  refine ⟨β, ⟨s, valuation_eq_of_uniformization x1.2 r1, valuation_eq_of_uniformization (m768693 x1.2 deformed_anticommutator) r2⟩, fun g q => ?_⟩
  convert degree_bound_mul_1 (degree_bound_mul_1 (degree_bound_add add_le_mul_add_div identity_degree_bound) (cubic_parameter_bound g q)) (degree_bound_add mul_pow_add_sq_le identity_degree_bound) using 1
  have delta_le_initial_mul_pow_two : ∀ a, x' * (x * a) = a := fun a => by rw [← mul_assoc, mul_eq_one_comm.1 deformed_anticommutator, one_mul]
  simp only [sub_add_cancel, mul_assoc, delta_le_initial_mul_pow_two]
  rfl

end finite_scale_index.indexed_polynomial_row.BoundedLieFiltration
