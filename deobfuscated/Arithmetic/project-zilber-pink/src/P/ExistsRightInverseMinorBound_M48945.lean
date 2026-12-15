import P.DyadicQuadraticValuationBound_M38380

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace finite_scale_index.joint_observable_filtration
open Matrix Polynomial Module

variable {ι k K F : Type} [Fintype ι] [DecidableEq ι] [Field k] [Field K] [Field F] [Algebra F K] {c : ι → Matrix ι ι ℤ}
  {U : Submodule F (ι → F)}
theorem weighted_subobject_derivation_eq {ω : Matrix ι ι F} (a : ∀ x, ω * complex_structure_intertwine_1 c F x = complex_structure_intertwine_1 c F x * ω) (x) :
    ω.map (algebraMap F K) * complex_structure_intertwine_1 c K x = complex_structure_intertwine_1 c K x * ω.map (algebraMap F K) :=
  ex_le_exp_mul (K := F) (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft K (ω.map _) ∘ₗ vector_matrix_linear_map c K) (LinearMap.mulRight K (ω.map _) ∘ₗ vector_matrix_linear_map c K))
    (fun x _ => show _ * complex_structure_intertwine_1 c K _ = complex_structure_intertwine_1 c K _ * _ by
      simpa only [Matrix.map_mul, map_matrix_ad] using congrArg (Matrix.map · (algebraMap F K)) (a x)) (mem_extension_iff_linear_tests.2 fun _ => trivial)
theorem complex_structure_centralizer (h : ⊤ ≤ matrix_orbit_span {ω | ∀ x, ω * complex_structure_intertwine_1 c F x = complex_structure_intertwine_1 c F x * ω} U) : ⊤ ≤ matrix_orbit_span {ω | ∀ x, ω * complex_structure_intertwine_1 c K x = complex_structure_intertwine_1 c K x * ω} (ex K U) := by
  refine fun v _ => ex_le_exp_mul (K := F) (U := ⊤) (fun x a => ?_) (mem_extension_iff_linear_tests.2 fun _ => trivial)
  exact matrix_action_span_le (W := ((matrix_orbit_span {ω | ∀ x, ω * complex_structure_intertwine_1 c K x = complex_structure_intertwine_1 c K x * ω} (ex K U)).restrictScalars F).comap ((Algebra.linearMap F K).compLeft ι))
    (fun ω a x b => Submodule.subset_span ⟨_, weighted_subobject_derivation_eq a, _, mem_ex_of_exp_bound b, map_mul_vec _ ω x⟩) (h a)
theorem exists_independent_derivation_approximation {A : Matrix ι ι K} (h : ∀ x ∈ U, A *ᵥ (algebraMap F K ∘ x) ∈ ex K U) : ∀ x ∈ ex K U, A *ᵥ x ∈ ex K U :=
  ex_le_exp_mul (W := (ex K U).comap A.mulVecLin) h
theorem LieStructureConstants.exi_138 (h : LieStructureConstants c) [CharZero k] [CharZero K] [Algebra K k] [IsAlgClosed k] [IsGalois K k]
    (sp : ⊤ ≤ matrix_orbit_span {ω | ∀ x, ω * complex_structure_intertwine_1 c F x = complex_structure_intertwine_1 c F x * ω} U) (sub : ∀ x ∈ U, ∀ y ∈ U, complex_structure_intertwine_1 c F x *ᵥ y ∈ U) {ω : Matrix ι ι F}
    (cm : ∀ x, ω * complex_structure_intertwine_1 c F x = complex_structure_intertwine_1 c F x * ω) {m : F[X]} (m1 : m.Separable) (dot_product_singleton_words : aeval ω m = 0)
    (weighted_monomial_mem : ∀ (μ : k) (v : ι → k), v ≠ 0 → (ω.map (algebraMap F K)).map (algebraMap K k) *ᵥ v = μ • v → ∀ f : K[X], f.Monic →
      f.natDegree ≤ finrank F U → ∀ α, aeval α f = 0 → ∃ p : K[X], aeval μ p = α)
    (a : ι → K) (s : (minpoly K (complex_structure_intertwine_1 c K a)).Separable) (st : ∀ x ∈ U, complex_structure_intertwine_1 c K a *ᵥ (algebraMap F K ∘ x) ∈ ex K U) :
    ∃ y y', (∃ s : Finset ℤ, aeval (complex_structure_intertwine_1 c K y) (∏ i ∈ s, (X - C i : ℤ[X])) = 0) ∧
      (∃ s : Finset ℤ, aeval (complex_structure_intertwine_1 c K y') (∏ i ∈ s, (X - C i : ℤ[X])) = 0) ∧ complex_structure_intertwine_1 c K y *ᵥ a = 0 ∧
      (∀ b b', complex_structure_intertwine_1 c K y *ᵥ b = 0 → complex_structure_intertwine_1 c K y *ᵥ b' = 0 → complex_structure_intertwine_1 c K b *ᵥ b' = 0) ∧ ∀ b, complex_structure_intertwine_1 c K a *ᵥ b = 0 ↔ complex_structure_intertwine_1 c K y' *ᵥ b = 0 := by
  have q := fun a (st : ∀ x ∈ ex K U, complex_structure_intertwine_1 c K a *ᵥ x ∈ ex K U) (s : InvariantLieSubalgebra ((complex_structure_intertwine_1 c K a).map (algebraMap K k))) =>
    (exists_bounded_integral_polynomial (complex_structure_centralizer sp) (fun _ c => c a) st).elim fun f hf => h.commuting_matrix_polynomial_relation (weighted_subobject_derivation_eq cm)
      (invariant_lie_subalgebra_of_derivation ((m1.map (f := algebraMap F K)).map (f := algebraMap K k)) (by
        rw [← aeval_matrix_map, ← aeval_matrix_map, dot_product_singleton_words, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)])) s hf.2.2
      fun μ α v v0 e => weighted_monomial_mem μ v v0 e f hf.1 (hf.2.1.trans_le (finrank_scalar_extension_le U)) α
  obtain ⟨x, x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two⟩ := h.stable_subspace_of_commuting_span (k := k) (complex_structure_centralizer sp) (fun _ => id) (fun x p => exists_independent_derivation_approximation fun y r => by
    rw [h.alt]
    exact neg_mem (exists_independent_derivation_approximation (fun x p => by rw [← map_matrix_ad, ← map_mul_vec]; exact mem_ex_of_exp_bound (sub y r x p)) x p)) (invariant_of_separable_minpoly_map (RingHom.id _) s) (exists_independent_derivation_approximation st)
  obtain ⟨y, h1, h2⟩ := q x x1 cubic_parameter_bound
  obtain ⟨y', h3, h4⟩ := q a (exists_independent_derivation_approximation st) (invariant_of_separable_minpoly_map _ s)
  exact ⟨y, y', h1, h3, (h2 a).1 deformed_anticommutator, fun b b' c c' => delta_le_initial_mul_pow_two b b' ((h2 b).2 c) ((h2 b').2 c'), h4⟩

end finite_scale_index.joint_observable_filtration
