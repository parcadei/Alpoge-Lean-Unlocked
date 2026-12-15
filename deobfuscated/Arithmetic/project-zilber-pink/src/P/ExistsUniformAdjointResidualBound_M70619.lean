import P.WedgeDerivativePullbackSmul_M76441

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.fib_100
open Matrix Module finite_scale_index.L
variable {n m : ℕ} {U U' V : RootCorootAxioms n}

def variable_degree_and_coeff_le (U : RootCorootAxioms n) : Submodule period_map_absolute_value_bound (complex_coordinate_condition n period_map_absolute_value_bound) where
  carrier := {y | ∀ φ : period_map_absolute_value_bound →ₗ[ℚ] ℚ, φ ∘ y ∈ U}
  zero_mem' φ := (congrArg (· ∈ U) (funext fun _ => φ.map_zero)).mpr U.zero_mem
  add_mem' a b φ := (congrArg (· ∈ U) (funext fun _ => φ.map_add _ _)).mpr (U.add_mem (a φ) (b φ))
  smul_mem' c _ h φ := h (φ ∘ₗ LinearMap.mulLeft ℚ c)
theorem definable_exists_bounded_degree : ∃ φ : period_map_absolute_value_bound →ₗ[ℚ] ℚ, ∀ q, φ (algebraMap ℚ period_map_absolute_value_bound q) = q :=
  ((Algebra.linearMap ℚ period_map_absolute_value_bound).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ period_map_absolute_value_bound).injective)).imp
    fun _ h q => LinearMap.congr_fun h q
theorem linear_map_comp_scalar_extension (φ : period_map_absolute_value_bound →ₗ[ℚ] ℚ) (x : complex_coordinate_condition n ℚ) : φ ∘ skew_adjoint_of_hermitian_contraction x = φ 1 • x := funext fun i => by
  show φ (algebraMap ℚ period_map_absolute_value_bound (x i)) = φ 1 * x i
  rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm]
theorem map_mul_vec_eq_mul_vec_map (φ : period_map_absolute_value_bound →ₗ[ℚ] ℚ) (α : InvolutionPreservingRepresentation m n ℚ) (y : complex_coordinate_condition n period_map_absolute_value_bound) : φ ∘ (map_mod_principal α *ᵥ y) = α *ᵥ (φ ∘ y) := funext fun i => by
  show φ (∑ j, algebraMap ℚ period_map_absolute_value_bound (α i j) * y j) = ∑ j, α i j * φ (y j)
  simp only [map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul]
theorem coefficient_property_of_finite_expansion {y z : complex_coordinate_condition n period_map_absolute_value_bound} (h : ∀ φ : period_map_absolute_value_bound →ₗ[ℚ] ℚ, φ ∘ y = φ ∘ z) : y = z := funext fun i =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by rw [map_sub, sub_eq_zero]; exact congrFun (h φ) i)
theorem mem_scalar_extension_iff {x : complex_coordinate_condition n ℚ} : skew_adjoint_of_hermitian_contraction x ∈ variable_degree_and_coeff_le U ↔ x ∈ U :=
  ⟨fun h => let ⟨φ, e⟩ := definable_exists_bounded_degree; (congrArg (· ∈ U) (funext fun i => e (x i))).mp (h φ), fun h φ => linear_map_comp_scalar_extension φ x ▸ U.smul_mem _ h⟩
theorem variable_degree_bound_mono (h : U ≤ V) : variable_degree_and_coeff_le U ≤ variable_degree_and_coeff_le V := fun _ a φ => h (a φ)
theorem mem_top_degree_bound (y : complex_coordinate_condition n period_map_absolute_value_bound) : y ∈ variable_degree_and_coeff_le ⊤ := fun _ => trivial
theorem eq_zero_of_mem_bottom {y : complex_coordinate_condition n period_map_absolute_value_bound} (h : y ∈ variable_degree_and_coeff_le ⊥) : y = 0 := coefficient_property_of_finite_expansion fun φ => (h φ).trans (funext fun _ => φ.map_zero.symm)
theorem mem_extension_inf {y : complex_coordinate_condition n period_map_absolute_value_bound} (a : y ∈ variable_degree_and_coeff_le U) (b : y ∈ variable_degree_and_coeff_le V) : y ∈ variable_degree_and_coeff_le (U ⊓ V) := fun φ => ⟨a φ, b φ⟩
theorem mul_vec_mem_degree_bound {α : InvolutionPreservingRepresentation m n ℚ} {W : RootCorootAxioms m} (h : ∀ x ∈ U, α *ᵥ x ∈ W) {y : complex_coordinate_condition n period_map_absolute_value_bound} (a : y ∈ variable_degree_and_coeff_le U) : map_mod_principal α *ᵥ y ∈ variable_degree_and_coeff_le W :=
  fun φ => map_mul_vec_eq_mul_vec_map φ α y ▸ h _ (a φ)
theorem mul_vec_comp_eq_zero {α : InvolutionPreservingRepresentation m n ℚ} {y : complex_coordinate_condition n period_map_absolute_value_bound} (h : map_mod_principal α *ᵥ y = 0) (φ : period_map_absolute_value_bound →ₗ[ℚ] ℚ) : α *ᵥ (φ ∘ y) = 0 := by
  rw [← map_mul_vec_eq_mul_vec_map, h]; exact funext fun _ => φ.map_zero
theorem proj (U : RootCorootAxioms n) : ∃ P : transform_compatible n ℚ, (∀ x, P *ᵥ x ∈ U) ∧ ∀ x ∈ U, P *ᵥ x = x := by
  obtain ⟨f, h⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨LinearMap.toMatrix' (U.subtype ∘ₗ f), fun x => ?_, fun x a => ?_⟩ <;> rw [← toLin'_apply, toLin'_toMatrix']
  exacts [(f x).2, congrArg Subtype.val (LinearMap.congr_fun h ⟨x, a⟩)]
theorem scalar_extension_span_le {W : Submodule period_map_absolute_value_bound (complex_coordinate_condition n period_map_absolute_value_bound)} (h : ∀ x ∈ U, skew_adjoint_of_hermitian_contraction x ∈ W) : variable_degree_and_coeff_le U ≤ W := fun y a => by
  obtain ⟨P, p, q⟩ := proj U
  have e : map_mod_principal P *ᵥ y = y := coefficient_property_of_finite_expansion fun φ => (map_mul_vec_eq_mul_vec_map φ P y).trans (q _ (a φ))
  rw [← e, pi_eq_sum_univ' y, mulVec_sum]
  refine sum_mem fun j _ => ?_
  rw [mulVec_smul, ← retract_single, skew_adjoint_equivariant]
  exact W.smul_mem _ (h _ (p _))
theorem nat_smul_mem_iff_of_pos {M : Type} [AddCommGroup M] [Module ℚ M] {W : Submodule ℚ M} {d : ℕ} (p : 0 < d) {x : M} :
    (d : ℚ) • x ∈ W ↔ x ∈ W := W.smul_mem_iff (Nat.cast_ne_zero.2 p.ne')
theorem abs_le_one_of_is_integral {W : RootCorootAxioms n} (h : ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ W) : U ≤ W := fun x a => by
  obtain ⟨d, A, _, p, e, -⟩ := exists_common_denominator_pair x x
  exact (nat_smul_mem_iff_of_pos p).1 (e ▸ h A (e ▸ U.smul_mem _ a))
theorem mat_101 {g : InvolutionPreservingRepresentation m n period_map_absolute_value_bound} {W : Submodule period_map_absolute_value_bound (complex_coordinate_condition m period_map_absolute_value_bound)} (h : ∀ x ∈ U, g *ᵥ skew_adjoint_of_hermitian_contraction x ∈ W) : ∀ y ∈ variable_degree_and_coeff_le U, g *ᵥ y ∈ W :=
  scalar_extension_span_le (W := W.comap g.mulVecLin) h
theorem mul_le' {g : InvolutionPreservingRepresentation m n period_map_absolute_value_bound} {W : Submodule period_map_absolute_value_bound (complex_coordinate_condition m period_map_absolute_value_bound)} (h : ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → g *ᵥ skew_adjoint_of_hermitian_contraction (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) ∈ W) :
    ∀ y ∈ variable_degree_and_coeff_le U, g *ᵥ y ∈ W := mat_101 (abs_le_one_of_is_integral (W := ((W.comap g.mulVecLin).restrictScalars ℚ).comap skew_adjoint_of_hermitian_contraction) h)
theorem exists_left_kernel_generators (U : RootCorootAxioms n) : ∃ (d : ℕ) (Q : transform_compatible n ℤ), 0 < d ∧ (∀ x ∈ U, pairing_condition_of_abs_det_le Q *ᵥ x = 0) ∧ ∀ x, (d : ℚ) • x - pairing_condition_of_abs_det_le Q *ᵥ x ∈ U := by
  obtain ⟨P, p, q⟩ := proj U
  obtain ⟨d, Q, _, a, e, -⟩ := exists_common_positive_denominator (1 - P) 1
  refine ⟨d, Q, a, fun x b => ?_, fun x => ?_⟩ <;> rw [e, smul_mulVec, sub_mulVec, one_mulVec]
  · rw [q x b, sub_self, smul_zero]
  · rw [← smul_sub, sub_sub_cancel]; exact U.smul_mem _ (p x)
theorem log_derivative_mem_of_eventually_mem {b : ℕ → complex_coordinate_condition n ℤ} (h : ∀ N, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (b N) ∈ U) : wed_100 b ∈ variable_degree_and_coeff_le U := fun φ => by
  obtain ⟨d, Q, p, q, r⟩ := exists_left_kernel_generators U
  have e : (fun N => Q *ᵥ b N) = fun _ => 0 := funext fun N => integer_matrix_map_injective (by rw [int_mul_vec_cast_rat, q _ (h N), aeval_complex_zero_iff])
  have := r (φ ∘ wed_100 b)
  rwa [mul_vec_comp_eq_zero (by rw [← parabolic_lie_automorphism_transform, ← matrix_limit_mul_vec, e, constant_sequence_embedding, aeval_complex_zero_iff, map_zero]), sub_zero, nat_smul_mem_iff_of_pos p] at this

variable {u u' : ℕ → transform_compatible n ℤ} {v : ℕ → transform_compatible m ℤ}
theorem prefix_permutation_iff (c : representation_sequence_condition u) : FinitePrefixPermutation u U U' ↔ ∀ y ∈ variable_degree_and_coeff_le U, rational_matrix_bound_base u *ᵥ y ∈ variable_degree_and_coeff_le U' := by
  refine ⟨fun h => mul_le' fun a b => ?_, fun h N p a b => ?_⟩
  · have : ∀ N : ℕ, ∃ z, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z ∈ U' ∧ (0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - z) i) := fun N => by
      by_cases p : 0 < N
      exacts [(h N p a b).imp fun _ e => ⟨e.1, fun _ => e.2⟩, ⟨0, by rw [aeval_complex_zero_iff]; exact U'.zero_mem, fun e => absurd e p⟩]
    choose z e e' using this
    rw [← constant_sequence_embedding, ← matrix_limit_mul_vec, limit_eq_of_coordinate_congruence e']
    exact log_derivative_mem_of_eventually_mem e
  · obtain ⟨d, Q, p', q, r⟩ := exists_left_kernel_generators U'
    have t := Nat.mul_pos p' p
    have := (adjoint_residue_eq_zero ((representation_sequence_condition.const Q).mul c) (a := a)).2 (by
      rw [surjective_intertwiner_comp_automorphism, parabolic_lie_automorphism_transform, ← mulVec_mulVec]; exact eq_zero_of_mem_bottom (mul_vec_mem_degree_bound q (h _ (mem_scalar_extension_iff.2 b)))) _ t
    choose z e using this
    refine ⟨u (d * N) *ᵥ a - (N : ℤ) • z, (nat_smul_mem_iff_of_pos p').1 ((congrArg (· ∈ U') (funext fun i => ?_)).mp (r (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (u (d * N) *ᵥ a)))),
      fun i => ?_⟩
    · rw [← int_mul_vec_cast_rat, mulVec_mulVec]
      simp only [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.sub_apply, Pi.smul_apply, e, smul_eq_mul]
      push_cast; ring
    · rw [← sub_add]
      exact dvd_add (dvd_mul_vec_sub_1 (c N _ t (Dvd.intro_left _ rfl)) a i) (Dvd.intro _ rfl)
theorem finite_prefix_permutation_of_congruence (c : representation_sequence_condition u) (h : ∀ x ∈ U, rational_matrix_bound_base u *ᵥ skew_adjoint_of_hermitian_contraction x ∈ variable_degree_and_coeff_le U') : FinitePrefixPermutation u U U' := (prefix_permutation_iff c).2 (mat_101 h)
theorem mul_vec_skew_adjoint_eq (c : representation_sequence_condition u) {a a' : complex_coordinate_condition n ℚ} : ProjectiveBoxChart u a a' ↔ rational_matrix_bound_base u *ᵥ skew_adjoint_of_hermitian_contraction a = skew_adjoint_of_hermitian_contraction a' :=
  ⟨fun ⟨d, A, A', p, e, e', h⟩ => by rwa [residue_transform_compatibility c, e, e', map_smul, map_smul, mulVec_smul, analytic_growth_of_local_bounds p] at h, fun h => by
    obtain ⟨d, A, A', p, e, e'⟩ := exists_common_denominator_pair a a'
    exact ⟨d, A, A', p, e, e', by rwa [residue_transform_compatibility c, e, e', map_smul, map_smul, mulVec_smul, analytic_growth_of_local_bounds p]⟩⟩
theorem lattice_congruence_iff_reduction_eq (c : representation_sequence_condition u) (c' : representation_sequence_condition v) {A B : InvolutionPreservingRepresentation m n ℤ} :
    (∀ N, 0 < N → ConjugatePeriodLattice N (v N * A) (B * u N)) ↔ rational_matrix_bound_base v * map_mod_principal (pairing_condition_of_abs_det_le A) = map_mod_principal (pairing_condition_of_abs_det_le B) * rational_matrix_bound_base u :=
  (conjugate_period_lattice_iff_local (c'.mul (.const A)) ((representation_sequence_condition.const B).mul c)).trans (by rw [surjective_intertwiner_comp_automorphism, surjective_intertwiner_comp_automorphism, parabolic_lie_automorphism_transform, parabolic_lie_automorphism_transform])
theorem scaled_compatibility_iff_intertwines (c : representation_sequence_condition u) (c' : representation_sequence_condition v) {α β : InvolutionPreservingRepresentation m n ℚ} : ScaledFiltrationCompatibility u v α β ↔ rational_matrix_bound_base v * map_mod_principal α = map_mod_principal β * rational_matrix_bound_base u :=
  ⟨fun ⟨d, A, B, p, e, e', h⟩ => by
    rwa [lattice_congruence_iff_reduction_eq c c', pairing_condition_of_abs_det_le, pairing_condition_of_abs_det_le, e, e', map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, analytic_growth_of_local_bounds p] at h, fun h => by
    obtain ⟨d, A, B, p, e, e'⟩ := exists_common_positive_denominator α β
    exact ⟨d, A, B, p, e, e', by rwa [lattice_congruence_iff_reduction_eq c c', e, e', map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, analytic_growth_of_local_bounds p]⟩⟩
theorem reduction_intertwines_mul_vec (c : representation_sequence_condition u) (c' : representation_sequence_condition v) {α β : InvolutionPreservingRepresentation m n ℚ} :
    root_coroot_transform_condition u v U α β ↔ ∀ y ∈ variable_degree_and_coeff_le U, rational_matrix_bound_base v *ᵥ map_mod_principal α *ᵥ y = map_mod_principal β *ᵥ rational_matrix_bound_base u *ᵥ y := by
  have k : ∀ (d : ℕ) (A B : InvolutionPreservingRepresentation m n ℤ), 0 < d → pairing_condition_of_abs_det_le A = (d : ℚ) • α → pairing_condition_of_abs_det_le B = (d : ℚ) • β → ∀ y,
      rational_matrix_bound_base (fun N => v N * A - B * u N) *ᵥ y = 0 ↔ rational_matrix_bound_base v *ᵥ map_mod_principal α *ᵥ y = map_mod_principal β *ᵥ rational_matrix_bound_base u *ᵥ y := fun d A B p e e' y => by
    rw [matrix_bound_map_sub, surjective_intertwiner_comp_automorphism, surjective_intertwiner_comp_automorphism, parabolic_lie_automorphism_transform, parabolic_lie_automorphism_transform, e, e', map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, sub_mulVec,
      sub_eq_zero, smul_mulVec, smul_mulVec, analytic_growth_of_local_bounds p, mulVec_mulVec, mulVec_mulVec]
  have w := fun A B : InvolutionPreservingRepresentation m n ℤ => (c'.mul (.const A)).fg_adjoin_and_is_transcendence_basis ((representation_sequence_condition.const B).mul c)
  refine ⟨fun ⟨d, A, B, p, e, e', h⟩ y a => (k d A B p e e' y).1
    (mul_le' (W := ⊥) (fun z b => (adjoint_residue_eq_zero (w A B)).1 fun N q => h N q z b) y a), fun h => ?_⟩
  obtain ⟨d, A, B, p, e, e'⟩ := exists_common_positive_denominator α β
  exact ⟨d, A, B, p, e, e', fun N q z b => (adjoint_residue_eq_zero (w A B)).2 ((k d A B p e e' _).2 (h _ (mem_scalar_extension_iff.2 b))) N q⟩

theorem mem_of_mul_vec_mem {w w' : transform_compatible n period_map_absolute_value_bound} (e : w * w' = 1) {W : Submodule period_map_absolute_value_bound (complex_coordinate_condition n period_map_absolute_value_bound)} (h : ∀ y ∈ W, w *ᵥ y ∈ W) {y : complex_coordinate_condition n period_map_absolute_value_bound}
    (a : w *ᵥ y ∈ W) : y ∈ W := by
  have := OrzechProperty.injective_of_surjective_endomorphism (W.mapQ W w.mulVecLin h) fun z => by
    obtain ⟨z, rfl⟩ := W.mkQ_surjective z
    exact ⟨W.mkQ (w' *ᵥ z), congrArg W.mkQ (show w *ᵥ w' *ᵥ z = z by rw [mulVec_mulVec, e, one_mulVec])⟩
  exact (Submodule.Quotient.mk_eq_zero W).1 (this (((Submodule.Quotient.mk_eq_zero W).2 a).trans (map_zero _).symm))
theorem adjoin_generator_comparison {g g' : transform_compatible n period_map_absolute_value_bound} (e : g * g' = 1) (h : ∀ y ∈ variable_degree_and_coeff_le U, g *ᵥ y ∈ variable_degree_and_coeff_le U') (r : finrank ℚ U' ≤ finrank ℚ U) :
    (∀ y ∈ variable_degree_and_coeff_le U', g' *ᵥ y ∈ variable_degree_and_coeff_le U) ∧ finrank ℚ U ≤ finrank ℚ U' := by
  obtain ⟨f, i⟩ := finrank_le_iff_exists_linearMap.1 r
  obtain ⟨T, t⟩ := Submodule.exists_linearEquiv_restrict_eq (LinearEquiv.ofInjective (U.subtype ∘ₗ f) (U.injective_subtype.comp i))
  have a : ∀ (S : complex_coordinate_condition n ℚ →ₗ[ℚ] complex_coordinate_condition n ℚ) x, LinearMap.toMatrix' S *ᵥ x = S x := fun S x => by rw [← toLin'_apply, toLin'_toMatrix']
  have b : ∀ x ∈ U', LinearMap.toMatrix' T.toLinearMap *ᵥ x ∈ U := fun x c => by
    rw [a]; exact (congrArg (· ∈ U) (t ⟨x, c⟩)).mp (f ⟨x, c⟩).2
  have k : ∀ y, map_mod_principal (LinearMap.toMatrix' T.toLinearMap) *ᵥ y ∈ variable_degree_and_coeff_le U → g' *ᵥ y ∈ variable_degree_and_coeff_le U := fun y c =>
    mem_of_mul_vec_mem (w := map_mod_principal (LinearMap.toMatrix' T.toLinearMap) * g) (w' := g' * map_mod_principal (LinearMap.toMatrix' T.symm.toLinearMap))
      (by rw [mul_assoc, ← mul_assoc g, e, one_mul, ← map_mod_principal_mul, ← LinearMap.toMatrix'_comp, T.comp_symm, LinearMap.toMatrix'_id, map_rat_matrix_one])
      (fun z d => by rw [← mulVec_mulVec]; exact mul_vec_mem_degree_bound b (h z d)) (by rwa [mulVec_mulVec, mul_assoc, e, mul_one])
  refine ⟨fun y c => k y (mul_vec_mem_degree_bound b c), (T.symm.finrank_map_eq U).symm.trans_le (Submodule.finrank_mono ?_)⟩
  rintro _ ⟨x, c, rfl⟩
  have := h _ (k (skew_adjoint_of_hermitian_contraction (T.symm x)) (by rw [skew_adjoint_equivariant, a, mem_scalar_extension_iff]; simpa using c))
  rwa [mulVec_mulVec, e, one_mulVec, mem_scalar_extension_iff] at this
theorem exists_rank_bound_of_valuation_le {g g' : transform_compatible n period_map_absolute_value_bound} (e : g * g' = 1) (h : ∀ y ∈ variable_degree_and_coeff_le U, g *ᵥ y ∈ variable_degree_and_coeff_le U') : finrank ℚ U ≤ finrank ℚ U' :=
  (le_total _ _).elim id fun r => (adjoin_generator_comparison e h r).2

theorem map_ad_integral_lie_bracket {R S : Type} [CommRing R] [CommRing S] (L : IntegralLieBracket n) (φ : R →+* S) (x : complex_coordinate_condition n R) :
    (ad L R x).map φ = ad L S (φ ∘ x) := by ext i j; simp [ad, Matrix.sum_apply]
theorem adjoint_reduction_eq (L : IntegralLieBracket n) (x : complex_coordinate_condition n ℚ) : ad L period_map_absolute_value_bound (skew_adjoint_of_hermitian_contraction x) = map_mod_principal (ad L ℚ x) := (map_ad_integral_lie_bracket L (algebraMap ℚ period_map_absolute_value_bound) x).symm
theorem limit_ad_eq_ad_limit (L : IntegralLieBracket n) (x : ℕ → complex_coordinate_condition n ℤ) : rational_matrix_bound_base (fun N => ad L ℤ (x N)) = ad L period_map_absolute_value_bound (wed_100 x) := by
  rw [wed_100, ← map_ad_integral_lie_bracket, rational_matrix_bound_base]; congr 1; ext i j N
  simp only [ad, of_apply, Matrix.sum_apply, Finset.sum_apply, Matrix.smul_apply, smul_eq_mul]; rfl
theorem filtration_map_mod_principal (L : IntegralLieBracket n) : scaled_mul_mem_filtration L period_map_absolute_value_bound = map_mod_principal (scaled_mul_mem_filtration L ℚ) := Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ period_map_absolute_value_bound) _).symm
theorem bounded_ratio_multiplier_of_joint_hypotheses {L : IntegralLieBracket n} {L' : IntegralLieBracket m} {g : InvolutionPreservingRepresentation m n period_map_absolute_value_bound}
    (h : ∀ a, g * ad L period_map_absolute_value_bound (skew_adjoint_of_hermitian_contraction (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) = ad L' period_map_absolute_value_bound (g *ᵥ skew_adjoint_of_hermitian_contraction (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) * g) (x : complex_coordinate_condition n period_map_absolute_value_bound) : g * ad L period_map_absolute_value_bound x = ad L' period_map_absolute_value_bound (g *ᵥ x) * g := by
  have e := fun i => h (Pi.single i 1)
  simp only [retract_single, ad_eq_structure_matrix] at e
  rw [ad_eq_structure_matrix, ad_eq_structure_matrix, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
namespace CompatibleLieCongruences
variable {D : IsHypersurfacePresentation} {u u' : ℕ → transform_compatible D.n ℤ} (w : CompatibleLieCongruences D u u')
include w
theorem symm : CompatibleLieCongruences D u' u := ⟨fun N N' p d => (w.cyclotomic_exponents_compatible N N' p d).symm, fun N p a => (w.exists_integral_commutator_expansion N p a).symm, fun N p => (w.inv N p).symm⟩
theorem c : representation_sequence_condition u := fun N N' p d => (w.cyclotomic_exponents_compatible N N' p d).1
theorem i : rational_matrix_bound_base u * rational_matrix_bound_base u' = 1 := by rw [← surjective_intertwiner_comp_automorphism, ← assemble_one_eq_one]; exact map_ad_mul_transform fun N p => (w.inv N p).2
theorem exists_uniform_adjoint_residual_bound (y : complex_coordinate_condition D.n period_map_absolute_value_bound) : rational_matrix_bound_base u *ᵥ rational_matrix_bound_base u' *ᵥ y = y := by rw [mulVec_mulVec, w.i, one_mulVec]
theorem h : SurjectiveParabolicLieEndomorphism D.L (rational_matrix_bound_base u) := bounded_ratio_multiplier_of_joint_hypotheses fun a => by
  rw [← constant_sequence_embedding, ← matrix_limit_mul_vec, ← limit_ad_eq_ad_limit, ← limit_ad_eq_ad_limit, ← surjective_intertwiner_comp_automorphism, ← surjective_intertwiner_comp_automorphism]; exact map_ad_mul_transform fun N p => (w.exists_integral_commutator_expansion N p a).1
theorem k (y z : complex_coordinate_condition D.n period_map_absolute_value_bound) : killing_pairing_ne_zero D (rational_matrix_bound_base u *ᵥ y) (rational_matrix_bound_base u *ᵥ z) = killing_pairing_ne_zero D y z := by
  rw [killing_pairing_ne_zero, killing_pairing_ne_zero, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, w.h.scaled_mul_mem_filtration w.i]
end CompatibleLieCongruences

end finite_scale_index.fib_100
