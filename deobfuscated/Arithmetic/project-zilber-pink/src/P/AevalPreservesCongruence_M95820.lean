import P.WedgeDerivativePullbackSmul_M76441

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.fib_100
open Matrix Module finite_scale_index.L
variable {D : IsHypersurfacePresentation} (T : CompatibleLevelSystem D) {σ : ℂ ≃+* ℂ} {y y' x x' z z' : complex_coordinate_condition D.n ℝ} {u u' : ℕ → transform_compatible D.n ℤ} {N : ℕ}

theorem reverse_mul_congruent_one {n : ℕ} {A B : transform_compatible n ℤ} (h : ConjugatePeriodLattice N (A * B) 1) : ConjugatePeriodLattice N (B * A) 1 := by
  rw [local_conjugacy_of_period_lattice, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h ⊢
  exact mul_eq_one_comm.1 h
theorem inverse_action_action {n : ℕ} (γ : matrix_transformation_group n) (y : complex_coordinate_condition n ℝ) : arithmeticAction_1 γ⁻¹ (arithmeticAction_1 γ y) = y := by
  rw [arithmeticAction_1, arithmeticAction_1, mulVec_mulVec, (lift_mul_inv_and_inv_mul γ).2, one_mulVec]
theorem generated_le_of_subset {M : ℕ} (d : N ∣ M) : D.norm_kronecker_eq_mul M ≤ D.norm_kronecker_eq_mul N := Subgroup.closure_mono fun _ h => ⟨h.1, conjugate_period_lattice_of_dvd_1 d h.2⟩
namespace CompatibleLevelSystem
theorem one' (h : y ∈ D.X) {γ : matrix_transformation_group D.n} (g : γ ∈ D.norm_kronecker_eq_mul 3) : T.GaloisLevelCompatibility (.refl ℂ) y (arithmeticAction_1 γ y) fun _ => γ.1 :=
  (T.one y h _ _).2 ⟨γ, g, rfl, fun _ _ => conjugate_period_lattice_refl⟩
theorem conjugate_orbit_symm (p : 0 < N) (e : ConjugatePeriodLattice N (u N * u' N) 1) (h : T.conjugate_orbit_condition σ u N x x') : T.conjugate_orbit_condition σ.symm u' N x' x := by
  obtain ⟨v, m, c⟩ := h
  obtain ⟨v', m', c'⟩ := T.inv _ _ _ _ m
  have a := conjugate_period_lattice_mul (conjugate_period_lattice_refl (A := v' N)) (conjugate_period_lattice_trans (conjugate_period_lattice_mul c conjugate_period_lattice_refl) e)
  have b := conjugate_period_lattice_mul (c' N p) (conjugate_period_lattice_refl (A := u' N))
  rw [← mul_assoc, mul_one] at a
  rw [one_mul] at b
  exact ⟨v', m', conjugate_period_lattice_trans (is_symm_congr a) b⟩
theorem aeval_preserves_congruence (m : T.GaloisLevelCompatibility σ y y' u) {γ : matrix_transformation_group D.n} (g : γ ∈ D.norm_kronecker_eq_mul 3) (m' : T.GaloisLevelCompatibility σ (arithmeticAction_1 γ y) z u') :
    ∃ β ∈ D.norm_kronecker_eq_mul 3, z = arithmeticAction_1 β y' ∧ ∀ N, 0 < N → ConjugatePeriodLattice N (u' N * γ.1) (β.1 * u N) := by
  obtain ⟨v, i, c⟩ := T.inv _ _ _ _ m
  have a := T.mul _ _ _ _ _ _ _ i (T.mul _ _ _ _ _ _ _ (T.one' (T.wf _ _ _ _ m).1 g) m')
  rw [show σ.symm.trans ((RingEquiv.refl ℂ).trans σ) = .refl ℂ from σ.symm_trans_self] at a
  obtain ⟨β, b, e, f⟩ := (T.one _ (T.wf _ _ _ _ m).2.1 _ _).1 a
  refine ⟨β, b, e, fun N p => conjugate_period_lattice_trans ?_ (conjugate_period_lattice_mul (f N p) conjugate_period_lattice_refl)⟩
  have := conjugate_period_lattice_mul (conjugate_period_lattice_refl (A := u' N * γ.1)) (c N p)
  rw [mul_one, ← mul_assoc] at this
  exact is_symm_congr this
theorem iterate_relation_mem_of_map (p : 0 < N) (d : 3 ∣ N) (e : ConjugatePeriodLattice N (u N * u' N) 1) (h : T.conjugate_orbit_condition σ u N x x') (h' : T.conjugate_orbit_condition σ u N z z')
    (o : z ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul N) {x}) : z' ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul N) {x'} := by
  obtain ⟨γ, g, _, rfl, rfl⟩ := o
  obtain ⟨v, m, c⟩ := h
  obtain ⟨w, m', c'⟩ := h'
  obtain ⟨β, b, rfl, f⟩ := T.aeval_preserves_congruence m (generated_le_of_subset d g) m'
  refine ⟨β, Subgroup.subset_closure ⟨(((canonical_heights D 3).1 β).1 b).1, ?_⟩, _, rfl, rfl⟩
  have a := conjugate_period_lattice_mul (conjugate_period_lattice_trans (is_symm_congr (conjugate_period_lattice_trans (f N p) (conjugate_period_lattice_mul conjugate_period_lattice_refl c))) (conjugate_period_lattice_mul c' (((canonical_heights D N).1 γ).1 g).2))
    (conjugate_period_lattice_refl (A := u' N))
  have a' := conjugate_period_lattice_mul (conjugate_period_lattice_refl (A := β.1)) e
  rw [mul_one, mul_assoc] at a
  rw [mul_one] at a'
  exact conjugate_period_lattice_trans (is_symm_congr a') (conjugate_period_lattice_trans a e)
end CompatibleLevelSystem

theorem local_matrix_mul_vec_mem : integer_exponent_data := fun D T σ y y' u m => by
  obtain ⟨u', m', c⟩ := T.inv _ _ _ _ m
  have w := T.wf _ _ _ _ m
  have w' := T.wf _ _ _ _ m'
  refine ⟨⟨u', ⟨fun N N' p d => ⟨w.2.2.2.1 N N' p d, w'.2.2.2.1 N N' p d⟩, fun N p a => ⟨(w.2.2.2.2 N p a).1, (w'.2.2.2.2 N p a).1⟩,
    fun N p => ⟨c N p, reverse_mul_congruent_one (c N p)⟩⟩, m', fun N p x x' => ⟨T.conjugate_orbit_symm p (reverse_mul_congruent_one (c N p)), T.conjugate_orbit_symm p (c N p)⟩⟩,
    fun γ g _ _ => T.aeval_preserves_congruence m g, fun γ g => ⟨T.mul _ _ _ _ _ _ _ m (T.one' w.2.1 g), ?_⟩, fun M x x' p d h =>
      ⟨fun N e => ?_, fun z z' h' => ⟨T.iterate_relation_mem_of_map p d (reverse_mul_congruent_one (c M p)) h h',
        T.iterate_relation_mem_of_map p d (c M p) (T.conjugate_orbit_symm p (reverse_mul_congruent_one (c M p)) h) (T.conjugate_orbit_symm p (reverse_mul_congruent_one (c M p)) h')⟩⟩⟩
  · have := T.one' (T.wf _ _ _ _ (T.one' w.1 g)).2.1 (inv_mem g)
    rw [inverse_action_action] at this
    exact T.mul _ _ _ _ _ _ _ this m
  · obtain ⟨v, a, b⟩ := h
    exact ⟨v, a, conjugate_period_lattice_trans ((T.wf _ _ _ _ a).2.2.2.1 N M p e) (conjugate_period_lattice_trans (conjugate_period_lattice_of_dvd_1 e b) (is_symm_congr (w.2.2.2.1 N M p e)))⟩

end finite_scale_index.fib_100
