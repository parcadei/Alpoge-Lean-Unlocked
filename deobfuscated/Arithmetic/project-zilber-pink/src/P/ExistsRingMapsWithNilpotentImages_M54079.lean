import P.PairedRepresentationBounds_M39760

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding.PolynomialContinuity_3
open Matrix BinaryPolynomial_1 Topology
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal)

theorem exists_ring_maps_with_nilpotent_images {R : Type} [Monoid R] {φ ψ a b c : R} (h : φ * a = b * φ) (k : ψ * b = c * ψ) : ψ * φ * a = c * (ψ * φ) := by
  rw [mul_assoc, h, ← mul_assoc, k, mul_assoc]
theorem inu_100 {R : Type} [Monoid R] {χ : Rˣ} {a b : R} (h : χ.1 * a = b * χ.1) : χ⁻¹.1 * b = a * χ⁻¹.1 := by
  rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, h, Units.mul_inv_cancel_right]
variable {D : IsHypersurfacePresentation} {g : ℕ} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {τ : WittCoordinateLift g} {i : upper_half_plane_relation g ℚ} {c₁ c₂ c₃ : RationalAndLocalMatrixData y U ρ i}
section
variable {K : Type} [Field K] [CharZero K] {φ ψ : upper_half_plane_relation g K}
theorem identity_intertwines : intertwiner_subalgebra c₁ c₁ (1 : upper_half_plane_relation g K) := ⟨fun _ _ => by rw [one_mul, mul_one], fun _ _ => by rw [one_mul, mul_one]⟩
theorem intertwine_mul (h : intertwiner_subalgebra c₁ c₂ φ) (k : intertwiner_subalgebra c₂ c₃ ψ) : intertwiner_subalgebra c₁ c₃ (ψ * φ) :=
  ⟨fun x m => exists_ring_maps_with_nilpotent_images (h.1 x m) (k.1 x m), fun b m => exists_ring_maps_with_nilpotent_images (h.2 b m) (k.2 b m)⟩
theorem inverse_intertwines_1 {χ : (upper_half_plane_relation g K)ˣ} (h : intertwiner_subalgebra c₁ c₂ χ.1) : intertwiner_subalgebra c₂ c₁ χ⁻¹.1 := ⟨fun x m => inu_100 (h.1 x m), fun b m => inu_100 (h.2 b m)⟩
theorem intertwiner_subalgebra_base_change {φ : upper_half_plane_relation g ℚ} (h : intertwiner_subalgebra c₁ c₂ φ) : intertwiner_subalgebra c₁ c₂ (skew_adjoint_of_hermitian_contraction K φ) :=
  ⟨fun x m => (map_mul _ _ _).symm.trans ((congrArg (skew_adjoint_of_hermitian_contraction K) (h.1 x m)).trans (map_mul _ _ _)),
    fun x m => (map_mul _ _ _).symm.trans ((congrArg (skew_adjoint_of_hermitian_contraction K) (h.2 x m)).trans (map_mul _ _ _))⟩
theorem intertwiner_map_linear (h : intertwiner_subalgebra c₁ c₂ φ) (f : K →ₗ[ℚ] ℚ) : intertwiner_subalgebra c₁ c₂ (φ.map f) :=
  ⟨fun x m => (map_mul_algebra_map_matrix f _ φ).symm.trans ((congrArg (·.map f) (h.1 x m)).trans (map_mul_rational f _ φ)),
    fun x m => (map_mul_algebra_map_matrix f _ φ).symm.trans ((congrArg (·.map f) (h.2 x m)).trans (map_mul_rational f _ φ))⟩
theorem intertwiner_commutes_with_lifts (h : intertwiner_subalgebra c₁ c₂ φ) {x} (m : x ∈ coordinate_subspace_1 U K) : φ * matrix_lattice_of_coprime_level c₁.ρ' K x = matrix_lattice_of_coprime_level c₂.ρ' K x * φ := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨x, m, rfl⟩ := m; rw [matrix_extension_rat_cast, matrix_extension_rat_cast]; exact h.1 x m
  | zero => simp
  | add _ _ _ _ a b => rw [map_add, map_add, mul_add, add_mul, a, b]
  | smul c _ _ a => rw [map_smul, map_smul, mul_smul_comm, smul_mul_assoc, a]
theorem proj_comp_smul_add {T φ : upper_half_plane_relation g ℚ} (h : witt_matrix_condition c₁ c₂ T φ) (k : intertwiner_subalgebra c₂ c₁ ψ) : (ψ * skew_adjoint_of_hermitian_contraction K φ).trace = (ψ * skew_adjoint_of_hermitian_contraction K T).trace := eq_of_rat_linear_forms fun f => by
  have t : ∀ M : upper_half_plane_relation g K, f M.trace = (M.map f).trace := fun M => map_sum f _ _
  rw [t, t, map_mul_algebra_map_matrix, map_mul_algebra_map_matrix, h.2 _ (intertwiner_map_linear k f)]
theorem mul_mem_evaluation_subspace_1 {x} (m : x ∈ coordinate_subspace_1 U K) : matrix_lattice_of_coprime_level ρ K x ∈ extend_rational_matrix_algebra K (local_transform_compatibility U ρ i) :=
  (Submodule.span_le (p := (extend_rational_matrix_algebra K (local_transform_compatibility U ρ i)).toSubmodule.comap (matrix_lattice_of_coprime_level ρ K))).2 (by
    rintro _ ⟨x, m, rfl⟩
    exact Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩), (matrix_extension_rat_cast ρ K x).symm⟩) m
theorem scalar_extension_preserves_matrix_condition {A : Subalgebra ℚ (upper_half_plane_relation g ℚ)} {a} (h : a ∈ ind_102 A) : skew_adjoint_of_hermitian_contraction K a ∈ ind_102 (extend_rational_matrix_algebra K A) := ⟨Algebra.subset_adjoin ⟨a, h.1, rfl⟩,
  fun _ m => commute_of_mem_adjoin m (by rintro _ ⟨b, m, rfl⟩; rw [← map_mul, h.2 b m, map_mul])⟩
theorem linear_projection_preserves_matrix_condition {A : Subalgebra ℚ (upper_half_plane_relation g ℚ)} (h : φ ∈ ind_102 (extend_rational_matrix_algebra K A)) (f : K →ₗ[ℚ] ℚ) : φ.map f ∈ ind_102 A :=
  ⟨span_iff_linear_projections_mem.1 ((scalar_extension_eq_span_image A).le h.1) f, fun a m => by rw [← map_mul_rational, h.2 _ (Algebra.subset_adjoin ⟨a, m, rfl⟩), map_mul_algebra_map_matrix]⟩
end
variable {l m : ℕ} [Fact l.Prime] {n n' χ : upper_half_plane_relation g ℚ_[l]}
variable (c₁ c₂ n) in
def ModularBranchData : Prop := (∀ b ∈ matrix_radius_condition U ρ i, n * skew_adjoint_of_hermitian_contraction _ b = skew_adjoint_of_hermitian_contraction _ b * n) ∧
  ∀ x ∈ coordinate_subspace_1 U ℚ_[l], n * matrix_lattice_of_coprime_level ρ _ ((c₁.w l)⁻¹.1 *ᵥ x) = matrix_lattice_of_coprime_level ρ _ ((c₂.w l)⁻¹.1 *ᵥ x) * n
theorem level_coordinate_comparison (c : RationalAndLocalMatrixData y U ρ i) {x} (h : x ∈ coordinate_subspace_1 U ℚ_[l]) : (c.V l).1 * matrix_lattice_of_coprime_level ρ _ ((c.w l)⁻¹.1 *ᵥ x) = matrix_lattice_of_coprime_level c.ρ' _ x * (c.V l).1 := by
  rw [(c.level_coordinate_comparison l _ (c.level_coordinate_comparison l x h).1.2).2, mulVec_mulVec, Units.mul_inv, one_mulVec]
theorem exi_145 (h : intertwiner_subalgebra c₁ c₂ χ) : ModularBranchData c₁ c₂ ((c₂.V l)⁻¹.1 * (χ * (c₁.V l).1)) :=
  ⟨fun b m => exists_ring_maps_with_nilpotent_images (exists_ring_maps_with_nilpotent_images (c₁.vb l b m) (h.2 b m)) (inu_100 (c₂.vb l b m)), fun _ m => exists_ring_maps_with_nilpotent_images (exists_ring_maps_with_nilpotent_images (level_coordinate_comparison c₁ m) (intertwiner_commutes_with_lifts h m)) (inu_100 (level_coordinate_comparison c₂ m))⟩
theorem up (h : ModularBranchData c₁ c₂ n) : intertwiner_subalgebra c₁ c₂ ((c₂.V l).1 * (n * (c₁.V l)⁻¹.1)) := ⟨fun x m => by
  have m' : (fun j => (x j : ℚ_[l])) ∈ coordinate_subspace_1 U ℚ_[l] := Submodule.subset_span ⟨x, m, rfl⟩
  have := exists_ring_maps_with_nilpotent_images (exists_ring_maps_with_nilpotent_images (inu_100 (level_coordinate_comparison c₁ m')) (h.2 _ m')) (level_coordinate_comparison c₂ m')
  rwa [matrix_extension_rat_cast, matrix_extension_rat_cast] at this, fun b m => exists_ring_maps_with_nilpotent_images (exists_ring_maps_with_nilpotent_images (inu_100 (c₁.vb l b m)) (h.1 b m)) (c₂.vb l b m)⟩
theorem ModularBranchData.matrix_lattice_of_coprime_level (h : ModularBranchData c₁ c₂ n) {x} (m : x ∈ coordinate_subspace_1 U ℚ_[l]) : n * matrix_lattice_of_coprime_level ρ _ x = matrix_lattice_of_coprime_level ρ _ ((c₂.w l)⁻¹.1 *ᵥ (c₁.w l).1 *ᵥ x) * n := by
  rw [← h.2 _ (c₁.level_coordinate_comparison l x m).1.1, mulVec_mulVec, Units.inv_mul, one_mulVec]
variable (u : PeriodIsogenyData y U ρ τ i) (z : HermitianLieRepresentation U ρ τ i) (m0 : 0 < m)
include u
theorem mem_period_index_set : i ∈ matrix_radius_condition U ρ i := by
  rintro _ (rfl | ⟨x, m, rfl⟩)
  exacts [rfl, (u.im.2.2 x m).symm]
theorem integral_and_residue_independent (h : ModularBranchData c₁ c₂ n) (e : n * n' = 1) : ∀ a ∈ IndependentResidueFamily U ρ i m l, n * a * n' ∈ IndependentResidueFamily U ρ i m l := by
  rintro _ (rfl | ⟨x, ⟨a, b⟩, rfl⟩)
  · exact .inl (by rw [h.1 i (mem_period_index_set u), mul_assoc, e, mul_one])
  exact .inr ⟨_, ⟨(c₂.level_coordinate_comparison l _ (c₁.level_coordinate_comparison l x a).1.1).1.2, mul_vec_entry_mem_subring (c₂.int l).2.2 (mul_vec_entry_mem_subring (c₁.int l).2.1 b)⟩, by
    simp only [mul_smul_comm, smul_mul_assoc, h.matrix_lattice_of_coprime_level a, mul_assoc, e, mul_one]⟩
include z m0
omit u in
theorem pow_mul_mem_of_span_mul_le (h : ModularBranchData c₁ c₂ n) : n ∈ Algebra.adjoin ℚ_[l] (IndependentResidueFamily U ρ i m l) := let ⟨_, _, d⟩ := z.dA
  (z.integral_and_residue_independent m l m0).ge (d.mem_matrix_algebra_of_adjoint fun b c => h.1 b fun a k => c a (Algebra.subset_adjoin k))
theorem sum_sq_norm_inner_matrix_mul_vec_eq {χ : (upper_half_plane_relation g ℚ_[l])ˣ} (h : intertwiner_subalgebra c₁ c₂ χ.1) : NormalizedWeightCoordinates (IndependentResidueFamily U ρ i m l) ((c₂.V l)⁻¹ * (χ * c₁.V l)).1 ((c₁.V l)⁻¹ * (χ⁻¹ * c₂.V l)).1 :=
  have e : ((c₂.V l)⁻¹ * (χ * c₁.V l)).1 * ((c₁.V l)⁻¹ * (χ⁻¹ * c₂.V l)).1 = 1 := by
    rw [← Units.val_mul, Units.val_eq_one]; group
  ⟨pow_mul_mem_of_span_mul_le z m0 (exi_145 h), pow_mul_mem_of_span_mul_le z m0 (exi_145 (inverse_intertwines_1 h)), e, fun a k => ⟨integral_and_residue_independent u (exi_145 h) e a k, integral_and_residue_independent u (exi_145 (inverse_intertwines_1 h)) (mul_eq_one_comm.1 e) a k⟩⟩
theorem local_intertwiner_mem : n ∈ ind_102 (Algebra.adjoin ℚ_[l] (IndependentResidueFamily U ρ i m l)) ↔ ModularBranchData c₁ c₁ n := by
  refine ⟨fun h => ?_, fun h => ⟨pow_mul_mem_of_span_mul_le z m0 h, fun a k => commute_of_mem_adjoin k ?_⟩⟩
  · rw [z.integral_and_residue_independent m l m0] at h
    exact ⟨fun b k => commute_of_mem_adjoin h.1 (by rintro _ ⟨a, m, rfl⟩; rw [← map_mul, commute_of_mem_adjoin m k, map_mul]),
      fun x k => (h.2 _ (mul_mem_evaluation_subspace_1 (c₁.level_coordinate_comparison l x k).1.2)).symm⟩
  rintro _ (rfl | ⟨x, ⟨a, -⟩, rfl⟩)
  · exact (h.1 i (mem_period_index_set u)).symm
  rw [mul_smul_comm, smul_mul_assoc, h.matrix_lattice_of_coprime_level a, mulVec_mulVec, Units.inv_mul, one_mulVec]

omit u z m0 in
theorem bounded_pow (sum_mul_vec_smul : prime_matrix_condition_26) (derivation_of_leibniz_1 : theta_integrality_condition) (height_data_reindex : valuation_conditions_comap_iff) : analytic_derivative_condition_6 := fun D g => ⟨Fintype.card (Fin (Fintype.card (power_series_order_ideal g)) → Fin (Fintype.card (power_series_order_ideal g) + 1)) +
    Fintype.card (power_series_order_ideal g), fun y U ρ τ i m M G l _ exists_uniform_length_of_degree_growth => by
  have u := G.un
  have z := (sum_mul_vec_smul D g).choose_spec y U ρ τ i u
  have e := z.integral_and_residue_independent m l G.pos
  obtain ⟨Λ, _, ε, I⟩ := exists_orthogonal_idempotent_decomposition (Algebra.adjoin ℚ_[l] (IndependentResidueFamily U ρ i m l))
  have L : LocalMatrixAlgebraData (IndependentResidueFamily U ρ i m l) ε := ⟨I, let ⟨_, _, d⟩ := z.dA; e ▸ ⟨_, _, d.eval_eq_zero_of_aeval_eq_zero_of_indep⟩, 0, fun o k =>
    coordinate_set_estimate.2 ((Submonoid.closure_le (S := (padic_matrix_subring l).toSubmonoid)).2 (G.int l) k)⟩
  refine ⟨?_, fun r matrix_reduction_of_auxiliary_bounds c₁ c₂ T φ ⟨χ, a, b, b'⟩ dou_100 pr => ?_⟩
  · obtain ⟨f, hf⟩ := L.exists_multiple_of_eigenvalue_mem
    let S : Setoid (RationalAndLocalMatrixData y U ρ i) := ⟨fun c c' => ∃ χ : (upper_half_plane_relation g ℚ_[l])ˣ, intertwiner_subalgebra c c' χ.1, fun _ => ⟨1, identity_intertwines⟩, fun ⟨_, h⟩ => ⟨_, inverse_intertwines_1 h⟩,
      fun ⟨a, h⟩ ⟨b, k⟩ => ⟨b * a, intertwine_mul h k⟩⟩
    choose χ hχ using fun c => Quotient.mk_out (s := S) c
    refine ⟨fun c => (Fintype.equivFin _ (f ((c.V l)⁻¹ * (χ c * (Quotient.mk S c).out.V l)).1)).castAdd _, fun c₁ c₂ h ⟨φ, k⟩ => ?_⟩
    have h₁ := hχ c₁
    replace h := (Fintype.equivFin _).injective (Fin.castAdd_injective _ _ h)
    rw [Quotient.sound (s := S) ⟨Units.map (skew_adjoint_of_hermitian_contraction ℚ_[l]).toMonoidHom φ, intertwiner_subalgebra_base_change k⟩] at h₁ h
    obtain ⟨a, map_tensor_action_1, k', e₁, k₁, k₂⟩ := hf _ _ _ _ (sum_sq_norm_inner_matrix_mul_vec_eq u z G.pos (hχ c₂)) (sum_sq_norm_inner_matrix_mul_vec_eq u z G.pos h₁) h.symm
    refine ⟨c₂.V l * (⟨_, k', e₁, mul_eq_one_comm.1 e₁⟩ * (c₁.V l)⁻¹), ?_, mul_mem (c₂.int l).1.1 (mul_mem (G.reduction_of_canonical_height_hypotheses l exists_uniform_length_of_degree_growth k₁) (c₁.int l).1.2),
      mul_mem (mul_mem (c₁.int l).1.1 (G.reduction_of_canonical_height_hypotheses l exists_uniform_length_of_degree_growth k₂)) (c₂.int l).1.2⟩
    convert intertwine_mul (intertwine_mul (inverse_intertwines_1 h₁) (hχ c₂)) (up ((local_intertwiner_mem (c₁ := c₂) u z G.pos).1 map_tensor_action_1)) using 1
    simp only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  have homogeneous_relation_matrix := (local_intertwiner_mem u z G.pos).2 (exi_145 (intertwine_mul (intertwiner_subalgebra_base_change pr.1) (inverse_intertwines_1 a)))
  obtain ⟨s, t, e₂, h⟩ : ∃ s t : ℕ, r = l ^ s * t ∧ (s = 1 ∨ ¬ l ∣ r) := (em (l ∣ r)).elim (fun ⟨t, e⟩ => ⟨1, t, by rw [e, pow_one], .inl rfl⟩)
    fun h => ⟨0, r, by rw [pow_zero, one_mul], .inr h⟩
  have := L.exists_dual_coordinate_expansion (G.reduction_of_canonical_height_hypotheses l exists_uniform_length_of_degree_growth) homogeneous_relation_matrix (fun v mv exists_uniform_adjoint_residual_bound => by
    have := proj_comp_smul_add pr (intertwine_mul (inverse_intertwines_1 a) (up ((local_intertwiner_mem (c₁ := c₁) u z G.pos).1 mv)))
    rw [← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, this]
    exact sum_mem fun j _ => mul_mem (mul_mem (mul_mem (c₁.int l).1.1 (mul_mem exists_uniform_adjoint_residual_bound (c₁.int l).1.2)) b') (dou_100.pow_mul_mem_of_span_mul_le _) j j) s (h.imp_right fun h j n => by
    generalize (c₁.V l)⁻¹.1 * _ = x at homogeneous_relation_matrix n ⊢
    obtain ⟨P⟩ := (height_data_reindex l).1
    have c : Continuous fun x : upper_half_plane_relation g ℚ_[l] => (x * ε j + (1 - ε j)).det := Continuous.matrix_det (by fun_prop)
    obtain ⟨f, k⟩ := exists_rational_linear_approximation (Padic.denseRange_ratCast l) x ((IsUltrametricDist.isOpen_sphere (0 : ℚ_[l]) (norm_ne_zero_iff.2 n)).preimage c
      |>.mem_nhds (mem_sphere_zero_iff_norm.2 rfl))
    replace k := mem_sphere_zero_iff_norm.1 k
    have m₀ := linear_projection_preserves_matrix_condition (e ▸ homogeneous_relation_matrix) f
    have m₁ := e ▸ scalar_extension_preserves_matrix_condition (K := ℚ_[l]) m₀
    have n₀ := norm_ne_zero_iff.1 (k.trans_ne (norm_ne_zero_iff.2 n))
    obtain ⟨t, w⟩ := L.derivation_of_leibniz_1 (G.reduction_of_canonical_height_hypotheses l exists_uniform_length_of_degree_growth) P j m₁ n₀ fun a k a0 => by
      rw [show (skew_adjoint_of_hermitian_contraction ℚ_[l] (x.map f)).map P.j = skew_adjoint_of_hermitian_contraction ℂ (x.map f) from Matrix.ext fun _ _ => map_ratCast P.j _] at k
      refine derivation_of_leibniz_1 r l a P.O ⟨_, (x.map f).charpoly_monic.ne_zero, ?_⟩ a0 (matrix_reduction_of_auxiliary_bounds _ m₀ a k) Fact.out h ?_
      · rw [← Polynomial.eval_map_algebraMap, ← charpoly_map]
        exact mem_spectrum_iff_isRoot_charpoly.1 k
      rw [← inv_inv (l : ℂ), map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using (Fact.out : l.Prime).ne_zero), ← not_le,
        P.O.valuation_le_one_iff, ← map_natCast P.j, ← map_inv₀, P.int, norm_inv, Padic.norm_p, inv_inv, not_le]
      exact_mod_cast (Fact.out : l.Prime).one_lt
    obtain ⟨d, -, -, -, q⟩ := exists_trace_valuation_shift (I.pm j)
    refine ⟨t, (q t _ homogeneous_relation_matrix.1 n).2.trans (Eq.trans (congrArg _ ?_) ((q t _ m₁.1 n₀).2.symm.trans w))⟩
    rw [Padic.norm_eq_zpow_neg_valuation n, Padic.norm_eq_zpow_neg_valuation n₀] at k
    exact (neg_injective (zpow_right_injective₀ (Nat.cast_pos.2 (Fact.out : l.Prime).pos)
      (Nat.cast_ne_one.2 (Fact.out : l.Prime).ne_one) k)).symm)
  obtain ⟨q, e₃⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (Fintype.card (power_series_order_ideal g))
    (Fintype.card (Fin (Fintype.card (power_series_order_ideal g)) → Fin (Fintype.card (power_series_order_ideal g) + 1))))
  convert factor_quotient_derivative (natCast_mem _ (q * t)) (mul_mem b (mul_mem (c₁.int l).1.1 (mul_mem this (c₁.int l).1.2))) using 1
  simp only [rational_matrix_lift_nat_smul, mul_smul_comm, smul_mul_assoc, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one, smul_smul, e₃, e₂]
  congr 1
  push_cast; ring⟩

end finite_scale_index.ClosedProjectiveEmbedding.PolynomialContinuity_3
