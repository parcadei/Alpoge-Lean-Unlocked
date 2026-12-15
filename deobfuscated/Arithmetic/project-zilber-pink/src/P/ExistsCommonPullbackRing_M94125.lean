import P.PairedRepresentationBounds_M39760
import P.MulVolumeBallLeLintegralOfCircleAverag_M81274

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding.valuation_normalization_condition
open Matrix finite_scale_index.L BinaryPolynomial_1
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal complex_of_rooted_direction_system finite_type_of_open_fiber_point exi_130)
variable {D : IsHypersurfacePresentation} {g : ℕ} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {τ : WittCoordinateLift g} {i : upper_half_plane_relation g ℚ}
  {l : ℕ} [Fact l.Prime] {m M : ℕ}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Subring ℚ}
theorem rational_matrix_map_eq_self (x : Matrix ι ι ℚ) : skew_adjoint_of_hermitian_contraction ℚ x = x := by ext; simp
theorem trace_dual_frame_bound {B : Subalgebra ℚ (Matrix ι ι ℚ)} {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι ℚ} (d : IsTraceDualFrame B.toSubmodule b b')
    (m : ∀ j, b j ∈ Γ.matrix ∧ b' j ∈ Γ.matrix)
    (u : ∀ a : ℕ, a ≤ Fintype.card ι ^ 2 * (Fintype.card ι).factorial → (a : ℚ)⁻¹ ∈ Γ) :
    ∃ z ∈ Γ.matrix, z ∈ B ∧ (∀ a ∈ B, a * z = z * a) ∧ z * ∑ j, b j * b' j = 1 := by
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := d.sum_imaginary_smul_eq
  have c : ∀ w, (∑ j, b j * b' j) * w = 0 → w = 0 := fun w e => by rw [← one_mul w, ← unit_equation_ratio_height_le, mul_assoc, e, mul_zero]
  obtain ⟨w, tez_100, -, analytic_tensor_entry⟩ := matrix_bound_of_spectral_control (x := ∑ j, b j * b' j) (c := 1 * (Fintype.card ι).factorial) (fun t v n e => by
    rcases (d.eval_eq_zero_of_aeval_eq_zero_of_indep (K := ℂ)).local_parameter t with ⟨s, -, f⟩ | ⟨a, c, a1, c1, f⟩
    · refine (n ?_).elim
      simp only [← map_mul, ← map_sum] at f
      rw [← one_mulVec v, ← f, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← e]
      exact (congrArg _ (sub_self _)).trans (mulVec_zero _)
    · exact scale_dominates_mul_factorial ⟨a, a1.2, by rw [f]; simp⟩ c1.1 c1.2) (by positivity) (fun w => c _) Γ
    (sum_mem fun j _ => mul_mem (m j).1 (m j).2) u
  obtain rfl : w = z := by
    rw [← mul_one w, ← mul_eq_one_comm.1 unit_equation_ratio_height_le, ← mul_assoc, ← sub_eq_zero.1 (c _ analytic_tensor_entry), one_mul]
  exact ⟨w, tez_100, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩

end
theorem matrix_lattice_mem_padic_subring (h : PairedRepresentationBounds y U ρ τ i m M) (n : ¬l ∣ m) {x : complex_coordinate_condition D.n ℚ_[l]} (a : x ∈ coordinate_subspace_1 U ℚ_[l]) (b : ∀ j, x j ∈ PadicInt.subring l) :
    matrix_lattice_of_coprime_level ρ _ x ∈ padic_matrix_subring l := by
  have := smul_mem_subring_matrix (Subring.mem_comap.1 (inv_nat_mem_of_not_dvd n)) (h.int l _ (.inr ⟨x, ⟨a, b⟩, rfl⟩))
  rwa [map_inv₀, map_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 h.pos.ne')] at this
theorem siegel_geometry_of_analytic_data (c : RationalAndLocalMatrixData y U ρ i) {b} (m : b ∈ matrix_radius_condition U ρ i) : skew_adjoint_of_hermitian_contraction ℚ_[l] (c.γ.1 * b * c.γ⁻¹.1) = (c.V l).1 * skew_adjoint_of_hermitian_contraction _ b * (c.V l)⁻¹.1 := by
  rw [c.vb l b m, Units.mul_inv_cancel_right]
theorem level_coordinate_comparison (c : RationalAndLocalMatrixData y U ρ i) {x} (m : x ∈ U) : ∃ z ∈ coordinate_subspace_1 U ℚ_[l], ((∀ j, x j ∈ lie_functional_bound l) → ∀ j, z j ∈ PadicInt.subring l) ∧
    skew_adjoint_of_hermitian_contraction ℚ_[l] (c.ρ' x) = (c.V l).1 * matrix_lattice_of_coprime_level ρ _ z * (c.V l)⁻¹.1 := by
  have a := (c.level_coordinate_comparison l _ (Submodule.subset_span ⟨x, m, rfl⟩)).1.2
  refine ⟨_, a, fun h => mul_vec_apply_mem_subring (c.int l).2.2 h, ?_⟩
  rw [(c.level_coordinate_comparison l _ a).2, mulVec_mulVec, Units.mul_inv, one_mulVec, Units.mul_inv_cancel_right]
  exact (matrix_extension_rat_cast _ _ x).symm
theorem adjoint_commutator_estimate (c : RationalAndLocalMatrixData y U ρ i) {b} (m : b ∈ matrix_radius_condition U ρ i) {x} (p : x ∈ U) :
    c.γ.1 * b * c.γ⁻¹.1 * c.ρ' x = c.ρ' x * (c.γ.1 * b * c.γ⁻¹.1) := modulus_inj (K := ℚ_[2]) (by
  obtain ⟨z, a, -, e⟩ := level_coordinate_comparison (l := 2) c p
  have : skew_adjoint_of_hermitian_contraction ℚ_[2] b * matrix_lattice_of_coprime_level ρ _ z = matrix_lattice_of_coprime_level ρ _ z * skew_adjoint_of_hermitian_contraction ℚ_[2] b := LinearMap.eqOn_span
    (f := LinearMap.mulLeft _ (skew_adjoint_of_hermitian_contraction ℚ_[2] b) ∘ₗ matrix_lattice_of_coprime_level ρ _) (g := LinearMap.mulRight _ (skew_adjoint_of_hermitian_contraction ℚ_[2] b) ∘ₗ matrix_lattice_of_coprime_level ρ _)
    (Set.forall_mem_image.2 fun x p => show skew_adjoint_of_hermitian_contraction ℚ_[2] b * matrix_lattice_of_coprime_level ρ _ _ = matrix_lattice_of_coprime_level ρ _ _ * skew_adjoint_of_hermitian_contraction ℚ_[2] b by
      rw [matrix_extension_rat_cast]
      exact (map_mul (skew_adjoint_of_hermitian_contraction ℚ_[2]) _ _).symm.trans ((congrArg _ (m _ (.inr ⟨x, p, rfl⟩)).symm).trans (map_mul _ _ _))) a
  rw [map_mul, map_mul _ (c.ρ' x), siegel_geometry_of_analytic_data c m, e]
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc (skew_adjoint_of_hermitian_contraction _ b), this, mul_assoc])
theorem exists_finite_level_representatives (l1 : SiegelGeometry.coefficientNorm_1) (tendsto_inv_pow_at_top_zero : matrix_commutator_eq_twice_ad_action) (h : Real D U ρ y τ) {Γ : Subring ℚ} (m : ∀ x ∈ U, (∀ j, x j ∈ Γ) → ρ x ∈ Γ.matrix) :
    LieRepresentationData y U Γ ρ :=
  ⟨fun x e => (h.2.2.2.1 x e).2, ⟨_, ((l1 g).1 τ h.2.1).2.2.1, fun x e => (tendsto_inv_pow_at_top_zero D g U ρ y τ h x e).1⟩, m⟩

theorem exists_nonzero_twisted_power_sum (l1 : SiegelGeometry.coefficientNorm_1) (tendsto_inv_pow_at_top_zero : matrix_commutator_eq_twice_ad_action) (h : PairedRepresentationBounds y U ρ τ i m M) (n : ¬l ∣ m) (c : RationalAndLocalMatrixData y U ρ i) : LieRepresentationData y U (lie_functional_bound l) c.ρ' :=
  exists_finite_level_representatives l1 tendsto_inv_pow_at_top_zero c.re fun x e o => by
    obtain ⟨z, a, b, f⟩ := level_coordinate_comparison (l := l) c e
    show skew_adjoint_of_hermitian_contraction ℚ_[l] _ ∈ padic_matrix_subring l
    rw [f]; exact mul_mem (mul_mem (c.int l).1.1 (matrix_lattice_mem_padic_subring h n a (b o))) (c.int l).1.2
theorem lie_representation_of_not_dvd (l1 : SiegelGeometry.coefficientNorm_1) (tendsto_inv_pow_at_top_zero : matrix_commutator_eq_twice_ad_action) (h : PairedRepresentationBounds y U ρ τ i m M) (n : ¬l ∣ m) : LieRepresentationData y U (lie_functional_bound l) ρ := exists_finite_level_representatives l1 tendsto_inv_pow_at_top_zero h.un.re fun x e o =>
  (congrArg (· ∈ padic_matrix_subring l) (matrix_extension_rat_cast ρ _ x)).mp (matrix_lattice_mem_padic_subring h n (Submodule.subset_span ⟨x, e, rfl⟩) o)
theorem exists_common_pullback_ring (c : RationalAndLocalMatrixData y U ρ i) {b} (e : b ∈ matrix_radius_condition U ρ i) (o : b ∈ (lie_functional_bound l).matrix) : c.γ.1 * b * c.γ⁻¹.1 ∈ (lie_functional_bound l).matrix := by
  show skew_adjoint_of_hermitian_contraction ℚ_[l] _ ∈ padic_matrix_subring l
  rw [siegel_geometry_of_analytic_data c e]; exact mul_mem (mul_mem (c.int l).1.1 o) (c.int l).1.2

theorem exists_generic_point_of_prime (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (l1 : SiegelGeometry.coefficientNorm_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (tendsto_inv_pow_at_top_zero : matrix_commutator_eq_twice_ad_action) (r1 : prime_matrix_condition_26) : prime_power_residue_ring := fun D g => by
  obtain ⟨_, r1⟩ := r1 D g
  refine ⟨tot_100 D.n (Fintype.card (power_series_order_ideal g × power_series_order_ideal g)) + Fintype.card (power_series_order_ideal g) ^ 2 * (Fintype.card (power_series_order_ideal g)).factorial + 2 +
    ∑ p : Fin D.n × Fin D.n, ((scaled_mul_mem_filtration D.L ℚ)⁻¹ p.1 p.2).den, fun y U ρ τ i m M N h exi_145 c₁ c₂ l _ n T hT => ?_⟩
  have u := fun (a : ℕ) e => show (a : ℚ)⁻¹ ∈ lie_functional_bound l from a.eq_zero_or_pos.elim (fun o => by simp [o]) fun o =>
    inv_nat_mem_of_not_dvd fun d => n (((d.trans (Nat.dvd_factorial o e)).mul_right _).mul_right _)
  have nm : ¬l ∣ m := fun d => n ((d.mul_left _).mul_right _)
  have hf := @mat_110 (power_series_order_ideal g) _ _ D y U (lie_functional_bound l) (fun c => analytic_matrix_data.ProjectiveCoordinates.fixed_of_rational_approximation a2) count_le_succ_height_mul_pi lie_normalizer_reduction_1 h.un.re.1 N exi_145 (inv_nat_mem_of_not_dvd fun d => n (d.mul_left _))
    (exists_integral_matrix_scaling _ fun a e => u a (le_add_left e)) fun a e => u a (le_add_right (le_add_right (le_add_right e)))
  obtain ⟨π₀, p⟩ := hf (lie_representation_of_not_dvd l1 tendsto_inv_pow_at_top_zero h nm) (lie_representation_of_not_dvd l1 tendsto_inv_pow_at_top_zero h nm)
  obtain ⟨π, q⟩ := hf (exists_nonzero_twisted_power_sum l1 tendsto_inv_pow_at_top_zero h nm c₁) (exists_nonzero_twisted_power_sum l1 tendsto_inv_pow_at_top_zero h nm c₂)
  obtain ⟨b, b', d, bi⟩ := valuation_comparison_of_linear_forms (Γ := lie_functional_bound l) h.un.im.1 h.un.im.2.2 (h.int l _ (.inl rfl))
    (u 2 (le_add_right (le_add_left le_rfl))) rfl (r1 y U ρ τ i h.un).power_bounds_of_rank_le p
  obtain ⟨w, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩ := trace_dual_frame_bound d bi fun a e => u a (le_add_right (le_add_right (le_add_left e)))
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := q T
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := mul_volume_ball_le_lintegral_of_circle_average d twm_100 analytic_tensor_entry invariant_period_coefficient c₁.γ c₂.γ (π T) _ rfl
  refine ⟨_, ⟨⟨fun x e => map_ring_bifiltration_exp_mul_exp _ _ (definable_formula_exists_arrays x e) (fun a o => adjoint_commutator_estimate c₁ o e) fun a o => adjoint_commutator_estimate c₂ o e, f1⟩,
    fun ψ k => (f2 ψ k.2).trans (eva_104 ψ k.1)⟩, ?_⟩
  have t : T ∈ (lie_functional_bound l).matrix := fun s t => by
    obtain ⟨a, e⟩ := hT s t
    exact e ▸ intCast_mem (lie_functional_bound l) a
  have k : ∀ j, c₂.γ.1 * b j * c₂.γ⁻¹.1 * π T * (c₁.γ.1 * (b' j * w) * c₁.γ⁻¹.1) ∈ (lie_functional_bound l).matrix := fun j =>
    Subring.mul_mem _ (Subring.mul_mem _ (exists_common_pullback_ring c₂ (d.m' j).1 (bi j).1) (bracket_quadratic_form_le t))
      (exists_common_pullback_ring c₁ (Subalgebra.mul_mem _ (d.m' j).2 twm_100) (Subring.mul_mem _ (bi j).2 tez_100))
  have := Subring.sum_mem _ fun j (_ : j ∈ Finset.univ) => k j
  exact this

end finite_scale_index.ClosedProjectiveEmbedding.valuation_normalization_condition
