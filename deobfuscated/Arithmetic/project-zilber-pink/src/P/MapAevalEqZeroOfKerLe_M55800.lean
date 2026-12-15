import P.PairedRepresentationBounds_M39760

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix BinaryPolynomial_1 Polynomial
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal complex_of_rooted_direction_system finite_type_of_open_fiber_point exi_130)
variable {D : IsHypersurfacePresentation} {g : ℕ} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {τ : WittCoordinateLift g} {i : upper_half_plane_relation g ℚ}
  {c c₁ c₂ c₃ : RationalAndLocalMatrixData y U ρ i}

theorem exists_injective_labeling_on_growth_set {Y : Type} {b : ℕ} {S : Y → Prop} (h : IterateGrowthBounds b S) :
    ∃ f : Y → Fin (b + 1), ∀ x y, S x → S y → f x = f y → x = y := by
  obtain ⟨F, a, e⟩ := h
  obtain ⟨f, -, k⟩ := F.finite_toSet.exists_injOn_of_encard_le (t := (Set.univ : Set (Fin (b + 1)))) (by
    simp only [Set.encard_coe_eq_coe_finsetCard, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast a.trans b.le_succ)
  exact ⟨f, fun x y p q => k (e x p) (e y q)⟩
theorem rep {X C : Type} {E R : X → X → Prop} (e : Equivalence E)
    (h : ∀ o, ∃ f : X → C, ∀ x y, E o x → E o y → f x = f y → R x y) : ∃ f : X → C, ∀ x y, f x = f y → E x y → R x y := by
  choose F h using h
  refine ⟨fun x => F (Quotient.mk ⟨E, e⟩ x).out x, fun x y p q => h _ x y (Quotient.mk_out (s := ⟨E, e⟩) x)
    (e.trans (Quotient.mk_out (s := ⟨E, e⟩) x) q) (p.trans ?_)⟩
  rw [Quotient.sound (s := ⟨E, e⟩) q]
theorem intertwine_conj_iff {M : Type} [Monoid M] (u v : Mˣ) (n a b : M) :
    v.1 * n * u⁻¹.1 * (u.1 * a * u⁻¹.1) = v.1 * b * v⁻¹.1 * (v.1 * n * u⁻¹.1) ↔ n * a = b * n := by
  simp only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_right_inj]
  simp only [← mul_assoc, Units.mul_left_inj]
theorem centralizer_elements_commute {a b : upper_half_plane_relation g ℚ} (p : a ∈ local_transform_compatibility U ρ i) (q : b ∈ matrix_radius_condition U ρ i) : a * b = b * a := commute_of_mem_adjoin p q
theorem PeriodIsogenyData.mem_period_index_set (h : PeriodIsogenyData y U ρ τ i) : i ∈ matrix_radius_condition U ρ i := Set.forall_mem_insert.2 ⟨rfl, Set.forall_mem_image.2 fun x m =>
  (h.im.2.2 x m).symm⟩

section
variable {K : Type} [Field K] [CharZero K] {φ ψ : upper_half_plane_relation g K}
theorem span_cast_le {ρ₁ ρ₂ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} : (∀ x ∈ U, φ * skew_adjoint_of_hermitian_contraction K (ρ₁ x) = skew_adjoint_of_hermitian_contraction K (ρ₂ x) * φ) ↔
    ∀ x ∈ coordinate_subspace_1 U K, φ * matrix_lattice_of_coprime_level ρ₁ K x = matrix_lattice_of_coprime_level ρ₂ K x * φ :=
  ⟨fun h => LinearMap.eqOn_span (f := LinearMap.mulLeft K φ ∘ₗ matrix_lattice_of_coprime_level ρ₁ K) (g := LinearMap.mulRight K φ ∘ₗ matrix_lattice_of_coprime_level ρ₂ K)
    (Set.forall_mem_image.2 fun x m => show φ * _ = _ * φ by rw [matrix_extension_rat_cast, matrix_extension_rat_cast]; exact h x m), fun h x m => by
      have := h _ (Submodule.subset_span ⟨x, m, rfl⟩)
      rwa [matrix_extension_rat_cast, matrix_extension_rat_cast] at this⟩
theorem mul_mem_evaluation_subspace_1 {S : Submodule K (upper_half_plane_relation g K)} (h : ∀ x ∈ U, skew_adjoint_of_hermitian_contraction K (ρ x) ∈ S) : ∀ x ∈ coordinate_subspace_1 U K, matrix_lattice_of_coprime_level ρ K x ∈ S :=
  (Submodule.span_le (p := S.comap (matrix_lattice_of_coprime_level ρ K))).2 (Set.image_subset_iff.2 fun x m => (congrArg (· ∈ S) (matrix_extension_rat_cast ρ K x)).mpr (h x m))
theorem intertwiner_subalgebra.mul (p : intertwiner_subalgebra c₂ c₃ ψ) (q : intertwiner_subalgebra c₁ c₂ φ) : intertwiner_subalgebra c₁ c₃ (ψ * φ) :=
  ⟨fun x m => SemiconjBy.mul_left (p.1 x m) (q.1 x m), fun x m => SemiconjBy.mul_left (p.2 x m) (q.2 x m)⟩
theorem intertwiner_subalgebra.exi_104 {u : (upper_half_plane_relation g K)ˣ} (p : intertwiner_subalgebra c₁ c₂ u.1) : intertwiner_subalgebra c₂ c₁ u⁻¹.1 :=
  ⟨fun x m => SemiconjBy.units_inv_symm_left (p.1 x m), fun x m => SemiconjBy.units_inv_symm_left (p.2 x m)⟩
variable (c₁ c₂ K) in
def differential_subsystem_condition : Submodule K (upper_half_plane_relation g K) where
  carrier := {φ | intertwiner_subalgebra c₁ c₂ φ}
  add_mem' p q := ⟨fun x m => SemiconjBy.add_left (p.1 x m) (q.1 x m), fun x m => SemiconjBy.add_left (p.2 x m) (q.2 x m)⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' t _ p := ⟨fun x m => SemiconjBy.smul_left (p.1 x m) t, fun x m => SemiconjBy.smul_left (p.2 x m) t⟩
variable (K) in
theorem intertwiner_subalgebra.skew_adjoint_of_hermitian_contraction {φ : upper_half_plane_relation g ℚ} (p : intertwiner_subalgebra c₁ c₂ φ) : intertwiner_subalgebra c₁ c₂ (skew_adjoint_of_hermitian_contraction K φ) :=
  ⟨fun x m => SemiconjBy.map (p.1 x m) (ClosedProjectiveEmbedding.skew_adjoint_of_hermitian_contraction K), fun x m => SemiconjBy.map (p.2 x m) (ClosedProjectiveEmbedding.skew_adjoint_of_hermitian_contraction K)⟩
theorem intertwiner_subalgebra.map_aeval_eq_zero_of_ker_le (p : intertwiner_subalgebra c₁ c₂ φ) : φ ∈ Submodule.span K (ClosedProjectiveEmbedding.skew_adjoint_of_hermitian_contraction K '' (differential_subsystem_condition c₁ c₂ ℚ)) := span_iff_linear_projections_mem.2 fun f =>
  ⟨fun x m => (map_mul_algebra_map_matrix f _ φ).symm.trans ((congrArg (·.map f) (p.1 x m)).trans (map_mul_rational f _ φ)),
    fun x m => (map_mul_algebra_map_matrix f _ φ).symm.trans ((congrArg (·.map f) (p.2 x m)).trans (map_mul_rational f _ φ))⟩
theorem HermitianLieRepresentation.pow_mul_mem_of_span_mul_le (z : HermitianLieRepresentation U ρ τ i) : φ ∈ extend_rational_matrix_algebra K (local_transform_compatibility U ρ i) ↔ ∀ b ∈ matrix_radius_condition U ρ i, φ * skew_adjoint_of_hermitian_contraction K b = skew_adjoint_of_hermitian_contraction K b * φ :=
  ⟨fun h b m => commute_of_mem_adjoin h (Set.forall_mem_image.2 fun _ p => by rw [← map_mul, centralizer_elements_commute p m, map_mul]),
    fun h => let ⟨_, _, d⟩ := z.dA; d.mem_matrix_algebra_of_adjoint fun b m => h b fun _ p => m _ (Algebra.subset_adjoin p)⟩
theorem HermitianLieRepresentation.conjugate_commutation_criterion (z : HermitianLieRepresentation U ρ τ i) (h : i ∈ matrix_radius_condition U ρ i) : φ ∈ ind_102 (extend_rational_matrix_algebra K (local_transform_compatibility U ρ i)) ↔
    (∀ x ∈ coordinate_subspace_1 U K, φ * matrix_lattice_of_coprime_level ρ K x = matrix_lattice_of_coprime_level ρ K x * φ) ∧ ∀ b ∈ matrix_radius_condition U ρ i, φ * skew_adjoint_of_hermitian_contraction K b = skew_adjoint_of_hermitian_contraction K b * φ :=
  ⟨fun p => ⟨span_cast_le.1 fun x m => (p.2 _ (Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩), rfl⟩)).symm,
    z.pow_mul_mem_of_span_mul_le.1 p.1⟩, fun p => ⟨z.pow_mul_mem_of_span_mul_le.2 p.2, fun _ m => commute_of_mem_adjoin m (Set.forall_mem_image.2 fun _ q => (map_adjoin_mem_subalgebra
      (A := Subalgebra.centralizer K {φ}) (Set.forall_mem_insert.2 ⟨Set.forall_mem_singleton.2 (p.2 i h),
        Set.forall_mem_image.2 fun x m => Set.forall_mem_singleton.2 (span_cast_le.2 p.1 x m)⟩) q φ rfl).symm)⟩⟩
end
theorem exists_unit_intertwiner_1 : Equivalence fun c₁ c₂ : RationalAndLocalMatrixData y U ρ i => ∃ φ : (upper_half_plane_relation g ℚ)ˣ, intertwiner_subalgebra c₁ c₂ φ.1 :=
  ⟨fun _ => ⟨1, by simp [intertwiner_subalgebra]⟩, fun ⟨_, p⟩ => ⟨_, p.exi_104⟩, fun ⟨u, p⟩ ⟨v, q⟩ => ⟨v * u, q.mul p⟩⟩
theorem intertwiner_subalgebra.coefficient_bound_of_algebraic_independence (z : HermitianLieRepresentation U ρ τ i) {φ : upper_half_plane_relation g ℚ} (p : intertwiner_subalgebra c₁ c₂ φ) : intertwiner_subalgebra c₂ c₁ (coefficient_bound_of_algebraic_independence φ) :=
  ⟨fun x m => neg_inj.1 ((mul_neg _ _).symm.trans ((conjugation_intertwines_mul (p.1 x m) (place_specialization_iff_neg.1 (c₁.re.2.2.2.1 x m).1)
    (place_specialization_iff_neg.1 (c₂.re.2.2.2.1 x m).1)).trans (neg_mul _ _))), fun b m => coefficient_transform_left_inverse b ▸ conjugation_intertwines_mul (p.2 _ (z.coordinate_transform b m).2)
      (c₁.en _ (z.coordinate_transform b m).2).2 (c₂.en _ (z.coordinate_transform b m).2).2⟩

section
variable {l : ℕ} [Fact l.Prime] {n : upper_half_plane_relation g ℚ_[l]}
theorem RationalAndLocalMatrixData.contraction_eq_conjugate (c : RationalAndLocalMatrixData y U ρ i) {b} (m : b ∈ matrix_radius_condition U ρ i) : skew_adjoint_of_hermitian_contraction ℚ_[l] (c.γ.1 * b * c.γ⁻¹.1) = (c.V l).1 * skew_adjoint_of_hermitian_contraction _ b * (c.V l)⁻¹.1 :=
  Units.eq_mul_inv_iff_mul_eq _ |>.2 (c.vb l b m).symm
theorem RationalAndLocalMatrixData.conjugate_matrix_lattice_formula (c : RationalAndLocalMatrixData y U ρ i) {x} (m : x ∈ coordinate_subspace_1 U ℚ_[l]) :
    matrix_lattice_of_coprime_level c.ρ' _ x = (c.V l).1 * matrix_lattice_of_coprime_level ρ _ ((c.w l)⁻¹.1 *ᵥ x) * (c.V l)⁻¹.1 := by
  rw [(c.level_coordinate_comparison l _ (c.level_coordinate_comparison l x m).1.2).2, mulVec_mulVec, Units.mul_inv, one_mulVec, Units.mul_inv_cancel_right]
theorem commute_skew_adjoint_contraction : intertwiner_subalgebra c₁ c₂ ((c₂.V l).1 * n * (c₁.V l)⁻¹.1) ↔ (∀ x ∈ coordinate_subspace_1 U ℚ_[l], n * matrix_lattice_of_coprime_level ρ _ ((c₁.w l)⁻¹.1 *ᵥ x) =
    matrix_lattice_of_coprime_level ρ _ ((c₂.w l)⁻¹.1 *ᵥ x) * n) ∧ ∀ b ∈ matrix_radius_condition U ρ i, n * skew_adjoint_of_hermitian_contraction _ b = skew_adjoint_of_hermitian_contraction _ b * n :=
  and_congr (span_cast_le.trans (forall₂_congr fun x m => by rw [c₁.conjugate_matrix_lattice_formula m, c₂.conjugate_matrix_lattice_formula m, intertwine_conj_iff]))
    (forall₂_congr fun b m => by rw [c₁.contraction_eq_conjugate m, c₂.contraction_eq_conjugate m, intertwine_conj_iff])
theorem local_intertwiner_mem (z : HermitianLieRepresentation U ρ τ i) (h : i ∈ matrix_radius_condition U ρ i) : intertwiner_subalgebra c c ((c.V l).1 * n * (c.V l)⁻¹.1) ↔ n ∈ ind_102 (extend_rational_matrix_algebra ℚ_[l] (local_transform_compatibility U ρ i)) :=
  (commute_skew_adjoint_contraction.trans (and_congr_left' ⟨fun p x m => by
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using p _ (c.level_coordinate_comparison l x m).1.1, fun p x m => p _ (c.level_coordinate_comparison l x m).1.2⟩)).trans
      (z.conjugate_commutation_criterion h).symm
theorem RationalAndLocalMatrixData.transport_cartan_weight (z : HermitianLieRepresentation U ρ τ i) (c : RationalAndLocalMatrixData y U ρ i) : skew_adjoint_of_hermitian_contraction ℚ_[l] c.γ⁻¹.1 * (c.V l).1 ∈ extend_rational_matrix_algebra _ (local_transform_compatibility U ρ i) ∧
    (c.V l)⁻¹.1 * skew_adjoint_of_hermitian_contraction ℚ_[l] c.γ.1 ∈ extend_rational_matrix_algebra _ (local_transform_compatibility U ρ i) :=
  ⟨z.pow_mul_mem_of_span_mul_le.2 fun b m => by simp only [mul_assoc, c.vb l b m]; simp only [← mul_assoc, ← map_mul, Units.inv_mul, one_mul],
    z.pow_mul_mem_of_span_mul_le.2 fun b m => by
      rw [mul_assoc, ← map_mul, ← c.γ.inv_mul_cancel_right (c.γ.1 * b), map_mul, c.contraction_eq_conjugate m]
      simp only [← mul_assoc, Units.inv_mul, one_mul]⟩
end
theorem RationalAndLocalMatrixData.adjoint_commutator_estimate (c : RationalAndLocalMatrixData y U ρ i) {b} (m : b ∈ matrix_radius_condition U ρ i) :
    ∀ x ∈ U, c.γ.1 * b * c.γ⁻¹.1 * c.ρ' x = c.ρ' x * (c.γ.1 * b * c.γ⁻¹.1) := fun x p => modulus_inj (K := ℚ_[2]) (by
  rw [map_mul, map_mul _ (c.ρ' x)]
  refine span_cast_le.2 (fun x p => ?_) x p
  rw [c.contraction_eq_conjugate m, c.conjugate_matrix_lattice_formula p, intertwine_conj_iff]
  exact span_cast_le.1 (fun x p => by rw [← map_mul, ← m _ (.inr ⟨x, p, rfl⟩), map_mul]) _ (c.level_coordinate_comparison 2 x p).1.2)
theorem intertwiner_subalgebra.conjugate_commutation_criterion (z : HermitianLieRepresentation U ρ τ i) (h : i ∈ matrix_radius_condition U ρ i) {K : Type} [Field K] [CharZero K] {d j : upper_half_plane_relation g K} (p : intertwiner_subalgebra c c d)
    (q : ∀ b ∈ matrix_radius_condition U ρ i, ClosedProjectiveEmbedding.skew_adjoint_of_hermitian_contraction K (c.γ.1 * b * c.γ⁻¹.1) * j = j * ClosedProjectiveEmbedding.skew_adjoint_of_hermitian_contraction K (c.γ.1 * b * c.γ⁻¹.1)) : d * j = j * d := by
  refine LinearMap.eqOn_span (f := LinearMap.mulRight K j) (g := LinearMap.mulLeft K j)
    (Set.forall_mem_image.2 fun r m => ?_) p.map_aeval_eq_zero_of_ker_le
  have k := (local_intertwiner_mem (c := c) (n := (c.V 2)⁻¹.1 * ClosedProjectiveEmbedding.skew_adjoint_of_hermitian_contraction _ r * (c.V 2).1) z h).1 (by
    simpa only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using intertwiner_subalgebra.skew_adjoint_of_hermitian_contraction ℚ_[2] m)
  have e : ClosedProjectiveEmbedding.skew_adjoint_of_hermitian_contraction _ (c.γ⁻¹.1 * r * c.γ.1) = (c.V 2)⁻¹.1 * ClosedProjectiveEmbedding.skew_adjoint_of_hermitian_contraction _ r * (c.V 2).1 := by
    have := congrArg (· * ((c.V 2)⁻¹.1 * ClosedProjectiveEmbedding.skew_adjoint_of_hermitian_contraction _ c.γ.1)) (k.2 _ (c.transport_cartan_weight z).1)
    simpa only [mul_assoc, Units.mul_inv_cancel_left, ← map_mul, Units.inv_mul, map_one, mul_one] using this
  change ClosedProjectiveEmbedding.skew_adjoint_of_hermitian_contraction K r * j = j * ClosedProjectiveEmbedding.skew_adjoint_of_hermitian_contraction K r
  simpa only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using q (c.γ⁻¹.1 * r * c.γ.1) fun a s =>
    modulus_inj (K := ℚ_[2]) (by
      rw [map_mul, map_mul _ _ a, e]; exact k.2 _ (Algebra.subset_adjoin ⟨a, Algebra.subset_adjoin s, rfl⟩))

end finite_scale_index.ClosedProjectiveEmbedding
