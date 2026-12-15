module
public import P.FramePeriodPairEquivariance_M08695
public import P.ExistsCyclicGeneratorOfNonCm_M19372
public import P.ExistsTorsionPointHom_M11482
public import P.ConjugatePeriodPairRelation_M41270
public import P.ExistsRingEquivOverCountable_M91246
public import P.ExistsPointHomOfLatticeMap_M77296
public import P.SharpSzpiroConjectureHolds_M47446

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private lemma uniformization_eq_of_period {W' : WeierstrassCurve ℂ} {Λ : PeriodPair}
    (hΛ : is_period_pair W' Λ) {u w : ℂ} (h : u - w ∈ Λ.lattice) :
    weierstrass_uniformization_point W' Λ u = weierstrass_uniformization_point W' Λ w := by
  have e := weierstrass_map_add sharp_szpiro_conjecture_holds_1 hΛ (u - w) w
  rwa [sub_add_cancel, (eq_zero_iff_mem_lattice sharp_szpiro_conjecture_holds_1 hΛ _).2 h, zero_add] at e

private lemma period_pair_homothety_comparison {τ₁ τ₂ : ℍ} {X : Matrix (Fin 2) (Fin 2) ℤ}
    (hX : PrescribedLocalFactors X τ₁ τ₂) {W₁ W₂ : WeierstrassCurve ℂ} {Λ₁ Λ₂ : PeriodPair} {c₁ c₂ γ : ℂ}
    (h_le_6791 : is_period_pair W₂ Λ₂) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (h_arg_551 : ∀ z, z ∈ Λ₂.lattice ↔ ∃ ω ∈ (period_pair_of_tau τ₂).lattice, z = c₂ * ω)
    (hγ : γ = c₂ * matrix_factor X τ₁ / c₁) {Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (weierstrass_uniformization_point W₁ Λ₁ z) = weierstrass_uniformization_point W₂ Λ₂ (γ * z))
    {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}
    (he₁ : ∀ v, e₁ v = weierstrass_uniformization_point W₁ Λ₁ (c₁ * scaled_period_vector p v τ₁))
    (he₂ : ∀ v, e₂ v = weierstrass_uniformization_point W₂ Λ₂ (c₂ * scaled_period_vector p v τ₂)) (v : Fin 2 → ZMod p) :
    Ψ (e₁ v) = e₂ (X.map ((↑) : ℤ → ZMod p) *ᵥ v) := by
  rw [he₁, hΨ, he₂]
  refine uniformization_eq_of_period h_le_6791 ((h_arg_551 _).2 ⟨_, matrix_factor_mul_period_sub_mem_lattice hX p v, ?_⟩)
  rw [hγ]
  field_simp

omit [NumberField F] in
theorem galois_transport_local_factors (f : Frame W p L) (hΔ : W.Δ ≠ 0) (hj : jInv_1 W ≠ 0)
    (hj' : jInv_1 W ≠ 1728) (hp : 1000 ≤ p) (s : L ≃ₐ[ℚ] L) (a b : F →+* L)
    {X X' : Matrix (Fin 2) (Fin 2) ℤ} (hX : PrescribedLocalFactors X (f.τ a) (f.τ b))
    (hgen : ∀ Z, PrescribedLocalFactors Z (f.τ ((s : L →+* L).comp a)) (f.τ ((s : L →+* L).comp b)) → ∃ k : ℤ, Z = k • X') :
    ∃ k : ℤ, f.S s b * X.map ((↑) : ℤ → ZMod p) =
      (k : ZMod p) • (X'.map ((↑) : ℤ → ZMod p) * f.S s a) := by
  have hF := sharp_szpiro_conjecture_holds_1
  obtain ⟨τ, hτ⟩ := exists_ring_equiv_over_countable f.ι (f.ι.comp (s : L →+* L))
  have hτ' : ∀ x, τ (f.ι x) = f.ι (s x) := hτ
  have is_unit_of_matrix_base_change : ∀ c : F →+* L, (W.map (f.ι.comp c)).map (τ : ℂ →+* ℂ) =
      W.map (f.ι.comp ((s : L →+* L).comp c)) := by
    intro c
    rw [WeierstrassCurve.map_map]
    congr 1
    ext x
    simp [hτ']
  obtain ⟨h_arg_8125, coeff_add_2, h_analytic_22, hca, h_arg_2074⟩ := exists_lattice_homothety f hΔ a
  obtain ⟨h_le_824, valuation_det_le_of_span, h_loc_16297, hcb, h_arg_449⟩ := exists_lattice_homothety f hΔ b
  obtain ⟨h_arg_13525, ca', h_arg_14216, h_loc_11813, h_arg_6845⟩ := exists_lattice_homothety f hΔ ((s : L →+* L).comp a)
  obtain ⟨h_arg_2700, valuation_family_of_filtered, h_arg_13432, h_le_7033, h_arg_12926⟩ := exists_lattice_homothety f hΔ ((s : L →+* L).comp b)
  obtain ⟨complex_linear_part_basis, -, h_loc_7203⟩ := exists_torsion_point_hom (f.τ a) p h_analytic_22 hca h_arg_2074
  obtain ⟨antilinear_part_eq, -, h_loc_19195⟩ := exists_torsion_point_hom (f.τ b) p h_loc_16297 hcb h_arg_449
  obtain ⟨ea', -, h_loc_24245⟩ := exists_torsion_point_hom (f.τ ((s : L →+* L).comp a)) p h_arg_14216 h_loc_11813 h_arg_6845
  obtain ⟨eb', hbb', h_loc_16107⟩ := exists_torsion_point_hom (f.τ ((s : L →+* L).comp b)) p h_arg_13432 h_le_7033 h_arg_12926
  obtain ⟨h_arg_7071, h_loc_15535, h_lt_1192⟩ := frame_period_pair_equivariance f hj hj' hp s a τ hτ' h_analytic_22 hca h_arg_2074 h_arg_14216 h_loc_11813
    h_arg_6845 (is_unit_of_matrix_base_change a)
  obtain ⟨h_le_2882, h_le_5051, h_le_6888⟩ := frame_period_pair_equivariance f hj hj' hp s b τ hτ' h_loc_16297 hcb h_arg_449 h_arg_13432 h_le_7033
    h_arg_12926 (is_unit_of_matrix_base_change b)
  have hμ : ∀ ω ∈ (period_pair_of_tau (f.τ a)).lattice, matrix_factor X (f.τ a) * ω ∈
      (period_pair_of_tau (f.τ b)).lattice := period_mem_root_relation hX
  have h_ne_zero_1056 : valuation_det_le_of_span * matrix_factor X (f.τ a) / coeff_add_2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hcb (matrix_factor_ne_zero hX)) hca
  have hβ : ∀ ω ∈ h_arg_8125.lattice, valuation_det_le_of_span * matrix_factor X (f.τ a) / coeff_add_2 * ω ∈ h_le_824.lattice := by
    intro ω hω
    obtain ⟨h_loc_16306, h_ne_zero_1075, rfl⟩ := (h_arg_2074 ω).1 hω
    refine (h_arg_449 _).2 ⟨_, hμ h_loc_16306 h_ne_zero_1075, ?_⟩
    field_simp
  obtain ⟨Ψ, hΨ⟩ := exists_point_hom_of_lattice_map hF h_analytic_22 h_loc_16297 hβ
  obtain ⟨h_loc_15369, hcomm⟩ :=
    conjugate_period_pair_relation hF τ (is_unit_of_matrix_base_change a) (is_unit_of_matrix_base_change b) h_analytic_22 h_loc_16297 h_arg_14216 h_arg_13432 h_ne_zero_1056 hβ
  obtain ⟨h_loc_7724, h_loc_20096⟩ := exists_point_hom_of_lattice_map hF h_arg_14216 h_arg_13432 h_loc_15369
  have h_ne_zero_298 : ca' * τ (valuation_det_le_of_span * matrix_factor X (f.τ a) / coeff_add_2) / valuation_family_of_filtered ≠ 0 :=
    div_ne_zero (mul_ne_zero h_loc_11813 ((map_ne_zero τ).2 h_ne_zero_1056)) h_le_7033
  have hμ' : ca' * τ (valuation_det_le_of_span * matrix_factor X (f.τ a) / coeff_add_2) / valuation_family_of_filtered ∈
      root_relation_subgroup (period_pair_of_tau (f.τ ((s : L →+* L).comp a))) (period_pair_of_tau (f.τ ((s : L →+* L).comp b))) := by
    change ∀ ω ∈ (period_pair_of_tau (f.τ ((s : L →+* L).comp a))).lattice, _ * ω ∈
      (period_pair_of_tau (f.τ ((s : L →+* L).comp b))).lattice
    intro h_loc_16306 h_ne_zero_1075
    obtain ⟨ω₁, hω₁, h1⟩ := (h_arg_12926 _).1 (h_loc_15369 _ ((h_arg_6845 _).2 ⟨h_loc_16306, h_ne_zero_1075, rfl⟩))
    convert hω₁ using 1
    rw [div_mul_eq_mul_div, div_eq_iff h_le_7033]
    linear_combination h1
  obtain ⟨Z, int_109, h_arg_467⟩ := exists_matrix_with_prescribed_factor hμ' h_ne_zero_298
  obtain ⟨k, rfl⟩ := hgen Z int_109
  have h_loc_4737 := period_pair_homothety_comparison hX h_loc_16297 hca hcb h_arg_449 rfl hΨ h_loc_7203 h_loc_19195
  have hγ : τ (valuation_det_le_of_span * matrix_factor X (f.τ a) / coeff_add_2) =
      valuation_family_of_filtered * matrix_factor (k • X') (f.τ ((s : L →+* L).comp a)) / ca' := by
    rw [h_arg_467]
    field_simp
  have h_loc_13752 := period_pair_homothety_comparison int_109 h_arg_13432 h_loc_11813 h_le_7033 h_arg_12926 hγ h_loc_20096 h_loc_24245 h_loc_16107
  have key : ∀ v, eb' ((h_le_2882 • f.S s b) *ᵥ (X.map ((↑) : ℤ → ZMod p) *ᵥ v)) =
      eb' ((k • X').map ((↑) : ℤ → ZMod p) *ᵥ ((h_arg_7071 • f.S s a) *ᵥ v)) := by
    intro v
    calc eb' ((h_le_2882 • f.S s b) *ᵥ (X.map ((↑) : ℤ → ZMod p) *ᵥ v))
        = map_affine_points_1 (τ : ℂ →+* ℂ) (is_unit_of_matrix_base_change b) (antilinear_part_eq (X.map ((↑) : ℤ → ZMod p) *ᵥ v)) := by
          rw [h_loc_16107, h_loc_19195, h_le_6888]
      _ = map_affine_points_1 (τ : ℂ →+* ℂ) (is_unit_of_matrix_base_change b) (Ψ (complex_linear_part_basis v)) := by rw [h_loc_4737]
      _ = h_loc_7724 (map_affine_points_1 (τ : ℂ →+* ℂ) (is_unit_of_matrix_base_change a) (complex_linear_part_basis v)) := hcomm Ψ h_loc_7724 hΨ h_loc_20096 _
      _ = h_loc_7724 (ea' ((h_arg_7071 • f.S s a) *ᵥ v)) := by rw [h_loc_24245, h_loc_7203, h_lt_1192]
      _ = eb' ((k • X').map ((↑) : ℤ → ZMod p) *ᵥ ((h_arg_7071 • f.S s a) *ᵥ v)) := h_loc_13752 _
  have h_loc_21243 : (h_le_2882 • f.S s b) * X.map ((↑) : ℤ → ZMod p) =
      (k • X').map ((↑) : ℤ → ZMod p) * (h_arg_7071 • f.S s a) := by
    ext i j
    have h := hbb'.1 (key (Pi.single j 1))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
    exact congrFun h i
  have h_loc_15198 : (k • X').map ((↑) : ℤ → ZMod p) = (k : ZMod p) • X'.map ((↑) : ℤ → ZMod p) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  have h_loc_15019 : h_le_2882 * h_le_2882 = 1 := by rcases h_le_5051 with rfl | rfl <;> simp
  have h_loc_16363 : f.S s b * X.map ((↑) : ℤ → ZMod p) =
      (h_le_2882 * h_arg_7071 * k) • (X'.map ((↑) : ℤ → ZMod p) * f.S s a) := by
    calc f.S s b * X.map ((↑) : ℤ → ZMod p)
        = (h_le_2882 * h_le_2882) • (f.S s b * X.map ((↑) : ℤ → ZMod p)) := by rw [h_loc_15019, one_smul]
      _ = h_le_2882 • ((h_le_2882 • f.S s b) * X.map ((↑) : ℤ → ZMod p)) := by rw [smul_mul_assoc, smul_smul]
      _ = h_le_2882 • ((k • X').map ((↑) : ℤ → ZMod p) * (h_arg_7071 • f.S s a)) := by rw [h_loc_21243]
      _ = (h_le_2882 * h_arg_7071 * k) • (X'.map ((↑) : ℤ → ZMod p) * f.S s a) := by
          rw [h_loc_15198, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul]
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, (k₀ : ZMod p) = h_le_2882 * h_arg_7071 * k := by
    rcases h_loc_15535 with rfl | rfl <;> rcases h_le_5051 with rfl | rfl
    exacts [⟨k, by ring⟩, ⟨-k, by push_cast; ring⟩, ⟨-k, by push_cast; ring⟩, ⟨k, by ring⟩]
  exact ⟨k₀, by rw [hk₀]; exact h_loc_16363⟩

end Corollaries_1.SubspaceDegree
