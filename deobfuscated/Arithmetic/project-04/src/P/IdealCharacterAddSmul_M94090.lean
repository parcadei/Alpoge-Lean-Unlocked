import P.ExistsRightInverseMinorBound_M05259
import P.ExistsExponentialCountingParameters_M28784

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open DenseRationalPlaceSystem

section Weights
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem meromorphic_unit_of_separated_basis_2 {U : BoundaryClosedFlags X n} {B : X → ℝ} (h : U.SeparatedBasisData B) : U.IsMeromorphicUnitAtCusp B :=
  Submodule.subset_span h

private theorem meromorphic_unit_of_separated_basis_1 {U : BoundaryClosedFlags X n} {φ : X → ℝ} (c : ℝ) (hα : U.SeparatedBasisData U.α)
    (h : U.SeparatedBasisData (φ + c • U.α)) : U.IsMeromorphicUnitAtCusp φ := by
  have hφ : φ = (φ + c • U.α) - c • U.α := by simp
  rw [hφ]
  exact Submodule.sub_mem _ (meromorphic_unit_of_separated_basis_2 h) (Submodule.smul_mem _ c (meromorphic_unit_of_separated_basis_2 hα))

private theorem ideal_character_add_smul (hP : effective_form_and_flag_transfer) (U : BoundaryClosedFlags X n) {T : PowerSeriesFrobeniusLift X n} {φ φ' : X → ℝ}
    (e : ℤ) (h : T.ideal_character_condition φ) (h' : T.ideal_character_condition φ') : T.ideal_character_condition (φ + (e : ℝ) • φ') :=
  ((hP n X U φ φ').2.1 T e).2 h h'

private theorem ideal_character_zero (hP : effective_form_and_flag_transfer) (U : BoundaryClosedFlags X n) (T : PowerSeriesFrobeniusLift X n) : T.ideal_character_condition 0 :=
  ((hP n X U 0 0).2.1 T 0).1

end Weights

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ}

private theorem target_increment_formula (A : Int_103 k K n) (P : weighted_sum_condition K) (a : Fin A.N → Fin n → ℕ) {R : Subalgebra k K}
    (U : BoundaryClosedFlags (TorusCoordinateRealization R) n) (c M j e r : ℕ) : target A P a U c M j e r =
      0 + ((M : ℤ) : ℝ) • transcendental_reciprocal_coprime A U c (integral_polynomial_coefficient A a) + ((-(j : ℤ) : ℤ) : ℝ) • P.exists_embedding_transcendental_image 0 + ((j : ℤ) : ℝ) • P.exists_embedding_transcendental_image 1 +
        ((-(e : ℤ) : ℤ) : ℝ) • P.exists_embedding_transcendental_image 4 + ((r : ℤ) : ℝ) • P.exi_138 := by
  funext x
  simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  push_cast
  ring

private theorem target_succ (A : Int_103 k K n) (P : weighted_sum_condition K) (a : Fin A.N → Fin n → ℕ) {R : Subalgebra k K}
    (U : BoundaryClosedFlags (TorusCoordinateRealization R) n) (c M j e r : ℕ) :
    transcendental_reciprocal_coprime A U c (integral_polynomial_coefficient A a) + target A P a U c M j e r = target A P a U c (M + 1) j e r := by
  funext x
  simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem valuation_differential_submodule_continuity : local_exactness_comparison := by
  intro h principal exact finite base valuation_cover_family k K _ _ _ _ n c P A a l R U h_loc_15316 h_loc_1676 hvol hlead h_loc_8030 hunit h_loc_17422
    hm B hn h_loc_21134 dif_105 h_loc_7943
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨hme_109, h_loc_15676, N, b, T, infinite_place_bounds_1, ψ, σ, a₀, h_loc_16461, h_loc_18644, hle, hle', hθ, h_arg_10404, h_arg_12077, hT⟩ :=
    valuation_cover_family k K (n + 1) c P A a l R U h_loc_15316 h_loc_1676 hvol hlead h_loc_8030 hunit h_loc_17422 hm
  set κ := transcendental_reciprocal_coprime A U c (integral_polynomial_coefficient A a)
  have h_loc_8305 : U.radial_contraction_and_connected := h_loc_17422.matrix_bound_of_analytic_bound
  have h_loc_16687 : U.radial_contraction_condition := h_loc_8305.1
  obtain ⟨-, -, -, -, -, -, hα, -, h_loc_3113⟩ := h.exists_bihomogeneous_coordinates.germ_control_of_bounded_norm (n + 1) (TorusCoordinateRealization R) U h_loc_16687
  have hcovers : field_coordinate_relations U T := h_loc_18644.covers
  have h_loc_10680 : U.IsMeromorphicUnitAtCusp κ := meromorphic_unit_of_separated_basis_1 _ hα h_arg_12077
  have h_loc_18573 : U.IsMeromorphicUnitAtCusp ((P.m : ℝ) • ψ) := meromorphic_unit_of_separated_basis_1 _ hα h_arg_10404
  have h_loc_10797 : U.IsMeromorphicUnitAtCusp ψ := by
    have hψ : ψ = (P.m : ℝ)⁻¹ • ((P.m : ℝ) • ψ) := by
      rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
    rw [hψ]
    exact Submodule.smul_mem _ _ h_loc_18573
  have h_loc_6538 : U.IsMeromorphicUnitAtCusp P.θ :=
    Submodule.sub_mem _ (meromorphic_unit_of_separated_basis_2 (hme_109 2)) (meromorphic_unit_of_separated_basis_2 (hme_109 3))
  have h_loc_4909 : ∀ v, U.IsMeromorphicUnitAtCusp (U.exists_iterate_close_to_constant ((P.m : ℝ) • ψ) κ v) := fun v =>
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (meromorphic_unit_of_separated_basis_2 hα))
      (Submodule.smul_mem _ _ h_loc_18573)) (Submodule.smul_mem _ _ h_loc_10680)
  have h_loc_10347 : ∀ M j e r, U.IsMeromorphicUnitAtCusp (target A P a U c M j e r) := fun M j e r =>
    Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ h_loc_10680)
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ (meromorphic_unit_of_separated_basis_2 (hme_109 0)) (meromorphic_unit_of_separated_basis_2 (hme_109 1)))))
      (Submodule.smul_mem _ _ (meromorphic_unit_of_separated_basis_2 (hme_109 4)))) (Submodule.smul_mem _ _ (meromorphic_unit_of_separated_basis_2 h_loc_15676))
  have h_loc_285 : ∀ v γ, (T γ).ideal_character_condition (U.exists_iterate_close_to_constant ((P.m : ℝ) • ψ) κ v) := by
    intro v γ
    have h_loc_6512 : U.exists_iterate_close_to_constant ((P.m : ℝ) • ψ) κ v =
        0 + ((v.1 : ℤ) : ℝ) • U.α + ((v.2.1 : ℤ) : ℝ) • ((P.m : ℝ) • ψ) + ((v.2.2 : ℤ) : ℝ) • κ := by
      simp [BoundaryClosedFlags.exists_iterate_close_to_constant]
    rw [h_loc_6512]
    exact ideal_character_add_smul principal U _ (ideal_character_add_smul principal U _
      (ideal_character_add_smul principal U _ (ideal_character_zero principal U _) (hT γ).2.2.1) (hT γ).2.2.2.1)
      (hT γ).2.2.2.2.1
  have h_loc_17665 : ∀ M j e r γ, (T γ).ideal_character_condition (target A P a U c M j e r) := by
    intro M j e r γ
    have hγ := hT γ
    rw [target_increment_formula]
    refine ideal_character_add_smul principal U _ (ideal_character_add_smul principal U _ (ideal_character_add_smul principal U _
      (ideal_character_add_smul principal U _ (ideal_character_add_smul principal U _ (ideal_character_zero principal U _)
      hγ.2.2.2.2.1) (hγ.2.2.2.2.2.2 0)) (hγ.2.2.2.2.2.2 1)) (hγ.2.2.2.2.2.2 4)) hγ.2.2.2.2.2.1
  have h_mem_573 : ∀ Λ, ContinuousOn Λ U.Ω → (∀ γ, (T γ).ideal_character_condition Λ) → B.boundary_flag_growth_condition U κ Λ := fun Λ hΛ hle_115 =>
    h.evaluation_at_injective_places (n + 1) N (TorusCoordinateRealization R) U B T P.θ κ Λ (fun γ => a (b γ)) h_loc_8305 hcovers (h_loc_3113 κ h_loc_10680).1 hΛ
      (fun γ => ⟨(hT γ).1, hle_115 γ, (hT γ).2.1⟩) dif_105
  have hlo_122 : B.BoundaryBundleData U ψ κ P.θ P.m :=
    { matrix_bound_of_analytic_bound := h_loc_8305
      pos := hm
      bound := h.bound (n + 1) (TorusCoordinateRealization R) U B ψ h_loc_16687 h_loc_10797
        (((principal (n + 1) (TorusCoordinateRealization R) U P.ψ ψ).2.2.2 hle').2.2 hle B h_loc_21134)
      meromorphic_continuity := h.meromorphic_continuity (n + 1) (TorusCoordinateRealization R) U B P.θ h_loc_16687 h_loc_6538 dif_105 h_loc_7943
      derivation_estimate_of_squarefree := h.derivation_estimate_of_squarefree (n + 1) N (TorusCoordinateRealization R) U B T P.θ (fun γ => a (b γ)) h_loc_8305 hcovers (fun γ => (hT γ).1) dif_105
      free := ⟨c, h_arg_12077, h_arg_10404⟩
      boundary := ⟨⟨P.exists_embedding_transcendental_image 2, P.exists_embedding_transcendental_image 3, hme_109 2, hme_109 3, rfl⟩, hθ⟩
      finite := finite (n + 1) N (TorusCoordinateRealization R) U T P.θ κ (fun γ => a (b γ)) h_loc_8305 hcovers (h_loc_3113 _ h_loc_6538).1
        (h_loc_3113 κ h_loc_10680).1 (fun γ => ⟨(hT γ).1, (hT γ).2.1⟩)
      evaluation_at_injective_places := fun v => h_mem_573 _ (h_loc_3113 _ (h_loc_4909 v)).1 (h_loc_285 v)
      exact := ⟨_, fun v => exact (n + 1) _ N c (TorusCoordinateRealization R) U _ infinite_place_bounds_1 T σ a₀ h_loc_8305 h_loc_16461 h_loc_18644 _ (h_loc_4909 v)
        (h_loc_285 v)⟩ }
  refine ⟨fun ε hε => ?_, fun M j e r => ⟨(h_loc_3113 _ (h_loc_10347 M j e r)).1, ?_⟩⟩
  · have hpos := h.positive n P.m (TorusCoordinateRealization R) B U ψ κ P.θ hlo_122 ε hε
    obtain ⟨C, hC⟩ := hle'
    have h_loc_15971 : U.Le (κ - ψ + ε • U.α) (κ - P.ψ + ε • U.α) :=
      ⟨C, fun x hx => by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; linarith [hC x hx]⟩
    exact ((principal (n + 1) (TorusCoordinateRealization R) U _ _).2.2.2 h_loc_15971).2.1 hpos
  · rw [← target_succ]
    exact base (n + 1) (TorusCoordinateRealization R) U B κ _ h_loc_16687
      (h_mem_573 _ (h_loc_3113 _ (h_loc_10347 M j e r)).1 (h_loc_17665 M j e r))

end w_arith.PolynomialLinearAlgebra_1.Cone
