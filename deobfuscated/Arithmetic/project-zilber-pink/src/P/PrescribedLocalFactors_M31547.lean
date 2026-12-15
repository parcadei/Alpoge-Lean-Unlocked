import Mathlib
import P.DisjointAverageNormDistBounds_M52385
import P.CoefficientNormEstimate_M19542
import P.ExistsCommonPolynomialDenominator_M63649
import P.PeriodCoordinateListHolds_M61749
import P.ToRealMul_M14486
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def PrescribedLocalFactors (a b : upper_half_plane_relation g ℚ) (𝔩 h_arg_6425 : Lie g) : Prop := ∀ A, A ∈ 𝔩 ↔ a * A * b ∈ h_arg_6425

private def conjugate_lie_subspace (c d : upper_half_plane_relation g ℚ) (hdc : d * c = 1) (𝔩 : Lie g) : Lie g where
  carrier := {A | c * A * d ∈ 𝔩}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, mul_add, add_mul] at *
    exact add_mem hx hy
  zero_mem' := by simp
  smul_mem' := by
    intro r x hx
    simp only [Set.mem_ofPred_eq, mul_smul_comm, smul_mul_assoc] at *
    exact 𝔩.smul_mem r hx
  lie_mem' := by
    intro x y hx hy
    have hl := 𝔩.lie_mem hx hy
    simp only [Set.mem_ofPred_eq, Ring.lie_def] at *
    convert hl using 1
    simp only [mul_sub, sub_mul, mul_assoc]
    congr 2 <;> simp only [← mul_assoc d c, hdc, one_mul, ← mul_assoc]

private lemma prescribed_factors_conjugate_lie (a b : upper_half_plane_relation g ℚ) (hba : b * a = 1) (h_arg_6425 : Lie g) :
    PrescribedLocalFactors a b (conjugate_lie_subspace a b hba h_arg_6425) h_arg_6425 := fun _ => Iff.rfl

private lemma prescribed_local_factors_symm {a b : upper_half_plane_relation g ℚ} (hab : a * b = 1) {𝔩 h_arg_6425 : Lie g}
    (h : PrescribedLocalFactors a b 𝔩 h_arg_6425) : PrescribedLocalFactors b a h_arg_6425 𝔩 := by
  intro B
  rw [h]
  have : a * (b * B * a) * b = B := by
    simp only [← mul_assoc, hab, one_mul]
    rw [mul_assoc, hab, mul_one]
  rw [this]

private lemma analytic_evaluation_uniqueness {a b : upper_half_plane_relation g ℚ} (hab : a * b = 1) (hba : b * a = 1) (𝔩 : Lie g) :
    ∃ h_arg_6425, PrescribedLocalFactors a b 𝔩 h_arg_6425 :=
  ⟨conjugate_lie_subspace b a hab 𝔩, prescribed_local_factors_symm hba (prescribed_factors_conjugate_lie b a hab 𝔩)⟩

private lemma to_real_mul (A B : upper_half_plane_relation g ℚ) : toR (A * B) = toR A * toR B :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private lemma to_real_one : toR (1 : upper_half_plane_relation g ℚ) = 1 :=
  Matrix.map_one _ Rat.cast_zero Rat.cast_one

private lemma to_real_mul_eq_one {a b : upper_half_plane_relation g ℚ} (hab : a * b = 1) : toR a * toR b = 1 := by
  rw [← to_real_mul, hab, to_real_one]

private lemma sandwich_mem_derivation_residue_set {a b : upper_half_plane_relation g ℚ} {𝔩 h_arg_6425 : Lie g} (h : PrescribedLocalFactors a b 𝔩 h_arg_6425) {Y : upper_half_plane_relation g ℝ}
    (hY : Y ∈ derivation_residue_set 𝔩) : toR a * Y * toR b ∈ derivation_residue_set h_arg_6425 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' : a * A * b ∈ h_arg_6425 := (h A).1 hA
    have : toR a * A.map (Rat.cast : ℚ → ℝ) * toR b = toR (a * A * b) := by
      rw [to_real_mul, to_real_mul]; rfl
    rw [this]
    exact Submodule.subset_span ⟨_, hA', rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ r hx

private lemma mem_residue_set_iff_conjugate {a b : upper_half_plane_relation g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 h_arg_6425 : Lie g}
    (h : PrescribedLocalFactors a b 𝔩 h_arg_6425) (Y : upper_half_plane_relation g ℝ) : Y ∈ derivation_residue_set 𝔩 ↔ toR a * Y * toR b ∈ derivation_residue_set h_arg_6425 := by
  refine ⟨sandwich_mem_derivation_residue_set h, fun hY => ?_⟩
  have := sandwich_mem_derivation_residue_set (prescribed_local_factors_symm hab h) hY
  have h_loc_11864 := to_real_mul_eq_one hba
  rwa [← mul_assoc, ← mul_assoc, h_loc_11864, one_mul, mul_assoc, h_loc_11864, mul_one] at this

private lemma place_specialization_conjugate {a b : upper_half_plane_relation g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {A : upper_half_plane_relation g ℚ} (hA : PlaceSpecialization A) : PlaceSpecialization (a * A * b) := by
  have blo_104 : aᵀ * J (Fin g) ℚ * a = J (Fin g) ℚ := SymplecticGroup.mem_iff'.1 ha
  have hbt : bᵀ * aᵀ = 1 := by rw [← transpose_mul, hab, transpose_one]
  unfold PlaceSpecialization at hA ⊢
  have key : aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a = 0 := by
    have e1 : aᵀ * (a * A * b)ᵀ = Aᵀ * aᵀ := by
      rw [← transpose_mul, ← transpose_mul, mul_assoc, mul_assoc, hba, mul_one]
    have e2 : (a * A * b) * a = a * A := by rw [mul_assoc, hba, mul_one]
    calc aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a
        = (aᵀ * (a * A * b)ᵀ) * J (Fin g) ℚ * a + aᵀ * J (Fin g) ℚ * ((a * A * b) * a) := by
          simp only [mul_add, add_mul, mul_assoc]
      _ = Aᵀ * (aᵀ * J (Fin g) ℚ * a) + (aᵀ * J (Fin g) ℚ * a) * A := by
          rw [e1, e2]; simp only [mul_assoc]
      _ = 0 := by rw [blo_104, hA]
  calc (a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)
      = bᵀ * (aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a) * b := by
        rw [← mul_assoc bᵀ, ← mul_assoc bᵀ, hbt, one_mul, mul_assoc _ a b, hab, mul_one]
    _ = 0 := by rw [key, mul_zero, zero_mul]

private def upper_half_plane_linear_equiv {K : Type} [Field K] (a b : upper_half_plane_relation g K) (hab : a * b = 1) (hba : b * a = 1) :
    upper_half_plane_relation g K ≃ₗ[K] upper_half_plane_relation g K where
  toFun Y := a * Y * b
  invFun Y := b * Y * a
  map_add' x y := by simp only [mul_add, add_mul]
  map_smul' r x := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
  left_inv x := by
    simp only [← mul_assoc, hba, one_mul]
    rw [mul_assoc, hba, mul_one]
  right_inv x := by
    simp only [← mul_assoc, hab, one_mul]
    rw [mul_assoc, hab, mul_one]

private lemma finrank_eq_of_equiv {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] V) (p q : Submodule K V) (h : ∀ x, x ∈ p ↔ e x ∈ q) :
    Module.finrank K q = Module.finrank K p := by
  have : p.map (e : V →ₗ[K] V) = q := by
    ext x
    rw [Submodule.mem_map_equiv, h, LinearEquiv.apply_symm_apply]
  rw [← this]
  exact LinearEquiv.finrank_map_eq e p

private lemma mem_tangent_space_iff_mul {A B : upper_half_plane_relation g ℝ} (hBA : B * A = 1) {τ τ' : WittCoordinateLift g}
    (hcx : complex_of_rooted_direction_system τ' = A * complex_of_rooted_direction_system τ * B) (Y : upper_half_plane_relation g ℝ) : Y ∈ dist_le_of_approximates_linear τ ↔ A * Y * B ∈ dist_le_of_approximates_linear τ' := by
  simp only [dist_le_of_approximates_linear, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, hcx]
  have e : A * complex_of_rooted_direction_system τ * B * (A * Y * B) + A * Y * B * (A * complex_of_rooted_direction_system τ * B) =
      A * (complex_of_rooted_direction_system τ * Y + Y * complex_of_rooted_direction_system τ) * B := by
    simp only [mul_add, add_mul, mul_assoc]
    congr 2 <;> simp only [← mul_assoc B A, hBA, one_mul, ← mul_assoc]
  rw [e]
  constructor
  · intro h0; rw [h0, mul_zero, zero_mul]
  · intro h0
    have := congrArg (fun Z => B * Z * A) h0
    simpa only [← mul_assoc, hBA, one_mul, mul_assoc _ B A, mul_zero, zero_mul, mul_one] using this

private lemma conjugate_mul_conjugate {K : Type} [Field K] {A B : upper_half_plane_relation g K} (hBA : B * A = 1) (X Y : upper_half_plane_relation g K) :
    A * X * B * (A * Y * B) = A * (X * Y) * B := by
  simp only [mul_assoc]
  rw [← mul_assoc B A, hBA, one_mul]

private lemma conjugation_cancel_of_mul_eq_one {K : Type} [Field K] {A B : upper_half_plane_relation g K} (hAB : A * B = 1) (X : upper_half_plane_relation g K) :
    A * (B * X * A) * B = X := by
  simp only [← mul_assoc, hAB, one_mul]
  rw [mul_assoc, hAB, mul_one]

private lemma invariant_matrix_of_lie_action {K : Type} [Field K] {A B : upper_half_plane_relation g K} (hBA : B * A = 1) (X : upper_half_plane_relation g K) :
    (A * X * B).trace = X.trace := by
  rw [trace_mul_comm, ← mul_assoc, hBA, one_mul]

private lemma to_real_mul_three (a b X : upper_half_plane_relation g ℚ) : toR (a * X * b) = toR a * toR X * toR b := by
  rw [to_real_mul, to_real_mul]

private lemma valuation_bound_invariant_1 {a b : upper_half_plane_relation g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 h_arg_6425 : Lie g}
    (h : PrescribedLocalFactors a b 𝔩 h_arg_6425) {τ τ' : WittCoordinateLift g} (hcx : complex_of_rooted_direction_system τ' = toR a * complex_of_rooted_direction_system τ * toR b) :
    dyadic_quadratic_valuation_bound h_arg_6425 τ' = dyadic_quadratic_valuation_bound 𝔩 τ := by
  unfold dyadic_quadratic_valuation_bound
  rw [finrank_eq_of_equiv (upper_half_plane_linear_equiv (toR a) (toR b) (to_real_mul_eq_one hab) (to_real_mul_eq_one hba))
    (derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ) (derivation_residue_set h_arg_6425 ⊓ dist_le_of_approximates_linear τ')]
  intro Y
  rw [Submodule.mem_inf, Submodule.mem_inf, mem_residue_set_iff_conjugate hab hba h Y, mem_tangent_space_iff_mul (to_real_mul_eq_one hba) hcx Y]
  rfl

private lemma finrank_eq_of_local_factors {a b : upper_half_plane_relation g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 h_arg_6425 : Lie g}
    (h : PrescribedLocalFactors a b 𝔩 h_arg_6425) : Module.finrank ℚ h_arg_6425 = Module.finrank ℚ 𝔩 :=
  finrank_eq_of_equiv (upper_half_plane_linear_equiv a b hab hba) 𝔩.toSubmodule h_arg_6425.toSubmodule h

private lemma mem_lie_closure_iff (τ : WittCoordinateLift g) (A : upper_half_plane_relation g ℚ) : A ∈ subobject_of_weighted_submodule τ ↔ ∀ 𝔥 : Lie g, complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔥 → A ∈ 𝔥 := by
  rw [subobject_of_weighted_submodule, ← SetLike.mem_coe, LieSubalgebra.coe_sInf]
  simp

private lemma weighted_subobject_conjugacy {a b : upper_half_plane_relation g ℚ} (hab : a * b = 1) (hba : b * a = 1) {τ τ' : WittCoordinateLift g}
    (hcx : complex_of_rooted_direction_system τ' = toR a * complex_of_rooted_direction_system τ * toR b) : PrescribedLocalFactors a b (subobject_of_weighted_submodule τ) (subobject_of_weighted_submodule τ') := by
  intro A
  rw [mem_lie_closure_iff, mem_lie_closure_iff]
  constructor
  · intro hA h_arg_9587 h_arg_13270
    have hc := prescribed_factors_conjugate_lie a b hba h_arg_9587
    exact (hc A).1 (hA _ ((mem_residue_set_iff_conjugate hab hba hc _).2 (hcx ▸ h_arg_13270)))
  · intro hA 𝔥 h_mem_1809
    obtain ⟨h_arg_9587, hc⟩ := analytic_evaluation_uniqueness hab hba 𝔥
    exact (hc A).2 (hA h_arg_9587 (hcx ▸ sandwich_mem_derivation_residue_set hc h_mem_1809))

private lemma symplectic_conjugation_compatibility {a b : upper_half_plane_relation g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ)
    (hb : b ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1) (hba : b * a = 1) {τ τ' : WittCoordinateLift g}
    (hτ' : τ' ∈ exi_130 g) (hcx : complex_of_rooted_direction_system τ' = toR a * complex_of_rooted_direction_system τ * toR b) (hτ : complex_matrix_function_condition τ) : complex_matrix_function_condition τ' := by
  obtain ⟨-, t, ht, commute_adjoin_of_commute_pow⟩ := hτ
  refine ⟨hτ', a * t * b, place_specialization_conjugate ha hab hba ht, fun A hA h_loc_14065 => ?_⟩
  have h_ne_zero_861 : PlaceSpecialization (b * A * a) := place_specialization_conjugate hb hba hab hA
  have hcomm : b * A * a * t = t * (b * A * a) := by
    calc b * A * a * t = b * (A * (a * t * b)) * a := by simp only [mul_assoc, hba, mul_one]
      _ = b * ((a * t * b) * A) * a := by rw [h_loc_14065]
      _ = t * (b * A * a) := by
        simp only [mul_assoc]
        rw [← mul_assoc b a, hba, one_mul]
  have h0 := commute_adjoin_of_commute_pow _ h_ne_zero_861 hcomm
  have hA : toR A = toR a * toR (b * A * a) * toR b := by
    rw [← to_real_mul_three, conjugation_cancel_of_mul_eq_one hab]
  rw [hcx, hA, conjugate_mul_conjugate (to_real_mul_eq_one hba), conjugate_mul_conjugate (to_real_mul_eq_one hba), h0]

private lemma germ_value_mul (A B : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (A * B) = exists_derivation_over_algebraic_extension A * exists_derivation_over_algebraic_extension B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma extension_map_one : exists_derivation_over_algebraic_extension (1 : upper_half_plane_relation g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma exists_compatible_subalgebra {a b : upper_half_plane_relation g ℤ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 h_arg_6425 : Lie g}
    (h : PrescribedLocalFactors (exists_derivation_over_algebraic_extension a) (exists_derivation_over_algebraic_extension b) 𝔩 h_arg_6425) (N : ℕ) (hN : subalgebra_compatibility (𝔩 : Set (upper_half_plane_relation g ℚ)) N) :
    subalgebra_compatibility (h_arg_6425 : Set (upper_half_plane_relation g ℚ)) N := by
  have h_loc_22431 : exists_derivation_over_algebraic_extension a * exists_derivation_over_algebraic_extension b = 1 := by rw [← germ_value_mul, hab, extension_map_one]
  have h_loc_9401 : exists_derivation_over_algebraic_extension b * exists_derivation_over_algebraic_extension a = 1 := by rw [← germ_value_mul, hba, extension_map_one]
  obtain ⟨hN, hD⟩ := hN
  refine ⟨hN, fun A => ?_⟩
  obtain ⟨B₀, hB₀, hY⟩ := hD (b * A * a)
  refine ⟨a * B₀ * b, ?_, fun Y hY' => ?_⟩
  · rw [germ_value_mul, germ_value_mul]
    exact (h _).1 hB₀
  · have h_mem_2286 : exists_derivation_over_algebraic_extension b * Y * exists_derivation_over_algebraic_extension a ∈ 𝔩 := (prescribed_local_factors_symm h_loc_22431 h Y).1 hY'
    have e₁ : exists_derivation_over_algebraic_extension a * ((N : ℚ) • exists_derivation_over_algebraic_extension (b * A * a) - exists_derivation_over_algebraic_extension B₀) * exists_derivation_over_algebraic_extension b =
        (N : ℚ) • exists_derivation_over_algebraic_extension A - exists_derivation_over_algebraic_extension (a * B₀ * b) := by
      simp only [germ_value_mul]
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, conjugation_cancel_of_mul_eq_one h_loc_22431]
    have e : ((N : ℚ) • exists_derivation_over_algebraic_extension A - exists_derivation_over_algebraic_extension (a * B₀ * b)) * Y = exists_derivation_over_algebraic_extension a *
        ((((N : ℚ) • exists_derivation_over_algebraic_extension (b * A * a) - exists_derivation_over_algebraic_extension B₀) * (exists_derivation_over_algebraic_extension b * Y * exists_derivation_over_algebraic_extension a))) * exists_derivation_over_algebraic_extension b := by
      rw [← conjugate_mul_conjugate h_loc_9401, e₁, conjugation_cancel_of_mul_eq_one h_loc_22431]
    rw [e, invariant_matrix_of_lie_action h_loc_9401]
    exact hY _ h_mem_2286

private lemma upper_half_plane_condition_transport {a b : upper_half_plane_relation g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 h_arg_6425 : Lie g} (h : PrescribedLocalFactors a b 𝔩 h_arg_6425) (commuting_matrix_polynomial_relation : upper_half_plane_condition_1 𝔩) : upper_half_plane_condition_1 h_arg_6425 := by
  intro B hB
  have := place_specialization_conjugate ha hab hba (commuting_matrix_polynomial_relation _ ((prescribed_local_factors_symm hab h B).1 hB))
  rwa [conjugation_cancel_of_mul_eq_one hab] at this

private lemma period_operator_transform {a b : upper_half_plane_relation g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 h_arg_6425 : Lie g} (h : PrescribedLocalFactors a b 𝔩 h_arg_6425) {τ τ' : WittCoordinateLift g} (hτ' : τ' ∈ exi_130 g)
    (hcx : complex_of_rooted_direction_system τ' = toR a * complex_of_rooted_direction_system τ * toR b) (hN : lie_subspace_compatible 𝔩 τ) : lie_subspace_compatible h_arg_6425 τ' := by
  obtain ⟨-, commuting_matrix_polynomial_relation, hn⟩ := hN
  refine ⟨hτ', upper_half_plane_condition_transport ha hab hba h commuting_matrix_polynomial_relation, fun B hB => ?_⟩
  have hB₀ := (prescribed_local_factors_symm hab h B).1 hB
  have hB : toR B = toR a * toR (b * B * a) * toR b := by
    rw [← to_real_mul_three, conjugation_cancel_of_mul_eq_one hab]
  have e : complex_of_rooted_direction_system τ' * toR B - toR B * complex_of_rooted_direction_system τ' =
      toR a * (complex_of_rooted_direction_system τ * toR (b * B * a) - toR (b * B * a) * complex_of_rooted_direction_system τ) * toR b := by
    rw [hcx, hB, conjugate_mul_conjugate (to_real_mul_eq_one hba), conjugate_mul_conjugate (to_real_mul_eq_one hba), mul_sub, sub_mul]
  rw [e]
  exact sandwich_mem_derivation_residue_set h (hn _ hB₀)

private lemma symplectic_period_transport {a b : upper_half_plane_relation g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 h_arg_6425 : Lie g} (h : PrescribedLocalFactors a b 𝔩 h_arg_6425) {τ τ' : WittCoordinateLift g} (hτ' : τ' ∈ exi_130 g)
    (hcx : complex_of_rooted_direction_system τ' = toR a * complex_of_rooted_direction_system τ * toR b) (hT : ultrafilter_bounded 𝔩 τ) : ultrafilter_bounded h_arg_6425 τ' := by
  refine ⟨period_operator_transform ha hab hba h hτ' hcx hT.1, fun 𝔪 h_ne_224 => ?_⟩
  have hc := prescribed_factors_conjugate_lie a b hba 𝔪
  have hle : derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ ≤ derivation_residue_set (conjugate_lie_subspace a b hba 𝔪) := by
    intro Y hY
    rw [Submodule.mem_inf] at hY
    exact (mem_residue_set_iff_conjugate hab hba hc Y).2
      (h_ne_224 (Submodule.mem_inf.2 ⟨sandwich_mem_derivation_residue_set h hY.1, (mem_tangent_space_iff_mul (to_real_mul_eq_one hba) hcx Y).1 hY.2⟩))
  intro B hB
  have := (hc _).1 (hT.2 _ hle ((prescribed_local_factors_symm hab h B).1 hB))
  rwa [conjugation_cancel_of_mul_eq_one hab] at this

private lemma symplectic_period_conjugacy {a b : upper_half_plane_relation g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 h_arg_6425 : Lie g} (h : PrescribedLocalFactors a b 𝔩 h_arg_6425) {τ τ' : WittCoordinateLift g} (hτ' : τ' ∈ exi_130 g)
    (hcx : complex_of_rooted_direction_system τ' = toR a * complex_of_rooted_direction_system τ * toR b) (hA : SmallRangeSequence 𝔩 τ) : SmallRangeSequence h_arg_6425 τ' :=
  ⟨hτ', upper_half_plane_condition_transport ha hab hba h hA.2.1, hcx ▸ sandwich_mem_derivation_residue_set h hA.2.2⟩

theorem continuous_polynomial_condition_holds_1 : continuous_polynomial_condition_36 := by
  intro g α hα
  have hu : IsUnit α.det := SymplecticGroup.symplectic_det hα
  have hab : α * α⁻¹ = 1 := mul_nonsing_inv α hu
  have hba : α⁻¹ * α = 1 := nonsing_inv_mul α hu
  have hβ : α⁻¹ ∈ symplecticGroup (Fin g) ℚ := by
    have := (⟨α, hα⟩ : symplecticGroup (Fin g) ℚ)⁻¹.2
    rwa [SymplecticGroup.coe_inv'] at this
  obtain ⟨-, -, bounded_field_representation_one, hact⟩ := nondegenerate_matrix_conditions_hold g
  have hR : (toR α)⁻¹ = toR α⁻¹ := inv_eq_right_inv (to_real_mul_eq_one hab)
  have hcx : ∀ τ ∈ exi_130 g, upper_half_plane_action α τ ∈ exi_130 g ∧ complex_of_rooted_direction_system (upper_half_plane_action α τ) = toR α * complex_of_rooted_direction_system τ * toR α⁻¹ := by
    intro τ hτ
    obtain ⟨h1, h2, -⟩ := (hact α hα).2 τ hτ
    exact ⟨h1, by rw [h2, hR]⟩
  refine ⟨analytic_evaluation_uniqueness hab hba, fun τ hτ => ?_, fun 𝔩 h_arg_6425 h => ?_⟩
  · obtain ⟨hs, hc⟩ := hcx τ hτ
    have hm := weighted_subobject_conjugacy hab hba hc
    exact ⟨hm, valuation_bound_invariant_1 hab hba hm hc, symplectic_conjugation_compatibility hα hβ hab hba hs hc⟩
  refine ⟨finrank_eq_of_local_factors hab hba h, fun γ hγ N hN => ?_, fun τ hτ => ?_⟩
  · have h1 : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have h2 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have hq : exists_derivation_over_algebraic_extension (γ⁻¹).1 = α⁻¹ := by
      rw [hγ]
      exact (inv_eq_right_inv (by rw [← germ_value_mul, h1, extension_map_one])).symm
    refine exists_compatible_subalgebra h1 h2 ?_ N hN
    rw [← hγ, hq]
    exact h
  obtain ⟨hs, hc⟩ := hcx τ hτ
  refine ⟨period_operator_transform hα hab hba h hs hc, symplectic_period_transport hα hab hba h hs hc,
    symplectic_period_conjugacy hα hab hba h hs hc, ?_, valuation_bound_invariant_1 hab hba h hc⟩
  ext τ₂
  constructor
  · rintro ⟨τ₁, ⟨hτ₁, hd⟩, rfl⟩
    obtain ⟨hs₁, hc₁⟩ := hcx τ₁ hτ₁
    refine ⟨hs₁, ?_⟩
    rw [hc₁, hc, ← sub_mul, ← mul_sub]
    exact sandwich_mem_derivation_residue_set h hd
  · rintro ⟨hτ₂, hd⟩
    obtain ⟨hs₁, -, hcomp⟩ := (hact α⁻¹ hβ).2 τ₂ hτ₂
    have heq : upper_half_plane_action α (upper_half_plane_action α⁻¹ τ₂) = τ₂ := by
      rw [← hcomp α hα, hab, (bounded_field_representation_one τ₂).1]
    refine ⟨upper_half_plane_action α⁻¹ τ₂, ⟨hs₁, ?_⟩, heq⟩
    rw [mem_residue_set_iff_conjugate hab hba h, mul_sub, sub_mul, ← (hcx _ hs₁).2, heq, ← hc]
    exact hd

end SiegelGeometry
