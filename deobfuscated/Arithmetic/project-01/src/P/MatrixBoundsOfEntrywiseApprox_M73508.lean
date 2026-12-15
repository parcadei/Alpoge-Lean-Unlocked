import P.PowerBasisDifferentBound_M94213

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace scaled_corrections_mem_valuation_subring

theorem exists_common_matrix_denominator {ι : Type} [Fintype ι] (q : ι → ℚ) : ∃ F : ℕ, 0 < F ∧ ∃ r : ι → ℤ, ∀ i, (F : ℚ) * q i = r i := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, ?_⟩
  have : ∀ i, ∃ r : ℤ, ((∏ i, (q i).den : ℕ) : ℚ) * q i = r := fun i => by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    refine ⟨k * (q i).num, ?_⟩
    rw [hk]; push_cast
    rw [← Rat.mul_den_eq_num]; ring
  choose r hr using this
  exact ⟨r, hr⟩
theorem den_mul_matrix_eq_one (A : upper_half_plane_relation g ℚ) : ∃ D : ℕ, 0 < D ∧ ∃ B : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension B = (D : ℚ) • A := by
  obtain ⟨F, hF, r, hr⟩ := exists_common_matrix_denominator fun p : power_series_order_ideal g × power_series_order_ideal g => A p.1 p.2
  exact ⟨F, hF, Matrix.of fun i j => r (i, j), by ext i j; exact (hr (i, j)).symm⟩
theorem integral_matrix_transform_injective {A B : upper_half_plane_relation g ℤ} (h : exists_derivation_over_algebraic_extension A = exists_derivation_over_algebraic_extension B) : A = B := by
  ext i j; exact Int.cast_injective (α := ℚ) (congrFun (congrFun h i) j)
theorem derivation_extension_subadditive (A B : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (A + B) = exists_derivation_over_algebraic_extension A + exists_derivation_over_algebraic_extension B := by ext i j; simp [exists_derivation_over_algebraic_extension]
theorem matrix_extension_sub (A B : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (A - B) = exists_derivation_over_algebraic_extension A - exists_derivation_over_algebraic_extension B := by ext i j; simp [exists_derivation_over_algebraic_extension]
theorem rational_matrix_int_smul (n : ℤ) (A : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (n • A) = (n : ℚ) • exists_derivation_over_algebraic_extension A := by
  ext i j; simp only [exists_derivation_over_algebraic_extension, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
theorem transform_finset_sum {ι : Type} (s : Finset ι) (A : ι → upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (∑ i ∈ s, A i) = ∑ i ∈ s, exists_derivation_over_algebraic_extension (A i) := by
  ext i j; simp [exists_derivation_over_algebraic_extension, Matrix.sum_apply]
theorem cast_sub_smul_eq {N : ℕ} {A B : upper_half_plane_relation g ℤ} (h : congruent_at_prime N A B) : ∃ Z : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension A - (N : ℚ) • exists_derivation_over_algebraic_extension Z = exists_derivation_over_algebraic_extension B := by
  choose z hz using h
  refine ⟨Matrix.of z, ?_⟩
  ext i j
  have := congrArg (Int.cast : ℤ → ℚ) (hz i j)
  simp only [Matrix.sub_apply] at this
  push_cast at this
  simp only [exists_derivation_over_algebraic_extension, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  linarith
theorem scaled_derivation_eq_weighted_sum (φ : Module.Dual ℚ (upper_half_plane_relation g ℚ)) : ∃ F : ℕ, 0 < F ∧ ∃ r : power_series_order_ideal g × power_series_order_ideal g → ℤ,
    ∀ Z : upper_half_plane_relation g ℤ, (F : ℚ) * φ (exists_derivation_over_algebraic_extension Z) = (∑ p, r p * Z p.1 p.2 : ℤ) := by
  obtain ⟨F, hF, r, hr⟩ := exists_common_matrix_denominator fun p : power_series_order_ideal g × power_series_order_ideal g => φ (Matrix.single p.1 p.2 1)
  refine ⟨F, hF, r, fun Z => ?_⟩
  have : exists_derivation_over_algebraic_extension Z = ∑ p : power_series_order_ideal g × power_series_order_ideal g, (Z p.1 p.2 : ℚ) • Matrix.single p.1 p.2 (1 : ℚ) := by
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [Matrix.matrix_eq_sum_single (exists_derivation_over_algebraic_extension Z)]
    simp [exists_derivation_over_algebraic_extension]
  rw [this, map_sum, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, ← hr p, smul_eq_mul]; ring

theorem mab_100 (finite_matrix_property_holds_1 : polynomial_comparison_principle_1) (PP : Set ((upper_half_plane_relation g ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ) × Submodule ℚ (upper_half_plane_relation g ℚ))) (a : ℕ → upper_half_plane_relation g ℤ)
    (h : ∀ p ∈ PP, ∃ E : ℕ, 0 < E ∧ ∀ N : ℕ, 0 < N → ∃ Z : upper_half_plane_relation g ℤ,
      (E : ℚ) • p.1 (exists_derivation_over_algebraic_extension (a N)) - (N : ℚ) • exists_derivation_over_algebraic_extension Z ∈ p.2) :
    ∃ D : ℕ, 0 < D ∧ ∀ N, 0 < N → ∃ B, (∀ p ∈ PP, p.1 (exists_derivation_over_algebraic_extension B) ∈ p.2) ∧ congruent_at_prime N (a (D * N)) B := by
  let Φ : Set (Module.Dual ℚ (upper_half_plane_relation g ℚ)) := {φ | ∃ p ∈ PP, ∃ l ∈ p.2.dualAnnihilator, φ = l ∘ₗ p.1}
  obtain ⟨T, hT, eT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset Φ).1
    (IsNoetherian.noetherian (Submodule.span ℚ Φ))
  have row : ∀ φ : T, ∃ F : ℕ, 0 < F ∧ ∃ r : power_series_order_ideal g × power_series_order_ideal g → ℤ,
      (∀ Z : upper_half_plane_relation g ℤ, (F : ℚ) * φ.1 (exists_derivation_over_algebraic_extension Z) = (∑ p, r p * Z p.1 p.2 : ℤ)) ∧
      ∀ N : ℕ, 0 < N → (N : ℤ) ∣ ∑ p, r p * a N p.1 p.2 := by
    intro φ
    obtain ⟨p, hp, l, hl, e⟩ := hT φ.2
    obtain ⟨E, hE, int_109⟩ := h p hp
    obtain ⟨F, hF, r, hr⟩ := scaled_derivation_eq_weighted_sum φ.1
    obtain ⟨F', hF', r', hr'⟩ := scaled_derivation_eq_weighted_sum l
    have k : ∀ Z : upper_half_plane_relation g ℤ, ((E * F' * F : ℕ) : ℚ) * φ.1 (exists_derivation_over_algebraic_extension Z) =
        (∑ p, ((E * F' : ℕ) * r p) * Z p.1 p.2 : ℤ) := fun Z => by
      simp only [mul_assoc ((E * F' : ℕ) : ℤ), ← Finset.mul_sum]
      rw [Int.cast_mul, ← hr Z]; push_cast; ring
    refine ⟨E * F' * F, by positivity, fun p => (E * F' : ℕ) * r p, k, fun N hN => ?_⟩
    obtain ⟨Z, int_109⟩ := int_109 N hN
    have z := (Submodule.mem_dualAnnihilator l).1 hl _ int_109
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at z
    refine ⟨F * ∑ p, r' p * Z p.1 p.2, Int.cast_injective (α := ℚ) ?_⟩
    rw [← k, Int.cast_mul, Int.cast_mul, ← hr' Z, e, LinearMap.comp_apply]
    push_cast
    linear_combination ((F' : ℚ) * F) * z
  choose F hF r hr hd using row
  obtain ⟨D, hD, hy⟩ := finite_matrix_property_holds_1 (power_series_order_ideal g × power_series_order_ideal g) T (Matrix.of r)
  refine ⟨D, hD, fun N hN => ?_⟩
  obtain ⟨y, frame_residual, derivation_expansion_with_integral_remainder⟩ := hy N (fun p => a (D * N) p.1 p.2) fun i => hd i (D * N) (Nat.mul_pos hD hN)
  refine ⟨Matrix.of fun i j => y (i, j), fun p hp => ?_, fun i j => derivation_expansion_with_integral_remainder (i, j)⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff p.2 _).1 fun l hl => ?_
  have m : l ∘ₗ p.1 ∈ Submodule.span ℚ (T : Set (Module.Dual ℚ (upper_half_plane_relation g ℚ))) :=
    eT ▸ Submodule.subset_span ⟨p, hp, l, hl, rfl⟩
  have : ∀ φ ∈ Submodule.span ℚ (T : Set (Module.Dual ℚ (upper_half_plane_relation g ℚ))),
      φ (exists_derivation_over_algebraic_extension (Matrix.of fun i j => y (i, j))) = 0 := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      have e := hr ⟨φ, hφ⟩ (Matrix.of fun i j => y (i, j))
      have e0 : (∑ p, r ⟨φ, hφ⟩ p * y p : ℤ) = 0 := congrFun frame_residual ⟨φ, hφ⟩
      simp only [Matrix.of_apply, Prod.mk.eta, e0, Int.cast_zero] at e
      exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 (hF _).ne')
    | zero => rfl
    | add _ _ _ _ a b => rw [LinearMap.add_apply, a, b, add_zero]
    | smul _ _ _ a => rw [LinearMap.smul_apply, a, smul_zero]
  exact this _ m

theorem map_matrix_symplectic_form {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : f.mapMatrix (J (Fin g) R) = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, Matrix.one_apply, apply_ite f]
theorem finite_span_of_bounded_images {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : upper_half_plane_relation g R) :
    f.mapMatrix (Aᵀ * J (Fin g) R + J (Fin g) R * A) =
      (f.mapMatrix A)ᵀ * J (Fin g) S + J (Fin g) S * f.mapMatrix A := by
  rw [map_add, map_mul, map_mul, map_matrix_symplectic_form]; rfl
theorem place_specialization_cast_iff {A : upper_half_plane_relation g ℤ} : PlaceSpecialization (exists_derivation_over_algebraic_extension A) ↔ PlaceSpecialization A := by
  have := finite_span_of_bounded_images (Int.castRingHom ℚ) A
  constructor
  · intro h; exact integral_matrix_transform_injective (this.trans (h.trans (by ext i j; simp [exists_derivation_over_algebraic_extension])))
  · intro h; unfold PlaceSpecialization at h; rw [h, map_zero] at this; exact this.symm
theorem place_specialization_power (N : ℕ) {A : upper_half_plane_relation g ℤ} (h : PlaceSpecialization A) : PlaceSpecialization (pow_100 N A) := by
  have := finite_span_of_bounded_images (Int.castRingHom (ZMod N)) A
  unfold PlaceSpecialization at h; rw [h, map_zero] at this; exact this.symm
theorem place_specialization_mul_1 {R : Type} [CommRing R] {u v A : upper_half_plane_relation g R} {k : ℤ} (h : u * v = 1)
    (hu : uᵀ * J (Fin g) R * u = k • J (Fin g) R) (hA : PlaceSpecialization A) : PlaceSpecialization (u * A * v) := by
  have h' : vᵀ * uᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  have : (u * A * v)ᵀ * J (Fin g) R + J (Fin g) R * (u * A * v) =
      vᵀ * (Aᵀ * (uᵀ * J (Fin g) R * u) + uᵀ * J (Fin g) R * u * A) * v := by
    simp only [transpose_mul, mul_add, add_mul, mul_assoc, h, mul_one]
    rw [← mul_assoc vᵀ uᵀ, h', one_mul]
  unfold PlaceSpecialization at *
  rw [this, hu, mul_smul_comm, smul_mul_assoc, ← smul_add, hA, smul_zero, mul_zero, zero_mul]
theorem place_specialization_mul {ρ : ℂ ≃+* ℂ} {a b : WittCoordinateLift g} {u : ℕ → upper_half_plane_relation g ℤ} (m : GaloisLevelCompatibility ρ a b u) {N : ℕ} (hN : 0 < N)
    {v A : upper_half_plane_relation g ℤ} (h : congruent_at_prime N (u N * v) 1) (hA : PlaceSpecialization A) : PlaceSpecialization (pow_100 N (u N * A * v)) := by
  obtain ⟨k, -, c⟩ := m.mul N hN
  have e := congruent_iff_eq_add_smul.1 c
  have e' := congruent_iff_eq_add_smul.1 h
  have j : pow_100 N (J (Fin g) ℤ) = J (Fin g) (ZMod N) := map_matrix_symplectic_form _
  rw [map_mul, map_mul, map_zsmul, j] at e
  rw [map_mul, map_one] at e'
  rw [map_mul, map_mul]
  exact place_specialization_mul_1 e' e (place_specialization_power N hA)
theorem symplectic_projection_condition {R : Type} [CommRing R] (W : upper_half_plane_relation g R) : PlaceSpecialization (W + J (Fin g) R * Wᵀ * J (Fin g) R) := by
  unfold PlaceSpecialization
  simp only [transpose_add, transpose_mul, transpose_transpose, J_transpose, add_mul, mul_add, neg_mul, mul_neg,
    neg_neg, mul_assoc, J_squared, mul_one]
  rw [← mul_assoc (J (Fin g) R) (J (Fin g) R), J_squared]; simp
theorem symplectic_transpose_eq_self {R : Type} [CommRing R] {W : upper_half_plane_relation g R} (h : PlaceSpecialization W) : J (Fin g) R * Wᵀ * J (Fin g) R = W := by
  rw [mul_assoc, eq_neg_of_add_eq_zero_left h, mul_neg, ← mul_assoc, J_squared]; simp
def exists_integral_commutator_expansion (Y : upper_half_plane_relation g ℚ) : upper_half_plane_relation g ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ := LinearMap.mulRight ℚ Y - LinearMap.mulLeft ℚ Y
def submodule_bound_of_analytic_estimates (g : ℕ) : upper_half_plane_relation g ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ :=
  LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin g) ℚ)
theorem commutator_eq_1 (Y A : upper_half_plane_relation g ℚ) : exists_integral_commutator_expansion Y A = A * Y - Y * A := rfl
theorem symplectic_linearization_eq (A : upper_half_plane_relation g ℚ) : submodule_bound_of_analytic_estimates g A = Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A := rfl
theorem scaled_derivation_mem_bot {N : ℕ} {A : upper_half_plane_relation g ℤ} (h : PlaceSpecialization (pow_100 N A)) :
    ∃ Z : upper_half_plane_relation g ℤ, ((1 : ℕ) : ℚ) • submodule_bound_of_analytic_estimates g (exists_derivation_over_algebraic_extension A) - (N : ℚ) • exists_derivation_over_algebraic_extension Z ∈ (⊥ : Submodule ℚ (upper_half_plane_relation g ℚ)) := by
  have : congruent_at_prime N (Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A) 0 :=
    congruent_iff_eq_add_smul.2 ((finite_span_of_bounded_images (Int.castRingHom (ZMod N)) A).trans (h.trans (map_zero _).symm))
  obtain ⟨Z, int_109⟩ := cast_sub_smul_eq this
  have e : exists_derivation_over_algebraic_extension (Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A) = submodule_bound_of_analytic_estimates g (exists_derivation_over_algebraic_extension A) := finite_span_of_bounded_images (Int.castRingHom ℚ) A
  refine ⟨Z, ?_⟩
  rw [Nat.cast_one, one_smul, ← e, int_109, Submodule.mem_bot]
  ext i j; simp [exists_derivation_over_algebraic_extension]

end scaled_corrections_mem_valuation_subring
end SiegelGeometry
