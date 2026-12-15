module
public import P.ExistsInvariantLeftIdentity_M93393

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness
open Ari_102 MvPolynomial w_arith.exists_symplectic_action_with_shift.Core

variable {γ Φ B : Type} {s A : ℕ}

def framed_variable_embedding (γ B : Type) (s A : ℕ) :
    MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ FramedExponentData B s A × Bool)) ℤ :=
  (rename (Sum.map id Sum.inl) :
    MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ (Fin s ⊕ FramedExponentData B s A × Bool)) ℤ).toRingHom

def framed_exponent_polynomial (g : FramedExponentData B s A) : MvPolynomial (γ ⊕ (Fin s ⊕ FramedExponentData B s A × Bool)) ℤ :=
  X (.inr (.inr (g, false)))

def framed_exponent_polynomial_1 (g : FramedExponentData B s A) : MvPolynomial (γ ⊕ (Fin s ⊕ FramedExponentData B s A × Bool)) ℤ :=
  X (.inr (.inr (g, true)))

open Classical in
def framed_exponent_polynomial_2 [Fintype B] (E : ℕ) (f : FramedExponentData B s A) :
    MvPolynomial (γ ⊕ (Fin s ⊕ FramedExponentData B s A × Bool)) ℤ :=
  ∏ g ∈ Finset.univ.erase f, (framed_exponent_polynomial g * framed_exponent_polynomial_1 g) ^ E

open Classical in
theorem framed_polynomial_eq_prod_pow [Fintype B] (E : ℕ) (f : FramedExponentData B s A) :
    (framed_exponent_polynomial f * framed_exponent_polynomial_1 f : MvPolynomial (γ ⊕ (Fin s ⊕ FramedExponentData B s A × Bool)) ℤ) ^ E * framed_exponent_polynomial_2 E f =
      ∏ g, (framed_exponent_polynomial g * framed_exponent_polynomial_1 g) ^ E := by
  unfold framed_exponent_polynomial_2
  exact Finset.mul_prod_erase _ (fun g => (framed_exponent_polynomial g * framed_exponent_polynomial_1 g) ^ E) (Finset.mem_univ f)

def framed_image_polynomial [Fintype B] (𝓜 : ProjectiveImageCriterion γ s Φ B) (A l E : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ FramedExponentData B s A × Bool)) ℤ :=
  framed_variable_embedding γ B s A 𝓜.dl ^ (l + 1) * ∏ g, (framed_exponent_polynomial g * framed_exponent_polynomial_1 g) ^ E

def framed_exponent_polynomial_3 [Fintype B] (𝓜 : ProjectiveImageCriterion γ s Φ B) (A l E : ℕ) (f : FramedExponentData B s A) (j a b : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ FramedExponentData B s A × Bool)) ℤ :=
  framed_variable_embedding γ B s A 𝓜.dl ^ (l + 1 - j) * framed_exponent_polynomial_2 E f * framed_exponent_polynomial f ^ (E - a) * framed_exponent_polynomial_1 f ^ (E - b)

theorem framed_polynomial_factor_identity [Fintype B] (𝓜 : ProjectiveImageCriterion γ s Φ B) (A l E : ℕ) (f : FramedExponentData B s A) {j a b : ℕ}
    (hj : j ≤ l + 1) (ha : a ≤ E) (hb : b ≤ E) :
    framed_variable_embedding γ B s A 𝓜.dl ^ j * framed_exponent_polynomial f ^ a * framed_exponent_polynomial_1 f ^ b * framed_exponent_polynomial_3 𝓜 A l E f j a b =
      framed_image_polynomial 𝓜 A l E := by
  rw [framed_image_polynomial, ← framed_polynomial_eq_prod_pow E f, framed_exponent_polynomial_3, mul_pow,
    ← pow_mul_pow_sub (framed_variable_embedding γ B s A 𝓜.dl) hj,
    ← pow_mul_pow_sub (framed_exponent_polynomial f : MvPolynomial (γ ⊕ (Fin s ⊕ FramedExponentData B s A × Bool)) ℤ) ha,
    ← pow_mul_pow_sub (framed_exponent_polynomial_1 f : MvPolynomial (γ ⊕ (Fin s ⊕ FramedExponentData B s A × Bool)) ℤ) hb]
  ring

theorem residue_map_lift (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ FramedExponentData B s A × Bool → S)
    (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    normalized_residue_map κ x (framed_variable_embedding γ B s A P) = normalized_residue_map κ (fun i => x (.inl i)) P := by
  show eval₂ (Int.castRingHom S) (Sum.elim (fun g => (κ g : S)) x) (rename (Sum.map id Sum.inl) P) =
    eval₂ (Int.castRingHom S) (Sum.elim (fun g => (κ g : S)) fun i => x (.inl i)) P
  rw [eval₂_rename]
  congr 1
  funext v
  cases v <;> rfl

theorem eval_framed_exponent (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ FramedExponentData B s A × Bool → S)
    (g : FramedExponentData B s A) : normalized_residue_map κ x (framed_exponent_polynomial g) = x (.inr (g, false)) :=
  eval₂_X _ _ _

theorem residue_map_framed_variable (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ FramedExponentData B s A × Bool → S)
    (g : FramedExponentData B s A) : normalized_residue_map κ x (framed_exponent_polynomial_1 g) = x (.inr (g, true)) :=
  eval₂_X _ _ _

section
variable {γ ι S : Type} [CommRing S] (κ : γ → ℤ) (x : ι → S) (Θ : S)

theorem residue_weighted_map_mul (a b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    residue_weighted_subobject κ x Θ (a * b) = residue_weighted_subobject κ x Θ a * residue_weighted_subobject κ x Θ b :=
  Polynomial.eval₂_mul _ _

theorem residue_weighted_map_const (r : MvPolynomial (γ ⊕ ι) ℤ) : residue_weighted_subobject κ x Θ (Polynomial.C r) = normalized_residue_map κ x r :=
  Polynomial.eval₂_C _ _

theorem residue_weighted_subobject_X : residue_weighted_subobject κ x Θ (Polynomial.X : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) = Θ :=
  Polynomial.eval₂_X _ _

theorem weighted_residue_pow (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (n : ℕ) :
    residue_weighted_subobject κ x Θ (a ^ n) = residue_weighted_subobject κ x Θ a ^ n :=
  Polynomial.eval₂_pow _ _ _
end

theorem weighted_residue_substitution (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ FramedExponentData B s A × Bool → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    residue_weighted_subobject κ x Θ (a.map (framed_variable_embedding γ B s A)) = residue_weighted_subobject κ (fun i => x (.inl i)) Θ a := by
  unfold residue_weighted_subobject
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun P => residue_map_lift κ x P

theorem FramedExponentData.framed_exponent_bounds (f : FramedExponentData B s A) (i : Fin s) : -(A : ℤ) ≤ f.witt_root_ceiling_bounds i ∧ f.witt_root_ceiling_bounds i ≤ A :=
  (f.2.2 i).2

theorem FramedExponentData.framed_exponent_bound_le_weight (l c W : ℕ) (f : FramedExponentData B s A) : f.framed_exponent_bound_1 l c W ≤ W := by
  unfold FramedExponentData.framed_exponent_bound_1
  split_ifs <;> omega

def framed_exponent_presentation [Fintype B] (𝓜 : ProjectiveImageCriterion γ s Φ B) (A l c W D₀ : ℕ) (group_action_of_lie_data : FramedExponentData B s A) :
    integral_parameter_family γ Φ B s A where
  D := framed_image_polynomial 𝓜 A l (A + W + D₀ + 1)
  W := 𝓜.W.map (framed_variable_embedding γ B s A)
  y f := Sum.elim
    (fun a => Polynomial.C (framed_exponent_polynomial_3 𝓜 A l (A + W + D₀ + 1) f 1 0 0 * framed_exponent_polynomial_1 f) *
      (𝓜.el a).map (framed_variable_embedding γ B s A))
    (Sum.elim (fun _ => Polynomial.C (framed_image_polynomial 𝓜 A l (A + W + D₀ + 1) * framed_exponent_polynomial_1 f)) fun i =>
      Polynomial.C (framed_exponent_polynomial_3 𝓜 A l (A + W + D₀ + 1) f 1 (-(f.witt_root_ceiling_bounds i + f.exi_112)).toNat 0 *
        framed_exponent_polynomial f ^ (f.witt_root_ceiling_bounds i + f.exi_112).toNat) * (𝓜.el (𝓜.inv (𝓜.fr f.1 i))).map (framed_variable_embedding γ B s A))
  be f := Polynomial.C (framed_exponent_polynomial_3 𝓜 A l (A + W + D₀ + 1) f l (f.framed_exponent_bound_1 l c W) D₀) *
    (𝓜.el (𝓜.normalized_coordinate_ratio f.1)).map (framed_variable_embedding γ B s A) ^ l
  exists_rational_intertwiner_of_weight_vanishing f o := o.elim 0 fun i => (𝓜.el (𝓜.fr f.1 i)).map (framed_variable_embedding γ B s A)
  prime_ideal_matrix_lift f o := o.elim Polynomial.X fun i => (𝓜.mp (𝓜.fr f.1 i)).map (framed_variable_embedding γ B s A)
  adjoint_conjugate_bracket_coordinates f o := o.elim (Polynomial.C (framed_image_polynomial 𝓜 A l (A + W + D₀ + 1) * framed_exponent_polynomial f)) fun i =>
    Polynomial.C (framed_exponent_polynomial_3 𝓜 A l (A + W + D₀ + 1) f 1 (f.witt_root_ceiling_bounds i).toNat 0 * framed_exponent_polynomial f ^ (-f.witt_root_ceiling_bounds i).toNat) *
      Polynomial.X
  ideal_multiplicity_le f := !decide (f.2.1 = 0)
  inf := group_action_of_lie_data
  monic := ⟨𝓜.monic.1.map _, fun f o => by
    cases o with
    | none => exact Polynomial.monic_X
    | some i => exact (𝓜.monic.2 _).map _⟩

theorem finite_type_polynomial_condition : exists_integral_family_with_projective_bound := by
  intro γ Φ B _ s A l c W D₀ 𝓜 group_action_of_lie_data
  refine ⟨framed_exponent_presentation 𝓜 A l c W D₀ group_action_of_lie_data, rfl, ?_⟩
  unfold projective_image_bound_1
  dsimp only
  refine ⟨fun f => by simp [framed_exponent_presentation], rfl, fun f => ⟨rfl, rfl⟩, fun f i => ⟨rfl, rfl⟩,
    fun κ S _ x Θ => ⟨?_, fun f => ⟨fun a => ?_, ?_, fun i => ?_, ?_, ?_, fun i Ξ => ?_⟩⟩⟩
  · simp only [framed_exponent_presentation, framed_image_polynomial, map_mul, map_pow, map_prod, residue_map_lift, eval_framed_exponent, residue_map_framed_variable,
      IsUnit.mul_iff, isUnit_pow_iff (by omega : l + 1 ≠ 0), isUnit_pow_iff (by omega : A + W + D₀ + 1 ≠ 0),
      IsUnit.prod_univ_iff, Prod.forall, Bool.forall_bool]
  · have h := congrArg (normalized_residue_map κ x) (framed_polynomial_factor_identity 𝓜 A l (A + W + D₀ + 1) f (j := 1) (a := 0) (b := 0)
      (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, residue_map_lift, eval_framed_exponent, residue_map_framed_variable] at h
    simp only [framed_exponent_presentation, Sum.elim_inl, residue_weighted_map_mul, residue_weighted_map_const, weighted_residue_substitution, map_mul, residue_map_framed_variable]
    linear_combination (x (.inr (f, true)) * residue_weighted_subobject κ (fun i => x (.inl i)) Θ (𝓜.el a)) * h
  · simp only [framed_exponent_presentation, Sum.elim_inr, Sum.elim_inl, residue_weighted_map_mul, residue_weighted_map_const, map_mul, residue_map_framed_variable]
  · have he := f.framed_exponent_bounds i
    have h := congrArg (normalized_residue_map κ x) (framed_polynomial_factor_identity 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (-(f.witt_root_ceiling_bounds i + f.exi_112)).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, residue_map_lift, eval_framed_exponent, residue_map_framed_variable] at h
    simp only [framed_exponent_presentation, Sum.elim_inr, residue_weighted_map_mul, residue_weighted_map_const, weighted_residue_pow, weighted_residue_substitution, map_mul, map_pow, eval_framed_exponent]
    linear_combination (x (.inr (f, false)) ^ (f.witt_root_ceiling_bounds i + f.exi_112).toNat *
      residue_weighted_subobject κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.inv (𝓜.fr f.1 i)))) * h
  · have hu := f.framed_exponent_bound_le_weight l c W
    have h := congrArg (normalized_residue_map κ x) (framed_polynomial_factor_identity 𝓜 A l (A + W + D₀ + 1) f (j := l)
      (a := f.framed_exponent_bound_1 l c W) (b := D₀) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, residue_map_lift, eval_framed_exponent, residue_map_framed_variable] at h
    simp only [framed_exponent_presentation, residue_weighted_map_mul, residue_weighted_map_const, weighted_residue_pow, weighted_residue_substitution]
    linear_combination (residue_weighted_subobject κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.normalized_coordinate_ratio f.1)) ^ l) * h
  · simp only [framed_exponent_presentation, Option.elim, residue_weighted_map_mul, residue_weighted_map_const, map_mul, eval_framed_exponent]
  · have he := f.framed_exponent_bounds i
    have h := congrArg (normalized_residue_map κ x) (framed_polynomial_factor_identity 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (f.witt_root_ceiling_bounds i).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, residue_map_lift, eval_framed_exponent, residue_map_framed_variable] at h
    simp only [framed_exponent_presentation, Option.elim, residue_weighted_map_mul, residue_weighted_map_const, residue_weighted_subobject_X, weighted_residue_pow, map_mul, map_pow, eval_framed_exponent]
    linear_combination (x (.inr (f, false)) ^ (-f.witt_root_ceiling_bounds i).toNat * Ξ) * h

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness
