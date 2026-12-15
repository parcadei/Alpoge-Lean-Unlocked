module
public import P.CompatiblePolynomialPresentation_M72428

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.MvPolynomialEvaluation_1
open w_arith.exists_symplectic_action_with_shift.Core MvPolynomial

section
variable {K S ι : Type} [CommRing K] [CommRing S] {Γ : Subring (K × S)}

theorem graph_right_unique (h : product_subring_condition Γ) {a : K} {c c' : S} (h₁ : (a, c) ∈ Γ) (h₂ : (a, c') ∈ Γ) : c = c' :=
  sub_eq_zero.1 (h _ (by simpa using Γ.sub_mem h₁ h₂))

theorem aeval_pair_mem {x : ι → K} {y : ι → S} (h : ∀ i, (x i, y i) ∈ Γ) (P : MvPolynomial ι ℤ) :
    (aeval x P, aeval y P) ∈ Γ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eq_intCast, map_intCast, map_intCast]
    exact intCast_mem Γ a
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact Γ.add_mem hP hQ
  | mul_X P i hP =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact Γ.mul_mem hP (h i)

theorem differential_weight_eq_map_domain {A : Type} [CommRing A] (e : A →+* K) (he : Function.Injective e) (ρ : A →+* S) :
    ∃ Γ : Subring (K × S), product_subring_condition Γ ∧ ∀ a, (e a, ρ a) ∈ Γ := by
  refine ⟨(e.prod ρ).range, ?_, fun a => ⟨a, rfl⟩⟩
  rintro c ⟨a, ha⟩
  obtain rfl : a = 0 := he ((congrArg Prod.fst ha).trans (map_zero e).symm)
  exact (congrArg Prod.snd ha).symm.trans (map_zero ρ)

theorem aeval_comp_rename_inr (T : ι → S) :
    (normalized_residue_map Empty.elim T).comp (rename (Sum.inr : ι → Empty ⊕ ι)).toRingHom = (aeval T).toRingHom :=
  MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast, map_intCast, map_intCast]) fun i => by simp [normalized_residue_map]

theorem normalized_residue_rename_inr (T : ι → S) (P : MvPolynomial ι ℤ) : normalized_residue_map Empty.elim T (rename .inr P) = aeval T P :=
  DFunLike.congr_fun (aeval_comp_rename_inr T) P

theorem residue_weighted_rename_inr (T : ι → S) (Θ : S) (q : Polynomial (MvPolynomial ι ℤ)) :
    residue_weighted_subobject Empty.elim T Θ (q.map (rename .inr).toRingHom) = q.eval₂ (aeval T).toRingHom Θ := by
  rw [residue_weighted_subobject, Polynomial.eval₂_map, aeval_comp_rename_inr]
end

theorem specialize_of_unit_and_root {X b s : ℕ} {Φ : Type} {Θ : integral_coordinate_family_1 s} {f : Φ → integral_coordinates Θ}
    (R : BoundedSimpleExtensionPresentation X b Θ f) {S : Type} [CommRing S] {T : Fin s → S} {ϑ : S} {v : Φ → S}
    (h₁ : IsUnit (aeval T R.dl)) (h₂ : (minpoly (integral_parameter_space s) Θ).eval₂ (aeval T).toRingHom ϑ = 0)
    (h₃ : ∀ φ, aeval T R.dl * v φ = (R.el φ).eval₂ (aeval T).toRingHom ϑ) :
    ∃ Γ : Subring (integral_coordinates Θ × S), product_subring_condition Γ ∧ (∀ i, (extension_index_element _ i, T i) ∈ Γ) ∧ ∀ φ, (f φ, v φ) ∈ Γ := by
  obtain ⟨-, -, ρ, hT, wed_100⟩ := R.spec S T ϑ v h₁ h₂ h₃
  obtain ⟨Γ, h, hΓ⟩ := @differential_weight_eq_map_domain _ _ _ _ R.A R.ring R.ι R.inj ρ
  exact ⟨Γ, h, fun i => R.lift.1 i ▸ hT i ▸ hΓ _, fun φ => R.lift.2 φ ▸ wed_100 φ ▸ hΓ _⟩

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.MvPolynomialEvaluation_1
