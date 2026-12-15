module
public import P.AlgebraicIndependentIffRat_M57073

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1

namespace valued_point_condition

private theorem aeval_map {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem aeval_int_comp_ring_hom_1 {σ A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (w : σ → A)
    (q : MvPolynomial σ ℤ) : aeval (fun l => g (w l)) q = g (aeval w q) :=
  aeval_map g.toIntAlgHom w q

theorem base_change_valuation_compatibility (S : SmoothHomogeneousPresentation) {Ω : Type} [Field Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.FieldValuedPoint Ω) (ξ : Fin (S.r + 1) → Ω) (hP : P.BaseChangeCompatibility ξ)
    (O : ValuationSubring Ω) (hE : ∀ c, algebraMap S.E Ω c ∈ O) (hξ : IntegralAt_1 S.ω.Λ O ξ) {N : ℕ}
    (s : Fin N → S.G.FieldValuedPoint S.E) (h_loc_18639 : Fin (S.r + 1)) (q : MvPolynomial (Fin (S.r + 1)) ℤ)
    (hcov : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.FieldValuedPoint M),
      ∃ j, ∀ τ, ∃ x, (X - S.const M (S.arithmeticAction_1 τ (s j))).BaseChangeCompatibility x ∧ x h_loc_18639 = 1 ∧ aeval x q ≠ 0) :
    ∃ j, ∀ τ, ∃ x, (P - S.const Ω (S.arithmeticAction_1 τ (s j))).BaseChangeCompatibility x ∧ x h_loc_18639 = 1 ∧ aeval x q ≠ 0 ∧ (∀ l, x l ∈ O) ∧
      (aeval x q)⁻¹ ∈ O := by
  classical
  let f : S.E →+* O := (algebraMap S.E Ω).codRestrict O hE
  let π : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  letI : Algebra S.k O := (f.comp (algebraMap S.k S.E)).toAlgebra
  letI : Algebra S.E (IsLocalRing.ResidueField O) := (π.comp f).toAlgebra
  letI : Algebra S.k (IsLocalRing.ResidueField O) := ((π.comp f).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E (IsLocalRing.ResidueField O) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let i : O →ₐ[S.k] Ω :=
    { O.subtype with commutes' := fun c => (IsScalarTower.algebraMap_apply S.k S.E Ω c).symm }
  let φ : O →ₐ[S.k] IsLocalRing.ResidueField O := { π with commutes' := fun _ => rfl }
  obtain ⟨o, h_loc_3064, h_loc_23709, h_mem_1303⟩ := hξ
  let a : Fin (S.r + 1) → O := fun l => ⟨ξ l / ξ o, h_mem_1303 l⟩
  have hPa : P.BaseChangeCompatibility fun l => i (a l) := by
    have h := hP.smul (inv_ne_zero h_loc_23709)
    have he : (fun l => i (a l)) = (ξ o)⁻¹ • ξ := funext fun l => by
      show ξ l / ξ o = (ξ o)⁻¹ * ξ l
      rw [div_eq_inv_mul]
    rw [he]
    exact h
  have hao : a o = 1 := Subtype.ext (div_self h_loc_23709)
  obtain ⟨X, hX⟩ : ∃ X : S.G.FieldValuedPoint (IsLocalRing.ResidueField O), X.BaseChangeCompatibility fun l => φ (a l) := by
    refine HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous (fun t => ?_) ⟨o, h_loc_3064, by show φ (a o) ≠ 0; rw [hao, map_one]; exact one_ne_zero⟩
    have h0 := hPa.polynomial_window_estimate S.homogeneous t
    rw [aeval_map i a] at h0
    rw [aeval_map φ a, (map_eq_zero_iff i Subtype.val_injective).1 h0, map_zero]
  obtain ⟨j, hj⟩ := hcov (IsLocalRing.ResidueField O) X
  refine ⟨j, fun τ => ?_⟩
  obtain ⟨x', hx', h_loc_19810, h_loc_21336⟩ := hj τ
  obtain ⟨o', y, -, hy⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates S.homogeneous (S.arithmeticAction_1 τ (s j))
  have h_mem_1621 : (S.const Ω (S.arithmeticAction_1 τ (s j))).BaseChangeCompatibility fun l => i (f (y l)) :=
    S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) hy
  have h_mem_436 : (S.const (IsLocalRing.ResidueField O) (S.arithmeticAction_1 τ (s j))).BaseChangeCompatibility fun l => φ (f (y l)) :=
    S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E (IsLocalRing.ResidueField O)) hy
  obtain ⟨z, h_mem_1646, h_le_8236⟩ := S.G.base_change_compatibility_1 i Subtype.val_injective φ a (fun l => f (y l)) hPa h_mem_1621 hX h_mem_436
  obtain ⟨u, hu, hzu⟩ := hx'.exists_nonzero_smul_of_common_image h_le_8236
  have h_le_1280 : ∀ l, π (z l) = u * x' l := fun l => congrFun hzu l
  have h_ne_208 : π (z h_loc_18639) = u := by rw [h_le_1280, h_loc_19810, mul_one]
  obtain ⟨b, hb⟩ : ∃ b : O, z h_loc_18639 * b = 1 :=
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rw [h_ne_208]; exact hu)).exists_right_inv
  have h_loc_2449 : (b : Ω) ≠ 0 := right_ne_zero_of_mul_eq_one (congrArg Subtype.val hb)
  have hπ : ∀ l, π (z l * b) = x' l := fun l => by
    have h1 : u * π b = 1 := by rw [← h_ne_208, ← map_mul, hb, map_one]
    rw [map_mul, h_le_1280]
    linear_combination x' l * h1
  obtain ⟨c, hc⟩ : ∃ c : O, aeval (fun l => z l * b) q * c = 1 := by
    refine ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 ?_).exists_right_inv
    rw [← aeval_int_comp_ring_hom_1 π]
    simp only [hπ]
    exact h_loc_21336
  have h_mem_1318 : ((aeval (fun l => z l * b) q : O) : Ω) * (c : Ω) = 1 := congrArg Subtype.val hc
  have hx : aeval (fun l => i (z l * b)) q = ((aeval (fun l => z l * b) q : O) : Ω) :=
    aeval_int_comp_ring_hom_1 (algebraMap O Ω) _ q
  refine ⟨fun l => i (z l * b), ?_, ?_, ?_, fun l => (z l * b).2, ?_⟩
  · have h := h_mem_1646.smul h_loc_2449
    have he : (fun l => i (z l * b)) = (b : Ω) • fun l => i (z l) := funext fun l => by
      show (z l : Ω) * b = (b : Ω) * z l
      ring
    rw [he]
    exact h
  · show ((z h_loc_18639 * b : O) : Ω) = 1
    rw [hb]
    rfl
  · rw [hx]
    exact left_ne_zero_of_mul_eq_one h_mem_1318
  · rw [hx, inv_eq_of_mul_eq_one_right h_mem_1318]
    exact c.2

end valued_point_condition

end Corollaries_1.LogCotangent_1
