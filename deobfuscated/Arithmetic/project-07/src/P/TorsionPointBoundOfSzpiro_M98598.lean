module
public import P.UniformizationEqOfPeriod_M25962
public import P.InjectiveMapAffinePoint_M71264

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine MvPolynomial

section Stable

variable {K E : Type} [Field K] [Field E] [Algebra K E]

private theorem algebraic_independent_add_nat {ι : Type} {v : ι → E}
    (wed_100 : AlgebraicIndependent K v) (n : ℕ) : AlgebraicIndependent K fun i ↦ v i + n := by
  let shift (m : K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := aeval fun i ↦ X i + C m
  have hinv : Function.LeftInverse (shift (-n)) (shift n) := fun p ↦ by
    rw [← AlgHom.comp_apply, show (shift (-n)).comp (shift n) = AlgHom.id K _ from
      algHom_ext fun i ↦ by simp [shift]]
    rfl
  rw [algebraicIndependent_iff_injective_aeval] at wed_100 ⊢
  have : aeval (fun i ↦ v i + n) = (aeval v).comp (shift n) :=
    algHom_ext fun i ↦ by simp [shift]
  rw [this]
  exact wed_100.comp hinv.injective

private theorem exists_hom_translating_basis [IsAlgClosed E] {B : Set E}
    (hB : IsTranscendenceBasis K ((↑) : B → E)) (n : ℕ) :
    ∃ f : E →ₐ[K] E, ∀ b ∈ B, f b = b + n := by
  have := hB.isAlgebraic_field
  let L := IntermediateField.adjoin K (Set.range ((↑) : B → E))
  let g : L →ₐ[K] E := (IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial B K))
      (algebraicIndependent_iff_injective_aeval.1
        (algebraic_independent_add_nat hB.1 n))).comp hB.1.aevalEquivField.symm.toAlgHom
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (L := L) (M := E) (E := E) g
  refine ⟨f, fun b hb ↦ ?_⟩
  have hbL : (⟨b, IntermediateField.subset_adjoin K _ ⟨⟨b, hb⟩, rfl⟩⟩ : L) =
      hB.1.aevalEquivField
        (algebraMap (MvPolynomial B K) (FractionRing (MvPolynomial B K)) (X ⟨b, hb⟩)) :=
    Subtype.ext (by rw [hB.1.aevalEquivField_algebraMap_apply_coe, aeval_X])
  have hfb : f b = g ⟨b, IntermediateField.subset_adjoin K _ ⟨⟨b, hb⟩, rfl⟩⟩ := by
    rw [← hf]
    rfl
  rw [hfb, hbL]
  simp [g, IsFractionRing.lift_algebraMap]

private theorem algebraic_of_stable_set [IsAlgClosed E] [CharZero E] {S : Set E}
    (hS : S.Finite) (h_loc_9197 : ∀ f : E →ₐ[K] E, ∀ x ∈ S, f x ∈ S) {x : E} (hx : x ∈ S) :
    IsAlgebraic K x := by
  by_contra hxt
  have hind : AlgebraicIndepOn K id {x} :=
    (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set E))).2 hxt
  obtain ⟨B, hxB, hB⟩ := exists_isTranscendenceBasis_superset hind
  have hmem (n : ℕ) : x + n ∈ S := by
    obtain ⟨f, hf⟩ := exists_hom_translating_basis hB n
    simpa [hf x (hxB rfl)] using h_loc_9197 f x hx
  exact Set.infinite_of_injective_forall_mem (fun m n h ↦ by simpa using h) hmem hS

end Stable

section affine_ratio_cover_point_coordinates

variable {R : Type} [CommRing R] {V : WeierstrassCurve R}

private noncomputable def point_x_coord : V.toAffine.Point → R
  | 0 => 0
  | .some x _ _ => x

private noncomputable def point_y : V.toAffine.Point → R
  | 0 => 0
  | .some _ y _ => y

end affine_ratio_cover_point_coordinates

private theorem torsion_point_coords_algebraic {F : Type} [Field F] [Algebra F ℂ]
    (W : WeierstrassCurve F) {n : ℕ}
    (hT : {P : (W.baseChange ℂ).toAffine.Point | n • P = 0}.Finite) {x y : ℂ}
    (h : (W.baseChange ℂ).toAffine.Nonsingular x y)
    (hP : n • (Point.some x y h : (W.baseChange ℂ).toAffine.Point) = 0) :
    IsAlgebraic F x ∧ IsAlgebraic F y := by
  set T := {P : (W.baseChange ℂ).toAffine.Point | n • P = 0}
  have hS : (point_x_coord '' T ∪ point_y '' T).Finite := (hT.image _).union (hT.image _)
  have h_loc_9197 : ∀ f : ℂ →ₐ[F] ℂ, ∀ z ∈ point_x_coord '' T ∪ point_y '' T,
      f z ∈ point_x_coord '' T ∪ point_y '' T := by
    intro f z hz
    have is_unit_of_matrix_base_change (P : (W.baseChange ℂ).toAffine.Point) (hP : P ∈ T) :
        Point.map (W' := W) f P ∈ T := by
      change n • Point.map (W' := W) f P = 0
      rw [← map_nsmul, show n • P = 0 from hP, map_zero]
    rcases hz with ⟨P, h_le_7061, rfl⟩ | ⟨P, h_le_7061, rfl⟩
    · refine Or.inl ⟨_, is_unit_of_matrix_base_change P h_le_7061, ?_⟩
      cases P with
      | zero => exact (map_zero f).symm
      | some => rfl
    · refine Or.inr ⟨_, is_unit_of_matrix_base_change P h_le_7061, ?_⟩
      cases P with
      | zero => exact (map_zero f).symm
      | some => rfl
  have h_le_7061 : (Point.some x y h : (W.baseChange ℂ).toAffine.Point) ∈ T := hP
  exact ⟨algebraic_of_stable_set hS h_loc_9197 (Or.inl ⟨_, h_le_7061, rfl⟩),
    algebraic_of_stable_set hS h_loc_9197 (Or.inr ⟨_, h_le_7061, rfl⟩)⟩

theorem torsion_point_bound_of_szpiro (hU : sharp_szpiro_conjecture_4) (hF : sharp_szpiro_conjecture_3) {F : Type}
    [Field F] [NumberField F] (W : WeierstrassCurve F) (σ : F →+* ℂ) (hΔ : W.Δ ≠ 0) {n : ℕ}
    (hn : 0 < n) {x y : ℂ} (h : (W.map σ).toAffine.Nonsingular x y)
    (hP : n • (Point.some x y h : (W.map σ).toAffine.Point) = 0) :
    IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y := by
  let _ : Algebra F ℂ := σ.toAlgebra
  obtain ⟨L, hL⟩ := hU (W.map σ) (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero σ).2 hΔ)
  have hT := finite_torsion_of_period_pair hF hL hn
  obtain ⟨hx, hy⟩ := torsion_point_coords_algebraic (F := F) W hT h hP
  exact ⟨hx.restrictScalars ℚ, hy.restrictScalars ℚ⟩

end Corollaries_1
