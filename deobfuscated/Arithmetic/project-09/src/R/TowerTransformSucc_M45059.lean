import Mathlib
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.RestrictIdealSheafMul_M22274
import R.EtaleCoordinateChart_M97060
import R.SchemeTowerOver_M88987
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

namespace IdealSheafTower

def tower_transform {X : Scheme.{u}} (d : SchemeTowerOver X) (B : (d.obj 0).IdealSheafData) (t : ℕ) :
    (d.obj t).IdealSheafData :=
  Nat.rec (motive := fun n => (d.obj n).IdealSheafData) B
    (fun n ih => ih.comap (d.map n)) t

@[simp]
theorem tower_transform_zero {X : Scheme.{u}} (d : SchemeTowerOver X) (B : (d.obj 0).IdealSheafData) :
    tower_transform d B 0 = B := rfl

@[simp]
theorem tower_transform_succ {X : Scheme.{u}} (d : SchemeTowerOver X) (B : (d.obj 0).IdealSheafData)
    (t : ℕ) : tower_transform d B (t + 1) = (tower_transform d B t).comap (d.map t) := rfl

theorem transform_support_subset_preimage {Y Y' : Scheme.{u}} [IsLocallyNoetherian Y']
    (π : Y' ⟶ Y) (Z D : Y.IdealSheafData) :
    ((transform_ideal_sheaf π Z D).support : Set Y') ⊆ ⇑π.base ⁻¹' (D.support : Set Y) := by
  have h2 : (((D.comap π).support : Closeds Y') : Set Y') = ⇑π.base ⁻¹' (D.support : Set Y) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have nonvanishing_on_closed_ball_of_frequently : IsClosed (((D.comap π).support : Closeds Y') : Set Y') :=
    (D.comap π).support.2
  rw [support_transform_eq_closure π Z D, ← h2]
  exact closure_minimal Set.sdiff_subset nonvanishing_on_closed_ball_of_frequently

theorem smooth_tower_factorization {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (d : SchemeTowerOver X) (L : ℕ) (hL : L ≤ d.length)
    (eval2_smul_of_is_homogeneous : ∀ t, t ≤ L → AlgebraicGeometry.Smooth (SchemeTowerOver.proj d t ≫ p))
    (B₀ : (d.obj 0).IdealSheafData)
    (hB₀ : ideal_sheaf_over_field_condition (SchemeTowerOver.proj d 0 ≫ p) B₀)
    (h_loc_24000 : ∀ t, t < L →
      Disjoint (((d.center t).support : Set (d.obj t)))
        ((tower_transform d B₀ t).support : Set (d.obj t))) :
    ∀ t, t ≤ L → ideal_sheaf_over_field_condition (SchemeTowerOver.proj d t ≫ p) (tower_transform d B₀ t) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact hB₀
  | succ n ih =>
    intro hn
    have four_mul_sq_le_size : n < L := Nat.lt_of_succ_le hn
    have hnle : n ≤ L := le_of_lt four_mul_sq_le_size
    have h1 : AlgebraicGeometry.Smooth (SchemeTowerOver.proj d n ≫ p) := eval2_smul_of_is_homogeneous n hnle
    have hcomp : SchemeTowerOver.proj d (n + 1) ≫ p = d.map n ≫ SchemeTowerOver.proj d n ≫ p := by
      rw [SchemeTowerOver.proj_succ, Category.assoc]
    have h2 : AlgebraicGeometry.Smooth (d.map n ≫ SchemeTowerOver.proj d n ≫ p) := by
      rw [← hcomp]
      exact eval2_smul_of_is_homogeneous (n + 1) hn
    have hbl : ideal_morphism_condition (d.map n) (d.center n) := d.boundary_lt_eq n (lt_of_lt_of_le four_mul_sq_le_size hL)
    have hres := comap_ideal_of_ideal_morphism (SchemeTowerOver.proj d n ≫ p) (d.map n)
      (d.center n) (tower_transform d B₀ n) hbl (ih hnle) (h_loc_24000 n four_mul_sq_le_size)
    rw [tower_transform_succ, hcomp]
    exact hres

theorem disjoint_tower_factorization {X : Scheme.{u}} (d : SchemeTowerOver X) (L : ℕ)
    (h_loc_7548 : ∀ t, t ≤ L → IsLocallyNoetherian (d.obj t))
    (K A : ∀ t : ℕ, (d.obj t).IdealSheafData) (B₀ : (d.obj 0).IdealSheafData)
    (hK0 : K 0 = A 0 * B₀)
    (h_arg_8750 : Disjoint ((A 0).support : Set (d.obj 0)) ((B₀).support : Set (d.obj 0)))
    (h_arg_3628 : ∀ t, t < L → K (t + 1) = transform_ideal_sheaf (d.map t) (d.center t) (K t))
    (h_arg_99 : ∀ t, t < L → A (t + 1) = transform_ideal_sheaf (d.map t) (d.center t) (A t))
    (h_loc_24000 : ∀ t, t < L →
      Disjoint (((d.center t).support : Set (d.obj t)))
        ((tower_transform d B₀ t).support : Set (d.obj t))) :
    ∀ t, t ≤ L →
      K t = A t * tower_transform d B₀ t ∧
        Disjoint ((A t).support : Set (d.obj t))
          ((tower_transform d B₀ t).support : Set (d.obj t)) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨hK0, h_arg_8750⟩
  | succ n ih =>
    intro hn
    have four_mul_sq_le_size : n < L := Nat.lt_of_succ_le hn
    have hnle : n ≤ L := le_of_lt four_mul_sq_le_size
    obtain ⟨h_ne_zero_472, hdn⟩ := ih hnle
    have h_loc_12189 : IsLocallyNoetherian (d.obj (n + 1)) := h_loc_7548 (n + 1) hn
    have hmul : K (n + 1) = A (n + 1) * tower_transform d B₀ (n + 1) := by
      rw [h_arg_3628 n four_mul_sq_le_size, h_ne_zero_472, transform_mul_eq_mul_comap (d.map n) (d.center n)
        (A n) (tower_transform d B₀ n) (h_loc_24000 n four_mul_sq_le_size).symm, h_arg_99 n four_mul_sq_le_size, tower_transform_succ]
    refine ⟨hmul, ?_⟩
    have h_loc_14725 : ((A (n + 1)).support : Set (d.obj (n + 1))) ⊆
        ⇑(d.map n).base ⁻¹' ((A n).support : Set (d.obj n)) := by
      rw [h_arg_99 n four_mul_sq_le_size]
      exact transform_support_subset_preimage (d.map n) (d.center n) (A n)
    have h_loc_24518 : ((((tower_transform d B₀ n).comap (d.map n)).support : Closeds (d.obj (n + 1))) :
          Set (d.obj (n + 1))) =
        ⇑(d.map n).base ⁻¹' ((tower_transform d B₀ n).support : Set (d.obj n)) := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    rw [tower_transform_succ, h_loc_24518]
    rw [Set.disjoint_left] at hdn ⊢
    intro x hx hx'
    exact hdn (h_loc_14725 hx) hx'

theorem tower_stage_conditions {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (d : SchemeTowerOver X) (L : ℕ) (hL : L ≤ d.length)
    (h_loc_7548 : ∀ t, t ≤ L → IsLocallyNoetherian (d.obj t))
    (eval2_smul_of_is_homogeneous : ∀ t, t ≤ L → AlgebraicGeometry.Smooth (SchemeTowerOver.proj d t ≫ p))
    (K A : ∀ t : ℕ, (d.obj t).IdealSheafData) (B₀ : (d.obj 0).IdealSheafData)
    (hK0 : K 0 = A 0 * B₀)
    (h_arg_8750 : Disjoint ((A 0).support : Set (d.obj 0)) ((B₀).support : Set (d.obj 0)))
    (h_arg_3628 : ∀ t, t < L → K (t + 1) = transform_ideal_sheaf (d.map t) (d.center t) (K t))
    (h_arg_99 : ∀ t, t < L → A (t + 1) = transform_ideal_sheaf (d.map t) (d.center t) (A t))
    (hB₀ : ideal_sheaf_over_field_condition (SchemeTowerOver.proj d 0 ≫ p) B₀)
    (hA : ∀ t, t ≤ L → ideal_sheaf_over_field_condition (SchemeTowerOver.proj d t ≫ p) (A t))
    (h_loc_24000 : ∀ t, t < L →
      Disjoint (((d.center t).support : Set (d.obj t)))
        ((tower_transform d B₀ t).support : Set (d.obj t))) :
    ∀ t, t ≤ L → ideal_sheaf_over_field_condition (SchemeTowerOver.proj d t ≫ p) (K t) := by
  intro t ht
  have hst : AlgebraicGeometry.Smooth (SchemeTowerOver.proj d t ≫ p) := eval2_smul_of_is_homogeneous t ht
  have hf := disjoint_tower_factorization d L h_loc_7548 K A B₀ hK0 h_arg_8750 h_arg_3628 h_arg_99 h_loc_24000 t ht
  have hB := smooth_tower_factorization p d L hL eval2_smul_of_is_homogeneous B₀ hB₀ h_loc_24000 t ht
  rw [hf.1]
  exact disjoint_support_ideal_condition (SchemeTowerOver.proj d t ≫ p) (A t)
    (tower_transform d B₀ t) (hA t ht) hB hf.2

end IdealSheafTower

end SchemeGeometry_7

end
