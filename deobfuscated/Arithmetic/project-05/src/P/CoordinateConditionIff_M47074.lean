module
public import P.Bounded_M51105

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def restricted_jacobian {A : Type} [CommRing A] [Algebra ℤ A] (T : Finset ι) (coordinate_polynomials_1 : ι → MvPolynomial ι ℤ)
    (x : ι → A) :
    Matrix {i // i ∉ T} {i // i ∉ T} A :=
  Matrix.of fun i l => aeval x (pderiv l.1 (coordinate_polynomials_1 i.1))

private lemma aeval_int_comp_ring_hom {σ A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A]
    [Algebra ℤ B] (φ : A →+* B) (w : σ → A) (p : MvPolynomial σ ℤ) :
    aeval (φ ∘ w) p = φ (aeval w p) := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private lemma sum_eq_sum_complement_of_zero {M : Type} [AddCommMonoid M] (T : Finset ι)
    (f : ι → M) (hf : ∀ l ∈ T, f l = 0) :
    ∑ l, f l = ∑ l : {l // l ∉ T}, f l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f,
    Finset.sum_eq_zero (fun l _ => hf l.1 l.2), zero_add]

private lemma coordinate_condition_iff {F : Type} [Field F] [Algebra ℤ F] (T : Finset ι)
    (coordinate_polynomials_1 : ι → MvPolynomial ι ℤ) (x : ι → F) :
    polynomial_coordinate_family_condition T coordinate_polynomials_1 x ↔ (∀ i ∉ T, aeval x (coordinate_polynomials_1 i) = 0) ∧ (restricted_jacobian T coordinate_polynomials_1 x).det ≠ 0 := by
  refine and_congr_right fun _ => ⟨fun h dif_105 => ?_, fun dif_105 v wed_100 hs => ?_⟩
  · obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr dif_105
    let v : ι → F := fun l => if h : l ∈ T then 0 else u ⟨l, h⟩
    have wed_100 : v = 0 := by
      refine h v (fun l hl => by simp [v, hl]) (fun i hi => ?_)
      rw [sum_eq_sum_complement_of_zero T _ (fun l hl => by simp [v, hl])]
      have := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, restricted_jacobian, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, mul_comm]
    exact hu0 (funext fun d => by simpa [v, d.2] using congrFun wed_100 d.1)
  · by_contra eva_108
    let u : {i // i ∉ T} → F := fun d => v d.1
    have hu : (restricted_jacobian T coordinate_polynomials_1 x).mulVec u = 0 := by
      funext i
      have := hs i.1 i.2
      rw [sum_eq_sum_complement_of_zero T _ (fun l hl => by simp [wed_100 l hl])] at this
      simp only [Matrix.mulVec, dotProduct, restricted_jacobian, Matrix.of_apply, Pi.zero_apply, u]
      rw [← this]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hu0 : u ≠ 0 := by
      intro h0
      refine eva_108 (funext fun l => ?_)
      by_cases hl : l ∈ T
      · exact wed_100 l hl
      · exact congrFun h0 ⟨l, hl⟩
    exact dif_105 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu0, hu⟩)

theorem formal_coordinate_solution_of_constant_terms {ι F : Type} [Fintype ι] [Field F] (T : Finset ι)
    (coordinate_polynomials_1 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : polynomial_coordinate_family_condition T coordinate_polynomials_1 x) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l) (hw : ∀ i ∉ T, aeval w (coordinate_polynomials_1 i) = 0) :
    polynomial_coordinate_family_condition T coordinate_polynomials_1
      (fun i => algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F)) (w i)) := by
  classical
  set φ := algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  have hW : (fun i => φ (w i)) = φ ∘ w := rfl
  have hx0 : (MvPowerSeries.constantCoeff : MvPowerSeries T F →+* F) ∘ w = x := funext hw0
  rw [coordinate_condition_iff] at hx ⊢
  refine ⟨fun i hi => by rw [hW, aeval_int_comp_ring_hom, hw i hi, map_zero], ?_⟩
  have h_le_3896 : restricted_jacobian T coordinate_polynomials_1 (φ ∘ w) = φ.mapMatrix (restricted_jacobian T coordinate_polynomials_1 w) := by
    ext i l
    simp [restricted_jacobian, aeval_int_comp_ring_hom]
  have h_loc_13677 : (MvPowerSeries.constantCoeff : MvPowerSeries T F →+* F).mapMatrix
      (restricted_jacobian T coordinate_polynomials_1 w) = restricted_jacobian T coordinate_polynomials_1 x := by
    ext i l
    simp [restricted_jacobian, ← hx0, aeval_int_comp_ring_hom]
  rw [hW, h_le_3896, ← RingHom.map_det]
  intro h0
  apply hx.2
  have hinj := IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  rw [← h_loc_13677, ← RingHom.map_det, hinj (h0.trans (map_zero φ).symm), map_zero]

end Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
