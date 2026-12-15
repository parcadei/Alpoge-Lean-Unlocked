module
public import P.UltrafilterBoxFamily_M11172

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.AmpleCotangent_1

variable {k k' : Type} [Field k] [Field k'] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem aeval_map_scalar_tower (f : k →+* k') {L : Type} [CommRing L] [Algebra k L] [Algebra k' L]
    (hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a) {n : Type} (x : n → L) (p : MvPolynomial n k) :
    aeval x (map f p) = aeval x p := by
  rw [aeval_def, aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext hf

def HomogeneousCoefficientSystem.stable_under_base_changed_endomorphism (f : k →+* k') (ω : HomogeneousCoefficientSystem ρ) : HomogeneousCoefficientSystem fun i => map f (ρ i) where
  M := ω.M
  g := ω.g
  c a b l := map f (ω.c a b l)
  Λ := ω.Λ
  homogeneous a b l := (ω.homogeneous a b l).map f
  unit L _ _ x hx hint b hb l hl := by
    letI : Algebra k L := ((algebraMap k' L).comp f).toAlgebra
    have hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a := fun _ => rfl
    exact ω.unit L x (fun i => by rw [← aeval_map_scalar_tower f hf]; exact hx i) hint b hb l hl
  split_coordinate_poly L _ _ x hx hint a b hb := by
    letI : Algebra k L := ((algebraMap k' L).comp f).toAlgebra
    have hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a := fun _ => rfl
    have h := ω.split_coordinate_poly L x (fun i => by rw [← aeval_map_scalar_tower f hf]; exact hx i) hint a b hb
    simpa only [logValue_1, aeval_map_scalar_tower f hf] using h
  glue L _ _ x y hxy hint a b b' hb hb' := by
    letI : Algebra k L := ((algebraMap k' L).comp f).toAlgebra
    have hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a := fun _ => rfl
    have ht : Tangent_1 ρ x y := ⟨hxy.1, fun i => by
      have h := hxy.2 i
      simp only [pderiv_map, aeval_map_scalar_tower f hf] at h
      exact h⟩
    have h := ω.glue L x y ht hint a b b' hb hb'
    simpa only [logValue_1, aeval_map_scalar_tower f hf] using h

theorem HomogeneousCoefficientSystem.base_change_chart_derivative (f : k →+* k') (ω : HomogeneousCoefficientSystem ρ) {L : Type} [Field L] [Algebra k L] [Algebra k' L]
    (hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a) (a : Fin ω.g) (o : Fin (r + 1)) (x : Fin (r + 1) → L)
    (D : L → L) : (ω.stable_under_base_changed_endomorphism f).value_1 a o x D = ω.value_1 a o x D := by
  simp only [HomogeneousCoefficientSystem.value_1, HomogeneousCoefficientSystem.stable_under_base_changed_endomorphism, aeval_map_scalar_tower f hf]

theorem HomogeneousCoefficientSystem.base_change_chart_iff (f : k →+* k') (ω : HomogeneousCoefficientSystem ρ) {L : Type} [Field L] [Algebra k L] [Algebra k' L]
    (hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a) (o : Fin (r + 1)) (x : Fin (r + 1) → L) :
    (ω.stable_under_base_changed_endomorphism f).projective_chart_condition_1 o x ↔ ω.projective_chart_condition_1 o x := by
  simp only [HomogeneousCoefficientSystem.projective_chart_condition_1, HomogeneousCoefficientSystem.stable_under_base_changed_endomorphism, aeval_map_scalar_tower f hf]

end Corollaries_1.LogCotangent_1
