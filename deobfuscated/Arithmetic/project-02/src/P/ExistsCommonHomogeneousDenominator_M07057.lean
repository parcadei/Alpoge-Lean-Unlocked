import P.EvalHomogeneousMul_M91153

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MvPolynomial Corollaries_1.LogCotangent_1 projective_equation_criterion

variable {K : Ground_1} {A : AbelianVariety_1 K} {m r : ℕ}

namespace abelian_coordinate_compatibility

theorem dehomogenized_coordinate_identity (c : A.AffineRatioCover m) {k : Fin m} {g p : MvPolynomial (Fin m) K} {n : ℕ}
    (hp : p.IsHomogeneous n)
    (hpg : ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin m → R), x k = 1 → aeval x p = aeval x g)
    (hg : c.point_value_alg_hom k g = 0) (j : Fin m) : ∃ N, c.point_value_alg_hom j (X k ^ N * p) = 0 := by
  let f := c.ratio j k
  let φ := algebraMap Γ(A.X.left, c.domain j) (Localization.Away f)
  obtain ⟨P, hP, wed_100⟩ := c.cone_condition_of_prime_windows (e := φ.comp (c.const j)) φ rfl
  have hk : ⊤ ≤ P.left ⁻¹ᵁ c.domain k := by
    rw [c.mem_chart_iff_is_unit_ratio hP k, wed_100]
    exact IsLocalization.Away.algebraMap_isUnit f
  let y : Fin m → Localization.Away f := fun i => value_1 P.left _ (c.ratio k i)
  have hy : (fun i => value_1 P.left _ (c.ratio j i)) = fun i => value_1 P.left _ (c.ratio j k) * y i :=
    funext fun i => c.ratio_mul _ P.left k j i hk hP
  have h0 : φ (c.point_value_alg_hom j p) = 0 := by
    letI := (φ.comp (c.const j)).toAlgebra
    have hyk : y k = 1 := c.value_ratio_self hk
    have hg0 : eval₂ (φ.comp (c.const j)) y g = 0 := by
      rw [← c.point_value_eq_eval P hk, hg, value_eq_affine_point_eval hk, map_zero]
    rw [← wed_100, c.point_value_eq_eval P hP, hy, eval_homogeneous_mul_1 _ hp]
    change _ * aeval y p = 0
    rw [hpg _ y hyk, aeval_def]
    exact mul_eq_zero_of_right _ hg0
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ _).1 h0
  refine ⟨N, ?_⟩
  rw [map_mul, map_pow]
  simpa [AbelianVariety_1.AffineRatioCover.point_value_alg_hom, f] using hN

theorem exists_dehomogenized_representation (c : A.AffineRatioCover m) {k : Fin m} {g p : MvPolynomial (Fin m) K} {n : ℕ}
    (hp : p.IsHomogeneous n)
    (hpg : ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin m → R), x k = 1 → aeval x p = aeval x g)
    (hg : c.point_value_alg_hom k g = 0) : ∃ N, ∀ j, c.point_value_alg_hom j (X k ^ N * p) = 0 := by
  choose N hN using dehomogenized_coordinate_identity c hp hpg hg
  refine ⟨Finset.univ.sup N, fun j => ?_⟩
  rw [← pow_sub_mul_pow _ (Finset.le_sup (Finset.mem_univ j)), _root_.mul_assoc, map_mul, hN j, mul_zero]

end abelian_coordinate_compatibility

open abelian_coordinate_compatibility

theorem exists_common_homogeneous_denominator (c : A.AffineRatioCover (r + 1)) :
    ∃ (n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K), Homogeneous_1 ρ ∧ (∀ i k, c.point_value_alg_hom k (ρ i) = 0) ∧
      ∀ k q, c.point_value_alg_hom k q = 0 → ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin (r + 1) → R), x k = 1 →
        (∀ i, aeval x (ρ i) = 0) → aeval x q = 0 := by
  classical
  choose s hs using fun k => IsNoetherian.noetherian (RingHom.ker (c.point_value_alg_hom k))
  let S := (Finset.univ : Finset (Fin (r + 1))).sigma s
  have exists_det_difference_representation : ∀ a ∈ S, c.point_value_alg_hom a.1 a.2 = 0 := fun a ha => by
    rw [← RingHom.mem_ker, ← hs a.1]
    exact Submodule.subset_span (Finset.mem_sigma.1 ha).2
  choose hom hhom using fun a : (Σ _ : Fin (r + 1), MvPolynomial (Fin (r + 1)) K) =>
    exists_homogenization_of_total_degree_le a.2 a.1 a.2.totalDegree le_rfl
  have hN : ∀ a : S, ∃ N, ∀ j, c.point_value_alg_hom j (X a.1.1 ^ N * hom a.1) = 0 := fun a =>
    exists_dehomogenized_representation c (hhom a.1).1 (hhom a.1).2 (exists_det_difference_representation a.1 a.2)
  choose N hN using hN
  let e := S.equivFin
  refine ⟨S.card, fun i => X (e.symm i).1.1 ^ N (e.symm i) * hom (e.symm i).1,
    fun i => ⟨_, ((isHomogeneous_X K _).pow _).mul (hhom _).1⟩, fun i k => hN _ k, ?_⟩
  intro k q hq R _ _ x hx hρ
  have hq' : q ∈ Submodule.span (MvPolynomial (Fin (r + 1)) K) (s k : Set (MvPolynomial (Fin (r + 1)) K)) := by
    rw [hs k]
    exact hq
  refine Submodule.span_induction (fun g hg => ?_) (map_zero _) (fun _ _ _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
    (fun a _ _ h => by rw [smul_eq_mul, map_mul, h, mul_zero]) hq'
  have hmem : (⟨k, g⟩ : Σ _ : Fin (r + 1), MvPolynomial (Fin (r + 1)) K) ∈ S :=
    Finset.mem_sigma.2 ⟨Finset.mem_univ _, hg⟩
  have := hρ (e ⟨_, hmem⟩)
  simp only [Equiv.symm_apply_apply, map_mul, map_pow, aeval_X, hx, one_pow, one_mul] at this
  rwa [(hhom _).2 R x hx] at this

end AbelianSetting_1
