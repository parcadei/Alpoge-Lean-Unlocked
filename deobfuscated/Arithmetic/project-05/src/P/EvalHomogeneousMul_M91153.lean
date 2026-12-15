import P.ConeConditionOfPrimeWindows_M38255

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MvPolynomial Corollaries_1.LogCotangent_1

namespace projective_equation_criterion

theorem eval_homogeneous_mul_1 {S R ι : Type} [CommRing S] [CommRing R] (e : S →+* R) {n : ℕ}
    {p : MvPolynomial ι S} (h : p.IsHomogeneous n) (a : R) (x : ι → R) :
    eval₂ e (fun i => a * x i) p = a ^ n * eval₂ e x p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    h.degree_eq_sum_deg_support hm]
  ring

variable {K : Ground_1} {A : AbelianVariety_1 K} {m : ℕ}

theorem etale_solution_range_bound (c : A.AffineRatioCover m) (X : Set A.X.left) (hX : IsClosed X) (j : Fin m) :
    ∃ Q : Finset (MvPolynomial (Fin m) K), ∀ (P : A.FieldValuedPoint (algebraMap K Algebraic_1))
      (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j), Set.range P.left ⊆ X ↔ ∀ q ∈ Q, affine_point_eval h (c.point_value_alg_hom j q) = 0 := by
  classical
  have hU := c.affine j
  let Z : Set (PrimeSpectrum Γ(A.X.left, c.domain j)) := hU.fromSpec ⁻¹' X
  have int_109 : IsClosed Z := hX.preimage hU.fromSpec.continuous
  haveI : IsNoetherianRing Γ(A.X.left, c.domain j) :=
    isNoetherianRing_of_surjective _ _ (c.point_value_alg_hom j) (c.point_value_surjective j)
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (PrimeSpectrum.vanishingIdeal Z)
  choose g hg using c.point_value_surjective j
  refine ⟨s.image g, fun P h => ?_⟩
  obtain ⟨x₀⟩ : Nonempty (Spec (.of Algebraic_1)) := inferInstanceAs (Nonempty (PrimeSpectrum Algebraic_1))
  have hsub : Subsingleton (Spec (.of Algebraic_1)) := inferInstanceAs (Subsingleton (PrimeSpectrum Algebraic_1))
  have hrange : Set.range P.left ⊆ X ↔ P.left x₀ ∈ X :=
    ⟨fun H => H ⟨x₀, rfl⟩, fun H _ ⟨x, hx⟩ => hx ▸ Subsingleton.elim x₀ x ▸ H⟩
  have hx0 : x₀.asIdeal = ⊥ := (Ideal.eq_bot_or_top x₀.asIdeal).resolve_right x₀.2.ne_top
  have e1 : Z = PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal Z : Set _) := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, int_109.closure_eq]
  have hx : P.left x₀ = hU.fromSpec (PrimeSpectrum.comap (affine_point_eval h) x₀) :=
    (congrArg (fun f => f x₀) (affine_eval_recovers_point hU h)).symm
  rw [hrange, hx]
  change PrimeSpectrum.comap (affine_point_eval h) x₀ ∈ Z ↔ _
  rw [e1, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, ← hs, Submodule.span_le,
    Finset.forall_mem_image]
  constructor
  · intro H t ht
    have : affine_point_eval h t ∈ x₀.asIdeal := H ht
    rw [hx0, Ideal.mem_bot] at this
    rw [hg]
    exact this
  · intro H t ht
    change affine_point_eval h t ∈ x₀.asIdeal
    rw [hx0, Ideal.mem_bot]
    have := H ht
    rwa [hg] at this

end projective_equation_criterion

open projective_equation_criterion

theorem projective_equation_criterion_holds : projective_equation_criterion := by
  classical
  intro K A r c X hX
  choose Q hQ using etale_solution_range_bound c X hX
  let hom : (Σ _ : Fin (r + 1), MvPolynomial (Fin (r + 1)) K) → MvPolynomial (Fin (r + 1)) K := fun a =>
    Classical.choose (exists_homogenization_of_total_degree_le a.2 a.1 a.2.totalDegree le_rfl)
  have hhom := fun a : (Σ _ : Fin (r + 1), MvPolynomial (Fin (r + 1)) K) =>
    Classical.choose_spec (exists_homogenization_of_total_degree_le a.2 a.1 a.2.totalDegree le_rfl)
  let S := (Finset.univ : Finset (Fin (r + 1))).sigma Q
  let e := S.equivFin
  refine ⟨S.card, fun i => MvPolynomial.X (e.symm i).1.1 * hom (e.symm i).1,
    fun i => ⟨_, (isHomogeneous_X K _).mul (hhom _).1⟩, ?_⟩
  rintro P y ⟨j₀, h₀, h_mem_1062, hy⟩
  have h_iff_1 : ∀ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ↔ y j ≠ 0 := fun j => by
    rw [c.mem_chart_iff_is_unit_ratio h₀ j, hy j, isUnit_iff_ne_zero, mul_ne_zero_iff,
      and_iff_right h_mem_1062.ne_zero]
  have eval : ∀ (a : Σ _ : Fin (r + 1), MvPolynomial (Fin (r + 1)) K) (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain a.1),
      aeval y (MvPolynomial.X a.1 * hom a) = y a.1 * (y a.1 ^ a.2.totalDegree * affine_point_eval h (c.point_value_alg_hom a.1 a.2)) := by
    intro a h
    let w : Fin (r + 1) → Algebraic_1 := fun i => value_1 P.left _ (c.ratio a.1 i)
    have hyw : y = fun i => y a.1 * w i := funext fun i => by
      rw [hy i, hy a.1, c.ratio_mul Algebraic_1 P.left a.1 j₀ i h h₀, _root_.mul_assoc]
    have hw : w a.1 = 1 := c.value_ratio_self h
    have e2 : aeval y (hom a) = aeval (fun i => y a.1 * w i) (hom a) :=
      congrArg (fun z => aeval z (hom a)) hyw
    rw [map_mul, aeval_X, e2, aeval_def, eval_homogeneous_mul_1 _ (hhom a).1, ← aeval_def,
      (hhom a).2 Algebraic_1 w hw, ← value_eq_affine_point_eval h, c.point_value_eq_eval P h, aeval_def]
  constructor
  · intro H i
    rcases eq_or_ne (y (e.symm i).1.1) 0 with h0 | h0
    · simp [h0]
    · have h := (h_iff_1 _).2 h0
      have hq : (e.symm i).1.2 ∈ Q (e.symm i).1.1 := (Finset.mem_sigma.1 (e.symm i).2).2
      rw [eval _ h, ((hQ _ P h).1 H) _ hq]
      simp
  · intro H
    refine (hQ j₀ P h₀).2 fun q hq => ?_
    have hmem : (⟨j₀, q⟩ : Σ _ : Fin (r + 1), MvPolynomial (Fin (r + 1)) K) ∈ S :=
      Finset.mem_sigma.2 ⟨Finset.mem_univ _, hq⟩
    have := H (e ⟨_, hmem⟩)
    simp only [Equiv.symm_apply_apply] at this
    rw [eval ⟨j₀, q⟩ h₀] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h_mem_1062.ne_zero)).resolve_left
      (pow_ne_zero _ h_mem_1062.ne_zero)

end AbelianSetting_1
