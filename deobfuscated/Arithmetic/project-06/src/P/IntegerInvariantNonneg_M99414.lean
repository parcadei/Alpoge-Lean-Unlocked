import P.AugmentedCoordinateLevelWeightBounds_M29261

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 MvPolynomial NumberField translated_modular_norm

namespace has_negligible_height

variable {F : Type} [Field F] [NumberField F]

theorem integer_invariant_nonneg (x : 𝓞 F) : 0 ≤ lie_hom_of_commutator x :=
  Real.log_nonneg (le_max_left _ _)

theorem lie_hom_map_zero : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
  simp [lie_hom_of_commutator, house]

theorem log_unit_neg_one : lie_hom_of_commutator (-1 : 𝓞 F) = 0 := by
  have h : house (-1 : F) = 1 := by
    simpa using house_intCast (K := F) (-1)
  simp [lie_hom_of_commutator, h]

theorem coeff_rename_eq_or_zero {R σ τ : Type} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ R) (a : τ →₀ ℕ) :
    (∃ b, (rename f P).coeff a = P.coeff b) ∨ (rename f P).coeff a = 0 := by
  by_cases h : ∃ b : σ →₀ ℕ, Finsupp.mapDomain f b = a
  · obtain ⟨b, rfl⟩ := h
    exact Or.inl ⟨b, coeff_rename_mapDomain f hf P b⟩
  · refine Or.inr (coeff_rename_eq_zero f P a fun b hb => (h ⟨b, hb⟩).elim)

theorem complexity_rename_left {ι : Type} {k Q Q' : ℕ} {J : ℝ} (hk : 1 ≤ k) (hQ : Q' ≤ Q) (blo_104 : 0 < J)
    {s : ℕ} (P : MvPolynomial ι (𝓞 F)) (hP : integral_polynomial_height_condition k Q J P) :
    integral_polynomial_height_condition (polynomial_complexity_step k) Q' (2 * J) (rename (Sum.inl : ι → level_index_type ι s) P) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_rename_le _ _).trans (hP.1.trans ?_)
    unfold polynomial_complexity_step
    nlinarith
  · have key : ∀ x : 𝓞 F, (Q : ℝ) * lie_hom_of_commutator x ≤ J → (Q' : ℝ) * lie_hom_of_commutator x ≤ 2 * J := fun x hx => by
      have : (Q' : ℝ) * lie_hom_of_commutator x ≤ Q * lie_hom_of_commutator x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (integer_invariant_nonneg x)
      linarith
    rcases coeff_rename_eq_or_zero Sum.inl_injective P a with ⟨b, hb⟩ | hb
    · rw [hb]; exact key _ (hP.2 b)
    · rw [hb, lie_hom_map_zero]; linarith

theorem binomial_relation_coeff_cases {σ : Type} (c : 𝓞 F) {x y w : σ} (hy : x ≠ y) (hw : x ≠ w) (a : σ →₀ ℕ) :
    (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = c ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = -1 ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = 0 := by
  classical
  have h_loc_12064 : (X y * X w : MvPolynomial σ (𝓞 F)) = monomial (Finsupp.single y 1 + Finsupp.single w 1) 1 := by
    simp [X, monomial_mul_monomial]
  rw [coeff_sub, coeff_C_mul, h_loc_12064, coeff_X, coeff_monomial]
  by_cases h1 : Finsupp.single x 1 = a
  · have h2 : ¬ Finsupp.single y 1 + Finsupp.single w 1 = a := by
      subst h1
      intro h
      have := congrArg (fun g : σ →₀ ℕ => g x) h
      simp [hy, hw] at this
    simp [h1, h2]
  · by_cases h2 : Finsupp.single y 1 + Finsupp.single w 1 = a <;> simp [h1, h2]

end has_negligible_height

open has_negligible_height in
theorem polynomial_product_condition_holds : polynomial_product_condition_2 := by
  intro F _ _ ι κ s k Q Q' J z ρ u U V m hk hQ blo_104 hρ hm i
  rcases i with i | j
  · refine ⟨complexity_rename_left hk hQ blo_104 (ρ i) (hρ i).1, ?_⟩
    simp only [extend_polynomial_family, Sum.elim_inl, eval_rename]
    exact (hρ i).2
  · refine ⟨⟨?_, fun a => ?_⟩, ?_⟩
    · simp only [extend_polynomial_family, Sum.elim_inr]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        unfold polynomial_complexity_step; nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, totalDegree_X]
        unfold polynomial_complexity_step; nlinarith
    · simp only [extend_polynomial_family, Sum.elim_inr]
      rcases binomial_relation_coeff_cases (m j) (x := (Sum.inl (u j) : level_index_type ι s))
          (y := Sum.inr (Sum.inl j)) (w := Sum.inr (Sum.inr j)) Sum.inl_ne_inr Sum.inl_ne_inr a
        with h | h | h
      · rw [h]; exact (hm j).2
      · rw [h, log_unit_neg_one]; linarith
      · rw [h, lie_hom_map_zero]; linarith
    · simp [extend_polynomial_family, augmented_coordinates_1, (hm j).1]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
