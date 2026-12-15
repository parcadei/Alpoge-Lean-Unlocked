module
public import P.AevalIntMemIntermediateField_M79385
public import P.AlgebraicIndependentIffRat_M57073

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.growth_duality_valuation_bound
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem aeval_specialise (S : SmoothHomogeneousPresentation) {K : Type} [Field K] [Algebra S.k K] (θ : S.k)
    (ξ : Fin (S.r + 1) → K) (q : MvPolynomial (Option (Fin (S.r + 1))) ℤ) :
    aeval ξ (GeneratedCotangent_1.specialise_1 θ q) =
      aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k K θ) ξ) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [GeneratedCotangent_1.specialise_1]
  | add p q hp hq => simp only [GeneratedCotangent_1.specialise_1, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [GeneratedCotangent_1.specialise_1, map_mul] at hp ⊢
    rw [hp]
    cases i <;> simp

theorem homogeneous_presentation_size_bound {G : ℕ → ℕ} (hG : Pol_100.EquivariantRadialContraction G) (h_le_422 : Num_100 G) (S : SmoothHomogeneousPresentation) {g : ℕ} {θ : S.k}
    (hS : S.homogeneous_chart_data g θ) {K : Type} [Field K] [CharZero K] [Algebra S.k K] {τ : Type} [Fintype τ] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {m : ℕ} (hgm : g ≤ m) (L : IntermediateField ℚ K)
    (hθ : algebraMap S.k K θ ∈ L) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → K)
    (hξ : ∀ l, ξ l ∈ L ∧ Alg_102 m y (ξ l)) (D : K → K) (hD : ∀ l, D (ξ l) ∈ L ∧ Alg_102 m y (D (ξ l)))
    (a : Fin S.ω.g) : S.ω.value_1 a o ξ D ∈ L ∧ Alg_102 (G^[2] m) y (S.ω.value_1 a o ξ D) := by
  obtain ⟨_, h_loc_5004, -⟩ := id hS
  choose q hq h_loc_5649 using fun l => h_loc_5004.2.2.2.2.2.2.2 a o l
  let w : Option (Fin (S.r + 1)) ⊕ Fin (S.r + 1) → K :=
    Sum.elim (fun j => j.elim (algebraMap S.k K θ) ξ) fun l => D (ξ l)
  let Q : MvPolynomial (Option (Fin (S.r + 1)) ⊕ Fin (S.r + 1)) ℤ :=
    ∑ l, rename Sum.inl (q l) * X (Sum.inr l)
  have hQ : aeval w Q = S.ω.value_1 a o ξ D := by
    simp only [Q, map_sum, map_mul, aeval_rename, aeval_X, HomogeneousCoefficientSystem.value_1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← h_loc_5649 l, aeval_specialise]
    rfl
  have h_le_1649 : ∀ j, w j ∈ L := by
    rintro ((_ | l) | l)
    · exact hθ
    · exact (hξ l).1
    · exact (hD l).1
  have hr : S.r + 1 ≤ g := h_loc_5004.2.2.2.1
  have h2 : (m + 2) ^ 2 ≤ G m := (Nat.pow_le_pow_right (by omega) (by omega)).trans (h_le_422.2 m)
  have hQb : Bounded_1 (G m) Q := by
    have h := Bounded_1.pol_100 Finset.univ (fun l => rename Sum.inl (q l) * X (Sum.inr l)) (g := g + 1)
      (fun l _ => ((hq l).rename _).mul (degree_coeff_bound_variable _))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.mono (by nlinarith)
  have hm : m ≤ G m := (h_le_422.weight_lt_of_boundary_bound m).le
  refine ⟨hQ ▸ aeval_int_mem_intermediate_field L w h_le_1649 Q, ?_⟩
  refine ((hG.2.1 : Pol_100.is_adapted_family G) { K := K, τ := τ, y := y, indep := hy } (G m) _).1 w _ (fun j => ?_)
    ⟨Q, 1, hQb, bounded_of_variable_or_constant _, by simp, by rw [map_one, one_mul, hQ]⟩
  rcases j with (_ | l) | l
  · exact (SmoothHomogeneousPresentation.alg_of_size_chart_scalar S hS y).mono (hgm.trans hm)
  · exact (hξ l).2.mono hm
  · exact (hD l).2.mono hm

end Corollaries_1.LogCotangent_1.growth_duality_valuation_bound
