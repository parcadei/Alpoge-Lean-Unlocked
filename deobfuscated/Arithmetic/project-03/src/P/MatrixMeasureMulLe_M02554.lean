module
public import P.ResidueEvaluationCondition_M28601
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open Fintype (card)

namespace PolynomialDegreeBounds

theorem height_polynomial_bound_mono {ν : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial ν ℤ)} (h : g ≤ g')
    (hq : height_polynomial_bound g q) : height_polynomial_bound g' q :=
  ⟨hq.1.trans h, fun k => bombieri_lang_height_conjecture_1.effective_form_bound_mono h (hq.2 k)⟩

theorem quartic_le_majorant {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  unfold power_growth_bound
  calc (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) ((by norm_num : 4 ≤ 100).trans
      (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem mat_101 {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) {K : ℕ} (hK : K ≤ 2 * a * a + 1) (y : ℕ) : K * y ≤ G y := by
  refine le_trans ?_ (hG.2 y)
  unfold power_growth_bound
  have hX : a + 2 ≤ a + y + 2 := by omega
  have hK' : K ≤ (a + y + 2) * (a + y + 2) * (a + y + 2) := by nlinarith
  calc K * y ≤ ((a + y + 2) * (a + y + 2) * (a + y + 2)) * (a + y + 2) := Nat.mul_le_mul hK' (by omega)
    _ = (a + y + 2) ^ 4 := by ring
    _ ≤ (a + y + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) ((by norm_num : 4 ≤ 100).trans
      (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem parameter_sum_le_sq {a m r s : ℕ} (hs : s ≤ m) (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    m * r + m * ((m + r) ^ s * (m + r)) + 1 ≤ 2 * a * a + 1 := by
  have h1 : m + r + 1 ≤ a := (Nat.le_self_pow (by omega) _).trans ha
  have h2 : (m + r) ^ s * (m + r) ≤ a :=
    calc (m + r) ^ s * (m + r) = (m + r) ^ (s + 1) := (pow_succ _ _).symm
      _ ≤ (m + r + 1) ^ (s + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (m + r + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ a := ha
  have h3 : m * r ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
  have h4 : m * ((m + r) ^ s * (m + r)) ≤ a * a := Nat.mul_le_mul (by omega) h2
  nlinarith

theorem height_bound_of_scaled_root (scaled_root_bound : bounded_equations_for_universal_vanishing) {γ ι : Type} {s b B : ℕ} (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (D P : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) (hW : W.Monic) (h_le_6269 : height_polynomial_bound b W)
    (hD : height_polynomial_bound b D) (hP : height_polynomial_bound b P) (hB : (b + 2) ^ 4 ≤ B)
    (Q : ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'], (γ → S) → (ι → S) → (Fin s → S') → S' → Prop)
    (hQ : ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S) (u : ι → S) (t : Fin s → S')
      (ϑ : S'), Q S S' c u t ϑ ↔ (eval_polynomial_mv_polynomial (algebraMap S S' ∘ c) t ϑ W = 0 →
        eval_polynomial_mv_polynomial (algebraMap S S' ∘ Sum.elim c u) t ϑ D ≠ 0 → eval_polynomial_mv_polynomial (algebraMap S S' ∘ Sum.elim c u) t ϑ P = 0)) :
    UltrafilterBoxFamily (fun S _ _ c u => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), Q S S' c u t ϑ) B := by
  obtain ⟨κ, hκ, Y, hY, hiff⟩ := scaled_root_bound γ ι s b W D P hW h_le_6269 hD hP
  let f : γ ⊕ ι → γ ⊕ ι ⊕ Empty := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  refine ⟨Empty, κ, inferInstance, hκ, fun i => rename f (Y i), by simp,
    fun i => bombieri_lang_height_conjecture_1.effective_form_bound_mono hB (bombieri_lang_height_conjecture_1.bounded_rename_of_le (hY i) f), ?_⟩
  intro S _ _ c u
  have hcomp : ∀ w : Empty → S, Sum.elim c (Sum.elim u w) ∘ f = Sum.elim c u := by
    intro w
    funext x
    rcases x with x | x <;> rfl
  constructor
  · intro h
    refine ⟨Empty.elim, fun i => ?_⟩
    rw [aeval_rename, hcomp]
    exact (hiff S c u).1 (fun S' _ _ t ϑ => (hQ S S' c u t ϑ).1 (h S' t ϑ)) i
  · rintro ⟨w, hw⟩ S' _ _ t ϑ
    refine (hQ S S' c u t ϑ).2 ?_
    refine (hiff S c u).2 (fun i => ?_) S' t ϑ
    have := hw i
    rwa [aeval_rename, hcomp] at this

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (n : ℕ)

def polynomial_family_specialization_1 (b : Fin (card σ)) (i : Fin r) (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
    (u : polynomial_family_index γ σ s r n → S) (t : Fin s → S') (ϑ : S') : Prop :=
  let c' := algebraMap S S' ∘ c
  𝒮.Regular_1 c' t ϑ → ∑ l, aeval (𝒮.exists_geometric_bound_of_generators c' t ϑ) (pderiv l (ρ i)) *
    (𝒮.exists_geometric_bound_of_generators c' t ϑ l * 𝒮.extended_substitution c' t ϑ (Sum.elim (algebraMap S S' ∘ indexed_coordinate_family u b) 0) l) = 0

def IntegralAt_1 (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (S : Type) [Field S] (S' : Type) [Field S']
    [Algebra S S'] (c : γ → S) (u : polynomial_family_index γ σ s r n → S) (t : Fin s → S') (ϑ : S') : Prop :=
  let c' := algebraMap S S' ∘ c
  𝒮.Regular_1 c' t ϑ → ∀ y, 𝒮.row_100 c' t ϑ I ≠ 0 →
    let v := 𝒮.extended_substitution c' t ϑ (Sum.elim (algebraMap S S' ∘ indexed_coordinate_family u b) y)
    (∀ j, v (I j) = 0) → v l ^ n +
      ∑ k, aeval (fun I' => 𝒮.row_100 c' t ϑ I' / 𝒮.row_100 c' t ϑ I) (indexed_coordinate_mv_polynomial u b I l k) * v l ^ (k : ℕ) = 0

def FinitePadicDifferentialData : (Fin (card σ) × Fin r) ⊕ (Fin (card σ) × (Fin s → σ ⊕ Fin r) × (σ ⊕ Fin r)) →
    ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (polynomial_family_index γ σ s r n → S) → Prop :=
  fun j S _ _ c u => match j with
    | .inl (b, i) => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), polynomial_family_specialization_1 𝒮 ρ n b i S S' c u t ϑ
    | .inr (b, I, l) => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        IntegralAt_1 𝒮 n b I l S S' c u t ϑ

theorem indexed_coordinate_condition (S : Type) [Field S] [CharZero S] (c : γ → S) (u : polynomial_family_index γ σ s r n → S) :
    (∀ j, FinitePadicDifferentialData 𝒮 ρ n j S c u) ↔ monic_system_substitution 𝒮 ρ c n (indexed_coordinate_family u) (indexed_coordinate_mv_polynomial u) := by
  constructor
  · intro h S' _ _ t ϑ hreg b
    exact ⟨fun i => h (.inl (b, i)) S' t ϑ hreg, fun I y hm wed_100 l => h (.inr (b, I, l)) S' t ϑ hreg y hm wed_100⟩
  · rintro h (⟨b, i⟩ | ⟨b, I, l⟩)
    · intro S' _ _ t ϑ hreg
      exact (h S' t ϑ hreg b).1 i
    · intro S' _ _ t ϑ hreg y hm _ wed_100
      exact (h S' t ϑ hreg b).2 I y hm wed_100 l

end PolynomialDegreeBounds

open PolynomialDegreeBounds in
theorem polynomial_specialization_property_1 : degree_condition_of_residue_evaluation := by
  intro h_loc_23921 scaled_root_bound htan hint a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hsize
  obtain ⟨hmono, h_loc_24305, hconj⟩ := h_loc_23921
  have hW : height_polynomial_bound (G g) 𝒮.W :=
    height_polynomial_bound_mono ((Nat.le_add_right g 2).trans ((Nat.le_self_pow (by norm_num : (4 : ℕ) ≠ 0) _).trans (quartic_le_majorant hG g)))
      hsize.2.1
  have hB : (G g + 2) ^ 4 ≤ G^[2] g := quartic_le_majorant hG (G g)
  have h_loc_8839 : ∀ j, UltrafilterBoxFamily (FinitePadicDifferentialData 𝒮 ρ n j) (G^[2] g) := by
    rintro (⟨b, i⟩ | ⟨b, I, l⟩)
    · obtain ⟨D, P, hD, hP, hiff⟩ := htan a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize b i
      exact height_bound_of_scaled_root scaled_root_bound 𝒮.W D P 𝒮.monic hW hD hP hB (polynomial_family_specialization_1 𝒮 ρ n b i)
        (fun S _ S' _ _ c u t ϑ => hiff S S' c u t ϑ)
    · obtain ⟨D, P, hD, hP, hiff⟩ := hint a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize b I l
      exact height_bound_of_scaled_root scaled_root_bound 𝒮.W D P 𝒮.monic hW hD hP hB (IntegralAt_1 𝒮 n b I l)
        (fun S _ S' _ _ c u t ϑ => hiff S S' c u t ϑ)
  have hK : card ((Fin (card σ) × Fin r) ⊕ (Fin (card σ) × (Fin s → σ ⊕ Fin r) × (σ ⊕ Fin r))) + 1 ≤
      2 * a * a + 1 := by
    simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using parameter_sum_le_sq hs ha
  exact h_loc_24305 _ _ _ _ _ (indexed_coordinate_condition 𝒮 ρ n) (hmono _ _ _ _ _ (mat_101 hG hK (G^[2] g)) (hconj _ _ _ _ _ h_loc_8839))

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion
