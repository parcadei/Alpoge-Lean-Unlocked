module
public import P.ExistsIndexFinsetAndFamily_M04444

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

namespace EffectiveForm_1
open w_arith.V.EffectiveForm_1

structure PolynomialSystemRefinement (G w' : ℕ → ℕ) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (T₀ : Finset ι) (ρ₀ : ι → MvPolynomial ι ℤ) (x : ι → F) (m₀ : ℕ) : Type 1 where
  T : Finset ι
  ρ : ι → MvPolynomial ι ℤ
  m : ℕ
  le : m ≤ (sequence_bound_2 w')^[Fintype.card ι] m₀
  index_and_power_bounds : m₀ ≤ m
  sub : T ⊆ T₀
  keep : ∀ i ∉ T₀, ρ i = ρ₀ i
  etale : polynomial_coordinate_family_condition T ρ x
  bounded : ∀ i ∉ T, Bounded_1 m (ρ i)
  not_exceptional : ¬ Exceptional_1 (w' m) fun t : T => x t
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  w : ι → K
  gen_eq_top : gen w = ⊤
  spec : Specialises_1 w x
  rel : ∀ i ∉ T, aeval w (ρ i) = 0
  indep : AlgebraicIndependent ℚ fun t : T => w t
  D : Basis T K (Derivation ℚ K K)
  dual : ∀ s t : T, D s (w t) = if s = t then 1 else 0
  size : ∀ i, Alg_102 (G m) (fun t : T => w t) (w i)

attribute [instance] PolynomialSystemRefinement.field PolynomialSystemRefinement.charZero

private theorem jacobian_minor_det_ne_zero {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (h : polynomial_coordinate_family_condition T ρ w) :
    (Matrix.of fun i j : {l // l ∉ T} => aeval w (pderiv (j : ι) (ρ i))).det ≠ 0 := by
  intro dif_105
  obtain ⟨v, wed_100, h_loc_24619⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr dif_105
  let V : ι → K := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
  have hV : V = 0 := by
    refine h.2 V (fun l hl => by simp [V, hl]) fun i hi => ?_
    have hi' := congrFun h_loc_24619 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi'
    rw [← hi', ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [V, l.2]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, l.2, mul_comm]
  apply wed_100
  funext j
  simpa [V, j.2] using congrFun hV j.1

theorem finite_polynomial_independence_criterion {G : ℕ → ℕ} (w' : ℕ → ℕ)
    (hlift : Field.independent_specialization) (hgen : Field.coordinate_condition_of_specialization) (htan : Field.uniform_polynomial_condition)
    (h_loc_11860 : Pol_100.IsIntegralPlanePresentation G) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F]
    {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ} (hx : polynomial_coordinate_family_condition T₀ ρ₀ x)
    (hρ : ∀ i ∉ T₀, Bounded_1 m₀ (ρ₀ i)) (hcard : Fintype.card ι ≤ m₀) :
    Nonempty (PolynomialSystemRefinement G w' T₀ ρ₀ x m₀) := by
  obtain ⟨j, T, ρ, hj, hT, h_loc_6446, hb, h_le_267, hex⟩ := exists_index_finset_and_family hx hρ w'
  obtain ⟨K, _, _, w, h_loc_2355, hspec, hrel, hind⟩ := hlift ι F T ρ x h_loc_6446
  have hw : polynomial_coordinate_family_condition T ρ w := hgen ι K F T ρ w x hspec hrel h_loc_6446
  have h_loc_19368 : id ≤ sequence_bound_2 w' := fun _ => le_max_left _ _
  have hm₀ : m₀ ≤ (sequence_bound_2 w')^[j] m₀ := Function.id_le_iterate_of_id_le h_loc_19368 j m₀
  have h_le_1956 : (sequence_bound_2 w')^[j] m₀ ≤ (sequence_bound_2 w')^[Fintype.card ι] m₀ :=
    Function.monotone_iterate_of_id_le h_loc_19368 (hj.trans (Finset.card_le_univ T₀)) m₀
  let e := Equiv.sumCompl fun l => l ∈ T
  let ρ' : {l // l ∉ T} → MvPolynomial (T ⊕ {l // l ∉ T}) ℤ := fun i => rename e.symm (ρ i)
  let x' : T ⊕ {l // l ∉ T} → K := w ∘ e
  have hcomp : x' ∘ e.symm = w := by funext l; simp [x']
  have com_102 (p : MvPolynomial ι ℤ) : aeval x' (rename e.symm p) = aeval w p := by
    rw [aeval_rename, hcomp]
  have h_loc_4317 (l : T ⊕ {l // l ∉ T}) (p : MvPolynomial ι ℤ) :
      pderiv l (rename e.symm p) = rename e.symm (pderiv (e l) p) := by
    conv_lhs => rw [← e.symm_apply_apply l]
    exact pderiv_rename e.symm.injective _ _
  have h_loc_18392 : gen x' = ⊤ := by
    change IntermediateField.adjoin ℚ (Set.range (w ∘ e)) = ⊤
    rw [EquivLike.range_comp]
    exact h_loc_2355
  have h_loc_22248 (i : {l // l ∉ T}) : aeval x' (ρ' i) = 0 := by rw [com_102]; exact hrel i i.2
  have dif_105 : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ' i))).det ≠ 0 := by
    convert jacobian_minor_det_ne_zero hw using 3
    ext i j
    simp only [ρ', h_loc_4317, com_102]
    simp [e]
  have h_inj_21 : AlgebraicIndependent ℚ (x' ∘ Sum.inl) := hind
  obtain ⟨aev_100, h_arg_5503⟩ := htan T {l // l ∉ T} K ρ' x' h_loc_18392 h_loc_22248 dif_105 h_inj_21
  exact ⟨⟨T, ρ, (sequence_bound_2 w')^[j] m₀, h_le_1956, hm₀, hT, h_le_267, h_loc_6446, hb, hex, K, w, h_loc_2355, hspec,
    hrel, hind, aev_100, h_arg_5503.2.2.1, fun l => h_loc_11860 _ ι K T ρ w (hcard.trans hm₀) hb hw l⟩⟩

end EffectiveForm_1

end Corollaries_1.GeneratedCotangent_1
