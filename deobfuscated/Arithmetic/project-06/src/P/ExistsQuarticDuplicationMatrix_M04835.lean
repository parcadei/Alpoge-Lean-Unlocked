module
public import P.EliminationPolynomialAtNone_M03344

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.IntegralPolynomialCoordinates
open MvPolynomial AbcStatement_1 w_arith.V.EffectiveForm_1
open Fintype (card)

namespace arithmetic_bound_of_polynomial_relation

theorem bounded_rename_of_le {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ} {P : MvPolynomial σ ℤ}
    (h : Bounded_1 g P) : Bounded_1 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

theorem map_rename_map_aeval {σ τ F : Type} [CommRing F] (P : Polynomial (MvPolynomial σ ℤ)) (ρ : σ → τ)
    (v : τ → F) :
    (P.map (rename ρ).toRingHom).map (aeval v).toRingHom = P.map (aeval (v ∘ ρ)).toRingHom := by
  rw [Polynomial.map_map]
  congr 1
  exact RingHom.ext fun q => by
    change aeval v (rename ρ q) = aeval (v ∘ ρ) q
    rw [aeval_rename]

theorem sum_option_reindex_injective {γ ι : Type} : Function.Injective (sum_option_reassoc : γ ⊕ Option ι → (γ ⊕ Unit) ⊕ ι) := by
  rintro (a | _ | a) (b | _ | b) h <;> simp_all [sum_option_reassoc]

def restore_distinguished_index {γ ι : Type} (l : ι) : (γ ⊕ Unit) ⊕ {i // i ≠ l} → γ ⊕ ι :=
  Sum.elim (Sum.elim Sum.inl fun _ => Sum.inr l) fun i => Sum.inr i.1

theorem variable_reindex_injective {γ ι : Type} (l : ι) : Function.Injective (restore_distinguished_index (γ := γ) l) := by
  rintro ((a | _) | ⟨a, ha⟩) ((b | _) | ⟨b, hb⟩) h <;> simp only [restore_distinguished_index, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq] at h ⊢
  · exact h
  · exact hb h.symm
  · exact ha h
  · exact Subtype.ext h

def algebraic_coordinate_polynomial_condition {γ ι F : Type} [Field F] (E : ℕ) (c : γ → F) (y : ι → AlgebraicClosure F) (n : ι → ℕ)
    (P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (l : ι) : Prop :=
  y l = n l ∨ ((P l).natDegree ≤ E ∧ (∀ k, Bounded_1 E ((P l).coeff k)) ∧
    (P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom ≠ 0 ∧
    Polynomial.aeval (y l) ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom) = 0)

theorem exists_quartic_duplication_matrix (exists_square_parameter_configuration : elimination_polynomial_at_none) (m : ℕ) : ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F]
    [CharZero F] (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → F) (S : Finset ι), S.card = m →
    card ι ≤ M → (∀ i, Bounded_1 g (Y i)) → w_arith.IntegralPolynomialCoordinates.mv_polynomial_family_specialization Y (algebraMap F (AlgebraicClosure F) ∘ c) →
    ∃ (y : ι → AlgebraicClosure F) (n : ι → ℕ) (P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
      (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) ∧
      ∀ l, n l ≤ w_arith.IntegralPolynomialCoordinates.integrality_degree_bound_2 M g ∧ (l ∈ S → algebraic_coordinate_polynomial_condition (w_arith.IntegralPolynomialCoordinates.integrality_degree_bound_2 M g) c y n P l) := by
  induction m with
  | zero =>
    intro γ ι κ F _ _ _ _ _ M g Y c S hS _ _ hme_100
    obtain ⟨y, hy⟩ := hme_100
    refine ⟨y, 0, 0, hy, fun l => ⟨Nat.zero_le _, fun hl => ?_⟩⟩
    simp [Finset.card_eq_zero.mp hS] at hl
  | succ m ih =>
    intro γ ι κ F _ _ _ _ _ M g Y c S hS hM hY hme_100
    classical
    obtain ⟨l, hl⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    have hS' : (S.erase l).card = m := by rw [Finset.card_erase_of_mem hl, hS]; rfl
    set φ := Equiv.optionSubtypeNe l
    set Y' : κ → MvPolynomial (γ ⊕ Option {i // i ≠ l}) ℤ := fun k => rename (Sum.map id φ.symm) (Y k) with hY'
    have hinj : Function.Injective (Sum.map id φ.symm : γ ⊕ ι → _) :=
      Sum.map_injective.mpr ⟨Function.injective_id, φ.symm.injective⟩
    have hM' : card (Option {i // i ≠ l}) ≤ M := by rw [Fintype.card_congr φ]; exact hM
    have h_loc_12781 : ∀ k, Bounded_1 g (Y' k) := fun k => bounded_rename_of_le hinj (hY k)
    have hcomp : ∀ w : ι → AlgebraicClosure F,
        Sum.elim (algebraMap F _ ∘ c) (w ∘ φ) ∘ Sum.map id φ.symm = Sum.elim (algebraMap F _ ∘ c) w := by
      intro w; funext x; rcases x with j | i <;> simp
    rcases exists_square_parameter_configuration γ {i // i ≠ l} κ F M g Y' c hM' h_loc_12781 with ⟨t, ht, h_arg_6753⟩ | ⟨Q, h_loc_7783, hQb, h_ne_zero_368, h_loc_13065⟩
    ·
      set S'' : Finset {i // i ≠ l} := (S.erase l).subtype (· ≠ l)
      have hS'' : S''.card = m := by
        rw [Finset.card_subtype, Finset.filter_true_of_mem fun i hi => Finset.ne_of_mem_erase hi, hS']
      obtain ⟨y', n', P', hy', h'⟩ := ih (γ ⊕ Unit) {i // i ≠ l} κ F M g (fun k => rename sum_option_reassoc (Y' k))
        (Sum.elim c fun _ => (t : F)) S'' hS'' ((Fintype.card_subtype_le _).trans hM)
        (fun k => bounded_rename_of_le sum_option_reindex_injective (h_loc_12781 k)) h_arg_6753
      set ρ : (γ ⊕ Unit) ⊕ {i // i ≠ l} → γ ⊕ ι := restore_distinguished_index l
      have hρ : Function.Injective ρ := variable_reindex_injective l
      let y : ι → AlgebraicClosure F := fun i => if h : i = l then (t : AlgebraicClosure F) else y' ⟨i, h⟩
      let n : ι → ℕ := fun i => if h : i = l then t else n' ⟨i, h⟩
      let P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ) :=
        fun i => if h : i = l then 0 else (P' ⟨i, h⟩).map (rename ρ).toRingHom
      have h_loc_24996 : (Sum.elim (algebraMap F _ ∘ Sum.elim c fun _ => (t : F)) y' ∘ sum_option_reassoc) ∘ Sum.map id φ.symm =
          Sum.elim (algebraMap F _ ∘ c) y := by
        funext x
        rcases x with j | i
        · simp [sum_option_reassoc]
        · by_cases hi : i = l
          · subst hi; simp [φ, sum_option_reassoc, y]
          · simp [φ, sum_option_reassoc, y, hi, Equiv.optionSubtypeNe_symm_of_ne hi]
      have wed_100 : (Sum.elim c fun i => (n i : F)) ∘ ρ = Sum.elim (Sum.elim c fun _ => (t : F)) fun i => (n' i : F) := by
        funext x
        rcases x with (j | _) | ⟨j, hj⟩
        · simp [ρ, restore_distinguished_index]
        · simp [ρ, restore_distinguished_index, n]
        · simp [ρ, restore_distinguished_index, n, hj]
      refine ⟨y, n, P, fun k => ?_, fun i => ⟨?_, fun hiS => ?_⟩⟩
      · have := hy' k
        rwa [hY', aeval_rename, aeval_rename, h_loc_24996] at this
      · by_cases hi : i = l
        · simpa [n, hi] using ht
        · simpa [n, hi] using (h' ⟨i, hi⟩).1
      · by_cases hi : i = l
        · left; simp [y, n, hi]
        · have hmem : (⟨i, hi⟩ : {i // i ≠ l}) ∈ S'' := Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hi, hiS⟩)
          rcases (h' ⟨i, hi⟩).2 hmem with h1 | ⟨hd, hb, h0, hr⟩
          · left; simpa [y, n, hi] using h1
          · right
            simp only [y, P, hi, ↓reduceDIte]
            rw [map_rename_map_aeval, wed_100]
            refine ⟨Polynomial.natDegree_map_le.trans hd, fun k => ?_, h0, hr⟩
            rw [Polynomial.coeff_map]
            exact bounded_rename_of_le hρ (hb k)
    · obtain ⟨y, n, P, hy, h⟩ := ih γ ι κ F M g Y c (S.erase l) hS' hM hY hme_100
      refine ⟨y, n, fun i => if i = l then Q.map (rename Sum.inl).toRingHom else P i, hy, fun i => ⟨(h i).1, ?_⟩⟩
      intro hi
      by_cases intermediate_valuation_condition_holds_2 : i = l
      · subst intermediate_valuation_condition_holds_2
        have com_102 : (Q.map (rename Sum.inl).toRingHom).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom =
            Q.map (aeval c).toRingHom := by
          rw [map_rename_map_aeval]; rfl
        right
        simp only [↓reduceIte, com_102]
        refine ⟨Polynomial.natDegree_map_le.trans h_loc_7783, fun k => ?_, h_ne_zero_368, ?_⟩
        · rw [Polynomial.coeff_map]; exact bounded_rename_of_le Sum.inl_injective (hQb k)
        · have := h_loc_13065 (y ∘ φ) fun k => by
            rw [hY', aeval_rename, hcomp]; exact hy k
          simpa [φ] using this
      · have := (h i).2 (Finset.mem_erase.mpr ⟨intermediate_valuation_condition_holds_2, hi⟩)
        simpa only [algebraic_coordinate_polynomial_condition, intermediate_valuation_condition_holds_2, ↓reduceIte] using this

end arithmetic_bound_of_polynomial_relation

theorem number_field_polynomial_criterion_29 : arithmetic_bound_of_polynomial_relation := by
  intro exists_square_parameter_configuration γ ι κ F _ _ _ _ _ M g Y c hM hY hme_100
  obtain ⟨y, n, P, hy, h⟩ := arithmetic_bound_of_polynomial_relation.exists_quartic_duplication_matrix exists_square_parameter_configuration _ γ ι κ F M g Y c Finset.univ rfl hM hY hme_100
  exact ⟨y, n, P, hy, fun l => ⟨(h l).1, (h l).2 (Finset.mem_univ l)⟩⟩

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.IntegralPolynomialCoordinates
