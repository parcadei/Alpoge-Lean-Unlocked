import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.SumExEqIteDvd_M71685
import P.ExistsEmbeddingConjugation_M28464
import P.CardCharacterGroupEq_M59208

namespace Deduction_1
namespace is_admissible_shift

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [IsGalois K L] in
open scoped Classical in
private lemma card_nontrivial_characters (hab : ∀ a b : Gal(L/K), a * b = b * a) (τ : Gal(L/K))
    (hτ : orderOf τ = 2) :
    ((sum_ex_eq_ite_dvd_1 K L).filter (fun ψ => ψ τ ≠ 1)).card = Nat.card Gal(L/K) / 2 := by
  have hsum := sum_characters_trivial_on_subgroup_1 hab (Subgroup.zpowers τ) 1
  rw [Nat.card_zpowers, hτ] at hsum
  simp only [Subgroup.one_mem, ite_true] at hsum
  have hiff : ∀ ψ : Gal(L/K) →* ℂˣ, (∀ x ∈ Subgroup.zpowers τ, ψ x = 1) ↔ ψ τ = 1 := by
    intro ψ
    rw [Subgroup.forall_mem_zpowers]
    exact ⟨fun h => by simpa using h 1, fun h m => by rw [map_zpow, h, one_zpow]⟩
  have heq : ((sum_ex_eq_ite_dvd_1 K L).filter (fun ψ => ψ τ = 1)).card = Nat.card Gal(L/K) / 2 := by
    have h2 : ∑ ψ ∈ sum_ex_eq_ite_dvd_1 K L, (if ψ τ = 1 then (1 : ℂ) else 0) =
        ((Nat.card Gal(L/K) / 2 : ℕ) : ℂ) := by
      rw [← hsum]
      refine Finset.sum_congr rfl (fun ψ _ => ?_)
      by_cases h : ψ τ = 1
      · simp [h, hiff]
      · simp [h, hiff]
    rw [Finset.sum_boole] at h2
    exact_mod_cast h2
  have h_le_3987 : (sum_ex_eq_ite_dvd_1 K L).card = Nat.card Gal(L/K) := card_character_group_eq hab
  have hsplit : ((sum_ex_eq_ite_dvd_1 K L).filter (fun ψ => ψ τ = 1)).card +
      ((sum_ex_eq_ite_dvd_1 K L).filter (fun ψ => ψ τ ≠ 1)).card = (sum_ex_eq_ite_dvd_1 K L).card := by
    convert Finset.card_filter_add_card_filter_not (s := sum_ex_eq_ite_dvd_1 K L)
      (fun ψ : Gal(L/K) →* ℂˣ => ψ τ = 1)
  have exi_115 : 2 ∣ Nat.card Gal(L/K) := hτ ▸ orderOf_dvd_natCard τ
  omega

theorem complex_places_extension_formula (hr : dirichlet_series_condition_1) (hab : ∀ a b : Gal(L/K), a * b = b * a) :
    ∑ ψ ∈ sum_ex_eq_ite_dvd_1 K L, (ideal_character_of_galois_character hr ψ).real_places.card + Nat.card Gal(L/K) * nrComplexPlaces K =
      nrComplexPlaces L := by
  classical
  choose φ τ hφ hτ using fun v : {v : InfinitePlace K // v.IsReal} =>
    exists_embedding_conjugation (L := L) v
  have hU : ∀ v, τ v = 1 ↔ v.1.IsUnramifiedIn L := by
    intro v
    have hc : (InfinitePlace.mk (φ v)).comap (algebraMap K L) = v.1 := by
      rw [comap_mk, hφ v, mk_embedding]
    rw [← hc, isUnramifiedIn_comap, (hτ v).isUnramified_mk_iff]
  have h_loc_18314 : ∀ v, ((sum_ex_eq_ite_dvd_1 K L).filter (fun ψ => ψ (τ v) ≠ 1)).card =
      if v.1.IsUnramifiedIn L then 0 else Nat.card Gal(L/K) / 2 := by
    intro v
    split_ifs with h
    · rw [← hU] at h
      simp [h]
    · rw [← hU] at h
      exact card_nontrivial_characters hab _ (ComplexEmbedding.orderOf_isConj_two_of_ne_one (hτ v) h)
  have h1 : ∀ ψ, (ideal_character_of_galois_character hr ψ).real_places = Finset.univ.filter (fun v => ψ (τ v) ≠ 1) := by
    intro ψ
    ext v
    simp [mem_real_places_iff hr ψ v (φ v) (τ v) (hφ v) (hτ v)]
  have hL : ∑ ψ ∈ sum_ex_eq_ite_dvd_1 K L, (ideal_character_of_galois_character hr ψ).real_places.card =
      (Finset.univ.filter
        (fun v : {v : InfinitePlace K // v.IsReal} => ¬ v.1.IsUnramifiedIn L)).card *
        (Nat.card Gal(L/K) / 2) := by
    calc ∑ ψ ∈ sum_ex_eq_ite_dvd_1 K L, (ideal_character_of_galois_character hr ψ).real_places.card
        = ∑ ψ ∈ sum_ex_eq_ite_dvd_1 K L, ∑ v, (if ψ (τ v) ≠ 1 then 1 else 0) := by
          refine Finset.sum_congr rfl (fun ψ _ => ?_)
          rw [h1, Finset.card_filter]
      _ = ∑ v : {v : InfinitePlace K // v.IsReal}, ∑ ψ ∈ sum_ex_eq_ite_dvd_1 K L, (if ψ (τ v) ≠ 1 then 1 else 0) := Finset.sum_comm
      _ = ∑ v : {v : InfinitePlace K // v.IsReal}, (if v.1.IsUnramifiedIn L then 0 else Nat.card Gal(L/K) / 2) := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [← Finset.card_filter, h_loc_18314]
      _ = _ := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  have h_loc_17422 : ∀ v : InfinitePlace K, ¬ v.IsUnramifiedIn L → v.IsReal := by
    intro v wed_100
    by_contra hc
    rw [not_isReal_iff_isComplex] at hc
    exact wed_100 (fun w hw => isUnramified_iff.mpr (Or.inr (by rw [hw]; exact hc)))
  have hB : (Finset.univ.filter
        (fun v : {v : InfinitePlace K // v.IsReal} => ¬ v.1.IsUnramifiedIn L)).card =
      (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card := by
    rw [Finset.compl_filter]
    refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
    · intro a ha
      simpa using ha
    · intro a _ b _ h
      exact Subtype.ext h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact ⟨⟨b, h_loc_17422 b hb⟩, by simpa using hb, rfl⟩
  have decode_assignment := card_eq_card_isUnramifiedIn K L
  have indexed_polynomial_row := Finset.card_add_card_compl ({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces] at decode_assignment indexed_polynomial_row
  have E2 := card_add_two_mul_card_eq_rank L
  rw [← Module.finrank_mul_finrank ℚ K L, ← card_add_two_mul_card_eq_rank K] at E2
  have exists_bounded_lattice_generators_1 : Nat.card Gal(L/K) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  rw [← exists_bounded_lattice_generators_1] at decode_assignment E2
  have exi_115 : (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card = 0 ∨
      2 * (Nat.card Gal(L/K) / 2) = Nat.card Gal(L/K) := by
    rcases Nat.eq_zero_or_pos (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card
      with h | h
    · exact Or.inl h
    · right
      obtain ⟨v, wed_100⟩ := Finset.card_pos.mp h
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at wed_100
      exact Nat.two_mul_div_two_of_even (even_card_aut_of_not_isUnramifiedIn wed_100)
  rw [hL, hB]
  generalize (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card = B at decode_assignment indexed_polynomial_row exi_115 ⊢
  generalize ((Finset.univ.filter (fun v : InfinitePlace K => v.IsUnramifiedIn L))).card = U
    at decode_assignment indexed_polynomial_row
  generalize Nat.card Gal(L/K) / 2 = m at decode_assignment exi_115 ⊢
  generalize Nat.card Gal(L/K) = n at decode_assignment E2 exi_115 ⊢
  have finitary_prime_condition : B * n = 2 * (B * m) := by
    rcases exi_115 with h | h
    · simp [h]
    · rw [← h]; ring
  zify at decode_assignment E2 indexed_polynomial_row finitary_prime_condition ⊢
  linear_combination decode_assignment - E2 + (n : ℤ) * indexed_polynomial_row - finitary_prime_condition

end

end is_admissible_shift
end Deduction_1
