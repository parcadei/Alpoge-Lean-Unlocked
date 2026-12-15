module

public import P.ResidueEvaluationCondition_M28601

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion
open MvPolynomial
open Fintype (card)

namespace PolynomialDerivatives

section Exponent
variable {ν : Type} [Fintype ν] {n : ℕ}

def place_degree_bound (m : ν → Fin (n + 1)) : ν →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)

theorem place_degree_pair (m : ν → Fin (n + 1)) (i : ν) : place_degree_bound m i = m i := rfl

theorem degree_index_injective : Function.Injective (place_degree_bound (ν := ν) (n := n)) := by
  intro m m' h
  funext i
  exact Fin.ext (by simpa [place_degree_pair] using DFunLike.congr_fun h i)

theorem sum_place_degree (m : ν → Fin (n + 1)) : ((place_degree_bound m).sum fun _ e => e) = ∑ i, (m i : ℕ) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

theorem exists_place_degree_encoding (α : ν →₀ ℕ) (h : (α.sum fun _ e => e) ≤ n) :
    ∃ m : ν → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ place_degree_bound m = α := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  refine ⟨fun i => ⟨α i, Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)).trans h)⟩, h, ?_⟩
  ext i
  rfl

end Exponent

section Decode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ}
  (u : polynomial_family_index γ σ s r n → S) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n)

theorem bounded_monomial_sum_expansion : indexed_coordinate_mv_polynomial u b I l k = ∑ m ∈ Finset.univ.filter
    (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    monomial (place_degree_bound m) (u (.inr (.inl (b, I, l, k, m)))) := rfl

theorem coeff_place_degree (m : (Fin s → σ ⊕ Fin r) → Fin (n + 1)) (hm : ∑ i, (m i : ℕ) ≤ n) :
    (indexed_coordinate_mv_polynomial u b I l k).coeff (place_degree_bound m) = u (.inr (.inl (b, I, l, k, m))) := by
  rw [bounded_monomial_sum_expansion, coeff_sum, Finset.sum_eq_single m]
  · rw [coeff_monomial]
    exact ite_eq_left_iff.2 fun h => (h rfl).elim
  · intro m' _ eva_108
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => (eva_108 (degree_index_injective h)).elim
  · intro hm'
    simp [hm] at hm'

theorem coeff_eq_zero_outside_degree (α : (Fin s → σ ⊕ Fin r) →₀ ℕ)
    (h : ∀ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n → place_degree_bound m ≠ α) :
    (indexed_coordinate_mv_polynomial u b I l k).coeff α = 0 := by
  rw [bounded_monomial_sum_expansion, coeff_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [coeff_monomial]
  exact ite_eq_right_iff.2 fun h' => (h m (Finset.mem_filter.1 hm).2 h').elim

theorem total_degree_reconstruction_le : (indexed_coordinate_mv_polynomial u b I l k).totalDegree ≤ n := by
  rw [bounded_monomial_sum_expansion]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((sum_place_degree m).le.trans (Finset.mem_filter.1 hm).2)

theorem coeff_reconstruction_mem (α : (Fin s → σ ⊕ Fin r) →₀ ℕ) :
    (indexed_coordinate_mv_polynomial u b I l k).coeff α ∈ insert 0 (Set.range u) := by
  by_cases h : ∃ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ place_degree_bound m = α
  · obtain ⟨m, hm, rfl⟩ := h
    rw [coeff_place_degree u b I l k m hm]
    exact Set.mem_insert_of_mem _ ⟨_, rfl⟩
  · push Not at h
    rw [coeff_eq_zero_outside_degree u b I l k α h]
    exact Set.mem_insert _ _

end Decode

section Encode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ}

def polynomial_family_assignment (z : Fin (card σ) → γ → S)
    (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S)
    (t₀ : Fin s → S) (h_loc_18741 : S) : polynomial_family_index γ σ s r n → S
  | .inl (b, k) => z b k
  | .inr (.inl (b, I, l, k, m)) => (q b I l k).coeff (place_degree_bound m)
  | .inr (.inr (.inl j)) => t₀ j
  | .inr (.inr (.inr _)) => h_loc_18741

theorem reconstruct_of_degree_le (z : Fin (card σ) → γ → S)
    (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S)
    (t₀ : Fin s → S) (h_loc_18741 : S) (hq : ∀ b I l k, (q b I l k).totalDegree ≤ n) :
    indexed_coordinate_mv_polynomial (polynomial_family_assignment (γ := γ) z q t₀ h_loc_18741) = q := by
  funext b I l k
  ext α
  by_cases h : ∃ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ place_degree_bound m = α
  · obtain ⟨m, hm, rfl⟩ := h
    rw [coeff_place_degree _ b I l k m hm]
    rfl
  · push Not at h
    rw [coeff_eq_zero_outside_degree _ b I l k α h]
    by_contra eva_108
    obtain ⟨m, hm, he⟩ := exists_place_degree_encoding α
      ((le_totalDegree (mem_support_iff.2 (Ne.symm eva_108))).trans (hq b I l k))
    exact h m hm he

end Encode

end PolynomialDerivatives

theorem polynomial_family_condition_17 : polynomial_relation_condition_9 := by
  intro γ σ S _ _ _ s r n
  exact ⟨fun u b I l k => ⟨PolynomialDerivatives.total_degree_reconstruction_le u b I l k, PolynomialDerivatives.coeff_reconstruction_mem u b I l k⟩,
    fun z q t₀ h_loc_18741 hq => ⟨PolynomialDerivatives.polynomial_family_assignment z q t₀ h_loc_18741, rfl, PolynomialDerivatives.reconstruct_of_degree_le z q t₀ h_loc_18741 hq, rfl, rfl⟩⟩

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion
