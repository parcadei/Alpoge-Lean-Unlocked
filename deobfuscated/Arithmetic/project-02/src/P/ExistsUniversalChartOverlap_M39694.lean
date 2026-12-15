module
public import P.CoeffHeight_M88948
public import P.Bounded_M51105
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.is_intermediate_number_field
open NumberField Height MvPolynomial w_arith.V.EffectiveForm_1

variable {k : Type} [Field k] {r : ℕ} {κ : Type} [Fintype κ]

abbrev polynomial_family_algebra_1 (π : κ → MvPolynomial (Fin (r + 1)) k) : Type := Σ i, (π i).support

def indexed_polynomial_coeff (π : κ → MvPolynomial (Fin (r + 1)) k) (j : polynomial_family_algebra_1 π) : k := (π j.1).coeff j.2

def exists_universal_chart_overlap (π : κ → MvPolynomial (Fin (r + 1)) k) (i : κ) : MvPolynomial (polynomial_family_algebra_1 π ⊕ Fin (r + 1)) ℤ :=
  ∑ α : (π i).support, X (Sum.inl ⟨i, α⟩) * rename Sum.inr (monomial (α : Fin (r + 1) →₀ ℕ) 1)

open scoped Classical in
private def bounded_exponents_2 (n e : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin (n + 1) => Finset.range (e + 1)).image Finsupp.equivFunOnFinite.symm

private theorem card_multiindices_le_3 (n e : ℕ) : (bounded_exponents_2 n e).card ≤ (e + 1) ^ (n + 1) := by
  classical
  unfold bounded_exponents_2
  refine Finset.card_image_le.trans ?_
  simp [Fintype.card_piFinset, Finset.prod_const]

private theorem card_support_le_of_homogeneous {p : MvPolynomial (Fin (r + 1)) k} {d : ℕ} (hp : p.totalDegree ≤ d) :
    p.support.card ≤ (d + 1) ^ (r + 1) := by
  classical
  have hsub : p.support ⊆ bounded_exponents_2 r d := by
    intro m hm
    refine Finset.mem_image.2 ⟨m, Fintype.mem_piFinset.2 fun l => ?_, by simp⟩
    have h := ((Finsupp.le_degree l m).trans (le_totalDegree hm)).trans hp
    rw [Finset.mem_range]
    omega
  exact (Finset.card_le_card hsub).trans (card_multiindices_le_3 r d)

theorem aeval_chart_overlap (π : κ → MvPolynomial (Fin (r + 1)) k) (i : κ) (L : Type) [CommRing L] [Algebra k L]
    (x : Fin (r + 1) → L) :
    aeval (Sum.elim (fun j => algebraMap k L (indexed_polynomial_coeff π j)) x) (exists_universal_chart_overlap π i) = aeval x (π i) := by
  classical
  unfold exists_universal_chart_overlap
  simp only [map_sum, map_mul, aeval_X, Sum.elim_inl, aeval_rename, Sum.elim_comp_inr, aeval_monomial, map_one,
    one_mul, indexed_polynomial_coeff]
  conv_rhs => rw [(π i).as_sum]
  rw [map_sum]
  simp only [aeval_monomial]
  exact Finset.sum_coe_sort (π i).support
    (fun α => algebraMap k L ((π i).coeff α) * α.prod fun n e => x n ^ e)

theorem bounded_universal_chart_overlap (π : κ → MvPolynomial (Fin (r + 1)) k) {d : ℕ} (hd : ∀ i, (π i).totalDegree ≤ d)
    (i : κ) : Bounded_1 ((d + 2) ^ (r + 2)) (exists_universal_chart_overlap π i) := by
  classical
  have h_loc_5629 : ∀ α ∈ (Finset.univ : Finset (π i).support), Bounded_1 (1 + d)
      (X (Sum.inl ⟨i, α⟩) * rename Sum.inr (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)) :
        MvPolynomial (polynomial_family_algebra_1 π ⊕ Fin (r + 1)) ℤ) := by
    intro α _
    have hm : Bounded_1 d (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)) := by
      refine ⟨?_, ?_⟩
      · rw [totalDegree_monomial _ one_ne_zero]
        exact (le_totalDegree α.2).trans (hd i)
      · rw [support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
        simpa using Nat.one_le_two_pow
    obtain ⟨-, -, hX, -, -, -, hmul, -⟩ := bombieri_lang_height_conjecture_holds_1 (polynomial_family_algebra_1 π ⊕ Fin (r + 1)) (polynomial_family_algebra_1 π ⊕ Fin (r + 1))
      1 d (X (Sum.inl ⟨i, α⟩)) (rename Sum.inr (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)))
    obtain ⟨-, -, -, -, -, -, -, -, -, h_loc_25116, -⟩ := bombieri_lang_height_conjecture_holds_1 (Fin (r + 1)) (polynomial_family_algebra_1 π ⊕ Fin (r + 1)) d d
      (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)) 0
    exact hmul (hX _) (h_loc_25116 hm Sum.inr)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := bombieri_lang_height_conjecture_holds_1 (polynomial_family_algebra_1 π ⊕ Fin (r + 1)) (π i).support
    (1 + d) 0 0 0
  have h := (hsum Finset.univ _ h_loc_5629).1
  rw [Finset.card_univ, Fintype.card_coe] at h
  have hle : 1 + d + (π i).support.card ≤ (d + 2) ^ (r + 2) := by
    have hc := card_support_le_of_homogeneous (hd i)
    have hA : (d + 1) ^ (r + 1) ≤ (d + 2) ^ (r + 1) := Nat.pow_le_pow_left (by omega) _
    have hA1 : 1 ≤ (d + 2) ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  exact ⟨h.1.trans hle, h.2.trans (Nat.pow_le_pow_right two_pos hle)⟩

theorem card_coefficient_indices_le (π : κ → MvPolynomial (Fin (r + 1)) k) {d : ℕ} (hd : ∀ i, (π i).totalDegree ≤ d) :
    Fintype.card (polynomial_family_algebra_1 π) ≤ Fintype.card κ * (d + 1) ^ (r + 1) := by
  classical
  rw [Fintype.card_sigma]
  calc ∑ i, Fintype.card (π i).support ≤ ∑ _i : κ, (d + 1) ^ (r + 1) :=
        Finset.sum_le_sum fun i _ => by rw [Fintype.card_coe]; exact card_support_le_of_homogeneous (hd i)
    _ = Fintype.card κ * (d + 1) ^ (r + 1) := by simp

theorem sum_log_height_eq_sum_coeff_height [NumberField k] (π : κ → MvPolynomial (Fin (r + 1)) k) :
    ∑ j, logHeight₁ (indexed_polynomial_coeff π j) = ∑ i, coeffHeight_1 (π i) := by
  unfold indexed_polynomial_coeff coeffHeight_1
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_coe_sort (π i).support (fun α => logHeight₁ ((π i).coeff α))

end Corollaries_1.LogCotangent_1.is_intermediate_number_field
