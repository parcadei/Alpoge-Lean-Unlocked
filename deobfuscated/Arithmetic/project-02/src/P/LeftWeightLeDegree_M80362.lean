module
public import P.UltrafilterBoxFamily_M11172

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.height_bound_of_growth_duality
open MvPolynomial w_arith.V.EffectiveForm_1 GeneratedCotangent_1

variable {r : ℕ}

private def augmented_relation_term_weight : Option (Fin (r + 1)) → ℕ := fun v => v.elim 0 fun _ => 1

private theorem left_weight_le_degree (d : Option (Fin (r + 1)) →₀ ℕ) :
    Finsupp.weight augmented_relation_term_weight d ≤ d.degree := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.weight_apply]
  unfold Finsupp.sum
  refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
  rcases i with _ | i <;> simp [augmented_relation_term_weight]

private def shift_optional_exponent (o : Fin (r + 1)) (N : ℕ) (d : Option (Fin (r + 1)) →₀ ℕ) : Option (Fin (r + 1)) →₀ ℕ :=
  d + Finsupp.single (some o) (N - Finsupp.weight augmented_relation_term_weight d)

private theorem transformed_exponent_weight (o : Fin (r + 1)) {N : ℕ} {d : Option (Fin (r + 1)) →₀ ℕ}
    (hd : Finsupp.weight augmented_relation_term_weight d ≤ N) : Finsupp.weight augmented_relation_term_weight (shift_optional_exponent o N d) = N := by
  rw [shift_optional_exponent, map_add, Finsupp.weight_apply (f := Finsupp.single _ _), Finsupp.sum_single_index (by simp)]
  simp only [augmented_relation_term_weight, Option.elim, smul_eq_mul, mul_one]
  omega

private def selected_monomial_transform (o : Fin (r + 1)) (h : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    MvPolynomial (Option (Fin (r + 1))) ℤ :=
  ∑ d ∈ h.support, monomial (shift_optional_exponent o h.totalDegree d) (h.coeff d)

private theorem exists_preimage_of_mem_transform_support (o : Fin (r + 1)) (h : MvPolynomial (Option (Fin (r + 1))) ℤ)
    {e : Option (Fin (r + 1)) →₀ ℕ} (he : e ∈ (selected_monomial_transform o h).support) :
    ∃ d ∈ h.support, shift_optional_exponent o h.totalDegree d = e := by
  classical
  obtain ⟨d, hd, h2⟩ := Finset.mem_biUnion.1 (support_sum he)
  exact ⟨d, hd, (Finset.mem_singleton.1 (support_monomial_subset h2)).symm⟩

private theorem total_degree_transform_le (o : Fin (r + 1)) (h : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    (selected_monomial_transform o h).totalDegree ≤ 2 * h.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun d hd => (totalDegree_monomial_le _ _).trans ?_)
  change Finsupp.degree (shift_optional_exponent o h.totalDegree d) ≤ _
  have h1 : Finsupp.degree d ≤ h.totalDegree := le_totalDegree hd
  have h2 := left_weight_le_degree d
  rw [shift_optional_exponent, map_add, Finsupp.degree_single]
  omega

private theorem abs_coeff_transform_le (o : Fin (r + 1)) (h : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    ∑ e ∈ (selected_monomial_transform o h).support, ((selected_monomial_transform o h).coeff e).natAbs ≤
      ∑ d ∈ h.support, (h.coeff d).natAbs := by
  classical
  calc _ ≤ ∑ e ∈ (selected_monomial_transform o h).support, ∑ d ∈ h.support,
        (if shift_optional_exponent o h.totalDegree d = e then (h.coeff d).natAbs else 0) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [selected_monomial_transform, coeff_sum]
        refine (Int.natAbs_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun d _ => ?_))
        rw [coeff_monomial]
        split_ifs <;> simp
    _ = ∑ d ∈ h.support, ∑ e ∈ (selected_monomial_transform o h).support,
        (if shift_optional_exponent o h.totalDegree d = e then (h.coeff d).natAbs else 0) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun d _ => by
        simp only [Finset.sum_ite_eq]
        split_ifs <;> simp

private theorem homogeneous_aeval_of_weight {σ τ k : Type} [CommRing k] (w : σ → ℕ) (f : σ → MvPolynomial τ k)
    (hf : ∀ v, (f v).IsHomogeneous (w v)) {N : ℕ} (P : MvPolynomial σ ℤ)
    (hP : ∀ d ∈ P.support, Finsupp.weight w d = N) : (aeval f P).IsHomogeneous N := by
  classical
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_apply, ← hP d hd, Finsupp.weight_apply]
  have exists_weighted_homogeneous_monic_relation : (d.sum fun i c => c • w i) = 0 + ∑ v ∈ d.support, w v * d v := by
    simp [Finsupp.sum, mul_comm]
  rw [exists_weighted_homogeneous_monic_relation]
  exact (isHomogeneous_C τ (algebraMap ℤ k (P.coeff d))).mul
    (IsHomogeneous.prod d.support (fun v => f v ^ d v) (fun v => w v * d v) fun v _ => (hf v).pow (d v))

private theorem aeval_transformed_monomial (o : Fin (r + 1)) {R : Type} [CommRing R] (t : R) (x : Fin (r + 1) → R)
    (hx : x o = 1) (N : ℕ) (d : Option (Fin (r + 1)) →₀ ℕ) (c : ℤ) :
    aeval (fun v : Option (Fin (r + 1)) => v.elim t x) (monomial (shift_optional_exponent o N d) c) =
      aeval (fun v : Option (Fin (r + 1)) => v.elim t x) (monomial d c) := by
  rw [aeval_monomial, aeval_monomial, shift_optional_exponent, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _), Finsupp.prod_single_index
    (h := fun (v : Option (Fin (r + 1))) (k : ℕ) => v.elim t x ^ k) (pow_zero _)]
  simp [hx]

theorem exists_bounded_specialization {r : ℕ} (o : Fin (r + 1)) {n : ℕ} (h : MvPolynomial (Option (Fin (r + 1))) ℤ)
    (hh : Bounded_1 n h) :
    ∃ (H : MvPolynomial (Option (Fin (r + 1))) ℤ) (m : ℕ), Bounded_1 (2 * n) H ∧
      (∀ (k : Type) [CommRing k] (θ : k), (specialise_1 θ H).IsHomogeneous m) ∧
      ∀ (R : Type) [CommRing R] (t : R) (x : Fin (r + 1) → R), x o = 1 →
        aeval (fun v : Option (Fin (r + 1)) => v.elim t x) H = aeval (fun v : Option (Fin (r + 1)) => v.elim t x) h := by
  classical
  refine ⟨selected_monomial_transform o h, h.totalDegree, ⟨?_, ?_⟩, fun k _ θ => ?_, fun R _ t x hx => ?_⟩
  · exact (total_degree_transform_le o h).trans (by have := hh.1; omega)
  · exact (abs_coeff_transform_le o h).trans
      (hh.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · rw [GeneratedCotangent_1.specialise_1]
    refine homogeneous_aeval_of_weight augmented_relation_term_weight _ (fun v => ?_) _ fun e he => ?_
    · rcases v with _ | l
      exacts [isHomogeneous_C _ θ, isHomogeneous_X _ l]
    · obtain ⟨d, hd, rfl⟩ := exists_preimage_of_mem_transform_support o h he
      exact transformed_exponent_weight o ((left_weight_le_degree d).trans (le_totalDegree hd))
  · rw [selected_monomial_transform, map_sum]
    conv_rhs => rw [h.as_sum, map_sum]
    exact Finset.sum_congr rfl fun d _ => aeval_transformed_monomial o t x hx _ d _

end Corollaries_1.LogCotangent_1.height_bound_of_growth_duality
