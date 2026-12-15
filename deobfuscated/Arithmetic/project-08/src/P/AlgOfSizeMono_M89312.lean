module
public import P.DerivationExtensionCriterion_M12791

@[expose] public section

namespace w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.EffectiveHeightBounds

private lemma sum_abs_coeff_on_superset {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) :
    ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

private lemma coeff_mass_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [sum_abs_coeff_on_superset (P + Q) support_add,
    sum_abs_coeff_on_superset P Finset.subset_union_left,
    sum_abs_coeff_on_superset Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [show (P + Q).coeff a = P.coeff a + Q.coeff a by simp]
  exact Int.natAbs_add_le _ _

private lemma sum_nat_abs_coeff_monomial_1 {σ : Type} (s : σ →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (monomial s c).support, ((monomial s c).coeff a).natAbs = c.natAbs := by
  classical
  rw [support_monomial]
  split_ifs with hc
  · simp [hc]
  · simp

private lemma quadratic_relation_bound {τ K : Type} [CommRing K] (y : τ → K) (x : K)
    (H : MvPolynomial (Option τ) ℤ) (h0 : H ≠ 0) (hd : H.totalDegree ≤ 2)
    (hs : ∑ a ∈ H.support, (H.coeff a).natAbs ≤ 4)
    (hx : aeval (fun o : Option τ => o.elim x y) H = 0) : Alg_102 2 y x :=
  ⟨H, h0, ⟨hd, by simpa using hs⟩, hx⟩

private lemma alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : Alg_102 g y x) (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, h0, ⟨hd, hs⟩, hx⟩ := h
  exact ⟨H, h0, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right two_pos hg)⟩, hx⟩

private lemma specialization_of_effective_coset {τ K : Type} [CommRing K] (y : τ → K) (t : τ) :
    Alg_102 2 y (y t) := by
  classical
  refine quadratic_relation_bound y (y t)
    (monomial (Finsupp.single none 1) 1 + monomial (Finsupp.single (some t) 1) (-1)) ?_ ?_ ?_ ?_
  · intro h
    have := congrArg (fun P : MvPolynomial (Option τ) ℤ => P.coeff (Finsupp.single none 1)) h
    simp [coeff_monomial, Finsupp.single_eq_single_iff] at this
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_monomial_le _ _).trans (by simp)
  · refine (coeff_mass_add_le _ _).trans ?_
    rw [sum_nat_abs_coeff_monomial_1, sum_nat_abs_coeff_monomial_1]
    norm_num
  · simp [aeval_monomial]

private lemma algebraic_size_one_add_coordinate {τ K : Type} [CommRing K] (y : τ → K) (t : τ) :
    Alg_102 2 y (1 + y t) := by
  classical
  refine quadratic_relation_bound y (1 + y t)
    (monomial (Finsupp.single none 1) 1 + monomial (Finsupp.single (some t) 1) (-1) +
      monomial 0 (-1)) ?_ ?_ ?_ ?_
  · intro h
    have := congrArg (fun P : MvPolynomial (Option τ) ℤ => P.coeff 0) h
    simp [coeff_monomial] at this
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_) <;>
      exact (totalDegree_monomial_le _ _).trans (by simp)
  · refine (coeff_mass_add_le _ _).trans ?_
    refine (Nat.add_le_add_right (coeff_mass_add_le _ _) _).trans ?_
    rw [sum_nat_abs_coeff_monomial_1, sum_nat_abs_coeff_monomial_1, sum_nat_abs_coeff_monomial_1]
    norm_num
  · simp [aeval_monomial]

private lemma algebraic_size_one_add_inv_coordinate {τ K : Type} [Field K] (y : τ → K) (t : τ) (ht : y t ≠ 0) :
    Alg_102 2 y (1 + (y t)⁻¹) := by
  classical
  refine quadratic_relation_bound y (1 + (y t)⁻¹)
    (monomial (Finsupp.single none 1 + Finsupp.single (some t) 1) 1 +
      monomial (Finsupp.single (some t) 1) (-1) + monomial 0 (-1)) ?_ ?_ ?_ ?_
  · intro h
    have := congrArg (fun P : MvPolynomial (Option τ) ℤ => P.coeff 0) h
    simp [coeff_monomial] at this
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_) <;>
      refine (totalDegree_monomial_le _ _).trans ?_
    · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    · simp
    · simp
  · refine (coeff_mass_add_le _ _).trans ?_
    refine (Nat.add_le_add_right (coeff_mass_add_le _ _) _).trans ?_
    rw [sum_nat_abs_coeff_monomial_1, sum_nat_abs_coeff_monomial_1, sum_nat_abs_coeff_monomial_1]
    norm_num
  · simp [aeval_monomial, Finsupp.prod_add_index', pow_add]
    field_simp
    ring

theorem finite_log_estimate_of_polynomials : logarithmic_sum_condition := by
  classical
  intro X g S hX hS
  have hsg : X.s ≤ g := by
    have := hX.card_le
    omega
  have hT : ∀ i, X.T i ≠ 0 ∧ X.T i ≠ -1 := by
    intro i
    have hd := X.dual i i
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [h] at hd
  have hy : ∀ i, X.y (Sum.inr i) = X.T i := fun i => rfl
  let Φ : Finset X.K := S.filter (· ≠ 0) ∪ (Finset.univ.image X.T ∪
    Finset.univ.image (fun i => 1 + X.T i) ∪ Finset.univ.image (fun i => 1 + (X.T i)⁻¹))
  have hcard : Φ.card ≤ 4 * g + 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := (Finset.card_filter_le S (· ≠ 0)).trans hS.1
    have h2 := Finset.card_union_le (Finset.univ.image X.T ∪
      Finset.univ.image (fun i => 1 + X.T i)) (Finset.univ.image (fun i => 1 + (X.T i)⁻¹))
    have h3 := Finset.card_union_le (Finset.univ.image X.T)
      (Finset.univ.image (fun i => 1 + X.T i))
    have h4 := (Finset.card_image_le (s := Finset.univ) (f := X.T)).trans_eq
      (Finset.card_univ.trans (Fintype.card_fin X.s))
    have h5 := (Finset.card_image_le (s := Finset.univ) (f := fun i => 1 + X.T i)).trans_eq
      (Finset.card_univ.trans (Fintype.card_fin X.s))
    have abv_100 := (Finset.card_image_le (s := Finset.univ) (f := fun i => 1 + (X.T i)⁻¹)).trans_eq
      (Finset.card_univ.trans (Fintype.card_fin X.s))
    omega
  have hle : 2 ≤ 4 * g + 2 := by omega
  have hsize : ∀ f ∈ Φ, Alg_102 (4 * g + 2) X.y f := by
    intro f hf
    simp only [Φ, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and] at hf
    rcases hf with ⟨bracket_cartan_lowering, -⟩ | ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact alg_111 (hS.2 f bracket_cartan_lowering) (by omega)
    · rw [← hy]; exact alg_111 (specialization_of_effective_coset _ _) hle
    · rw [← hy]; exact alg_111 (algebraic_size_one_add_coordinate _ _) hle
    · rw [← hy]
      exact alg_111 (algebraic_size_one_add_inv_coordinate _ _ (by rw [hy]; exact (hT i).1)) hle
  have eva_108 : ∀ f ∈ Φ, f ≠ 0 := by
    intro f hf
    simp only [Φ, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and] at hf
    rcases hf with ⟨-, eq_zero_of_rat_mul_integral⟩ | ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact eq_zero_of_rat_mul_integral
    · exact (hT i).1
    · intro h
      exact (hT i).2 (eq_neg_of_add_eq_zero_right h)
    · intro h
      apply (hT i).2
      have h' : (X.T i)⁻¹ = -1 := eq_neg_of_add_eq_zero_right h
      rw [← inv_inv (X.T i), h', inv_neg, inv_one]
  refine ⟨Φ, ⟨⟨hcard, hsize⟩, eva_108, fun i => ?_⟩, fun f hf eq_zero_of_rat_mul_integral => ?_⟩
  · simp [Φ]
  · simp [Φ, hf, eq_zero_of_rat_mul_integral]

end w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
