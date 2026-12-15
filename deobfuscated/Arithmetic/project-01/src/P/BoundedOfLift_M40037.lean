module
public import P.Sized_M75717
import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem bounded_of_lift {σ : Type} {b b' : ℕ} {p : MvPolynomial σ ℤ} (h : b ≤ b') (hp : Bounded_1 b p) :
    Bounded_1 b' p :=
  (bombieri_lang_height_conjecture_holds_1 σ σ b b' p p).1 h hp

private theorem weighted_component_support_subset_1 {σ : Type} (w : σ → ℕ) (m : ℕ) (p : MvPolynomial σ ℤ) :
    (weightedHomogeneousComponent w m p).support ⊆ p.support := by
  classical
  intro d hd
  rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hd
  rw [mem_support_iff]
  split_ifs at hd
  · exact hd
  · exact absurd rfl hd

private theorem bounded_weighted_homogeneous_component {σ : Type} (w : σ → ℕ) (m : ℕ) {b : ℕ} {p : MvPolynomial σ ℤ}
    (hp : Bounded_1 b p) : Bounded_1 b (weightedHomogeneousComponent w m p) := by
  classical
  refine ⟨(totalDegree_le_of_support_subset (weighted_component_support_subset_1 w m p)).trans hp.1, le_trans ?_ hp.2⟩
  refine (Finset.sum_le_sum fun d _ => ?_).trans
    (Finset.sum_le_sum_of_subset (f := fun d => (p.coeff d).natAbs) (weighted_component_support_subset_1 w m p))
  rw [coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private theorem exponent_le_sum_exponent_of_injective {σ : Type} {w : σ → ℕ} {c : ℕ} (hw : ∀ i, w i ≤ c) {p : MvPolynomial σ ℤ}
    {d : σ →₀ ℕ} (hd : d ∈ p.support) : Finsupp.weight w d ≤ c * p.totalDegree := by
  rw [Finsupp.weight_apply]
  calc (d.sum fun i e => e • w i) ≤ d.sum fun _ e => c * e := by
        simp only [Finsupp.sum]
        exact Finset.sum_le_sum fun i _ => by rw [smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_right _ (hw i)
    _ = c * d.sum fun _ e => e := by simp only [Finsupp.sum, Finset.mul_sum]
    _ ≤ c * p.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hd)

private theorem mem_span_of_weighted_components {σ : Type} (w : σ → ℕ) {K : ℕ} {p : MvPolynomial σ ℤ}
    (hK : ∀ d ∈ p.support, Finsupp.weight w d ≤ K) {S : Set (MvPolynomial σ ℤ)}
    (hS : ∀ k ≤ K, weightedHomogeneousComponent w k p ∈ Ideal.span S) : p ∈ Ideal.span S := by
  classical
  have hsub : Function.support (fun k => weightedHomogeneousComponent w k p) ⊆
      ((Finset.range (K + 1) : Finset ℕ) : Set ℕ) := fun k hk => by
    by_contra galois_compatibility_of_surjective_hom
    refine hk (weightedHomogeneousComponent_eq_zero' k p fun d hd hdk => galois_compatibility_of_surjective_hom ?_)
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (hdk ▸ hK d hd)))
  have hp := finsum_weightedHomogeneousComponent w p
  rw [finsum_eq_sum_of_support_subset _ hsub] at hp
  rw [← hp]
  exact Ideal.sum_mem _ fun k hk => hS k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private theorem standard_monomial_map_variable {P : WeightedGenerators g M} {s : ℕ} (y : P.η)
    {q : Polynomial (MvPolynomial (Der_100 g M) ℤ)} (hq : height_polynomial_bound s q) :
    Bounded_1 (3 * s + 1) (q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.sta_100 ℤ)) := by
  rw [Polynomial.eval₂_eq_sum_range]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have h_loc_5629 : ∀ k ∈ Finset.range (q.natDegree + 1),
      Bounded_1 (s + s) (rename Sum.inl (q.coeff k) * (X (Sum.inr y) : MvPolynomial P.sta_100 ℤ) ^ k) := by
    intro k hk
    have hk' : k ≤ s := by have := Finset.mem_range.mp hk; have := hq.1; omega
    have hc : Bounded_1 s (rename Sum.inl (q.coeff k) : MvPolynomial P.sta_100 ℤ) :=
      (bombieri_lang_height_conjecture_holds_1 (Der_100 g M) P.sta_100 s s (q.coeff k) (q.coeff k)).2.2.2.2.2.2.2.2.2.1 (hq.2 k) Sum.inl
    have hX : Bounded_1 1 (X (Sum.inr y) : MvPolynomial P.sta_100 ℤ) :=
      (bombieri_lang_height_conjecture_holds_1 P.sta_100 P.sta_100 1 1 0 0).2.2.1 (Sum.inr y)
    have h_loc_3096 : Bounded_1 s ((X (Sum.inr y) : MvPolynomial P.sta_100 ℤ) ^ k) :=
      bounded_of_lift (by omega) ((bombieri_lang_height_conjecture_holds_1 P.sta_100 P.sta_100 1 1 (X (Sum.inr y)) 0).2.2.2.2.2.2.2.1 hX k)
    exact (bombieri_lang_height_conjecture_holds_1 P.sta_100 P.sta_100 s s _ _).2.2.2.2.2.2.1 hc h_loc_3096
  have hsum := ((bombieri_lang_height_conjecture_holds_1 P.sta_100 ℕ (s + s) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.range (q.natDegree + 1))
    (fun k => rename Sum.inl (q.coeff k) * (X (Sum.inr y) : MvPolynomial P.sta_100 ℤ) ^ k) h_loc_5629).1
  refine bounded_of_lift ?_ hsum
  rw [Finset.card_range]
  have := hq.1
  omega

theorem exists_bounded_weighted_polynomials {G : ℕ → ℕ} (hG : Num_100 G) (hT : polynomial_growth_condition_2 G) {P : WeightedGenerators g M}
    {s : ℕ} (hP : WeightedGeneratorSizeBound P s) :
    ∃ f : Fin (G^[2] s) → MvPolynomial P.sta_100 ℤ,
      (∀ j, f j ∈ P.valuation_approximation_of_dedekind ∧ Bounded_1 (G^[2] s) (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.weighted_norm_mul_le e) ∧
      (∀ F ∈ P.valuation_approximation_of_dedekind, ∃ a : ℕ, (G^[2] s)! ^ a • F ∈ Ideal.span (Set.range f)) ∧
      ∀ y, ∃ q : Polynomial (MvPolynomial (Der_100 g M) ℤ), q.Monic ∧ height_polynomial_bound (G^[2] s) q ∧
        q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.sta_100 ℤ) ∈ Ideal.span (Set.range f) := by
  classical
  have hx : (s + 2) ^ (s + 2) ≤ G s := hG.2 s
  have det_eq_weight_two_minor : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsx : 3 * s + 2 ≤ G s := by nlinarith
  have h_loc_22605 : G s ≤ G^[2] s := by
    have h1 : G s + 2 ≤ (G s + 2) ^ (G s + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 (G s)
    show G s ≤ G (G s)
    omega
  obtain ⟨τ, _, yb, hyb, extended_function_family⟩ := hP.sized
  let w : P.sta_100 → period_scalar_algebra g := fun l => period_fraction_map g (P.standard_monomial l)
  have hcard : Fintype.card P.η ≤ s := by
    have h2 := extended_function_family.2.1
    rw [Fintype.card_sum, Fintype.card_sum] at h2
    omega
  have h_loc_10937 : (FinitelyIndexedField.mk (period_scalar_algebra g) τ yb hyb).Inv_100 s w := by
    refine ⟨extended_function_family.1, le_trans ?_ extended_function_family.2.1, fun l => extended_function_family.2.2 (Sum.inl l)⟩
    rw [Fintype.card_sum (α := P.sta_100)]
    exact Nat.le_add_right _ _
  let relative_polynomial_period_hom : relative_polynomial g →+* period_scalar_algebra g := period_fraction_map g
  have key : ∀ F : MvPolynomial P.sta_100 ℤ, aeval w F = relative_polynomial_period_hom (aeval P.standard_monomial F) := fun F => by
    rw [aeval_def, aeval_def, eval₂_comp_left relative_polynomial_period_hom]
    congr 1
    exact RingHom.ext_int _ _
  have hmem : ∀ F, F ∈ witt_constraint_polynomials (K := (FinitelyIndexedField.mk (period_scalar_algebra g) τ yb hyb).K) w ↔ F ∈ P.valuation_approximation_of_dedekind := fun F => by
    rw [RingHom.mem_ker, WeightedGenerators.valuation_approximation_of_dedekind, RingHom.mem_ker]
    change aeval w F = 0 ↔ _
    rw [key]
    exact map_eq_zero_iff relative_polynomial_period_hom (period_fraction_map g).injective
  obtain ⟨f₀, hf₀, h_exists_135⟩ := hT.2.2.1 (FinitelyIndexedField.mk (period_scalar_algebra g) τ yb hyb) s P.sta_100 w h_loc_10937
  choose q hqm hqb h_mem_1694 using hP.integral
  let base : Fin (G s) ⊕ P.η → MvPolynomial P.sta_100 ℤ :=
    Sum.elim f₀ fun y => (q y).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))
  have h_mem_2382 : ∀ b, base b ∈ P.valuation_approximation_of_dedekind := by
    rintro (j | y)
    · exact (hmem _).1 (hf₀ j).1
    · exact h_mem_1694 y
  have hbase : ∀ b, Bounded_1 (G s) (base b) := by
    rintro (j | y)
    · exact (hf₀ j).2
    · exact bounded_of_lift (by omega) (standard_monomial_map_variable y (hqb y))
  have hw : ∀ i, P.weighted_norm_mul_le i ≤ s + 1 := by
    rintro (a | y)
    · show 1 ≤ s + 1
      omega
    · exact (hP.weight y).trans (Nat.le_succ s)
  let ι := (Fin (G s) ⊕ P.η) × Fin ((s + 1) * G s + 1)
  let comp : ι → MvPolynomial P.sta_100 ℤ := fun i => weightedHomogeneousComponent P.weighted_norm_mul_le (i.2 : ℕ) (base i.1)
  have h_le_1564 : Fintype.card ι ≤ G^[2] s := by
    have hc : Fintype.card ι = (G s + Fintype.card P.η) * ((s + 1) * G s + 1) := by
      simp [ι, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    rw [hc]
    set x := G s
    have h1 : x + Fintype.card P.η ≤ (x + 2) ^ 2 := by nlinarith
    have h2 : (s + 1) * x + 1 ≤ (x + 2) ^ 2 := by nlinarith
    have h3 : (x + 2) ^ 2 * (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h4 := hG.2 x
    show _ ≤ G x
    exact (Nat.mul_le_mul h1 h2).trans (h3.trans h4)
  let e := Fintype.equivFin ι
  let f : Fin (G^[2] s) → MvPolynomial P.sta_100 ℤ := fun j =>
    if h : (j : ℕ) < Fintype.card ι then comp (e.symm ⟨j, h⟩) else 0
  have hf_comp : ∀ i, comp i ∈ Set.range f := fun i => by
    refine ⟨⟨e i, (e i).2.trans_le h_le_1564⟩, ?_⟩
    show (if h : ((e i : ℕ)) < Fintype.card ι then comp (e.symm ⟨e i, h⟩) else 0) = comp i
    rw [dite_eq_left (e i).2]
    simp
  have h_mem_812 : ∀ b, base b ∈ Ideal.span (Set.range f) := fun b =>
    mem_span_of_weighted_components P.weighted_norm_mul_le (K := (s + 1) * G s)
      (fun d hd => (exponent_le_sum_exponent_of_injective hw hd).trans (Nat.mul_le_mul_left _ (hbase b).1))
      fun k hk => Ideal.subset_span (hf_comp (b, ⟨k, Nat.lt_succ_of_le hk⟩))
  refine ⟨f, fun j => ?_, fun F hF => ?_, fun y => ?_⟩
  · by_cases h : (j : ℕ) < Fintype.card ι
    · have h_loc_7991 : f j = comp (e.symm ⟨j, h⟩) := dite_eq_left h
      rw [h_loc_7991]
      exact ⟨P.weighted_homogeneous_component_mem (h_mem_2382 _) _,
        bounded_weighted_homogeneous_component _ _ (bounded_of_lift h_loc_22605 (hbase _)),
        ⟨_, weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩⟩
    · have h_loc_7991 : f j = 0 := dite_eq_right h
      rw [h_loc_7991]
      exact ⟨zero_mem _, (bombieri_lang_height_conjecture_holds_1 P.sta_100 P.sta_100 (G^[2] s) 0 0 0).2.1,
        ⟨0, isWeightedHomogeneous_zero _ _ _⟩⟩
  · obtain ⟨a, ha⟩ := h_exists_135 F ((hmem F).2 hF)
    obtain ⟨c, hc⟩ : (G s)! ∣ (G^[2] s)! := Nat.factorial_dvd_factorial h_loc_22605
    have hle : Ideal.span (Set.range f₀) ≤ Ideal.span (Set.range f) :=
      Ideal.span_le.2 (Set.range_subset_iff.2 fun j => h_mem_812 (Sum.inl j))
    refine ⟨a, ?_⟩
    rw [hc, mul_pow, mul_comm ((G s)! ^ a), mul_smul]
    exact nsmul_mem (hle ha) _
  · exact ⟨q y, hqm y, ⟨(hqb y).1.trans (by omega), fun k => bounded_of_lift (by omega) ((hqb y).2 k)⟩,
      h_mem_812 (Sum.inr y)⟩

end w_arith.AbelianHeights_1.PolynomialRelations_11
