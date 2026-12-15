module
public import P.LieSubalgebraReduction_M77372
public import P.ExistsChartForParameterFiber_M04861

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial HomogeneousCoefficientSystem

namespace exists_valuation_subgroup
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}

def witt_constraint_polynomials (G : ω.CompleteProjectiveAdditionLaws) (o o' : Fin (r + 1)) : Set (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :=
  Set.range (fun i => rename Sum.inl (ρ i)) ∪ Set.range (fun i => rename Sum.inr (ρ i)) ∪
    {X (Sum.inl o) - 1, X (Sum.inr o') - 1} ∪ {q | ∃ j h_arg_10390, ω.Λ h_arg_10390 = ∅ ∧ q = G.law j h_arg_10390}

theorem linear_substitution_eval_1 (G : ω.CompleteProjectiveAdditionLaws) {o o' : Fin (r + 1)} {L : Type} [Field L] [Algebra k L]
    {x y : Fin (r + 1) → L} (hx : ω.projective_chart_condition_1 o x) (hy : ω.projective_chart_condition_1 o' y) {q} (hq : q ∈ witt_constraint_polynomials G o o') :
    aeval (Sum.elim x y) q = 0 ∨ ∃ j h_arg_10390, ω.Λ h_arg_10390 = ∅ ∧ q = G.law j h_arg_10390 := by
  rcases hq with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | hq) | hq
  · left
    rw [aeval_rename, Sum.elim_comp_inl]
    exact hx.2.2 i
  · left
    rw [aeval_rename, Sum.elim_comp_inr]
    exact hy.2.2 i
  · left
    rcases hq with rfl | rfl
    · simp [hx.2.1]
    · simp [hy.2.1]
  · exact Or.inr hq

theorem witt_constraints_span_top (hρ : Homogeneous_1 ρ) (G : ω.CompleteProjectiveAdditionLaws) {o o' : Fin (r + 1)} (ho : ω.Λ o = ∅)
    (ho' : ω.Λ o' = ∅) : Ideal.span (witt_constraint_polynomials G o o') = ⊤ := by
  by_contra eva_108
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ eva_108
  letI := Ideal.Quotient.field M
  set e := (Ideal.Quotient.mkₐ k M) ∘ X
  have house_zero_2 : ∀ q ∈ witt_constraint_polynomials G o o', aeval e q = 0 := fun q hq => by
    rw [← DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ k M)) q, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span hq)
  have h_loc_84 : ∀ (b : Fin (r + 1)) (s : Fin (r + 1) → Fin (r + 1) ⊕ Fin (r + 1)), ω.Λ b = ∅ →
      (∀ i, rename s (ρ i) ∈ witt_constraint_polynomials G o o') → X (s b) - 1 ∈ witt_constraint_polynomials G o o' → ω.projective_chart_condition_1 b (e ∘ s) := by
    intro b s hb h_le_6177 hs
    refine ⟨hb, ?_, fun i => ?_⟩
    · have h := house_zero_2 _ hs
      rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
    · rw [← aeval_rename]
      exact house_zero_2 _ (h_le_6177 i)
  have hx := h_loc_84 o Sum.inl ho (fun i => Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))) (Or.inl (Or.inr (Or.inl rfl)))
  have hy := h_loc_84 o' Sum.inr ho' (fun i => Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
    (Or.inl (Or.inr (Or.inr rfl)))
  obtain ⟨P, hP⟩ := FieldValuedPoint.exists_point_of_homogeneous_zero hρ hx.2.2 ⟨o, ho, by rw [hx.2.1]; exact one_ne_zero⟩
  obtain ⟨Q, hQ⟩ := FieldValuedPoint.exists_point_of_homogeneous_zero hρ hy.2.2 ⟨o', ho', by rw [hy.2.1]; exact one_ne_zero⟩
  obtain ⟨j, l, hjl⟩ := G.complete _ P Q _ _ hP hQ
  obtain ⟨h_arg_10390, h_le_3038, hz⟩ := (G.sound _ P Q _ _ hP hQ j l hjl).interior_of_base_change
  apply hz
  rw [Sum.elim_comp_inl_inr]
  exact house_zero_2 _ (Or.inr ⟨j, h_arg_10390, h_le_3038, rfl⟩)

theorem aeval_mem_of_integral_coeffs {σ L : Type} [Field L] [Algebra k L] (O : ValuationSubring L) (p : MvPolynomial σ k)
    (hp : ∀ t ∈ p.coeffs, algebraMap k L t ∈ O) {x : σ → L} (hx : ∀ i, x i ∈ O) : aeval x p ∈ O := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun m hm => mul_mem (hp _ (coeff_mem_coeffs m (mem_support_iff.mp hm)))
    (prod_mem fun i _ => pow_mem (hx i) _)

theorem integral_at_of_compatible {L : Type} [Field L] [Algebra k L] {O : ValuationSubring L} {P : ω.FieldValuedPoint L} {x y}
    (hx : P.BaseChangeCompatibility x) (hy : P.BaseChangeCompatibility y) (h : IntegralAt_1 ω.Λ O x) : IntegralAt_1 ω.Λ O y := by
  obtain ⟨u, hu, rfl⟩ := hx.exists_nonzero_smul_of_common_image hy
  obtain ⟨o, ho, hxo, hO⟩ := h
  refine ⟨o, ho, by simp [hu, hxo], fun l => ?_⟩
  simpa [mul_div_mul_left _ _ hu] using hO l

theorem exists_integral_projective_chart (hρ : Homogeneous_1 ρ) {L : Type} [Field L] [Algebra k L]
    {O : ValuationSubring L} {P : ω.FieldValuedPoint L} {x} (hP : P.BaseChangeCompatibility x) (hx : IntegralAt_1 ω.Λ O x) :
    ∃ o x', ω.projective_chart_condition_1 o x' ∧ P.BaseChangeCompatibility x' ∧ ∀ l, x' l ∈ O := by
  obtain ⟨o, ho, hxo, hO⟩ := hx
  have h := hP.smul (inv_ne_zero hxo)
  refine ⟨o, _, ⟨ho, ?_, FieldValuedPoint.BaseChangeCompatibility.polynomial_window_estimate hρ h⟩, h, fun l => ?_⟩
  · simp [hxo]
  · simpa [div_eq_inv_mul] using hO l

theorem valuation_chart_of_bezout (G : ω.CompleteProjectiveAdditionLaws) {o o' : Fin (r + 1)} {n : ℕ}
    {f g : Fin n → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} (hg : ∀ i, g i ∈ witt_constraint_polynomials G o o')
    (hfg : ∑ i, f i * g i = 1) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hf : ∀ i, ∀ t ∈ (f i).coeffs, algebraMap k L t ∈ O)
    (h_loc_11455 : ∀ j l, ∀ t ∈ (G.law j l).coeffs, algebraMap k L t ∈ O) {P Q : G.FieldValuedPoint L} {x y}
    (hx : ω.projective_chart_condition_1 o x) (hy : ω.projective_chart_condition_1 o' y) (hPx : P.BaseChangeCompatibility x) (h_ne_zero_775 : Q.BaseChangeCompatibility y) (h_loc_13692 : ∀ l, x l ∈ O)
    (h_mem_1530 : ∀ l, y l ∈ O) : ∃ z, (P - Q).BaseChangeCompatibility z ∧ IntegralAt_1 ω.Λ O z := by
  have h_mem_1483 : ∀ s, Sum.elim x y s ∈ O := fun s => by cases s <;> simp [h_loc_13692, h_mem_1530]
  obtain ⟨j, h_arg_10390, h_le_3038, hv1⟩ : ∃ j h_arg_10390, ω.Λ h_arg_10390 = ∅ ∧ 1 ≤ O.valuation (aeval (Sum.elim x y) (G.law j h_arg_10390)) := by
    by_contra hno
    push_neg at hno
    have hsum : O.valuation (∑ i, aeval (Sum.elim x y) (f i) * aeval (Sum.elim x y) (g i)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
      rcases linear_substitution_eval_1 G hx hy (hg i) with h0 | ⟨j, h_arg_10390, h_le_3038, hgi⟩
      · rw [h0, mul_zero, map_zero]
        exact zero_lt_one
      · rw [map_mul, hgi]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs O _ (hf i) h_mem_1483))).trans_lt
          (hno j h_arg_10390 h_le_3038)
    have h1 := congrArg (aeval (Sum.elim x y)) hfg
    simp only [map_sum, map_mul, map_one] at h1
    rw [h1, map_one] at hsum
    exact lt_irrefl _ hsum
  have hle : O.valuation (aeval (Sum.elim x y) (G.law j h_arg_10390)) ≤ 1 :=
    (O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs O _ (h_loc_11455 j h_arg_10390) h_mem_1483)
  have h1 := le_antisymm hle hv1
  have hz : aeval (Sum.elim x y) (G.law j h_arg_10390) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hinv : (aeval (Sum.elim x y) (G.law j h_arg_10390))⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, h1, inv_one]
  refine ⟨_, G.sound L P Q x y hPx h_ne_zero_775 j h_arg_10390 hz, h_arg_10390, h_le_3038, hz, fun l => ?_⟩
  rw [div_eq_mul_inv]
  exact mul_mem (aeval_mem_of_integral_coeffs O _ (h_loc_11455 j l) h_mem_1483) hinv

end exists_valuation_subgroup

open exists_valuation_subgroup in
theorem valuation_subgroup_exists : exists_valuation_subgroup := by
  intro k _ r ι ρ hρ ω G
  classical
  have hc : ∀ o o' : Fin (r + 1), ∃ (n : ℕ) (f g : Fin n → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k),
      ω.Λ o = ∅ → ω.Λ o' = ∅ → (∀ i, g i ∈ witt_constraint_polynomials G o o') ∧ ∑ i, f i * g i = 1 := by
    intro o o'
    by_cases h : ω.Λ o = ∅ ∧ ω.Λ o' = ∅
    · have h1 : (1 : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) ∈ Ideal.span (witt_constraint_polynomials G o o') := by
        rw [witt_constraints_span_top hρ G h.1 h.2]
        exact Submodule.mem_top
      obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp h1
      exact ⟨n, f, fun i => g i, fun _ _ => ⟨fun i => (g i).2, hfg⟩⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun ho ho' => (h ⟨ho, ho'⟩).elim⟩
  choose n f g hfg using hc
  obtain ⟨h_loc_18639, h_loc_21922, hz₀⟩ := (0 : G.FieldValuedPoint k).2.2
  set z₀ := (0 : G.FieldValuedPoint k).1.rep
  refine ⟨(Finset.univ.biUnion fun p : Fin (r + 1) × Fin (r + 1) =>
      Finset.univ.biUnion fun i => (f p.1 p.2 i).coeffs) ∪
    (Finset.univ.biUnion fun p : Fin G.n × Fin (r + 1) => (G.law p.1 p.2).coeffs) ∪
    Finset.univ.image (fun l => z₀ l / z₀ h_loc_18639), fun L _ _ O hT => ?_⟩
  have hf : ∀ o o' i, ∀ t ∈ (f o o' i).coeffs, algebraMap k L t ∈ O := fun o o' i t ht =>
    hT t (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨(o, o'), Finset.mem_univ _, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ht⟩⟩)))
  have h_loc_11455 : ∀ j l, ∀ t ∈ (G.law j l).coeffs, algebraMap k L t ∈ O := fun j l t ht =>
    hT t (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨(j, l), Finset.mem_univ _, ht⟩)))
  have hsub : ∀ P Q : G.FieldValuedPoint L, (∃ x, P.BaseChangeCompatibility x ∧ IntegralAt_1 ω.Λ O x) → (∃ x, Q.BaseChangeCompatibility x ∧ IntegralAt_1 ω.Λ O x) →
      ∃ z, (P - Q).BaseChangeCompatibility z ∧ IntegralAt_1 ω.Λ O z := by
    rintro P Q ⟨x, hPx, hx⟩ ⟨y, h_ne_zero_775, hy⟩
    obtain ⟨o, x', hx', h_loc_6779, h_loc_13692⟩ := exists_integral_projective_chart hρ hPx hx
    obtain ⟨o', y', hy', h_arg_9711, h_mem_1530⟩ := exists_integral_projective_chart hρ h_ne_zero_775 hy
    obtain ⟨hg, hfg'⟩ := hfg o o' hx'.1 hy'.1
    exact valuation_chart_of_bezout G hg hfg' O (hf o o') h_loc_11455 hx' hy' h_loc_6779 h_arg_9711 h_loc_13692 h_mem_1530
  have house_zero_2 : ∃ x, (0 : G.FieldValuedPoint L).BaseChangeCompatibility x ∧ IntegralAt_1 ω.Λ O x := by
    have h := G.base_change_compatibility_map hρ (Algebra.ofId k L) (FieldValuedPoint.base_change_compatible_rep (0 : G.FieldValuedPoint k))
    rw [map_zero] at h
    refine ⟨_, h, h_loc_18639, h_loc_21922, (map_ne_zero _).2 hz₀, fun l => ?_⟩
    rw [← map_div₀]
    exact hT _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))
  refine ⟨AddSubgroup.ofSub {P | ∃ x, P.BaseChangeCompatibility x ∧ IntegralAt_1 ω.Λ O x} ⟨0, house_zero_2⟩ fun P hP Q hQ => ?_,
    fun P x hP => ⟨fun ⟨y, hy, hI⟩ => integral_at_of_compatible hy hP hI, fun hI => ⟨x, hP, hI⟩⟩⟩
  obtain ⟨z, hz, hI⟩ := hsub P Q hP hQ
  exact ⟨z, by rwa [← sub_eq_add_neg], hI⟩

end Corollaries_1.LogCotangent_1
