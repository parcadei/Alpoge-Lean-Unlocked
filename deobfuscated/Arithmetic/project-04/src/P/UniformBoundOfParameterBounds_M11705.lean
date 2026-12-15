module
public import P.NumberFieldValuationHypothesis_M79652
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.number_field_valuation_product_condition
open NumberField Module TopologicalSpace w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness ProperIntegralVariety

private theorem nat_abs_coeff_le_of_unit_torus_bound {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : Bounded_1 e H)
    (s : σ →₀ ℕ) : (H.coeff s).natAbs ≤ 2 ^ e := by
  classical
  by_cases hs : s ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) hs).trans hH.2
  · rw [MvPolynomial.mem_support_iff, not_not] at hs
    simp [hs]

private theorem coeff_mem_symmetric_interval {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : Bounded_1 e H)
    (s : σ →₀ ℕ) : H.coeff s ∈ Set.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
  have h : ((H.coeff s).natAbs : ℤ) ≤ 2 ^ e := by exact_mod_cast nat_abs_coeff_le_of_unit_torus_bound hH s
  rw [Int.natCast_natAbs] at h
  exact abs_le.mp h

private theorem uni_113 {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : Bounded_1 e H)
    {s : σ →₀ ℕ} (hs : s ∈ H.support) (i : σ) : s i ≤ e :=
  (MvPolynomial.monomial_le_degreeOf i hs).trans ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1)

private theorem finite_bounded_integer_mv_polynomials (σ : Type) [Finite σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | Bounded_1 e H}.Finite := by
  classical
  have hT : (Set.univ.pi fun _ : σ → Fin (e + 1) => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine Set.Finite.of_finite_image (f := fun H : MvPolynomial σ ℤ => fun v : σ → Fin (e + 1) =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ))) (hT.subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩ v -
    exact coeff_mem_symmetric_interval hH _
  · intro H hH H' h_le_7456 h_loc_8364
    ext s
    by_cases hs : s ∈ H.support ∨ s ∈ H'.support
    · have key : ∀ i, s i < e + 1 := fun i =>
        Nat.lt_succ_of_le (hs.elim (fun h => uni_113 hH h i) fun h => uni_113 h_le_7456 h i)
      have h := congrFun h_loc_8364 fun i => ⟨s i, key i⟩
      simpa only [Fin.val_mk, Finsupp.equivFunOnFinite_symm_coe] using h
    · rw [not_or, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_not, not_not] at hs
      rw [hs.1, hs.2]

private theorem formal_series_relation_aeval_and_value {k : Type} [Field k] {V : ProperIntegralVariety k} {F : Type} [Field F] [Algebra k F]
    (P : V.FieldValuedPoint F) {σ : Type} (τ : σ → V.K) (hτ : ∀ j, formal_series_relation P.pt (τ j)) (H : MvPolynomial σ ℤ) :
    formal_series_relation P.pt (MvPolynomial.aeval τ H) ∧
      P.value_1 (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.value_1 ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : MvPolynomial.aeval τ (MvPolynomial.C a) = algebraMap k V.K (a : k) := by
      rw [MvPolynomial.aeval_C, eq_intCast, map_intCast]
    refine ⟨h ▸ formal_relation_constant _ _, ?_⟩
    rw [h, P.stalk_closed_point_to_apply]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.value_derivation_add hp.1 hr.1, hp.2, hr.2]
    exact ⟨(localRing_1 P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.theta_eq_base_mul_eval hp.1 (hτ j), hp.2]
    exact ⟨(localRing_1 P.pt).mul_mem hp.1 (hτ j), rfl⟩

private def closed_locus {X : Type} [TopologicalSpace X] (U : Opens X) : Closeds X :=
  ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩

private theorem open_complement_ne_top_of_mem {X : Type} [TopologicalSpace X] {U : Opens X} {x : X} (hx : x ∈ U) :
    closed_locus U ≠ ⊤ := by
  intro h
  have : x ∈ (closed_locus U : Set X) := by rw [h, Closeds.coe_top]; trivial
  exact this hx

theorem exists_divisor_specialization (hU : local_number_field_condition) {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k} {q s : ℕ}
    (𝒜 : V.PolynomialReconstructionConditions q s) (h𝒜 : ∀ i, ∃ x, x ∈ (𝒜.U i).1) (E : Finset ℕ) (Φ : Finset V.K) (hΦ : 0 ∉ Φ) {ι : Type}
    [Finite ι] (D : ι → V.CartierDivisor) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F), P.pt ∉ Z →
        (∀ i, P.pt ∈ (𝒜.U i).1) ∧ (∀ f ∈ Φ, is_unit_at P.pt f) ∧ (∀ a, P.pt ∉ (D a).log_has_finite_support_of_finite_ne_one) ∧
          ∀ e ∈ E, ¬ Exceptional_1 e (P.value_1 ∘ 𝒜.τ) := by
  obtain ⟨h_le_4107, hsupp, hunion⟩ := hU k V
  set S : Set (MvPolynomial (Fin V.dim) ℤ) := {H | H ≠ 0 ∧ ∃ e ∈ E, Bounded_1 e H}
  have h_finite_95 : S.Finite := by
    refine (Set.Finite.biUnion E.finite_toSet fun e _ => finite_bounded_integer_mv_polynomials (Fin V.dim) e).subset ?_
    rintro H ⟨-, e, he, hH⟩
    exact Set.mem_biUnion he hH
  have eva_108 : ∀ H ∈ S, MvPolynomial.aeval 𝒜.τ H ≠ 0 := by
    rintro H ⟨hH, -⟩ h
    have h' : MvPolynomial.aeval 𝒜.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
      rw [MvPolynomial.aeval_map_algebraMap, h]
    have h0 := (algebraicIndependent_iff.1 𝒜.independent) _ h'
    exact hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h0.trans (map_zero _).symm))
  set Ψ : Set V.K := (Φ : Set V.K) ∪ (fun H => MvPolynomial.aeval 𝒜.τ H) '' S
  have h_finite_30 : Ψ.Finite := Φ.finite_toSet.union (h_finite_95.image _)
  have h_loc_9102 : (0 : V.K) ∉ Ψ := by
    rintro (h | ⟨H, hH, h⟩)
    · exact hΦ h
    · exact eva_108 H hH h
  obtain ⟨Z₀, h_le_8020, h_arg_3197⟩ := h_le_4107 Ψ h_finite_30 h_loc_9102
  choose integral_matrix_candidates h_le_7113 h_arg_1969 using fun a => hsupp (D a)
  let h_loc_7063 : Unit ⊕ Fin (q + 1) ⊕ ι → Closeds V.X
    | .inl _ => Z₀
    | .inr (.inl i) => closed_locus (𝒜.U i).1
    | .inr (.inr a) => integral_matrix_candidates a
  have szp_100 : ∀ j, h_loc_7063 j ≠ ⊤ := by
    rintro (_ | i | a)
    · exact h_le_8020
    · obtain ⟨x, hx⟩ := h𝒜 i
      exact open_complement_ne_top_of_mem hx
    · exact h_le_7113 a
  obtain ⟨Z, int_109, h_le_6929⟩ := hunion _ h_loc_7063 szp_100
  refine ⟨Z, int_109, fun F _ _ _ P hP => ?_⟩
  have hoff : ∀ j, P.pt ∉ (h_loc_7063 j : Set V.X) := fun j h => hP (h_le_6929 j h)
  have hU' : ∀ i, P.pt ∈ (𝒜.U i).1 := fun i => by
    by_contra h
    exact hoff (.inr (.inl i)) h
  have h_mem_709 : ∀ f ∈ Ψ, is_unit_at P.pt f := h_arg_3197 P.pt (hoff (.inl ()))
  refine ⟨hU', fun f hf => h_mem_709 f (Or.inl hf), fun a h => hoff (.inr (.inr a)) (h_arg_1969 a h), ?_⟩
  rintro e he ⟨H, h_ne_zero_173, h_loc_24104, house_zero_2⟩
  have hτ : ∀ l, formal_series_relation P.pt (𝒜.τ l) := fun l =>
    ((𝒜.exists_derivation_test_family 0) _).2 (Algebra.subset_adjoin (R := k) (Set.mem_range_self (𝒜.base l))) P.pt (hU' 0)
  have com_102 := (formal_series_relation_aeval_and_value P 𝒜.τ hτ H).2
  have hunit := h_mem_709 _ (Or.inr ⟨H, ⟨h_ne_zero_173, e, he, h_loc_24104⟩, rfl⟩)
  exact (P.value_ne_zero_iff_is_unit_at_1.2 hunit) (com_102.trans house_zero_2)

end w_arith.MonotoneChainCompleteness.number_field_valuation_product_condition
