module
public import P.Sized_M66245

@[expose] public section

namespace w_arith.V.EffectiveForm_1.Field
open MvPolynomial

variable {K : Type} [Field K] [CharZero K]

private theorem derivation_mv_polynomial_aeval {ι : Type} [Fintype ι] (D : Derivation ℚ K K) (x : ι → K)
    (q : MvPolynomial ι ℤ) : D (aeval x q) = ∑ l, aeval x (pderiv l q) * D (x l) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, map_add, pderiv_X, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply]
    simp [mul_comm, mul_left_comm]

private theorem derivation_eq_zero_of_generators_1 {ι : Type} {w : ι → K} (hw : gen w = ⊤)
    (D : Derivation ℚ K K) (hD : ∀ l, D (w l) = 0) : D = 0 := by
  refine Derivation.ext fun a => ?_
  rw [Derivation.zero_apply]
  have ha : a ∈ gen w := hw ▸ IntermediateField.mem_top
  induction ha using IntermediateField.adjoin_induction with
  | mem b hb => obtain ⟨l, rfl⟩ := hb; exact hD l
  | algebraMap q => exact D.map_algebraMap q
  | add b c _ _ hb hc => rw [map_add, hb, hc, add_zero]
  | inv b _ hb => rw [Derivation.leibniz_inv, hb, smul_zero]
  | mul b c _ _ hb hc => rw [Derivation.leibniz, hb, hc, smul_zero, smul_zero, add_zero]

section arithmetic_system_condition
variable {σ ν : Type} [Finite σ] [Fintype ν] [DecidableEq ν]
  {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K}

private theorem derivation_constraint_of_etale (hgen : gen x = ⊤) (house_zero_2 : ∀ i, aeval x (ρ i) = 0)
    (dif_105 : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0)
    (D : Derivation ℚ K K) (hD : ∀ s, D (x (.inl s)) = 0) : D = 0 := by
  have wed_100 : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).mulVec
      (fun j => D (x (.inr j))) = 0 := by
    have := Fintype.ofFinite σ
    ext i
    have h := congrArg D (house_zero_2 i)
    rw [map_zero, derivation_mv_polynomial_aeval, Fintype.sum_sum_type] at h
    simpa [hD, Matrix.mulVec, dotProduct] using h
  refine derivation_eq_zero_of_generators_1 hgen D ?_
  rintro (s | j)
  · exact hD s
  · exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero dif_105 wed_100) j

private theorem exists_integral_trace_denominator (h_loc_16134 : number_field_arithmetic_condition_7) {ι : Type} [Finite ι] [DecidableEq ι]
    {T : ι → K} (hT : IsTranscendenceBasis ℚ T) :
    ∃ D : ι → Derivation ℚ K K, ∀ i j, D i (T j) = if i = j then 1 else 0 := by
  have := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  have hT' : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (T ∘ e.symm) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ _).1 ((isTranscendenceBasis_equiv e.symm).2 hT)
  obtain ⟨D, -, hD⟩ := h_loc_16134 K ⊥ _ (T ∘ e.symm) hT'
  refine ⟨fun i => D (e i), fun i j => ?_⟩
  simpa [e.injective.eq_iff] using hD (e i) (e j)

private theorem transcendence_basis_of_independent_inl (h_loc_16134 : number_field_arithmetic_condition_7) (hgen : gen x = ⊤)
    (house_zero_2 : ∀ i, aeval x (ρ i) = 0)
    (dif_105 : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0)
    (hind : AlgebraicIndependent ℚ (x ∘ .inl)) : IsTranscendenceBasis ℚ (x ∘ .inl) := by
  classical
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top,
      show IntermediateField.adjoin ℚ _ = ⊤ from hgen, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨u, finite_family_of_valuation_bound, h_loc_24253, hu⟩ := exists_isTranscendenceBasis_between (R := ℚ)
    (Set.range (x ∘ .inl)) (Set.range x) (Set.range_comp_subset_range _ _) hind.to_subtype_range
  have : Finite u := (Set.finite_range x).subset h_loc_24253
  obtain ⟨D, hD⟩ := exists_integral_trace_denominator h_loc_16134 hu
  have h_loc_5603 : u = Set.range (x ∘ .inl) := by
    refine Set.Subset.antisymm (fun a ha => ?_) finite_family_of_valuation_bound
    by_contra hna
    have h0 := derivation_constraint_of_etale hgen house_zero_2 dif_105 (D ⟨a, ha⟩) fun s => ?_
    · simpa [h0] using hD ⟨a, ha⟩ ⟨a, ha⟩
    · refine (hD ⟨a, ha⟩ ⟨x (.inl s), finite_family_of_valuation_bound ⟨s, rfl⟩⟩).trans (ite_eq_right_iff.2 fun h => ?_)
      exact absurd ⟨s, (congrArg Subtype.val h).symm⟩ hna
  subst h_loc_5603
  exact (isTranscendenceBasis_subtype_range hind.injective).1 hu

end arithmetic_system_condition

theorem absolute_value_reduction_1 : absolute_value_reduction_3 := by
  intro h_loc_16134 _ σ ν K _ _ _ _ _ _ ρ x hgen house_zero_2 dif_105 hind
  obtain ⟨D, hD⟩ := exists_integral_trace_denominator h_loc_16134 (transcendence_basis_of_independent_inl h_loc_16134 hgen house_zero_2 dif_105 hind)
  let ev : Derivation ℚ K K →ₗ[K] σ → K :=
    { toFun := fun E t => E (x (.inl t)), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have exi_115 (s : σ) : ev (D s) = fun t => if s = t then 1 else 0 := funext (hD s)
  have hli : LinearIndependent K D := by
    refine LinearIndependent.of_comp ev ?_
    convert (Pi.basisFun K σ).linearIndependent using 1
    ext s t
    simp [exi_115, Pi.single_apply, eq_comm]
  have commuting_matrix_polynomial_relation : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro E _
    have hE : E = ∑ s, ev E s • D s := by
      rw [← sub_eq_zero]
      refine derivation_constraint_of_etale hgen house_zero_2 dif_105 _ fun s => ?_
      have h : ev (E - ∑ s, ev E s • D s) = 0 := by
        rw [map_sub, map_sum, sub_eq_zero]
        simp only [map_smul, exi_115]
        exact pi_eq_sum_univ (ev E)
      exact congrFun h s
    rw [hE]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  refine ⟨Module.Basis.mk hli commuting_matrix_polynomial_relation, ?_⟩
  simp only [Module.Basis.mk_apply]
  refine ⟨house_zero_2, dif_105, hD, fun s i => ?_⟩
  have h := congrArg (D s) (house_zero_2 i)
  rw [map_zero, derivation_mv_polynomial_aeval] at h
  simpa [mul_comm] using h

end w_arith.V.EffectiveForm_1.Field
