module
public import P.FiniteIndexData_M81242

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

private theorem coefficient_height_rename_2 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) : coefficient_height (rename f P) = coefficient_height P := by
  classical
  unfold coefficient_height
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]

private theorem equivariant_domain_map_embedding {F₀ F : Type} [Field F₀] [Field F] [Algebra F₀ F] {𝒢 : Germ F₀} {𝒢' : Germ F}
    (ε : 𝒢.GermEmbedding 𝒢') {X L : ℕ} {f : 𝒢.K} (h : 𝒢.EquivariantDomainMap X L f) : 𝒢'.EquivariantDomainMap X L (ε.j f) := by
  obtain ⟨hA, P, hP, hS, hP0⟩ := h
  have hinj : Function.Injective (Option.map ε.e) := Option.map_injective ε.e.injective
  refine ⟨(ε.val f hA).1, rename (Option.map ε.e) P, fun h0 => hP (rename_injective _ hinj ?_), ?_, ?_⟩
  · rw [h0, map_zero]
  · exact ⟨(totalDegree_rename_le _ _).trans hS.1, (coefficient_height_rename_2 hinj P).le.trans hS.2⟩
  · have hcomp : (fun o : Option (Fin 𝒢'.s) => o.elim (ε.j f) 𝒢'.T) ∘ Option.map ε.e =
        fun o : Option (Fin 𝒢.s) => ε.j.toIntAlgHom (o.elim f 𝒢.T) := by
      funext o
      cases o <;> simp [ε.coord]
    rw [aeval_rename, hcomp, ← comp_aeval_apply, hP0, map_zero]

private def rational_base_point : w_arith.V.FieldValuedPoint ℚ ℚ := ⟨⊤, (⊤ : Subring ℚ).subtype⟩

private theorem empty_transcendence_basis_rat :
    IsTranscendenceBasis ℚ (Fin.elim0 : Fin 0 → ℚ) := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨algebraicIndependent_empty_type, ⟨fun y => ?_⟩⟩
  exact isAlgebraic_algebraMap (⟨y, Subalgebra.algebraMap_mem _ y⟩ : Algebra.adjoin ℚ (Set.range Fin.elim0))

private def rational_germ : Germ ℚ where
  K := ℚ
  s := 0
  T := Fin.elim0
  basis := empty_transcendence_basis_rat
  D := Fin.elim0
  dual i := Fin.elim0 i
  z := rational_base_point
  isLocal _ _ _ := Subring.mem_top _
  exists_valuation_extension_adjoin := by simp [rational_base_point, Subfield.closure_univ]
  mem i := Fin.elim0 i

private theorem aeval_ne_zero_of_is_empty {K : Type} [Field K] [CharZero K] (x : Fin 0 → K)
    {H : MvPolynomial (Fin 0) ℤ} (hH : H ≠ 0) : aeval x H ≠ 0 := by
  have hc : H.coeff 0 ≠ 0 := fun h0 => hH (by rw [eq_C_of_isEmpty H, h0, map_zero])
  rw [eq_C_of_isEmpty H, aeval_C, algebraMap_int_eq, eq_intCast]
  exact Int.cast_ne_zero.mpr hc

theorem polynomial_field_algebra : integral_absolute_value_condition_4 := by
  refine ⟨fun F₀ F _ _ _ 𝒢 𝒢' ε X L f h => equivariant_domain_map_embedding ε h, rational_germ, rfl, fun a L L' J ha hL blo_104 => ?_⟩
  refine ⟨Nat.zero_le a, ha, hL, le_rfl, 0, ?_, fun H hH _ => aeval_ne_zero_of_is_empty _ hH⟩
  have exh_100 : Real.log ((2 : ℕ) : ℝ) ≤ 1 := by
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have hpos : (0 : ℝ) ≤ ((2 ^ size L' : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [zero_add]
  calc ((2 ^ size L' : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤ ((2 ^ size L' : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left exh_100 hpos
    _ ≤ J := by rw [mul_one]; exact blo_104

end w_arith.V.number_field_polynomial_2
