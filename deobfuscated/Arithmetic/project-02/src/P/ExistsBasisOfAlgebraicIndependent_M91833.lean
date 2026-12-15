module
public import P.AdmissibleMultiIndex_M34581
public import P.SumSmulDerivationApply_M09180

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
open AbcStatement_1 MvPolynomial Module

private theorem transcendence_basis_of_height_indices {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (h : height_index_condition g P T) : IsTranscendenceBasis ℚ (P.x ∘ T) := by
  obtain ⟨-, hind, halg, -⟩ := h
  set s := Set.range (P.x ∘ T)
  have hx : ∀ b, IsAlgebraic (IntermediateField.adjoin ℚ s) (P.x b) := fun b => by
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    by_contra hb
    obtain ⟨H, hH, -, h_loc_17913⟩ := halg b
    have hi := ((hind.option_iff_transcendental (P.x b)).2 hb).restrictScalars
      (R := ℤ) (algebraMap ℤ ℚ).injective_int
    exact hH (hi.eq_zero_of_aeval_eq_zero H h_loc_17913)
  refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set E := IntermediateField.adjoin ℚ s
  have htop : ∀ a : P.K, a ∈ IntermediateField.adjoin E (Set.range P.x) := by
    intro a
    have h : IntermediateField.adjoin ℚ (Set.range P.x) ≤
        (IntermediateField.adjoin E (Set.range P.x)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨b, rfl⟩
        rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
        exact IntermediateField.subset_adjoin E _ ⟨b, rfl⟩)
    rw [← IntermediateField.mem_restrictScalars ℚ]
    exact h (by rw [P.integral_comparison_eq]; exact IntermediateField.mem_top)
  have hE : Algebra.IsAlgebraic E (IntermediateField.adjoin E (Set.range P.x)) :=
    (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic E P.K).2 fun _ ⟨b, hb⟩ => hb ▸ hx b
  exact ⟨fun a => IntermediateField.isAlgebraic_iff.1 (hE.isAlgebraic ⟨a, htop a⟩)⟩

private theorem exists_basis_of_algebraic_independent (h_loc_16134 : number_field_arithmetic_condition_7) (ring_hom_ext_of_surjective_mod : FieldExtensionData.absolute_value_valuation_condition_1) {K : Type}
    [Field K] [CharZero K] {n : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) :
    ∃ b : Basis (Fin n) K (Derivation ℚ K K), ∀ i j, b j (t i) = if i = j then 1 else 0 := by
  have ht' := (FieldExtensionData.valued_extension_condition_2.transcendence_basis_bot_iff t).2 ht
  obtain ⟨D, -, hD⟩ := h_loc_16134 K ⊥ n t ht'
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    simpa [FieldExtensionData.valued_extension_condition_2.sum_smul_derivation_apply_1, hD] using congrArg (fun d => d (t i)) hw
  refine ⟨Basis.mk hli fun d _ => ?_, fun i j => by simp [hD, eq_comm]⟩
  have hd : d - ∑ l, d (t l) • D l = 0 := by
    refine ring_hom_ext_of_surjective_mod K ⊥ K (Fin n) t ht' _ (fun x hx => ?_) fun i => ?_
    · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ r
    · simp [hD]
  rw [sub_eq_zero.1 hd]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private theorem derivation_jacobian_change_basis (P : Pair) (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K))
    (u : Fin P.n → P.K) :
    P.der_117 u = { P with aev_100 := b }.der_117 u * (b.toMatrix P.aev_100).det := by
  rw [Pair.der_117, Pair.der_117, ← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  conv_lhs => rw [← b.sum_toMatrix_smul_self P.aev_100 j]
  rw [FieldExtensionData.valued_extension_condition_2.sum_smul_derivation_apply_1, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem polynomial_arithmetic_condition_holds : faltings_coset_height_reduction := by
  intro h_loc_16134 ring_hom_ext_of_surjective_mod G hV g P T m k N f 𝒞 p q hP h𝒞 hp hq F _ _ y hy
  obtain ⟨b, hb⟩ := exists_basis_of_algebraic_independent h_loc_16134 ring_hom_ext_of_surjective_mod (transcendence_basis_of_height_indices hP)
  set c := (b.toMatrix P.aev_100).det with hc
  have hc0 : c ≠ 0 := by
    rw [hc, ← b.det_apply]
    exact (b.isUnit_det P.aev_100).ne_zero
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ t i, AffineRatioCover.generic_point_compatibility P (𝒞.exists_chart_for_parameter_fiber t) (𝒞.s t) * (f i / c ^ m / P.x (𝒞.exists_chart_for_parameter_fiber t) ^ k) =
      ∑ a, AffineRatioCover.generic_point_compatibility P (𝒞.exists_chart_for_parameter_fiber t) (𝒞.c t i a) *
        ∏ l, ({ P with aev_100 := b } : Pair).der_117 (𝒞.u t a l) := by
    intro t i
    have h := 𝒞.expand t i
    simp only [derivation_jacobian_change_basis P b, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← hc, ← mul_assoc] at h
    rw [div_right_comm, ← mul_div_assoc, h, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => mul_div_cancel_right₀ _ (pow_ne_zero m hc0)
  let 𝒞' : AffineRatioCover.SeparatingFormFamily { P with aev_100 := b } m k fun i => f i / c ^ m := { 𝒞 with expand := parabolic_lie_automorphism_exp_of_nilpotent_ad }
  have hq' : ∀ i, q * c ^ m * (f i / c ^ m) = aeval P.x (p i) := fun i => by
    rw [← hq i]
    field_simp
  exact hV g { P with aev_100 := b } T m k N _ 𝒞' p (q * c ^ m) hb hP h𝒞 hp hq' F y hy

end w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
