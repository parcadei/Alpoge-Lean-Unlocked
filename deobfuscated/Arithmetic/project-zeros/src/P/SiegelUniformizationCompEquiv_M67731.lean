module

public import P.PadicPointProximity_M70871
public import P.PrimeFamilyEstimate_M49943
public import P.BoundedMultiplierOfCellBounds_M46026
public import P.PrimeWeightScaleBound_M83547
public import P.FiniteUnionLeSum_M19182
public import P.UniformizationOfEncodingBounds_M64431
public import P.RatioLeLocalLifting_M92413
public import P.PrimeFamilyEstimateConstant_M83483

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PlaceMeasure

theorem siegel_uniformization_comp_equiv {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) (e : Γ ≃ Δ) :
    siegel_uniformization_1 fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

theorem independent_family_estimate {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ k, NeZero (q k)]
    {X : (k : ι) → characteristic_locus → ZMod (q k)} (hX : siegel_uniformization_1 fun o k => X k o) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Loc Z)
    (hXZ : Indep (fun o k => X k o) Z) {m : ℕ} [NeZero m] (hm : ∀ k, m ≤ q k) :
    ∃ E : ι → characteristic_locus → ZMod m, siegel_uniformization_1 (fun o k => E k o) ∧
      Indep (fun o => ((fun k => X k o), (fun k => E k o))) Z ∧
      ∀ k, thi_100 (fun o => E k o ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound (X k)) o) ≤ (m : ℝ) / q k := by
  obtain ⟨E, Q, h_le_784, hind, hpr⟩ := com_125.uniformization_of_indep_local hX int_109 hXZ hm
  refine ⟨E, siegel_uniformization_fst_of_prod h_le_784, hind.mono (fun o o' h => ?_) (fun _ _ h => h),
    fun k => exceptional_residue_disagreement (Q := fun o => ((Q k o : ℕ))) (hpr k)⟩
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨h.1, h.2.1⟩

open Classical in
theorem large_modulus_coordinate_bound (w : FlatUltrafilterModel L) {ν : Type} [Fintype ν] [DecidableEq ν] {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound)
    (n : ℕ) {q : ν → ℕ} [∀ α, NeZero (q α)] (Q : ℕ) (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : ∀ α, Q ≤ q α)
    (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (hX : siegel_uniformization_1 fun o α => X α o) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Loc Z)
    (hXZ : Indep (fun o α => X α o) Z) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_approximation_1 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E (fun α => w.conjugate_integer_family 1 (X α)) ∧
      Indep (fun o => ((fun α => X α o), (fun i => E i o))) Z := by
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n
  let quadratic_form_eq_neg_trace : ν × w.D → ℕ := fun k => q k.1
  haveI : ∀ k, NeZero (quadratic_form_eq_neg_trace k) := fun k => inferInstanceAs (NeZero (q k.1))
  let h_cont_92 : (k : ν × w.D) → characteristic_locus → ZMod (quadratic_form_eq_neg_trace k) := fun k o => X k.1 o k.2
  let e : ((α : ν) → mem_of_coordinate_extension w.D (q α)) ≃ ((k : ν × w.D) → ZMod (quadratic_form_eq_neg_trace k)) :=
    { toFun := fun x k => x k.1 k.2
      invFun := fun y α j => y (α, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_loc_8274 : siegel_uniformization_1 fun o k => h_cont_92 k o := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hX e
  have h_loc_8996 : Indep (fun o k => h_cont_92 k o) Z :=
    hXZ.mono (fun o o' h => by funext k; exact congrFun (congrFun h k.1) k.2) fun _ _ h => h
  obtain ⟨phase_pair_condition, h_loc_22855, h_loc_24041, h_loc_16582⟩ := independent_family_estimate (q := quadratic_form_eq_neg_trace) (X := h_cont_92) h_loc_8274 int_109 h_loc_8996 (m := m)
    (fun k => hPQ.trans (hQ k.1))
  let e' : ((k : ν × w.D) → ZMod m) ≃ (ν → mem_of_coordinate_extension w.D m) :=
    { toFun := fun y α j => y (α, j)
      invFun := fun x k => x k.1 k.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Y : characteristic_locus → ν → mem_of_coordinate_extension w.D m := fun o => e' fun k => phase_pair_condition k o
  have hY : siegel_uniformization_1 Y := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_22855 e'
  let coordinate_polynomials_1 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.prime_power_reduction P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1) := w.reduction_comp_galois hP n
  refine ⟨fun i o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (Y o i.1) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert uniformization_of_basis_residues (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 hb hY
  · have hrd : ∀ a, w.pow_100 P n a = w.prime_power_reduction P hP n a := fun a => by rw [FlatUltrafilterModel.pow_100, dif_pos hP]; rfl
    have hsub : ∀ o, real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (Y o α) τ' ≠ w.pow_100 P n (τ' • w.conjugate_integer_family 1 (X α) o) →
        ∃ j : w.D, phase_pair_condition (α, j) o ≠ derivation_residue_set m (Ari_102.PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound (h_cont_92 (α, j))) o := by
      intro o ho
      by_contra hc
      push_neg at hc
      apply ho
      have h_loc_9511 : Y o α = fun j => ((((X α o j).val : ℕ) : ℤ) : ZMod m) := by
        funext j
        exact hc j
      rw [h_loc_9511, hrd]
      simp only [real_linear_of_complex_matrix, coordinate_polynomials_1, FlatUltrafilterModel.conjugate_integer_family, com_125.Field.exists_uniform_adjoint_residual_bound, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm τ' (((X α o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
    calc thi_100 (fun o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (Y o α) τ' ≠ w.pow_100 P n (τ' • w.conjugate_integer_family 1 (X α) o))
        ≤ thi_100 (fun o => ∃ j : w.D, phase_pair_condition (α, j) o ≠ derivation_residue_set m (Ari_102.PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound (h_cont_92 (α, j))) o) :=
          measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ j : w.D, thi_100 (fun o => phase_pair_condition (α, j) o ≠ derivation_residue_set m (Ari_102.PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound (h_cont_92 (α, j))) o) :=
          GlobalMeasure.finite_union_le_sum _
      _ ≤ ∑ _j : w.D, ((m : ℕ) : ℝ) / Q := by
          refine Finset.sum_le_sum fun j _ => (h_loc_16582 (α, j)).trans ?_
          have h_ne_zero_368 : (0 : ℝ) < Q := by
            have : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
            exact_mod_cast this.trans_le hPQ
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h_ne_zero_368 (by exact_mod_cast hQ α)
      _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  · refine h_loc_24041.mono (fun o o' h => ?_) fun _ _ h => h
    simp only [Prod.mk.injEq] at h ⊢
    refine ⟨funext fun α => funext fun j => congrFun h.1 (α, j), funext fun i => ?_⟩
    show real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (e' (fun k => phase_pair_condition k o) i.1) i.2 = real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (e' (fun k => phase_pair_condition k o') i.1) i.2
    rw [h.2]

theorem bounded_sum_absolute_value_reindex {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} {V : ι → characteristic_locus → 𝓞 L}
    (h : w.SublatticeShiftAndTailConditions ω S n a V) (eq : ι ≃ κ) : w.SublatticeShiftAndTailConditions ω S n (fun P => a P ∘ eq.symm) (V ∘ eq.symm) := by
  obtain ⟨hl, hc, hP⟩ := h
  refine ⟨fun k => hl _, ?_, fun P hP' => ?_⟩
  · rw [← Fintype.card_congr eq]; exact hc
  · obtain ⟨h1, h2, h3, E, hE⟩ := hP P hP'
    exact ⟨fun k => h1 _, fun k m μ => h2 _ m μ, h3, fun k => E (eq.symm k),
      siegel_uniformization_1.exists_integral_reindexing hE.1 eq.symm.injective, fun k => hE.2 _⟩

theorem prime_pow_le_encoding_modulus {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} (hS : 1 ≤ S) {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {q : ι → ℕ} (hq : w.EncodingSizeBounds ω S n q) : ∀ γ, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q γ := fun γ P hP => by
  have hf := (hq γ).2 P hP
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 P.2.pos
  have h_mem_1963 := pow_pos hP0 n
  have h_le_6587 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have h4 : ((P : ℕ) : ℝ) ^ n ≤ 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 := by nlinarith
  have h5 : (((P : ℕ) ^ n : ℕ) : ℝ) ≤ ((q γ : ℕ) : ℝ) := by push_cast; exact h4.trans hf
  exact_mod_cast h5

end PlaceMeasure

open Classical in
theorem prime_weight_family_condition.swap {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    [Fintype σ'] [DecidableEq σ'] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} {q' : σ' → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ}
    (hs : prime_family_estimate ω S n fun P (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
    (h : prime_weight_family_condition w ω S n (fun P i => Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
      (Sum.elim q q') B e) :
    prime_weight_family_condition w ω S n (fun P i => Sum.elim (fun α => a' P (α, i.2)) (fun α => a P (α, i.2)) i.1)
      (Sum.elim q' q) B e := by
  intro X hX
  let _ : DecidableEq (σ ⊕ σ') := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq (σ' ⊕ σ) := fun a b => Classical.propDecidable (a = b)
  let ope_100 : ((γ : σ' ⊕ σ) → mem_of_coordinate_extension w.D (Sum.elim q' q γ)) ≃ ((γ : σ ⊕ σ') → mem_of_coordinate_extension w.D (Sum.elim q q' γ)) :=
    { toFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      invFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      left_inv := fun c => by funext γ; cases γ <;> rfl
      right_inv := fun c => by funext γ; cases γ <;> rfl }
  let Y : (γ : σ ⊕ σ') → characteristic_locus → mem_of_coordinate_extension w.D (Sum.elim q q' γ) := fun γ o => ope_100 (fun δ => X δ o) γ
  have hY : siegel_uniformization_1 fun o γ => Y γ o := PlaceMeasure.siegel_uniformization_comp_equiv hX ope_100
  let eq : (σ ⊕ σ') × (L ≃ₐ[ℚ] L) ≃ (σ' ⊕ σ) × (L ≃ₐ[ℚ] L) :=
    Equiv.prodCongr (Equiv.sumComm σ σ') (Equiv.refl _)
  have h1 := FlatUltrafilterModel.prime_weight_estimate_1.exists_integral_reindexing hs (h Y hY) eq
  have e1 : (fun P (i : (σ' ⊕ σ) × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a' P (α, i.2)) (fun α => a P (α, i.2)) i.1) =
      fun P => (fun (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
        Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1) ∘ eq.symm := by
    funext P i; rcases i with ⟨γ | γ, τ⟩ <;> rfl
  have e2 : conjugate_coordinates w X = conjugate_coordinates w Y ∘ eq.symm := by
    funext i; rcases i with ⟨γ | γ, τ⟩ <;> rfl
  rw [e1, e2]; exact h1

open Classical in
theorem prime_weight_family_condition.drop {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ} {σ σ' : Type}
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : prime_family_estimate ω S n fun P (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
    {q : σ → ℕ} {q' : σ' → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.EncodingSizeBounds ω S n (Sum.elim q q'))
    (h_loc_15676 : ∀ γ, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Sum.elim q q' γ)
    {B e : ℝ} (hB : B ≤ 4 * G) (he : e ≤ 3)
    (h : prime_weight_family_condition w ω S n (fun P i => Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
      (Sum.elim q q') B e) :
    prime_weight_family_condition w ω S n a q (B + S ^ 30) (e + 1 / S) := by
  intro X hX
  let _ : DecidableEq σ := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq σ' := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq (σ ⊕ σ') := fun a b => Classical.propDecidable (a = b)
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  obtain ⟨Y, hY, hYX⟩ := exists_independent_subset_rank_bound ((α : σ') → mem_of_coordinate_extension w.D (q' α)) hX.1
  let Y' : (α : σ') → characteristic_locus → mem_of_coordinate_extension w.D (q' α) := fun α o => Y o α
  let h_loc_6829 : (γ : σ ⊕ σ') → characteristic_locus → mem_of_coordinate_extension w.D (Sum.elim q q' γ) := fun γ =>
    Sum.rec (motive := fun γ => characteristic_locus → mem_of_coordinate_extension w.D (Sum.elim q q' γ)) (fun α => X α) (fun α => Y' α) γ
  have hX2 : siegel_uniformization_1 fun o α => X α o := by convert hX
  have hU : siegel_uniformization_1 fun o γ => h_loc_6829 γ o := by
    have := FiniteMeasureModels.siegel_uniformization_comp_equiv (uniform_pair_iff.2 ⟨hX2, hY, hYX.symm⟩)
      (Equiv.sumPiEquivProdPi fun γ => mem_of_coordinate_extension w.D (Sum.elim q q' γ)).symm
    convert this using 1
    funext o γ
    cases γ <;> rfl
  have h_loc_3991 : ∀ γ, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ Sum.elim q q' γ := PlaceMeasure.prime_pow_le_encoding_modulus hS1 hq
  have h_loc_7619 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have h0 := hs.2.1
    rw [Fintype.card_prod, Fintype.card_sum] at h0
    rw [Fintype.card_prod]
    push_cast at h0 ⊢
    nlinarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (Fintype.card (L ≃ₐ[ℚ] L)) : (0 : ℝ) ≤ _)]
  have h_loc_8222 : prime_family_estimate ω S n a :=
    ⟨fun P hP => ⟨fun i => (hs.1 P hP).1 (Sum.inl i.1, i.2), fun i m μ => (hs.1 P hP).2 (Sum.inl i.1, i.2) m μ⟩,
      h_loc_7619, hs.2.2⟩
  let eq : (σ ⊕ σ') × (L ≃ₐ[ℚ] L) ≃ (σ × (L ≃ₐ[ℚ] L)) ⊕ (σ' × (L ≃ₐ[ℚ] L)) :=
    Equiv.sumProdDistrib σ σ' (L ≃ₐ[ℚ] L)
  have e1 : (fun P => Sum.elim (a P) (a' P)) = fun P => (fun (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1) ∘ eq.symm := by
    funext P i; rcases i with ⟨α, τ⟩ | ⟨α, τ⟩ <;> rfl
  have e2 : Sum.elim (conjugate_coordinates w X) (conjugate_coordinates w Y') = conjugate_coordinates w h_loc_6829 ∘ eq.symm := by
    funext i; rcases i with ⟨α, τ⟩ | ⟨α, τ⟩ <;> rfl
  have blo_104 : w.prime_weight_estimate_1 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim (conjugate_coordinates w X) (conjugate_coordinates w Y')) B e := by
    rw [e1, e2]; exact FlatUltrafilterModel.prime_weight_estimate_1.exists_integral_reindexing hs (h h_loc_6829 (by convert hU)) eq
  have htJ : w.SublatticeShiftAndTailConditions ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim (conjugate_coordinates w X) (conjugate_coordinates w Y')) := by
    rw [e1, e2]
    exact PlaceMeasure.bounded_sum_absolute_value_reindex (NumberFieldIntegration.prime_family_modulus_estimate hS1 hreg.2.1 hs h_loc_3991 h_loc_15676 (by convert hU)) eq
  have htA : w.SublatticeShiftAndTailConditions ω S n a (conjugate_coordinates w X) :=
    NumberFieldIntegration.prime_family_modulus_estimate hS1 hreg.2.1 h_loc_8222 (fun α => h_loc_3991 (Sum.inl α)) (fun α => h_loc_15676 (Sum.inl α)) hX
  refine FlatUltrafilterModel.prime_weight_estimate_1.drop hreg htJ htA ?_ hB he blo_104
  intro P hP
  have hSp : P ∈ w.GermExpressionBound := hreg.2.1 (Finset.mem_coe.2 hP)
  set Q : ℕ := max ((P : ℕ) ^ n) ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ with h_loc_22225
  have hPQ : (P : ℕ) ^ n ≤ Q := le_max_left _ _
  have hQ : ∀ γ, Q ≤ Sum.elim q q' γ := fun γ => max_le (h_loc_3991 γ P hP) (Nat.ceil_le.2 (h_loc_15676 γ P hP))
  have h_ne_zero_368 : (0 : ℝ) < Q := by
    have : 0 < (P : ℕ) ^ n := pow_pos P.2.pos n
    exact_mod_cast lt_of_lt_of_le this hPQ
  have hceil : ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ ≤ Q := le_max_right _ _
  have h_le_1278 : (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hlo_101 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Q ≤ local_component_lifting S := by
    rw [div_le_iff₀ h_ne_zero_368, com_125.local_component_lifting, inv_pow]
    have h_loc_6700 : (0 : ℝ) < S ^ 20 := by positivity
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℝ) ^ n)
        = (S ^ 20)⁻¹ * ((Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * Q := mul_le_mul_of_nonneg_left h_le_1278 (inv_nonneg.2 h_loc_6700.le)
  obtain ⟨E, hE, hiX⟩ := PlaceMeasure.large_modulus_coordinate_bound w hSp n Q hPQ (fun α => hQ (Sum.inl α)) X hX2 hY.1
    hYX.symm
  obtain ⟨E', hle_121, h_loc_15988⟩ := PlaceMeasure.large_modulus_coordinate_bound w hSp n Q hPQ (fun α => hQ (Sum.inr α)) Y' hY hiX.1
    (hiX.symm.mono (fun o o' h => by funext α; exact congrFun h α) fun _ _ h => h)
  have h_loc_17983 : Indep (fun o i => E i o) (fun o i => E' i o) :=
    h_loc_15988.symm.mono (fun o o' h => congrArg Prod.snd h) fun o o' h => congrArg Prod.snd h
  refine ⟨E, E', ⟨siegel_uniformization_sum_elim hE.1 hle_121.1 h_loc_17983, ?_⟩, ?_⟩
  · rintro (⟨α, τ⟩ | ⟨α, τ⟩)
    · exact (hE.2 α τ).trans hlo_101
    · exact (hle_121.2 α τ).trans hlo_101
  · refine h_loc_15988.mono (fun o o' h => congrArg Prod.snd h) fun o o' h => ?_
    replace h := Prod.ext_iff.1 h
    show (fun i => conjugate_coordinates w X i o, fun i => E i o) = (fun i => conjugate_coordinates w X i o', fun i => E i o')
    rw [Prod.mk.injEq]
    refine ⟨funext fun i => ?_, h.2⟩
    have hx : X i.1 o = X i.1 o' := congrFun h.1 i.1
    show i.2 • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X i.1 o) = i.2 • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X i.1 o')
    rw [hx]

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
