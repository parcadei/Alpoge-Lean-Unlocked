module

public import P.PadicPointProximity_M70871
public import P.GaloisPowerBasisBound_M77328
public import P.UniformizationRowSum_M31066
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.FiniteUnionLeSum_M19182

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.NumberFieldIntegration.NumberFieldIntegration_3

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem event_weight_mono {A B : characteristic_locus → Prop} (h : ∀ o, A o → B o) : thi_100 A ≤ thi_100 B :=
  measureReal_mono fun o ho => h o ho

theorem measure_or_le_add (A B : characteristic_locus → Prop) : thi_100 (fun o => A o ∨ B o) ≤ thi_100 A + thi_100 B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem measure_finset_union_le_sum {ι : Type} [Fintype ι] (A : ι → characteristic_locus → Prop) :
    thi_100 (fun o => ∃ i, A i o) ≤ ∑ i, thi_100 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold thi_100
  rw [e]
  exact measureReal_biUnion_finset_le _ _

theorem real_linear_map_add {O D T : Type} [CommRing O] [Fintype D] [Fintype T] {m : ℕ} (b : Module.Basis D ℤ O)
    (ρ : T → O →+* ZMod m) (x y : D → ZMod m) :
    real_linear_of_complex_matrix b ρ (x + y) = real_linear_of_complex_matrix b ρ x + real_linear_of_complex_matrix b ρ y := by
  funext τ
  simp only [real_linear_of_complex_matrix, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem residue_representative_apply {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {n : ℕ}
    (x : mem_of_coordinate_extension D n) (j : D) : b.repr (com_125.Field.exists_uniform_adjoint_residual_bound b x) j = ((x j).val : ℤ) := by
  unfold com_125.Field.exists_uniform_adjoint_residual_bound
  rw [map_sum, Finsupp.finset_sum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem basis_coordinate_size_le_1 {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O)
    {n : ℕ} [NeZero n] (x : mem_of_coordinate_extension D n) : basis_coordinate_size b (com_125.Field.exists_uniform_adjoint_residual_bound b x) ≤ n := by
  unfold basis_coordinate_size
  refine Finset.sup_le fun j _ => ?_
  rw [residue_representative_apply, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def lie_representation_of_adjoint_generation (w : FlatUltrafilterModel L) (P : Nat.Primes) (hP : P ∈ w.GermExpressionBound) (n : ℕ) :
    (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod ((P : ℕ) ^ n) :=
  fun τ' => (w.prime_power_reduction P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')

theorem decoded_coordinate_congruence (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) {n : ℕ} {σ : Type} {q : σ → ℕ}
    {Θ : σ → Type} {dec : (α : σ) → mem_of_coordinate_extension w.D ((P : ℕ) ^ n) × Θ α → mem_of_coordinate_extension w.D (q α)}
    (h_mem_1416 : ∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    {Z : characteristic_locus → (α : σ) → mem_of_coordinate_extension w.D (q α)} {F : characteristic_locus → σ → mem_of_coordinate_extension w.D ((P : ℕ) ^ n)} {Q : characteristic_locus → (α : σ) → Θ α}
    (α : σ) (τ' : L ≃ₐ[ℚ] L) :
    thi_100 (fun o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (lie_representation_of_adjoint_generation w P hP n) (F o α) τ' ≠ w.pow_100 P n (τ' • com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (Z o α))) ≤
      thi_100 (fun o => Z o α ≠ dec α (F o α, Q o α)) := by
  refine event_weight_mono fun o ho heq => ho ?_
  rw [heq, galois_power_basis_bound w hP n _ (F o α) (h_mem_1416 α (F o α) (Q o α)) τ']
  rfl

open Classical in
theorem uniformization_residue_quotient (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) {n : ℕ} {σ : Type} [Fintype σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Θ scale_eq_1 : σ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, Fintype (scale_eq_1 α)] {dec : (α : σ) → mem_of_coordinate_extension w.D ((P : ℕ) ^ n) × Θ α → mem_of_coordinate_extension w.D (q α)}
    {exists_weight_space_decomposition : (α : σ) → mem_of_coordinate_extension w.D ((P : ℕ) ^ n) × scale_eq_1 α → mem_of_coordinate_extension w.D (q' α)}
    (h_mem_1416 : ∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    (h_loc_20523 : ∀ α e θ j, (((exists_weight_space_decomposition α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    {Z : characteristic_locus → (α : σ) → mem_of_coordinate_extension w.D (q α)} {X' : characteristic_locus → (α : σ) → mem_of_coordinate_extension w.D (q' α)}
    {F F' : characteristic_locus → σ → mem_of_coordinate_extension w.D ((P : ℕ) ^ n)} {Q : characteristic_locus → (α : σ) → Θ α} {Q' : characteristic_locus → (α : σ) → scale_eq_1 α}
    (hU : siegel_uniformization_1 (exi_114 (exi_114 F Q) (exi_114 F' Q'))) {t : ℝ}
    (int_109 : ∀ α, thi_100 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ t)
    (hX : ∀ α, thi_100 (fun o => X' o α ≠ exists_weight_space_decomposition α (F' o α, Q' o α)) ≤ t) :
    w.prime_power_residue_condition_1 P n t (fun i o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (lie_representation_of_adjoint_generation w P hP n)
        (Sum.elim (fun α => F o α) (fun α => F' o α) i.1) i.2)
      (conjugate_coordinates w fun γ o => MatrixSplittingConditions.sum_observable Z X' γ o) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.2.ne_zero⟩
  obtain ⟨h_loc_3372, h_loc_8313, hI⟩ := uniform_pair_iff.1 hU
  have hP2 : siegel_uniformization_1 (exi_114 F F') := uniform_pair_iff.2 ⟨FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_3372, FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_8313,
    hI.mono (FiniteMeasureModels.observable_relation_prime_power_zero_one F Q) (FiniteMeasureModels.observable_relation_prime_power_zero_one F' Q')⟩
  let projection_relations_vanish : mem_of_coordinate_extension w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    Equiv.ofBijective _ (w.reduction_comp_galois hP n)
  let e : (σ → mem_of_coordinate_extension w.D ((P : ℕ) ^ n)) × (σ → mem_of_coordinate_extension w.D ((P : ℕ) ^ n)) ≃
      ((σ ⊕ σ) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    (Equiv.sumArrowEquivProdArrow σ σ _).symm.trans
      ((Equiv.arrowCongr (Equiv.refl _) projection_relations_vanish).trans (Equiv.curry _ _ _).symm)
  refine ⟨?_, ?_⟩
  · convert FiniteMeasureModels.siegel_uniformization_comp_equiv hP2 e using 1
    funext o i
    rcases i with ⟨γ | γ, τ'⟩ <;> rfl
  · rintro ⟨γ | γ, τ'⟩
    · exact (decoded_coordinate_congruence w hP h_mem_1416 (Q := Q) γ τ').trans (int_109 γ)
    · exact (decoded_coordinate_congruence w hP h_loc_20523 (Q := Q') γ τ').trans (hX γ)

open Classical in
theorem residue_family_decomposition (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) {n : ℕ} {σ : Type} [Fintype σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Θ scale_eq_1 : σ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, Fintype (scale_eq_1 α)] {dec : (α : σ) → mem_of_coordinate_extension w.D ((P : ℕ) ^ n) × Θ α → mem_of_coordinate_extension w.D (q α)}
    {exists_weight_space_decomposition : (α : σ) → mem_of_coordinate_extension w.D ((P : ℕ) ^ n) × scale_eq_1 α → mem_of_coordinate_extension w.D (q' α)}
    (h_mem_1416 : ∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    (h_loc_20523 : ∀ α e θ j, (((exists_weight_space_decomposition α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    {Z : characteristic_locus → (α : σ) → mem_of_coordinate_extension w.D (q α)} {X' : characteristic_locus → (α : σ) → mem_of_coordinate_extension w.D (q' α)} (h_loc_11117 : siegel_uniformization_1 (exi_114 Z X'))
    {F F' : characteristic_locus → σ → mem_of_coordinate_extension w.D ((P : ℕ) ^ n)} {Q : characteristic_locus → (α : σ) → Θ α} {Q' : characteristic_locus → (α : σ) → scale_eq_1 α}
    (hU : siegel_uniformization_1 (exi_114 (exi_114 F Q) (exi_114 F' Q'))) {s s' : σ → ℝ}
    (int_109 : ∀ α, thi_100 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ s α)
    (hX : ∀ α, thi_100 (fun o => X' o α ≠ exists_weight_space_decomposition α (F' o α, Q' o α)) ≤ s' α) :
    (siegel_uniformization_1 fun o (i : σ × (L ≃ₐ[ℚ] L)) => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (lie_representation_of_adjoint_generation w P hP n) (F o i.1) i.2 +
        real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (lie_representation_of_adjoint_generation w P hP n) (F' o i.1) i.2) ∧
      ∀ α τ', thi_100 (fun o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (lie_representation_of_adjoint_generation w P hP n) (F o α) τ' +
          real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (lie_representation_of_adjoint_generation w P hP n) (F' o α) τ' ≠
            w.pow_100 P n (τ' • com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (translate_coordinates (w.is_transcendence_basis_sum_elim 1) (Z o α) (com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X' o α))))) ≤
        s α + s' α + (Fintype.card w.D : ℝ) * q' α / q α := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.2.ne_zero⟩
  obtain ⟨h_loc_3372, h_loc_8313, hI⟩ := uniform_pair_iff.1 hU
  have h_finite_46 : Indep F' F :=
    (hI.mono (FiniteMeasureModels.observable_relation_prime_power_zero_one F Q) (FiniteMeasureModels.observable_relation_prime_power_zero_one F' Q')).symm
  have hsum : siegel_uniformization_1 fun o α => F o α + F' o α := by
    convert (Indep.finite_polynomial_system_estimate (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_8313) h_finite_46 fun x => Equiv.addLeft x).1 using 1
    funext o
    rfl
  refine ⟨?_, fun α τ' => ?_⟩
  · let projection_relations_vanish : mem_of_coordinate_extension w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      Equiv.ofBijective _ (w.reduction_comp_galois hP n)
    let e : (σ → mem_of_coordinate_extension w.D ((P : ℕ) ^ n)) ≃ (σ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      (Equiv.arrowCongr (Equiv.refl σ) projection_relations_vanish).trans (Equiv.curry _ _ _).symm
    convert FiniteMeasureModels.siegel_uniformization_comp_equiv hsum e using 1
    funext o i
    exact (congrFun (real_linear_map_add (w.is_transcendence_basis_sum_elim 1) (lie_representation_of_adjoint_generation w P hP n) (F o i.1) (F' o i.1)) i.2).symm
  obtain ⟨h_diff, -, h_arg_734⟩ := uniform_pair_iff.1 h_loc_11117
  have h_mem_1674 : siegel_uniformization_1 fun o => Z o α := ((joint_iff_marginals_and_independence (E := fun α o => Z o α)).1 h_diff).1 α
  have h_loc_10636 : Indep (fun o => Z o α) (fun o => com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X' o α)) :=
    h_arg_734.mono (fun o o' e => congrFun e α) fun o o' e => by rw [e]
  have hw := modular_shift_error_bound (w.is_transcendence_basis_sum_elim 1) h_mem_1674 h_loc_10636 (B := q' α) fun o => basis_coordinate_size_le_1 (w.is_transcendence_basis_sum_elim 1) (X' o α)
  have key : ∀ o, Z o α = dec α (F o α, Q o α) → X' o α = exists_weight_space_decomposition α (F' o α, Q' o α) →
      com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (translate_coordinates (w.is_transcendence_basis_sum_elim 1) (Z o α) (com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X' o α))) =
        com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (Z o α) + com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X' o α) →
      real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (lie_representation_of_adjoint_generation w P hP n) (F o α) τ' + real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (lie_representation_of_adjoint_generation w P hP n) (F' o α) τ' =
        w.pow_100 P n (τ' • com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (translate_coordinates (w.is_transcendence_basis_sum_elim 1) (Z o α) (com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X' o α)))) := by
    intro o h1 h2 h3
    rw [h3, smul_add, map_add, h1, h2, galois_power_basis_bound w hP n _ (F o α) (h_mem_1416 α _ _) τ',
      galois_power_basis_bound w hP n _ (F' o α) (h_loc_20523 α _ _) τ']
    rfl
  calc _ ≤ thi_100 (fun o => (Z o α ≠ dec α (F o α, Q o α) ∨ X' o α ≠ exists_weight_space_decomposition α (F' o α, Q' o α)) ∨
          com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (translate_coordinates (w.is_transcendence_basis_sum_elim 1) (Z o α) (com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X' o α))) ≠
            com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (Z o α) + com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X' o α)) :=
        event_weight_mono fun o ho => by
          by_contra hc
          push_neg at hc
          exact ho (key o hc.1.1 hc.1.2 hc.2)
    _ ≤ _ := measure_or_le_add _ _
    _ ≤ _ := add_le_add (measure_or_le_add _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (int_109 α) (hX α)) hw

theorem siegel_uniformization_estimate {K : Type} [Field K] (W : NormalizedMeasureAction K) {O D T : Type} [CommRing O] [Fintype D]
    [DecidableEq D] [Fintype T] {m : ℕ} [NeZero m] (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m)
    (hR : Function.Injective (real_linear_of_complex_matrix b ρ)) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {Θ : σ → Type} [∀ α, Fintype (Θ α)] {Z : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q α)} (h_loc_8499 : siegel_uniformization_1 Z)
    {dec : (α : σ) → mem_of_coordinate_extension D m × Θ α → mem_of_coordinate_extension D (q α)} (hinj : ∀ α, Function.Injective (dec α))
    {F : characteristic_locus → σ → mem_of_coordinate_extension D m} {Q : characteristic_locus → (α : σ) → Θ α} (h_loc_3372 : siegel_uniformization_1 (exi_114 F Q)) {s : σ → ℝ}
    (int_109 : ∀ α, thi_100 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ s α) (h₁ : ∑ α, s α ≤ 1) :
    dist (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W (exi_114 (fun o (i : σ × T) => real_linear_of_complex_matrix b ρ (F o i.1) i.2) Q)) ≤
      2 * int_to_lex_product (∑ α, s α) (Real.log (Fintype.card ((α : σ) → mem_of_coordinate_extension D (q α)))) := by
  have outside_exceptional_primes : witt_lift_matrix_condition W (exi_114 (fun o (i : σ × T) => real_linear_of_complex_matrix b ρ (F o i.1) i.2) Q) = witt_lift_matrix_condition W (exi_114 F Q) := by
    refine valuation_matrix_eq_of_same_fibers (fun a c e => ?_) (fun a c e => ?_)
    · have e1 : F a = F c := congrArg Prod.fst e
      have e2 : Q a = Q c := congrArg Prod.snd e
      show (fun i : σ × T => real_linear_of_complex_matrix b ρ (F a i.1) i.2, Q a) = (fun i : σ × T => real_linear_of_complex_matrix b ρ (F c i.1) i.2, Q c)
      rw [e1, e2]
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine Prod.ext (funext fun α => hR (funext fun τ => ?_)) e2
      exact congrFun e1 (α, τ)
  set G : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q α) := fun o α => dec α (F o α, Q o α) with hG
  have exists_det_difference_representation : Setoid.ker (exi_114 F Q) = Setoid.ker G := by
    ext a c
    show (F a, Q a) = (F c, Q c) ↔ G a = G c
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      simp only [G, e.1, e.2]
    · intro e
      have e' : ∀ α, (F a α, Q a α) = (F c α, Q c α) := fun α => hinj α (congrFun e α)
      rw [Prod.mk.injEq]
      exact ⟨funext fun α => (Prod.mk.inj (e' α)).1, funext fun α => (Prod.mk.inj (e' α)).2⟩
  have h_loc_17884 : witt_lift_matrix_condition W (exi_114 F Q) = witt_lift_matrix_condition W G := by unfold witt_lift_matrix_condition; rw [exists_det_difference_representation]
  rw [outside_exceptional_primes, h_loc_17884]
  have h_loc_10339 : Loc G := h_loc_3372.1.comp fun x : (σ → mem_of_coordinate_extension D m) × ((α : σ) → Θ α) => fun α => dec α (x.1 α, x.2 α)
  have hr : ∀ Y : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q α), (Set.range Y).ncard ≤ Fintype.card ((α : σ) → mem_of_coordinate_extension D (q α)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hs0 : 0 ≤ ∑ α, s α := Finset.sum_nonneg fun α _ => (measureReal_nonneg).trans (int_109 α)
  refine normalized_action_comparison W h_loc_8499.1 h_loc_10339 (hr Z) (hr G) hs0 h₁ ?_
  refine le_trans (event_weight_mono (B := fun o => ∃ α, Z o α ≠ dec α (F o α, Q o α)) fun o ho => ?_)
    ((measure_finset_union_le_sum _).trans (Finset.sum_le_sum fun α _ => int_109 α))
  by_contra hc
  push_neg at hc
  exact ho (funext fun α => hc α)

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.NumberFieldIntegration.NumberFieldIntegration_3
