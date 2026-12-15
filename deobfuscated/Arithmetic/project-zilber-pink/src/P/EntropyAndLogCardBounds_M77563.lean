module
public import P.FiniteSystemHypotheses_M24065
public import P.UniformizationRowSum_M31066
public import P.EventFunctionalMono_M01626

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace MatrixSplittingConditions

def sum_observable {q q' : σ → ℕ} (Z : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q α)) (X' : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q' α)) :
    (β : σ ⊕ σ) → characteristic_locus → mem_of_coordinate_extension D (Sum.elim q q' β)
  | Sum.inl α => fun o => Z o α
  | Sum.inr α => fun o => X' o α

variable {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private theorem observable_of_ker_eq {Γ Δ : Type} {A : characteristic_locus → Γ} {B : characteristic_locus → Δ} (h : Setoid.ker A = Setoid.ker B) :
    observable_relation B A := fun ω ω' e => by
  have e' : (Setoid.ker A) ω ω' := e
  rw [h] at e'
  exact e'

private theorem event_measure_mono_1 {A B : characteristic_locus → Prop} (h : ∀ o, A o → B o) : thi_100 A ≤ thi_100 B :=
  measureReal_mono fun o ho => h o ho

private theorem measure_or_le_add_1 (A B : characteristic_locus → Prop) : thi_100 (fun o => A o ∨ B o) ≤ thi_100 A + thi_100 B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

private theorem probability_exists_le_sum {ι : Type} [Fintype ι] (A : ι → characteristic_locus → Prop) :
    thi_100 (fun o => ∃ i, A i o) ≤ ∑ i, thi_100 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold thi_100
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem basis_repr_residue_lift (b : Module.Basis D ℤ O) {n : ℕ} (x : mem_of_coordinate_extension D n) (j : D) :
    b.repr (exists_uniform_adjoint_residual_bound b x) j = ((x j).val : ℤ) := by
  unfold exists_uniform_adjoint_residual_bound
  rw [map_sum, Finsupp.finset_sum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

private theorem coordinate_size_lift_le (b : Module.Basis D ℤ O) {n : ℕ} [NeZero n] (x : mem_of_coordinate_extension D n) :
    basis_coordinate_size b (exists_uniform_adjoint_residual_bound b x) ≤ n := by
  unfold basis_coordinate_size
  refine Finset.sup_le fun j _ => ?_
  rw [basis_repr_residue_lift, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

theorem exists_disjoint_uniformization (q q' : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] :
    ∃ (Z : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q α)) (X' : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q' α)) (I I' : Finset prime_measure_index),
      Disjoint I I' ∧ siegel_uniformization_1 (exi_114 Z X') ∧ observable_relation Z (fin_110 I) ∧ observable_relation (fin_110 I) Z ∧ observable_relation X' (fin_110 I') ∧
        observable_relation (fin_110 I') X' := by
  obtain ⟨Z, I, -, h_loc_8499, h_loc_2587⟩ := finsupp_dual_coordinate_relation ((α : σ) → mem_of_coordinate_extension D (q α)) ∅
  obtain ⟨X', I', hd, h_loc_20584, h_loc_22134⟩ := finsupp_dual_coordinate_relation ((α : σ) → mem_of_coordinate_extension D (q' α)) I
  have h_loc_1966 : Setoid.ker Z = Setoid.ker (fin_110 I) := by rw [ker_finite_coordinate_projection]; exact FiniteMeasureModels.is_iff_ker_eq.1 h_loc_2587
  have kX : Setoid.ker X' = Setoid.ker (fin_110 I') := by rw [ker_finite_coordinate_projection]; exact FiniteMeasureModels.is_iff_ker_eq.1 h_loc_22134
  exact ⟨Z, X', I, I', hd, uniform_pair_iff.2 ⟨h_loc_8499, h_loc_20584, indep_of_disjoint_supports (FiniteMeasureModels.depends_on_of_finite_support h_loc_2587)
    (FiniteMeasureModels.depends_on_of_finite_support h_loc_22134) hd⟩, observable_of_ker_eq h_loc_1966.symm, observable_of_ker_eq h_loc_1966,
    observable_of_ker_eq kX.symm, observable_of_ker_eq kX⟩

theorem siegel_uniformization_joint_coordinates {Z : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q α)} {X' : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q' α)}
    (h : siegel_uniformization_1 (exi_114 Z X')) : siegel_uniformization_1 fun o β => sum_observable Z X' β o := by
  convert FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.sumPiEquivProdPi fun β => mem_of_coordinate_extension D (Sum.elim q q' β)).symm using 1
  funext o β
  cases β <;> rfl

theorem translated_basis_coordinates_uniform (b : Module.Basis D ℤ O) {Z : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q α)}
    {X' : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q' α)} (h : siegel_uniformization_1 (exi_114 Z X')) :
    siegel_uniformization_1 fun o α => translate_coordinates b (Z o α) (exists_uniform_adjoint_residual_bound b (X' o α)) := by
  obtain ⟨int_109, -, hI⟩ := uniform_pair_iff.1 h
  convert (Indep.finite_polynomial_system_estimate int_109 hI fun x : (α : σ) → mem_of_coordinate_extension D (q' α) =>
    Equiv.addRight fun α => basis_coordinates_mod b (q α) (exists_uniform_adjoint_residual_bound b (x α))).1 using 1
  funext o α
  rfl

private def split_residue_family_equiv (m : ℕ) (Θ : σ ⊕ σ → Type) :
    ((β : σ ⊕ σ) → ZMod m × Θ β) ≃
      ((σ → ZMod m) × ((α : σ) → Θ (Sum.inl α))) × ((σ → ZMod m) × ((α : σ) → Θ (Sum.inr α))) where
  toFun g := ((fun α => (g (Sum.inl α)).1, fun α => (g (Sum.inl α)).2),
    (fun α => (g (Sum.inr α)).1, fun α => (g (Sum.inr α)).2))
  invFun p
    | Sum.inl α => (p.1.1 α, p.1.2 α)
    | Sum.inr α => (p.2.1 α, p.2.2 α)
  left_inv g := by funext β; cases β <;> rfl
  right_inv p := rfl

theorem uniform_residue_family_split (b : Module.Basis D ℤ O) {m : ℕ} [NeZero m] (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {Z : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q α)} {X' : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q' α)}
    (hU : siegel_uniformization_1 (exi_114 Z X')) (hm : ∀ α, m ≤ q α) (hm' : ∀ α, m ≤ q' α) :
    ∃ (Θ scale_eq_1 : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (_ : ∀ α, Fintype (scale_eq_1 α)) (_ : ∀ α, DecidableEq (scale_eq_1 α)) (_ : ∀ α, Nonempty (scale_eq_1 α))
      (dec : (α : σ) → ZMod m × Θ α → mem_of_coordinate_extension D (q α)) (exists_weight_space_decomposition : (α : σ) → ZMod m × scale_eq_1 α → mem_of_coordinate_extension D (q' α))
      (F F' : characteristic_locus → σ → ZMod m) (Q : characteristic_locus → (α : σ) → Θ α) (Q' : characteristic_locus → (α : σ) → scale_eq_1 α),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α, Function.Injective (exists_weight_space_decomposition α)) ∧
        (∀ α e θ, ρ (exists_uniform_adjoint_residual_bound b (dec α (e, θ))) = e) ∧ (∀ α e θ, ρ (exists_uniform_adjoint_residual_bound b (exists_weight_space_decomposition α (e, θ))) = e) ∧
        siegel_uniformization_1 (exi_114 (exi_114 F Q) (exi_114 F' Q')) ∧
        (∀ α, thi_100 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α) ∧
        ∀ α, thi_100 (fun o => X' o α ≠ exists_weight_space_decomposition α (F' o α, Q' o α)) ≤ (m : ℝ) / q' α := by
  have blo_104 := siegel_uniformization_joint_coordinates hU
  obtain ⟨I, hI⟩ := blo_104.1
  have hind : Indep (fun o β => sum_observable Z X' β o) (fun _ : characteristic_locus => ()) :=
    indep_of_disjoint_supports (I := I) (I' := ∅) hI (fun _ _ _ => rfl) (Finset.disjoint_empty_right I)
  obtain ⟨h_arg_5629, _, _, _, E, Q, dec, hinj, h_mem_1416, h_le_784, -, hb⟩ := uniform_basis_residue b ρ hρ (q := Sum.elim q q')
    (X := fun β => sum_observable Z X' β) blo_104 (Z := fun _ : characteristic_locus => ()) ⟨∅, fun _ _ _ => rfl⟩ hind
    (fun β => by cases β <;> simp [hm, hm'])
  exact ⟨fun α => h_arg_5629 (Sum.inl α), fun α => h_arg_5629 (Sum.inr α), fun α => inferInstance, fun α => inferInstance,
    fun α => inferInstance, fun α => inferInstance, fun α => inferInstance, fun α => inferInstance,
    fun α => dec (Sum.inl α), fun α => dec (Sum.inr α), fun o α => E (Sum.inl α) o, fun o α => E (Sum.inr α) o,
    fun o α => Q (Sum.inl α) o, fun o α => Q (Sum.inr α) o, fun α => hinj _, fun α => hinj _,
    fun α => h_mem_1416 _, fun α => h_mem_1416 _, FiniteMeasureModels.siegel_uniformization_comp_equiv h_le_784 (split_residue_family_equiv m h_arg_5629),
    fun α => hb (Sum.inl α), fun α => hb (Sum.inr α)⟩

private theorem uniform_decoded_coordinates (b : Module.Basis D ℤ O) {m : ℕ} (ρ : O →+* ZMod m) {n : σ → ℕ} {Θ : σ → Type}
    {dec : (α : σ) → ZMod m × Θ α → mem_of_coordinate_extension D (n α)} (h_mem_1416 : ∀ α e θ, ρ (exists_uniform_adjoint_residual_bound b (dec α (e, θ))) = e)
    {Z : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (n α)} {F : characteristic_locus → σ → ZMod m} {Q : characteristic_locus → (α : σ) → Θ α}
    (int_109 : ∀ α, thi_100 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / n α) (α : σ) :
    thi_100 (fun o => F o α ≠ ρ (exists_uniform_adjoint_residual_bound b (Z o α))) ≤ (m : ℝ) / n α := by
  refine (event_measure_mono_1 ?_).trans (int_109 α)
  intro o ho he
  apply ho
  rw [he, h_mem_1416]

section padic_operator_condition

variable {m : ℕ} [NeZero m] {Θ scale_eq_1 : σ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)]
  [∀ α, Fintype (scale_eq_1 α)] [∀ α, DecidableEq (scale_eq_1 α)]

theorem decoded_residue_uniformity (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) {dec : (α : σ) → ZMod m × Θ α → mem_of_coordinate_extension D (q α)}
    {exists_weight_space_decomposition : (α : σ) → ZMod m × scale_eq_1 α → mem_of_coordinate_extension D (q' α)} (h_mem_1416 : ∀ α e θ, ρ (exists_uniform_adjoint_residual_bound b (dec α (e, θ))) = e)
    (h_loc_20523 : ∀ α e θ, ρ (exists_uniform_adjoint_residual_bound b (exists_weight_space_decomposition α (e, θ))) = e) {Z : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q α)}
    {X' : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q' α)} {F F' : characteristic_locus → σ → ZMod m} {Q : characteristic_locus → (α : σ) → Θ α}
    {Q' : characteristic_locus → (α : σ) → scale_eq_1 α} (hU : siegel_uniformization_1 (exi_114 (exi_114 F Q) (exi_114 F' Q')))
    (int_109 : ∀ α, thi_100 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α)
    (hX : ∀ α, thi_100 (fun o => X' o α ≠ exists_weight_space_decomposition α (F' o α, Q' o α)) ≤ (m : ℝ) / q' α)
    {t : ℝ} (ht : ∀ α, (m : ℝ) / q α ≤ t) (ht' : ∀ α, (m : ℝ) / q' α ≤ t) :
    observable_pair_condition ρ t (fun β => Sum.elim (fun α o => F o α) (fun α o => F' o α) β)
      (fun β o => exists_uniform_adjoint_residual_bound b (sum_observable Z X' β o)) := by
  obtain ⟨h_loc_3372, h_loc_8313, hI⟩ := uniform_pair_iff.1 hU
  have hP : siegel_uniformization_1 (exi_114 F F') := uniform_pair_iff.2 ⟨FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_3372, FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_8313,
    hI.mono (FiniteMeasureModels.observable_relation_prime_power_zero_one F Q) (FiniteMeasureModels.observable_relation_prime_power_zero_one F' Q')⟩
  refine ⟨?_, ?_⟩
  · convert FiniteMeasureModels.siegel_uniformization_comp_equiv hP (Equiv.sumArrowEquivProdArrow σ σ (ZMod m)).symm using 1
    funext o β
    cases β <;> rfl
  · rintro (α | α)
    · exact (uniform_decoded_coordinates b ρ h_mem_1416 int_109 α).trans (ht α)
    · exact (uniform_decoded_coordinates b ρ h_loc_20523 hX α).trans (ht' α)

theorem coordinate_decoding_relation (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    {dec : (α : σ) → ZMod m × Θ α → mem_of_coordinate_extension D (q α)} (h_mem_1416 : ∀ α e θ, ρ (exists_uniform_adjoint_residual_bound b (dec α (e, θ))) = e)
    {Z : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q α)} {F : characteristic_locus → σ → ZMod m} {Q : characteristic_locus → (α : σ) → Θ α}
    (int_109 : ∀ α, thi_100 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α) (α : σ) :
    thi_100 (fun o => F o α ≠ ρ (exists_uniform_adjoint_residual_bound b (Z o α))) ≤ (m : ℝ) / q α :=
  uniform_decoded_coordinates b ρ h_mem_1416 int_109 α

theorem injective_coordinate_decoding_relation {K : Type} [Field K] (W : NormalizedMeasureAction K) {Z : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q α)}
    (h_loc_8499 : siegel_uniformization_1 Z) {dec : (α : σ) → ZMod m × Θ α → mem_of_coordinate_extension D (q α)} (hinj : ∀ α, Function.Injective (dec α))
    {F : characteristic_locus → σ → ZMod m} {Q : characteristic_locus → (α : σ) → Θ α} (h_loc_3372 : siegel_uniformization_1 (exi_114 F Q))
    (int_109 : ∀ α, thi_100 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α) (h₁ : ∑ α, (m : ℝ) / q α ≤ 1) :
    dist (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W (exi_114 F Q)) ≤
      2 * int_to_lex_product (∑ α, (m : ℝ) / q α) (Real.log (Fintype.card ((α : σ) → mem_of_coordinate_extension D (q α)))) := by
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
  rw [h_loc_17884]
  have h_loc_10339 : Loc G := h_loc_3372.1.comp fun x : (σ → ZMod m) × ((α : σ) → Θ α) => fun α => dec α (x.1 α, x.2 α)
  have hr : ∀ Y : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q α), (Set.range Y).ncard ≤ Fintype.card ((α : σ) → mem_of_coordinate_extension D (q α)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hs0 : 0 ≤ ∑ α, (m : ℝ) / q α := Finset.sum_nonneg fun _ _ => by positivity
  refine normalized_action_comparison W h_loc_8499.1 h_loc_10339 (hr Z) (hr G) hs0 h₁ ?_
  refine le_trans (event_measure_mono_1 (B := fun o => ∃ α, Z o α ≠ dec α (F o α, Q o α)) fun o ho => ?_)
    ((probability_exists_le_sum _).trans (Finset.sum_le_sum fun α _ => int_109 α))
  by_contra hc
  push Not at hc
  exact ho (funext fun α => hc α)

theorem decoded_residue_pair_bound (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) {dec : (α : σ) → ZMod m × Θ α → mem_of_coordinate_extension D (q α)}
    {exists_weight_space_decomposition : (α : σ) → ZMod m × scale_eq_1 α → mem_of_coordinate_extension D (q' α)} (h_mem_1416 : ∀ α e θ, ρ (exists_uniform_adjoint_residual_bound b (dec α (e, θ))) = e)
    (h_loc_20523 : ∀ α e θ, ρ (exists_uniform_adjoint_residual_bound b (exists_weight_space_decomposition α (e, θ))) = e) {Z : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q α)}
    {X' : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q' α)} (h_loc_11117 : siegel_uniformization_1 (exi_114 Z X')) {F F' : characteristic_locus → σ → ZMod m}
    {Q : characteristic_locus → (α : σ) → Θ α} {Q' : characteristic_locus → (α : σ) → scale_eq_1 α} (hU : siegel_uniformization_1 (exi_114 (exi_114 F Q) (exi_114 F' Q')))
    (int_109 : ∀ α, thi_100 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α)
    (hX : ∀ α, thi_100 (fun o => X' o α ≠ exists_weight_space_decomposition α (F' o α, Q' o α)) ≤ (m : ℝ) / q' α) :
    (siegel_uniformization_1 fun o α => F o α + F' o α) ∧
      ∀ α, thi_100 (fun o => F o α + F' o α ≠ ρ (exists_uniform_adjoint_residual_bound b (translate_coordinates b (Z o α) (exists_uniform_adjoint_residual_bound b (X' o α))))) ≤
        (m : ℝ) / q α + (m : ℝ) / q' α + (Fintype.card D : ℝ) * q' α / q α := by
  obtain ⟨h_loc_3372, h_loc_8313, hI⟩ := uniform_pair_iff.1 hU
  have h_finite_46 : Indep F' F :=
    (hI.mono (FiniteMeasureModels.observable_relation_prime_power_zero_one F Q) (FiniteMeasureModels.observable_relation_prime_power_zero_one F' Q')).symm
  refine ⟨?_, fun α => ?_⟩
  · convert (Indep.finite_polynomial_system_estimate (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_8313) h_finite_46 fun x => Equiv.addLeft x).1 using 1
    funext o
    rfl
  obtain ⟨h_diff, -, h_arg_734⟩ := uniform_pair_iff.1 h_loc_11117
  have h_mem_1674 : siegel_uniformization_1 fun o => Z o α := ((joint_iff_marginals_and_independence (E := fun α o => Z o α)).1 h_diff).1 α
  have h_loc_10636 : Indep (fun o => Z o α) (fun o => exists_uniform_adjoint_residual_bound b (X' o α)) :=
    h_arg_734.mono (fun o o' e => congrFun e α) fun o o' e => by rw [e]
  have hw := modular_shift_error_bound b h_mem_1674 h_loc_10636 (B := q' α) fun o => coordinate_size_lift_le b (X' o α)
  have key : ∀ o, Z o α = dec α (F o α, Q o α) → X' o α = exists_weight_space_decomposition α (F' o α, Q' o α) →
      exists_uniform_adjoint_residual_bound b (translate_coordinates b (Z o α) (exists_uniform_adjoint_residual_bound b (X' o α))) = exists_uniform_adjoint_residual_bound b (Z o α) + exists_uniform_adjoint_residual_bound b (X' o α) →
      F o α + F' o α = ρ (exists_uniform_adjoint_residual_bound b (translate_coordinates b (Z o α) (exists_uniform_adjoint_residual_bound b (X' o α)))) := by
    intro o h1 h2 h3
    rw [h3, map_add, h1, h2, h_mem_1416, h_loc_20523]
  calc thi_100 (fun o => F o α + F' o α ≠ ρ (exists_uniform_adjoint_residual_bound b (translate_coordinates b (Z o α) (exists_uniform_adjoint_residual_bound b (X' o α)))))
      ≤ thi_100 (fun o => (Z o α ≠ dec α (F o α, Q o α) ∨ X' o α ≠ exists_weight_space_decomposition α (F' o α, Q' o α)) ∨
          exists_uniform_adjoint_residual_bound b (translate_coordinates b (Z o α) (exists_uniform_adjoint_residual_bound b (X' o α))) ≠ exists_uniform_adjoint_residual_bound b (Z o α) + exists_uniform_adjoint_residual_bound b (X' o α)) :=
        event_measure_mono_1 fun o ho => by
          by_contra hc
          push Not at hc
          exact ho (key o hc.1.1 hc.1.2 hc.2)
    _ ≤ _ := measure_or_le_add_1 _ _
    _ ≤ _ := add_le_add (measure_or_le_add_1 _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (int_109 α) (hX α)) hw

end padic_operator_condition

theorem entropy_and_log_card_bounds {Z : characteristic_locus → (α : σ) → mem_of_coordinate_extension D (q α)} (int_109 : siegel_uniformization_1 Z) {S : ℝ} (hS : 0 ≤ S)
    (hq : ∀ α, (Fintype.card D : ℝ) * Real.log (q α) ≤ S) (hσ : (Fintype.card σ : ℝ) ≤ S) :
    H Z ≤ S ^ 2 ∧ Real.log (Fintype.card ((α : σ) → mem_of_coordinate_extension D (q α))) ≤ S ^ 2 := by
  have exh_100 : Real.log (Fintype.card ((α : σ) → mem_of_coordinate_extension D (q α))) ≤ S ^ 2 := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun α _ => Nat.cast_ne_zero.2 Fintype.card_ne_zero]
    calc ∑ α, Real.log ((Fintype.card (mem_of_coordinate_extension D (q α)) : ℕ) : ℝ) ≤ ∑ _α : σ, S :=
          Finset.sum_le_sum fun α _ => by
            rw [show Fintype.card (mem_of_coordinate_extension D (q α)) = q α ^ Fintype.card D by
              simp [mem_of_coordinate_extension, Fintype.card_fun, ZMod.card], Nat.cast_pow, Real.log_pow]
            exact hq α
      _ = Fintype.card σ * S := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * S := mul_le_mul_of_nonneg_right hσ hS
      _ = S ^ 2 := (sq S).symm
  exact ⟨int_109.H ▸ exh_100, exh_100⟩

end MatrixSplittingConditions
end com_125.Field
