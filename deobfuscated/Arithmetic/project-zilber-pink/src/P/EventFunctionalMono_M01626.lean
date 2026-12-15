module
public import P.LocalComponentLifting_M51577
public import P.NeZeroSumElim_M25000
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.UniformizationOfEncodingBounds_M64431

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace MatrixSplittingConditions

def sum_residue_family {q q' : σ → ℕ} (Z : characteristic_locus → (α : σ) → ZMod (q α)) (X' : characteristic_locus → (α : σ) → ZMod (q' α)) :
    (β : σ ⊕ σ) → characteristic_locus → ZMod (Sum.elim q q' β)
  | Sum.inl α => fun o => Z o α
  | Sum.inr α => fun o => X' o α

variable {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private theorem observable_relation_of_ker_eq {Γ Δ : Type} {A : characteristic_locus → Γ} {B : characteristic_locus → Δ} (h : Setoid.ker A = Setoid.ker B) :
    observable_relation B A := fun ω ω' e => by
  have e' : (Setoid.ker A) ω ω' := e
  rw [h] at e'
  exact e'

private theorem event_functional_mono {A B : characteristic_locus → Prop} (h : ∀ o, A o → B o) : thi_100 A ≤ thi_100 B :=
  measureReal_mono fun o ho => h o ho

private theorem measure_or_le (A B : characteristic_locus → Prop) : thi_100 (fun o => A o ∨ B o) ≤ thi_100 A + thi_100 B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

private theorem finite_union_le_sum {ι : Type} [Fintype ι] (A : ι → characteristic_locus → Prop) :
    thi_100 (fun o => ∃ i, A i o) ≤ ∑ i, thi_100 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold thi_100
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem eq_val_cast_of_int_decomposition {n m : ℕ} [NeZero m] {z : ZMod n} {f : ZMod m} {k : ℕ}
    (h : ((z.val : ℕ) : ℤ) = ((f.val : ℕ) : ℤ) + (m : ℤ) * (k : ℤ)) : f = ((z.val : ℕ) : ZMod m) := by
  have h' : z.val = f.val + m * k := by exact_mod_cast h
  rw [h']
  push_cast
  simp

private theorem zmod_eq_of_val_decomposition {n m : ℕ} [NeZero n] {z : ZMod n} {f : ZMod m} {k : ℕ}
    (h : ((z.val : ℕ) : ℤ) = ((f.val : ℕ) : ℤ) + (m : ℤ) * (k : ℤ)) : z = ((f.val + m * k : ℕ) : ZMod n) := by
  have h' : z.val = f.val + m * k := by exact_mod_cast h
  rw [← h', ZMod.natCast_zmod_val]

private theorem residue_add_mul_lt {n m : ℕ} [NeZero m] (f : ZMod m) (k : Fin (n / m)) : f.val + m * (k : ℕ) < n := by
  have h1 := ZMod.val_lt f
  have h2 : (k : ℕ) + 1 ≤ n / m := k.isLt
  calc f.val + m * (k : ℕ) < m * ((k : ℕ) + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ m * (n / m) := Nat.mul_le_mul_left _ h2
    _ ≤ n := Nat.mul_div_le n m

private theorem zmod_digits_unique {n m : ℕ} [NeZero m] {f f' : ZMod m} {k k' : Fin (n / m)}
    (h : ((f.val + m * (k : ℕ) : ℕ) : ZMod n) = ((f'.val + m * (k' : ℕ) : ℕ) : ZMod n)) : f = f' ∧ k = k' := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (residue_add_mul_lt f k),
    Nat.mod_eq_of_lt (residue_add_mul_lt f' k')] at h
  have hm : 0 < m := Nat.pos_of_neZero m
  have e1 : f.val = f'.val := by
    have := congrArg (· % m) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt f), Nat.mod_eq_of_lt (ZMod.val_lt f')] using this
  refine ⟨ZMod.val_injective _ e1, Fin.ext ?_⟩
  rw [e1] at h
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)

private def split_two_coordinates_equiv (q q' : σ → ℕ) (m : ℕ) :
    ((β : σ ⊕ σ) → ZMod m × Fin (Sum.elim q q' β / m)) ≃
      ((σ → ZMod m) × ((α : σ) → Fin (q α / m))) × ((σ → ZMod m) × ((α : σ) → Fin (q' α / m))) where
  toFun g := ((fun α => (g (Sum.inl α)).1, fun α => (g (Sum.inl α)).2),
    (fun α => (g (Sum.inr α)).1, fun α => (g (Sum.inr α)).2))
  invFun p
    | Sum.inl α => (p.1.1 α, p.1.2 α)
    | Sum.inr α => (p.2.1 α, p.2.2 α)
  left_inv g := by funext β; cases β <;> rfl
  right_inv p := rfl

theorem exists_reindex_disjoint_dependencies (q q' : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] :
    ∃ (Z : characteristic_locus → (α : σ) → ZMod (q α)) (X' : characteristic_locus → (α : σ) → ZMod (q' α)) (I I' : Finset prime_measure_index),
      Disjoint I I' ∧ siegel_uniformization_1 (exi_114 Z X') ∧ observable_relation Z (fin_110 I) ∧ observable_relation (fin_110 I) Z ∧ observable_relation X' (fin_110 I') ∧ observable_relation (fin_110 I') X' := by
  obtain ⟨Z, I, -, h_loc_8499, h_loc_2587⟩ := finsupp_dual_coordinate_relation ((α : σ) → ZMod (q α)) ∅
  obtain ⟨X', I', hd, h_loc_20584, h_loc_22134⟩ := finsupp_dual_coordinate_relation ((α : σ) → ZMod (q' α)) I
  have h_loc_1966 : Setoid.ker Z = Setoid.ker (fin_110 I) := by rw [ker_finite_coordinate_projection]; exact FiniteMeasureModels.is_iff_ker_eq.1 h_loc_2587
  have kX : Setoid.ker X' = Setoid.ker (fin_110 I') := by rw [ker_finite_coordinate_projection]; exact FiniteMeasureModels.is_iff_ker_eq.1 h_loc_22134
  exact ⟨Z, X', I, I', hd, uniform_pair_iff.2 ⟨h_loc_8499, h_loc_20584, indep_of_disjoint_supports (FiniteMeasureModels.depends_on_of_finite_support h_loc_2587)
    (FiniteMeasureModels.depends_on_of_finite_support h_loc_22134) hd⟩, observable_relation_of_ker_eq h_loc_1966.symm, observable_relation_of_ker_eq h_loc_1966, observable_relation_of_ker_eq kX.symm,
    observable_relation_of_ker_eq kX⟩

theorem siegel_uniformization_trace_residues {Z : characteristic_locus → (α : σ) → ZMod (q α)} {X' : characteristic_locus → (α : σ) → ZMod (q' α)} (h : siegel_uniformization_1 (exi_114 Z X')) :
    siegel_uniformization_1 fun o β => sum_residue_family Z X' β o := by
  convert FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.sumPiEquivProdPi fun β => ZMod (Sum.elim q q' β)).symm using 1
  funext o β
  cases β <;> rfl

theorem siegel_uniformization_unit_shear {Z : characteristic_locus → (α : σ) → ZMod (q α)} {X' : characteristic_locus → (α : σ) → ZMod (q' α)} (h : siegel_uniformization_1 (exi_114 Z X')) :
    siegel_uniformization_1 fun o α => valuation_of_directional_difference (fun o => Z o α) (exists_uniform_adjoint_residual_bound fun o => X' o α) o := by
  obtain ⟨int_109, -, hI⟩ := uniform_pair_iff.1 h
  convert (Indep.finite_polynomial_system_estimate int_109 hI fun x : (α : σ) → ZMod (q' α) =>
    Equiv.addRight fun α => (((x α).val : ℤ) : ZMod (q α))).1 using 1
  funext o α
  rfl

theorem exists_residue_quotient_decomposition {Z : characteristic_locus → (α : σ) → ZMod (q α)} {X' : characteristic_locus → (α : σ) → ZMod (q' α)}
    (hU : siegel_uniformization_1 (exi_114 Z X')) {m : ℕ} [NeZero m] (hm : ∀ α, m ≤ q α) (hm' : ∀ α, m ≤ q' α) :
    ∃ (F F' : characteristic_locus → σ → ZMod m) (Q : characteristic_locus → (α : σ) → Fin (q α / m)) (Q' : characteristic_locus → (α : σ) → Fin (q' α / m)),
      siegel_uniformization_1 (exi_114 (exi_114 F Q) (exi_114 F' Q')) ∧
        (∀ α, thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => Z o α) o ≠ exists_uniform_adjoint_residual_bound (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
          (m : ℝ) / q α) ∧
        ∀ α, thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => X' o α) o ≠ exists_uniform_adjoint_residual_bound (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ≤
          (m : ℝ) / q' α := by
  have blo_104 := siegel_uniformization_trace_residues hU
  obtain ⟨I, hI⟩ := blo_104.1
  have hind : Indep (fun o β => sum_residue_family Z X' β o) (fun _ : characteristic_locus => ()) :=
    indep_of_disjoint_supports (I := I) (I' := ∅) hI (fun _ _ _ => rfl) (Finset.disjoint_empty_right I)
  obtain ⟨E, Q, h_le_784, -, hb⟩ := uniformization_of_indep_local (q := Sum.elim q q') (X := fun β => sum_residue_family Z X' β) blo_104
    (Z := fun _ : characteristic_locus => ()) ⟨∅, fun _ _ _ => rfl⟩ hind (m := m) (fun β => by cases β <;> simp [hm, hm'])
  exact ⟨fun o α => (E (Sum.inl α) o), fun o α => (E (Sum.inr α) o), fun o α => Q (Sum.inl α) o,
    fun o α => Q (Sum.inr α) o, FiniteMeasureModels.siegel_uniformization_comp_equiv h_le_784 (split_two_coordinates_equiv q q' m), fun α => hb (Sum.inl α),
    fun α => hb (Sum.inr α)⟩

theorem uniformization_residue_quotient {Z : characteristic_locus → (α : σ) → ZMod (q α)} {X' : characteristic_locus → (α : σ) → ZMod (q' α)} {m : ℕ} [NeZero m]
    {F F' : characteristic_locus → σ → ZMod m} {Q : characteristic_locus → (α : σ) → Fin (q α / m)} {Q' : characteristic_locus → (α : σ) → Fin (q' α / m)}
    (hU : siegel_uniformization_1 (exi_114 (exi_114 F Q) (exi_114 F' Q')))
    (int_109 : ∀ α, thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => Z o α) o ≠ exists_uniform_adjoint_residual_bound (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α)
    (hX : ∀ α, thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => X' o α) o ≠ exists_uniform_adjoint_residual_bound (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q' α)
    {t : ℝ} (ht : ∀ α, (m : ℝ) / q α ≤ t) (ht' : ∀ α, (m : ℝ) / q' α ≤ t) :
    prime_power_residue_condition_1 t (fun β => Sum.elim (fun α o => F o α) (fun α o => F' o α) β) (fun β => exists_uniform_adjoint_residual_bound (sum_residue_family Z X' β)) := by
  obtain ⟨h_loc_3372, h_loc_8313, hI⟩ := uniform_pair_iff.1 hU
  have hP : siegel_uniformization_1 (exi_114 F F') := uniform_pair_iff.2 ⟨FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_3372, FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_8313,
    hI.mono (FiniteMeasureModels.observable_relation_prime_power_zero_one F Q) (FiniteMeasureModels.observable_relation_prime_power_zero_one F' Q')⟩
  refine ⟨?_, ?_⟩
  · convert FiniteMeasureModels.siegel_uniformization_comp_equiv hP (Equiv.sumArrowEquivProdArrow σ σ (ZMod m)).symm using 1
    funext o β
    cases β <;> rfl
  · rintro (α | α)
    · refine (event_functional_mono ?_).trans ((int_109 α).trans (ht α))
      intro o ho he
      apply ho
      show F o α = ((((Z o α).val : ℕ) : ℤ) : ZMod m)
      rw [Int.cast_natCast]
      exact eq_val_cast_of_int_decomposition he
    · refine (event_functional_mono ?_).trans ((hX α).trans (ht' α))
      intro o ho he
      apply ho
      show F' o α = ((((X' o α).val : ℕ) : ℤ) : ZMod m)
      rw [Int.cast_natCast]
      exact eq_val_cast_of_int_decomposition he

theorem residual_ne_add_modulus {Z : characteristic_locus → (α : σ) → ZMod (q α)} {m : ℕ} [NeZero m] {F : characteristic_locus → σ → ZMod m}
    {Q : characteristic_locus → (α : σ) → Fin (q α / m)}
    (int_109 : ∀ α, thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => Z o α) o ≠ exists_uniform_adjoint_residual_bound (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α) (α : σ) :
    thi_100 (fun o => F o α ≠ (fun (β : σ) (z : (α : σ) → ZMod (q α)) => (((z β).val : ℕ) : ZMod m)) α (Z o)) ≤
      (m : ℝ) / q α := by
  refine (event_functional_mono ?_).trans (int_109 α)
  intro o ho he
  exact ho (eq_val_cast_of_int_decomposition he)

theorem siegel_uniformization_estimate {K : Type} [Field K] (W : NormalizedMeasureAction K) {Z : characteristic_locus → (α : σ) → ZMod (q α)} (h_loc_8499 : siegel_uniformization_1 Z)
    {m : ℕ} [NeZero m] {F : characteristic_locus → σ → ZMod m} {Q : characteristic_locus → (α : σ) → Fin (q α / m)} (h_loc_3372 : siegel_uniformization_1 (exi_114 F Q))
    (int_109 : ∀ α, thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => Z o α) o ≠ exists_uniform_adjoint_residual_bound (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α) (h₁ : ∑ α, (m : ℝ) / q α ≤ 1) :
    dist (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W (exi_114 F Q)) ≤
      2 * int_to_lex_product (∑ α, (m : ℝ) / q α) (Real.log (Fintype.card ((α : σ) → ZMod (q α)))) := by
  set G : characteristic_locus → (α : σ) → ZMod (q α) := fun o α => (((F o α).val + m * (Q o α : ℕ) : ℕ) : ZMod (q α)) with hG
  have exists_det_difference_representation : Setoid.ker (exi_114 F Q) = Setoid.ker G := by
    ext a b
    show (F a, Q a) = (F b, Q b) ↔ G a = G b
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      simp only [G, e.1, e.2]
    · intro e
      have e' := fun α => zmod_digits_unique (congrFun e α)
      rw [Prod.mk.injEq]
      exact ⟨funext fun α => (e' α).1, funext fun α => (e' α).2⟩
  have h_loc_17884 : witt_lift_matrix_condition W (exi_114 F Q) = witt_lift_matrix_condition W G := by unfold witt_lift_matrix_condition; rw [exists_det_difference_representation]
  rw [h_loc_17884]
  have h_loc_10339 : Loc G := h_loc_3372.1.comp fun x : (σ → ZMod m) × ((α : σ) → Fin (q α / m)) =>
    fun α => (((x.1 α).val + m * (x.2 α : ℕ) : ℕ) : ZMod (q α))
  have hr : ∀ Y : characteristic_locus → (α : σ) → ZMod (q α), (Set.range Y).ncard ≤ Fintype.card ((α : σ) → ZMod (q α)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hs0 : 0 ≤ ∑ α, (m : ℝ) / q α := Finset.sum_nonneg fun _ _ => by positivity
  refine normalized_action_comparison W h_loc_8499.1 h_loc_10339 (hr Z) (hr G) hs0 h₁ ?_
  refine le_trans (event_functional_mono (B := fun o => ∃ α, exists_uniform_adjoint_residual_bound (fun o => Z o α) o ≠
    exists_uniform_adjoint_residual_bound (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) fun o ho => ?_)
    ((finite_union_le_sum _).trans (Finset.sum_le_sum fun α _ => int_109 α))
  by_contra hc
  push Not at hc
  exact ho (funext fun α => zmod_eq_of_val_decomposition (hc α))

theorem residue_digits_injective_1 {Z : characteristic_locus → (α : σ) → ZMod (q α)} {X' : characteristic_locus → (α : σ) → ZMod (q' α)} (h_loc_11117 : siegel_uniformization_1 (exi_114 Z X'))
    {m : ℕ} [NeZero m] {F F' : characteristic_locus → σ → ZMod m} {Q : characteristic_locus → (α : σ) → Fin (q α / m)}
    {Q' : characteristic_locus → (α : σ) → Fin (q' α / m)} (hU : siegel_uniformization_1 (exi_114 (exi_114 F Q) (exi_114 F' Q')))
    (int_109 : ∀ α, thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => Z o α) o ≠ exists_uniform_adjoint_residual_bound (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α)
    (hX : ∀ α, thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => X' o α) o ≠ exists_uniform_adjoint_residual_bound (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q' α) :
    (siegel_uniformization_1 fun o α => F o α + F' o α) ∧
      ∀ α, thi_100 (fun o => F o α + F' o α ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (fun o => Z o α) (exists_uniform_adjoint_residual_bound fun o => X' o α))) o) ≤
        (m : ℝ) / q α + (m : ℝ) / q' α + (q' α : ℝ) / q α := by
  obtain ⟨h_loc_3372, h_loc_8313, hI⟩ := uniform_pair_iff.1 hU
  have h_finite_46 : Indep F' F :=
    (hI.mono (FiniteMeasureModels.observable_relation_prime_power_zero_one F Q) (FiniteMeasureModels.observable_relation_prime_power_zero_one F' Q')).symm
  refine ⟨?_, fun α => ?_⟩
  · convert (Indep.finite_polynomial_system_estimate (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_8313) h_finite_46 fun x => Equiv.addLeft x).1 using 1
    funext o
    rfl
  obtain ⟨h_diff, -, h_arg_734⟩ := uniform_pair_iff.1 h_loc_11117
  have h_mem_1674 : siegel_uniformization_1 fun o => Z o α := ((joint_iff_marginals_and_independence (E := fun α o => Z o α)).1 h_diff).1 α
  have h_loc_10636 : Indep (fun o => Z o α) (exists_uniform_adjoint_residual_bound fun o => X' o α) :=
    h_arg_734.mono (fun o o' e => congrFun e α) fun o o' e => by
      show (((X' o α).val : ℕ) : ℤ) = (((X' o' α).val : ℕ) : ℤ)
      rw [e]
  have hw := measure_lift_add_error_le h_mem_1674 h_loc_10636 (m := (q' α : ℝ)) fun o => by
    show |(((((X' o α).val : ℕ) : ℤ) : ℝ))| ≤ (q' α : ℝ)
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt (X' o α)).le
  have key : ∀ o, exists_uniform_adjoint_residual_bound (fun o => Z o α) o = exists_uniform_adjoint_residual_bound (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ) →
      exists_uniform_adjoint_residual_bound (fun o => X' o α) o = exists_uniform_adjoint_residual_bound (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ) →
      exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (fun o => Z o α) (exists_uniform_adjoint_residual_bound fun o => X' o α)) o = exists_uniform_adjoint_residual_bound (fun o => Z o α) o + exists_uniform_adjoint_residual_bound (fun o => X' o α) o →
      F o α + F' o α = derivation_residue_set m (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (fun o => Z o α) (exists_uniform_adjoint_residual_bound fun o => X' o α))) o := by
    intro o h1 h2 h3
    simp only [derivation_residue_set]
    rw [h3, h1, h2]
    simp only [exists_uniform_adjoint_residual_bound]
    push_cast
    simp
  calc thi_100 (fun o => F o α + F' o α ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (fun o => Z o α) (exists_uniform_adjoint_residual_bound fun o => X' o α))) o)
      ≤ thi_100 (fun o => (exists_uniform_adjoint_residual_bound (fun o => Z o α) o ≠ exists_uniform_adjoint_residual_bound (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ) ∨
          exists_uniform_adjoint_residual_bound (fun o => X' o α) o ≠ exists_uniform_adjoint_residual_bound (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ∨
          exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (fun o => Z o α) (exists_uniform_adjoint_residual_bound fun o => X' o α)) o ≠ exists_uniform_adjoint_residual_bound (fun o => Z o α) o + exists_uniform_adjoint_residual_bound (fun o => X' o α) o) :=
        event_functional_mono fun o ho => by
          by_contra hc
          push Not at hc
          exact ho (key o hc.1.1 hc.1.2 hc.2)
    _ ≤ _ := measure_or_le _ _
    _ ≤ _ := add_le_add (measure_or_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (int_109 α) (hX α)) hw

theorem disagreement_triangle_le {Γ : Type} (A B C : characteristic_locus → Γ) :
    thi_100 (fun o => A o ≠ C o) ≤ thi_100 (fun o => A o ≠ B o) + thi_100 (fun o => C o ≠ B o) := by
  refine le_trans (event_functional_mono (B := fun o => A o ≠ B o ∨ C o ≠ B o) fun o ho => ?_) (measure_or_le _ _)
  by_contra hc
  push Not at hc
  exact ho (hc.1.trans hc.2.symm)

theorem entropy_and_log_card_le_sq {Z : characteristic_locus → (α : σ) → ZMod (q α)} (int_109 : siegel_uniformization_1 Z) {S : ℝ} (hS : 0 ≤ S)
    (hq : ∀ α, Real.log (q α) ≤ S) (hσ : (Fintype.card σ : ℝ) ≤ S) :
    H Z ≤ S ^ 2 ∧ Real.log (Fintype.card ((α : σ) → ZMod (q α))) ≤ S ^ 2 := by
  have exh_100 : Real.log (Fintype.card ((α : σ) → ZMod (q α))) ≤ S ^ 2 := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun α _ => by simp [ZMod.card, NeZero.ne]]
    calc ∑ α, Real.log ((Fintype.card (ZMod (q α)) : ℕ) : ℝ) ≤ ∑ _α : σ, S :=
          Finset.sum_le_sum fun α _ => by rw [ZMod.card]; exact hq α
      _ = Fintype.card σ * S := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * S := mul_le_mul_of_nonneg_right hσ hS
      _ = S ^ 2 := (sq S).symm
  exact ⟨int_109.H ▸ exh_100, exh_100⟩

end MatrixSplittingConditions
end com_125
