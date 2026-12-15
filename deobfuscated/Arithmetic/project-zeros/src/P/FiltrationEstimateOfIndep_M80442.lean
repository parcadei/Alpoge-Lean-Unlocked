module

public import P.CoordinateExtensionVectorEstimate_M66060
public import P.PrimeModulusTraceEstimate_M10266
public import P.AnnihilatorRelationIdentity_M92601
public import P.ExistsIntegralReindexing_M68406
public import P.EntropyLeLogCardOfLoc_M03106

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.MatrixMeasure_9.FieldMeasureNormalization

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem power_series_lift_bijective {R : Type*} [CommRing R] [Finite R] (r : ℕ) (s : R) :
    Function.Bijective (PrimeMeasureTheory.exists_unique_power_series_lift (r := r) s) := by
  have hu : IsUnit (PrimeMeasureTheory.scalar_step_matrix r s) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
    · simp [PrimeMeasureTheory.scalar_step_matrix]
    · intro i l hli
      simp [PrimeMeasureTheory.scalar_step_matrix, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]
  have hs : Function.Surjective (PrimeMeasureTheory.scalar_step_matrix r s).mulVec := Matrix.mulVec_surjective_iff_isUnit.2 hu
  exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩

theorem annihilator_singleton_eq {K : Type} [Field K] (W : NormalizedMeasureAction K) (B : Fin (0 + 1) → FilteredNilpotentGenerators) (ϱ : ℝ≥0)
    (y : W.M.F) : ExtendedRiemannHypothesis_1.DiscreteScaleBounds.filtered_field_element W B ϱ y = ExtendedRiemannHypothesis_1.DiscreteScaleBounds.exists_annihilator_mod_principal W (B 0) ϱ y := by
  first | rfl | simp [ExtendedRiemannHypothesis_1.DiscreteScaleBounds.filtered_field_element, List.finRange_succ] | simp [ExtendedRiemannHypothesis_1.DiscreteScaleBounds.filtered_field_element]

def filtration_estimate_of_indep (κ : Type) (r : ℕ) (D γ : Type) : (κ × Fin (r + 1) → D → γ) ≃ (Fin 1 × κ → Fin (r + 1) × D → γ) where
  toFun f x euler_derivation_extension := f (x.2, euler_derivation_extension.1) euler_derivation_extension.2
  invFun g ν j := g (0, ν.1) (ν.2, j)
  left_inv f := rfl
  right_inv g := by
    funext x euler_derivation_extension
    rcases x with ⟨a, k⟩
    rw [Fin.fin_one_eq_zero a]

theorem modulus_extension_card_bound {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] [NeZero m] (h_ne_zero_406 : q₃ = q₂ * m)
    (hcard : (Fintype.card (κ × Fin (r + 1) × w.D) : ℝ) ≤ S) (h_loc_15676 : ContainsSpecialLinear_1 ω S n q₂)
    (h_arg_3372 : EncodingSizeBounds ω S n fun _ : κ × Fin (r + 1) × w.D => q₃) (v : ℤ)
    (Z : κ × Fin (r + 1) → characteristic_locus → mem_of_coordinate_extension w.D q₂) (U : κ × Fin (r + 1) → characteristic_locus → mem_of_coordinate_extension w.D m)
    (hZU : siegel_uniformization_1 (exi_114 (fun o ν => Z ν o) fun o ν => U ν o)) (matrix_reindex_condition : FilteredNilpotentGenerators) (h_le_3745 : matrix_reindex_condition.Is fun o ν => U ν o)
    (hoff : matrix_reindex_condition.filtered_generator_condition fun o ν => Z ν o) {P : Nat.Primes} (hP : P ∈ ω.S)
    (F₀ : κ × Fin (r + 1) → characteristic_locus → w.D → ZMod ((P : ℕ) ^ n))
    (Q : κ × Fin (r + 1) → characteristic_locus → w.D → Fin (q₂ / (P : ℕ) ^ n))
    (h_loc_3372 : siegel_uniformization_1 (exi_114 (exi_114 (fun o x => F₀ x o) fun o x => Q x o) fun o ν => U ν o))
    (hX : ∀ x j, thi_100 (fun o => (((Z x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q₂)
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ ν : κ × Fin (r + 1) × w.D, com_125.nonnegative_function_family_bound n (A ν.1 ν.2.1)) (ϱ : ℝ≥0)
    (h_le_309 : (ϱ : ℝ) ≤ S) (h_loc_1054 : ∀ (ν : κ × Fin (r + 1) × w.D) μ, A ν.1 ν.2.1 0 μ ≤ ϱ)
    (ψ : κ × Fin (r + 1) × w.D → (κ × Fin (r + 1) → mem_of_coordinate_extension w.D m) → ZMod ((P : ℕ) ^ n)) :
    dist (exists_annihilator_mod_principal (w.A.res P) matrix_reindex_condition ϱ (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1)
        (fun (ν : κ × Fin (r + 1) × w.D) o =>
          PrimeMeasureTheory.exists_unique_power_series_lift (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o)))
      (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
          PrimeMeasureTheory.exists_unique_power_series_lift (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1)) ≤
      6 * S ^ (-13 : ℝ) := by
  classical
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have h7 : 7 ≤ (P : ℕ) := ω.seven_le_mem P hP
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.pos.ne'⟩
  haveI := (w.core P).dense
  let eigenspace_inf_finrank_bound : (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    Equiv.ofBijective _ (power_series_lift_bijective r (v : ZMod ((P : ℕ) ^ n)))
  let ArithmeticProjectorData : (Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f euler_derivation_extension => eigenspace_inf_finrank_bound (fun l => f (l, euler_derivation_extension.2)) euler_derivation_extension.1
      invFun := fun f euler_derivation_extension => eigenspace_inf_finrank_bound.symm (fun l => f (l, euler_derivation_extension.2)) euler_derivation_extension.1
      left_inv := fun f => by funext euler_derivation_extension; simp
      right_inv := fun f => by funext euler_derivation_extension; simp }
  let extend_local_section_2 : (κ × Fin (r + 1) → w.D → ZMod ((P : ℕ) ^ n)) ≃ (κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f ν => eigenspace_inf_finrank_bound (fun l => f (ν.1, l) ν.2.2) ν.2.1
      invFun := fun g ν j => eigenspace_inf_finrank_bound.symm (fun i => g (ν.1, i, j)) ν.2
      left_inv := fun f => by funext ν j; simp
      right_inv := fun g => by funext ν; simp }
  let Ψ : (κ × Fin (r + 1) → mem_of_coordinate_extension w.D m) → κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n) := fun t ν => ψ ν t
  let e : (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) ≃ κ × Fin (r + 1) × w.D :=
    { toFun := fun i => (i.1.2, i.2.1, i.2.2)
      invFun := fun ν => ((0, ν.1), (ν.2.1, ν.2.2))
      left_inv := by
        rintro ⟨⟨a, k⟩, l, j⟩
        rw [Fin.fin_one_eq_zero a]
      right_inv := fun _ => rfl }
  let X : Fin (0 + 1) × κ → characteristic_locus → Fin (r + 1) × w.D → ZMod q₂ := fun x o euler_derivation_extension => Z (x.2, euler_derivation_extension.1) o euler_derivation_extension.2
  let T : characteristic_locus → (κ × Fin (r + 1) → mem_of_coordinate_extension w.D m) := fun o ν => U ν o
  let h_loc_18438 : Fin (0 + 1) × κ → characteristic_locus → Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n) :=
    fun x o euler_derivation_extension => F₀ (x.2, euler_derivation_extension.1) o euler_derivation_extension.2
  let Q' : Fin (0 + 1) × κ → characteristic_locus → Fin (r + 1) × w.D → Fin (q₂ / (P : ℕ) ^ n) :=
    fun x o euler_derivation_extension => Q (x.2, euler_derivation_extension.1) o euler_derivation_extension.2
  let A' : (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → ℕ → ℝ → ℝ≥0 := fun i => A i.1.2 i.2.1
  let φ' : (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → (κ × Fin (r + 1) → mem_of_coordinate_extension w.D m) →
      ((Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → ZMod ((P : ℕ) ^ n)) →
      (Fin (0 + 1) × κ → Fin (r + 1) × w.D → Fin (q₂ / (P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n) :=
    fun i t _ _ => ψ (e i) t
  have h_ne_zero_522 : Loc T := hZU.1.comp Prod.snd
  have hU' : siegel_uniformization_1 (exi_114 (fun o x => X x o) T) := by
    have h := FiniteMeasureModels.siegel_uniformization_comp_equiv hZU ((filtration_estimate_of_indep κ r w.D (ZMod q₂)).prodCongr (Equiv.refl _))
    convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
  have h_loc_8313 : siegel_uniformization_1 (exi_114 (exi_114 (fun o x => h_loc_18438 x o) fun o x => Q' x o) T) := by
    have h := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_3372
      (((filtration_estimate_of_indep κ r w.D _).prodCongr (filtration_estimate_of_indep κ r w.D _)).prodCongr (Equiv.refl _))
    convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
  have h_loc_11165 : (Fintype.card ((Fin (0 + 1) × κ) × (Fin (r + 1) × w.D)) : ℝ) ≤ S := by
    rw [Fintype.card_congr e]
    exact hcard
  have h_le_7456 : H (exi_114 (fun o x => X x o) T) ≤ S ^ 2 := by
    refine (com_125.entropy_le_log_card_of_loc hU'.1).trans ?_
    have hle_103 : Fintype.card ((Fin (0 + 1) × κ → Fin (r + 1) × w.D → ZMod q₂) × (κ × Fin (r + 1) → mem_of_coordinate_extension w.D m)) =
        q₃ ^ Fintype.card (κ × Fin (r + 1) × w.D) := by
      rw [h_ne_zero_406]
      simp only [mem_of_coordinate_extension, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      ring
    rw [hle_103, Nat.cast_pow, Real.log_pow]
    have hlo_200 : 0 ≤ Real.log (q₃ : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    by_cases eva_108 : Nonempty (κ × Fin (r + 1) × w.D)
    · have hl : Real.log (q₃ : ℝ) ≤ S := (h_arg_3372 eva_108.some).1
      calc (Fintype.card (κ × Fin (r + 1) × w.D) : ℝ) * Real.log q₃ ≤ S * S :=
            mul_le_mul hcard hl hlo_200 (by linarith)
        _ = S ^ 2 := by ring
    · rw [Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 eva_108)]
      simp only [Nat.cast_zero, zero_mul]
      positivity
  have hB' : ∀ l : Fin (0 + 1), matrix_reindex_condition.Is (exi_114 T fun o (x : {x : Fin (0 + 1) × κ // x.1 < l}) => X x o) := by
    intro l
    unfold FilteredNilpotentGenerators.Is at h_le_3745 ⊢
    rw [← h_le_3745]
    refine Setoid.ext fun a b => ?_
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      exact congrArg Prod.fst h
    · intro h
      refine Prod.ext h (funext fun x => absurd x.2 ?_)
      have h1 : x.1.1 = l := Fin.ext (by have := x.1.1.isLt; have := l.isLt; omega)
      rw [h1]
      exact lt_irrefl _
  have h_loc_8203 : ∀ l : Fin (0 + 1), matrix_reindex_condition.filtered_generator_condition fun o (x : {x : Fin (0 + 1) × κ // l ≤ x.1}) => X x o := by
    intro l
    refine ⟨hoff.1.comp (fun z (x : {x : Fin (0 + 1) × κ // l ≤ x.1}) (euler_derivation_extension : Fin (r + 1) × w.D) =>
      z (x.1.2, euler_derivation_extension.1) euler_derivation_extension.2), fun a b hab => ?_⟩
    have h := hoff.2 hab
    rw [Setoid.ker_def] at h ⊢
    exact congrArg (fun z (x : {x : Fin (0 + 1) × κ // l ≤ x.1}) (euler_derivation_extension : Fin (r + 1) × w.D) =>
      z (x.1.2, euler_derivation_extension.1) euler_derivation_extension.2) h
  have h_loc_9143 := prime_modulus_trace_estimate (w.exists_derivation_over_algebraic_extension.sys P h7) hS (h_loc_15676 P hP) h_loc_11165 X hU' h_le_7456 (fun _ => matrix_reindex_condition) hB' h_loc_8203
    h_loc_18438 Q' h_loc_8313 (fun x j => hX (x.2, j.1) j.2) ArithmeticProjectorData A' (fun i => hA (e i)) ϱ h_le_309 (fun i μ _ => h_loc_1054 (e i) μ)
    (fun _ => 1) φ' (fun _ _ _ _ _ _ _ _ => rfl)
  rw [annihilator_singleton_eq] at h_loc_9143
  simp only [Units.val_one, one_mul] at h_loc_9143
  have h_loc_6740 : ∀ E : characteristic_locus → (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → ZMod ((P : ℕ) ^ n),
      w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n A' (fun i o => E o i) = (w.exists_derivation_over_algebraic_extension.core P).exi_102 (com_125.Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P h7) n A' E) := by
    intro E
    simp only [com_125.FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt, com_125.Cone.homogeneous_mem_span_of_degree_gt, com_125.map_finset_sum_2]
    congr 1
    funext i
    simp only [com_125.FlatUltrafilterModel.con_100, dif_pos h7]
  have h_loc_8779 : siegel_uniformization_1 fun o (ν : κ × Fin (r + 1) × w.D) =>
      PrimeMeasureTheory.exists_unique_power_series_lift (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_3372.exists_level_three_translate.exists_level_three_translate extend_local_section_2
  have h_loc_9188 : siegel_uniformization_1 fun o (ν : κ × Fin (r + 1) × w.D) =>
      PrimeMeasureTheory.exists_unique_power_series_lift (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o := by
    let Φ : ((κ × Fin (r + 1) → w.D → ZMod ((P : ℕ) ^ n)) × (κ × Fin (r + 1) → w.D → Fin (q₂ / (P : ℕ) ^ n))) ×
        (κ × Fin (r + 1) → mem_of_coordinate_extension w.D m) ≃
        ((κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) × (κ × Fin (r + 1) → w.D → Fin (q₂ / (P : ℕ) ^ n))) ×
        (κ × Fin (r + 1) → mem_of_coordinate_extension w.D m) :=
      { toFun := fun z => ((extend_local_section_2 z.1.1 + Ψ z.2, z.1.2), z.2)
        invFun := fun z => ((extend_local_section_2.symm (z.1.1 - Ψ z.2), z.1.2), z.2)
        left_inv := fun z => by simp
        right_inv := fun z => by simp }
    have h := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_3372 Φ
    have h2 : siegel_uniformization_1 (exi_114 (exi_114 (fun o (ν : κ × Fin (r + 1) × w.D) =>
        PrimeMeasureTheory.exists_unique_power_series_lift (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o)
        fun o x => Q x o) T) := by
      convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
    exact h2.exists_level_three_translate.exists_level_three_translate
  have L1 : w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
        PrimeMeasureTheory.exists_unique_power_series_lift (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o) =
      (w.exists_derivation_over_algebraic_extension.core P).exi_102 (com_125.Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P h7) n A' fun o i =>
        ArithmeticProjectorData (h_loc_18438 i.1 o) i.2 + φ' i (T o) (fun j => ArithmeticProjectorData (h_loc_18438 j.1 o) j.2) fun x => Q' x o) := by
    rw [← com_125.FlatUltrafilterModel.prime_weights_reindex w.exists_derivation_over_algebraic_extension P n e hA h_loc_9188]
    exact h_loc_6740 (fun o i =>
        ArithmeticProjectorData (h_loc_18438 i.1 o) i.2 + φ' i (T o) (fun j => ArithmeticProjectorData (h_loc_18438 j.1 o) j.2) fun x => Q' x o)
  have L2 : w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
        PrimeMeasureTheory.exists_unique_power_series_lift (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1) =
      (w.exists_derivation_over_algebraic_extension.core P).exi_102 (com_125.Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P h7) n A' fun o i => ArithmeticProjectorData (h_loc_18438 i.1 o) i.2) := by
    rw [← com_125.FlatUltrafilterModel.prime_weights_reindex w.exists_derivation_over_algebraic_extension P n e hA h_loc_8779]
    exact h_loc_6740 (fun o i => ArithmeticProjectorData (h_loc_18438 i.1 o) i.2)
  rw [L1, L2]
  show dist (exists_annihilator_mod_principal (w.exists_derivation_over_algebraic_extension.A.res P) matrix_reindex_condition ϱ _) _ ≤ _
  rw [← CoreScaleBounds.annihilator_relation_identity (w.exists_derivation_over_algebraic_extension.core P) h_le_3745 h_ne_zero_522 ϱ, (w.exists_derivation_over_algebraic_extension.core P).coordinate_map_isometry.dist_eq]
  exact h_loc_9143.trans_eq (by norm_num)

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.MatrixMeasure_9.FieldMeasureNormalization
