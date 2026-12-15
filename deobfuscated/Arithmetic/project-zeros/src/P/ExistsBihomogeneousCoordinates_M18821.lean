module

public import P.ResidueCellEstimate_M85243
public import P.EventFunctionalMono_M01722
public import P.ExistsUniformAdjointResidualBound_M84161
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ExistsColumnChoiceForDetProduct_M70893

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.ResidueMeasure_17

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {q q' bounded_range_condition M : ℕ} [NeZero q] [NeZero q'] [NeZero bounded_range_condition] [NeZero M]

def adjust_residue_coordinates (X₁ : characteristic_locus → ZMod q) (E : characteristic_locus → ZMod bounded_range_condition) (X' : characteristic_locus → ZMod q') : characteristic_locus → ZMod q :=
  fun o => X₁ o + ((E o).val : ZMod q) + ((bounded_range_condition * (X' o).val : ℕ) : ZMod q)

def lifted_residue_coordinate (r : characteristic_locus → ZMod bounded_range_condition) (B'' : characteristic_locus → ZMod M) (X₁ : characteristic_locus → ZMod q) (E : characteristic_locus → ZMod bounded_range_condition) : characteristic_locus → ZMod (bounded_range_condition * M) :=
  fun o => (((r o).val + bounded_range_condition * (B'' o).val : ℕ) : ZMod (bounded_range_condition * M)) - ((X₁ o).val : ZMod (bounded_range_condition * M)) -
    ((E o).val : ZMod (bounded_range_condition * M))

def residue_observable (r : characteristic_locus → ZMod bounded_range_condition) (B'' : characteristic_locus → ZMod M) (X' : characteristic_locus → ZMod q') : characteristic_locus → ZMod (bounded_range_condition * M) :=
  fun o => (((r o).val + bounded_range_condition * (valuation_of_directional_difference B'' (exists_uniform_adjoint_residual_bound X') o).val : ℕ) : ZMod (bounded_range_condition * M))

theorem mixed_radix_lt {a b : ℕ} (ha : a < bounded_range_condition) (hb : b < M) : a + bounded_range_condition * b < bounded_range_condition * M := by
  have hb' : b + 1 ≤ M := hb
  have h1 : bounded_range_condition * (b + 1) ≤ bounded_range_condition * M := Nat.mul_le_mul (le_refl bounded_range_condition) hb'
  rw [mul_add_one] at h1
  omega

def filtered_sign_index (t : ZMod bounded_range_condition × ZMod M) : ZMod (bounded_range_condition * M) := ((t.1.val + bounded_range_condition * t.2.val : ℕ) : ZMod (bounded_range_condition * M))

theorem filtered_sign_index_val (t : ZMod bounded_range_condition × ZMod M) : (filtered_sign_index t).val = t.1.val + bounded_range_condition * t.2.val := by
  unfold filtered_sign_index
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (mixed_radix_lt (ZMod.val_lt _) (ZMod.val_lt _))

theorem injective_filtered_sign_index : Function.Injective (filtered_sign_index (bounded_range_condition := bounded_range_condition) (M := M)) := by
  intro s t h
  have h' := congrArg ZMod.val h
  rw [filtered_sign_index_val, filtered_sign_index_val] at h'
  have hm : (s.1.val + bounded_range_condition * s.2.val) % bounded_range_condition = (t.1.val + bounded_range_condition * t.2.val) % bounded_range_condition := by rw [h']
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _),
    Nat.mod_eq_of_lt (ZMod.val_lt _)] at hm
  rw [hm] at h'
  have h2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne bounded_range_condition)) (Nat.add_left_cancel h')
  exact Prod.ext (ZMod.val_injective _ hm) (ZMod.val_injective _ h2)

def zmod_product_equiv : ZMod bounded_range_condition × ZMod M ≃ ZMod (bounded_range_condition * M) :=
  Equiv.ofBijective filtered_sign_index ((Fintype.bijective_iff_injective_and_card _).2
    ⟨injective_filtered_sign_index, by simp [ZMod.card]⟩)

theorem finsupp_dual_coordinate_relation (X₁ : characteristic_locus → ZMod q) (E : characteristic_locus → ZMod bounded_range_condition) (X' : characteristic_locus → ZMod q')
    (hU : siegel_uniformization_1 (fun o => (X₁ o, E o, X' o))) :
    ∃ (r : characteristic_locus → ZMod bounded_range_condition) (B'' : characteristic_locus → ZMod M), siegel_uniformization_1 (fun o => (r o, B'' o, X' o, X₁ o, E o)) := by
  obtain ⟨R, hR, hi⟩ := exists_independent_subset_rank_bound (ZMod bounded_range_condition × ZMod M) hU.1
  have h2 : siegel_uniformization_1 (exi_114 R (fun o => (X₁ o, E o, X' o))) := uniform_pair_iff.2 ⟨hR, hU, hi⟩
  let e : (ZMod bounded_range_condition × ZMod M) × (ZMod q × ZMod bounded_range_condition × ZMod q') ≃
      ZMod bounded_range_condition × ZMod M × ZMod q' × ZMod q × ZMod bounded_range_condition :=
    { toFun := fun t => (t.1.1, t.1.2, t.2.2.2, t.2.1, t.2.2.1)
      invFun := fun s => ((s.1, s.2.1), (s.2.2.2.1, s.2.2.2.2, s.2.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨fun o => (R o).1, fun o => (R o).2, FiniteMeasureModels.siegel_uniformization_comp_equiv h2 e⟩

variable {r : characteristic_locus → ZMod bounded_range_condition} {B'' : characteristic_locus → ZMod M} {X₁ : characteristic_locus → ZMod q} {E : characteristic_locus → ZMod bounded_range_condition} {X' : characteristic_locus → ZMod q'}

theorem indep_residue_pair (hU : siegel_uniformization_1 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    siegel_uniformization_1 (exi_114 r B'') ∧ Indep (exi_114 r B'') (exi_114 X' (exi_114 X₁ E)) := by
  let e1 : ZMod bounded_range_condition × ZMod M × ZMod q' × ZMod q × ZMod bounded_range_condition ≃
      (ZMod bounded_range_condition × ZMod M) × (ZMod q' × (ZMod q × ZMod bounded_range_condition)) :=
    { toFun := fun t => ((t.1, t.2.1), (t.2.2.1, (t.2.2.2.1, t.2.2.2.2)))
      invFun := fun s => (s.1.1, s.1.2, s.2.1, s.2.2.1, s.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : siegel_uniformization_1 (exi_114 (exi_114 r B'') (exi_114 X' (exi_114 X₁ E))) := FiniteMeasureModels.siegel_uniformization_comp_equiv hU e1
  have hs := uniform_pair_iff.1 h
  exact ⟨hs.1, hs.2.2⟩

theorem indep_uniform_transform (hU : siegel_uniformization_1 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    siegel_uniformization_1 (exi_114 r (valuation_of_directional_difference B'' (exists_uniform_adjoint_residual_bound X'))) ∧ Indep (exi_114 r (valuation_of_directional_difference B'' (exists_uniform_adjoint_residual_bound X'))) (exi_114 X' (exi_114 X₁ E)) := by
  obtain ⟨hu, hi⟩ := indep_residue_pair hU
  exact Indep.finite_polynomial_system_estimate hu hi
    (fun z => (Equiv.refl (ZMod bounded_range_condition)).prodCongr (Equiv.addRight (((z.1.val : ℤ) : ZMod M))))

theorem uniform_indep_residue_transform (hU : siegel_uniformization_1 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    siegel_uniformization_1 (residue_observable r B'' X') ∧ Indep (residue_observable r B'' X') (exi_114 X' (exi_114 X₁ E)) := by
  obtain ⟨hu, hi⟩ := indep_uniform_transform hU
  have hf : observable_relation (residue_observable r B'' X') (exi_114 r (valuation_of_directional_difference B'' (exists_uniform_adjoint_residual_bound X'))) := by
    intro ω ω' h
    exact congrArg filtered_sign_index h
  exact ⟨FiniteMeasureModels.siegel_uniformization_comp_equiv hu zmod_product_equiv, hi.mono hf (FiniteMeasureModels.random_variable_relation_refl _)⟩

theorem uniformization_trace_pair (hU : siegel_uniformization_1 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    siegel_uniformization_1 (lifted_residue_coordinate r B'' X₁ E) ∧ Indep (lifted_residue_coordinate r B'' X₁ E) (exi_114 X' (exi_114 X₁ E)) := by
  obtain ⟨hu, hi⟩ := indep_residue_pair hU
  have hf : observable_relation (fun o => filtered_sign_index (r o, B'' o)) (exi_114 r B'') := fun ω ω' h => congrArg filtered_sign_index h
  have h_le_4685 : siegel_uniformization_1 (fun o => filtered_sign_index (r o, B'' o)) := FiniteMeasureModels.siegel_uniformization_comp_equiv hu zmod_product_equiv
  have h_integrable_60 : Indep (fun o => filtered_sign_index (r o, B'' o)) (exi_114 X' (exi_114 X₁ E)) :=
    hi.mono hf (FiniteMeasureModels.random_variable_relation_refl _)
  exact Indep.finite_polynomial_system_estimate h_le_4685 h_integrable_60 (fun z => (Equiv.subRight ((z.2.1.val : ZMod (bounded_range_condition * M)))).trans
    (Equiv.subRight ((z.2.2.val : ZMod (bounded_range_condition * M)))))

theorem uniform_indep_first_digit (hU : siegel_uniformization_1 (fun o => (r o, B'' o, X' o, X₁ o, E o))) : siegel_uniformization_1 X₁ ∧ Indep X₁ (exi_114 E X') := by
  let e2 : ZMod bounded_range_condition × ZMod M × ZMod q' × ZMod q × ZMod bounded_range_condition ≃
      (ZMod q × (ZMod bounded_range_condition × ZMod q')) × (ZMod bounded_range_condition × ZMod M) :=
    { toFun := fun t => ((t.2.2.2.1, (t.2.2.2.2, t.2.2.1)), (t.1, t.2.1))
      invFun := fun s => (s.2.1, s.2.2, s.1.2.2, s.1.1, s.1.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : siegel_uniformization_1 (exi_114 (exi_114 X₁ (exi_114 E X')) (exi_114 r B'')) := FiniteMeasureModels.siegel_uniformization_comp_equiv hU e2
  have hs := uniform_pair_iff.1 (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h)
  exact ⟨hs.1, hs.2.2⟩

theorem uniformization_and_independence (hU : siegel_uniformization_1 (fun o => (r o, B'' o, X' o, X₁ o, E o))) : siegel_uniformization_1 B'' ∧ Indep B'' X' := by
  let spe_100 : ZMod bounded_range_condition × ZMod M × ZMod q' × ZMod q × ZMod bounded_range_condition ≃
      (ZMod M × ZMod q') × (ZMod bounded_range_condition × (ZMod q × ZMod bounded_range_condition)) :=
    { toFun := fun t => ((t.2.1, t.2.2.1), (t.1, (t.2.2.2.1, t.2.2.2.2)))
      invFun := fun s => (s.2.1, s.1.1, s.1.2, s.2.2.1, s.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : siegel_uniformization_1 (exi_114 (exi_114 B'' X') (exi_114 r (exi_114 X₁ E))) := FiniteMeasureModels.siegel_uniformization_comp_equiv hU spe_100
  have hs := uniform_pair_iff.1 (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h)
  exact ⟨hs.1, hs.2.2⟩

theorem adjust_residue_factorization : observable_relation (adjust_residue_coordinates X₁ E X') (exi_114 X' (exi_114 X₁ E)) := by
  intro ω ω' h
  simp only [exi_114, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [adjust_residue_coordinates, h1, h2, h3]

theorem uniformization_adjust_residues (hU : siegel_uniformization_1 (fun o => (r o, B'' o, X' o, X₁ o, E o))) : siegel_uniformization_1 (adjust_residue_coordinates X₁ E X') := by
  obtain ⟨hu, hi⟩ := uniform_indep_first_digit hU
  have hm : adjust_residue_coordinates X₁ E X' =
      fun ω => X₁ ω + (((E ω).val : ZMod q) + ((bounded_range_condition * (X' ω).val : ℕ) : ZMod q)) :=
    funext fun ω => by simp only [adjust_residue_coordinates, add_assoc]
  rw [hm]
  exact (Indep.finite_polynomial_system_estimate hu hi
    (fun z => Equiv.addRight (((z.1.val : ZMod q)) + ((bounded_range_condition * z.2.val : ℕ) : ZMod q)))).1

theorem exists_bihomogeneous_coordinates (hU : siegel_uniformization_1 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    siegel_uniformization_1 (fun o => (r o, B'' o, X' o, exi_114 X₁ E o)) ∧
    siegel_uniformization_1 (valuation_of_directional_difference B'' (exists_uniform_adjoint_residual_bound X')) ∧ Indep (valuation_of_directional_difference B'' (exists_uniform_adjoint_residual_bound X')) r ∧
    siegel_uniformization_1 (residue_observable r B'' X') ∧ Indep (residue_observable r B'' X') (exi_114 X₁ E) ∧
    siegel_uniformization_1 (adjust_residue_coordinates X₁ E X') ∧ Indep (adjust_residue_coordinates X₁ E X') (lifted_residue_coordinate r B'' X₁ E) ∧
    Indep (lifted_residue_coordinate r B'' X₁ E) (exi_114 X' (exi_114 X₁ E)) ∧
    observable_relation (exi_114 r (exi_114 B'' (exi_114 X₁ E))) (exi_114 (lifted_residue_coordinate r B'' X₁ E) (exi_114 X₁ E)) := by
  have hV := indep_uniform_transform hU
  have hVs := uniform_pair_iff.1 hV.1
  have hW := uniform_indep_residue_transform hU
  have hB := uniformization_trace_pair hU
  refine ⟨hU, hVs.2.1, hVs.2.2.symm, hW.1,
    hW.2.mono (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.coordinate_pair_relation _ _), uniformization_adjust_residues hU,
    hB.2.symm.mono adjust_residue_factorization (FiniteMeasureModels.random_variable_relation_refl _), hB.2, ?_⟩
  intro ω ω' h
  simp only [exi_114, Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  simp only [lifted_residue_coordinate] at h1
  rw [h2, h3] at h1
  have hd : filtered_sign_index (r ω, B'' ω) = filtered_sign_index (r ω', B'' ω') := sub_left_inj.1 (sub_left_inj.1 h1)
  have hp := injective_filtered_sign_index hd
  simp only [Prod.mk.injEq] at hp
  exact ⟨hp.1, hp.2, h2, h3⟩

theorem trace_coordinate_identity (o : characteristic_locus) : exists_uniform_adjoint_residual_bound (residue_observable r B'' X') o = ((r o).val : ℤ) + (bounded_range_condition : ℤ) * exists_uniform_adjoint_residual_bound (valuation_of_directional_difference B'' (exists_uniform_adjoint_residual_bound X')) o := by
  show ((filtered_sign_index (r o, valuation_of_directional_difference B'' (exists_uniform_adjoint_residual_bound X') o)).val : ℤ) =
    ((r o).val : ℤ) + (bounded_range_condition : ℤ) * ((valuation_of_directional_difference B'' (exists_uniform_adjoint_residual_bound X') o).val : ℤ)
  rw [filtered_sign_index_val]
  push_cast
  ring

theorem adjusted_residue_error_bound (hU : siegel_uniformization_1 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    thi_100 (fun o => exists_uniform_adjoint_residual_bound (residue_observable r B'' X') o ≠ ((lifted_residue_coordinate r B'' X₁ E o).val : ℤ) + ((1 : ℕ) : ℤ) * exists_uniform_adjoint_residual_bound (adjust_residue_coordinates X₁ E X') o) ≤
      2 * bounded_range_condition * q' / q + q' / M + q / (bounded_range_condition * M) := by
  obtain ⟨h_ne_zero_1238, hBX⟩ := uniformization_and_independence hU
  obtain ⟨h_loc_20584, h_loc_15161⟩ := uniform_indep_first_digit hU
  obtain ⟨h_le_4685, h_integrable_60⟩ := uniform_indep_residue_transform hU
  have p1 := measure_lift_add_error_le (X := B'') (V := exists_uniform_adjoint_residual_bound X') h_ne_zero_1238
    (hBX.mono (FiniteMeasureModels.random_variable_relation_refl _) (fun ω ω' h => by simp only [exists_uniform_adjoint_residual_bound, h])) (m := (q' : ℝ))
    (fun ω => by
      have h := (ZMod.val_lt (X' ω)).le
      simp only [exists_uniform_adjoint_residual_bound, Int.cast_natCast]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h)
  have hsx : valuation_of_directional_difference X₁ (fun ω => ((E ω).val : ℤ) + (bounded_range_condition : ℤ) * ((X' ω).val : ℤ)) = adjust_residue_coordinates X₁ E X' := by
    funext ω
    simp only [valuation_of_directional_difference, adjust_residue_coordinates]
    push_cast
    ring
  have p2 := measure_lift_add_error_le (X := X₁) (V := fun ω => ((E ω).val : ℤ) + (bounded_range_condition : ℤ) * ((X' ω).val : ℤ)) h_loc_20584
    (h_loc_15161.mono (FiniteMeasureModels.random_variable_relation_refl _) (fun ω ω' h => by
      simp only [exi_114, Prod.mk.injEq] at h
      simp only [h.1, h.2])) (m := (bounded_range_condition : ℝ) * q')
    (fun ω => by
      have h := mixed_radix_lt (M := q') (ZMod.val_lt (E ω)) (ZMod.val_lt (X' ω))
      have h' : ((E ω).val : ℝ) + (bounded_range_condition : ℝ) * (X' ω).val ≤ (bounded_range_condition : ℝ) * q' := by exact_mod_cast h.le
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact h')
  rw [hsx] at p2
  have projection_eq_of_bracket_eq_zero := measure_lift_add_error_le (X := residue_observable r B'' X') (V := fun ω => -exists_uniform_adjoint_residual_bound (adjust_residue_coordinates X₁ E X') ω) h_le_4685
    (h_integrable_60.mono (FiniteMeasureModels.random_variable_relation_refl _) (fun ω ω' h => by simp only [exists_uniform_adjoint_residual_bound, adjust_residue_factorization ω ω' h]))
    (m := (q : ℝ))
    (fun ω => by
      have h := (ZMod.val_lt (adjust_residue_coordinates X₁ E X' ω)).le
      simp only [exists_uniform_adjoint_residual_bound, Int.cast_neg, Int.cast_natCast, abs_neg]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h)
  have h_le_8510 : thi_100 (fun ω => exists_uniform_adjoint_residual_bound (adjust_residue_coordinates X₁ E X') ω ≠ exists_uniform_adjoint_residual_bound X₁ ω + (((E ω).val : ℤ) + (bounded_range_condition : ℤ) * ((X' ω).val : ℤ)) ∨
      exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (residue_observable r B'' X') (fun ω => -exists_uniform_adjoint_residual_bound (adjust_residue_coordinates X₁ E X') ω)) ω ≠
        exists_uniform_adjoint_residual_bound (residue_observable r B'' X') ω + -exists_uniform_adjoint_residual_bound (adjust_residue_coordinates X₁ E X') ω) ≤ (bounded_range_condition : ℝ) * q' / q + q / ((bounded_range_condition * M : ℕ) : ℝ) :=
    (ResidueSums.measure_le_add_of_cover
      (B := fun ω => exists_uniform_adjoint_residual_bound (adjust_residue_coordinates X₁ E X') ω ≠ exists_uniform_adjoint_residual_bound X₁ ω + (((E ω).val : ℤ) + (bounded_range_condition : ℤ) * ((X' ω).val : ℤ)))
      (C := fun ω => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (residue_observable r B'' X') (fun ω => -exists_uniform_adjoint_residual_bound (adjust_residue_coordinates X₁ E X') ω)) ω ≠
        exists_uniform_adjoint_residual_bound (residue_observable r B'' X') ω + -exists_uniform_adjoint_residual_bound (adjust_residue_coordinates X₁ E X') ω)
      (fun ω h2 h3 hh => hh.elim h2 h3)).trans (add_le_add p2 projection_eq_of_bracket_eq_zero)
  refine (ResidueSums.measure_le_add_of_cover (B := fun ω => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference B'' (exists_uniform_adjoint_residual_bound X')) ω ≠ exists_uniform_adjoint_residual_bound B'' ω + exists_uniform_adjoint_residual_bound X' ω)
    (C := fun ω => exists_uniform_adjoint_residual_bound (adjust_residue_coordinates X₁ E X') ω ≠ exists_uniform_adjoint_residual_bound X₁ ω + (((E ω).val : ℤ) + (bounded_range_condition : ℤ) * ((X' ω).val : ℤ)) ∨
      exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (residue_observable r B'' X') (fun ω => -exists_uniform_adjoint_residual_bound (adjust_residue_coordinates X₁ E X') ω)) ω ≠
        exists_uniform_adjoint_residual_bound (residue_observable r B'' X') ω + -exists_uniform_adjoint_residual_bound (adjust_residue_coordinates X₁ E X') ω) ?_).trans ?_
  · intro ω n1 h_ne_zero_1183
    push_neg at n1 h_ne_zero_1183
    obtain ⟨power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := h_ne_zero_1183
    have hV : (valuation_of_directional_difference B'' (exists_uniform_adjoint_residual_bound X') ω).val = (B'' ω).val + (X' ω).val := by
      have h : ((valuation_of_directional_difference B'' (exists_uniform_adjoint_residual_bound X') ω).val : ℤ) = ((B'' ω).val : ℤ) + ((X' ω).val : ℤ) := n1
      exact_mod_cast h
    have hX : (adjust_residue_coordinates X₁ E X' ω).val = (X₁ ω).val + ((E ω).val + bounded_range_condition * (X' ω).val) := by
      have h : ((adjust_residue_coordinates X₁ E X' ω).val : ℤ) =
          ((X₁ ω).val : ℤ) + (((E ω).val : ℤ) + (bounded_range_condition : ℤ) * ((X' ω).val : ℤ)) := power_growth_estimate_of_le_pow
      exact_mod_cast h
    have key : valuation_of_directional_difference (residue_observable r B'' X') (fun ω => -exists_uniform_adjoint_residual_bound (adjust_residue_coordinates X₁ E X') ω) ω = lifted_residue_coordinate r B'' X₁ E ω := by
      show (((r ω).val + bounded_range_condition * (valuation_of_directional_difference B'' (exists_uniform_adjoint_residual_bound X') ω).val : ℕ) : ZMod (bounded_range_condition * M)) +
          ((-(((adjust_residue_coordinates X₁ E X' ω).val : ℕ) : ℤ) : ℤ) : ZMod (bounded_range_condition * M)) = lifted_residue_coordinate r B'' X₁ E ω
      rw [hV, hX]
      simp only [lifted_residue_coordinate]
      push_cast
      ring
    have h3 : ((lifted_residue_coordinate r B'' X₁ E ω).val : ℤ) = exists_uniform_adjoint_residual_bound (residue_observable r B'' X') ω + -exists_uniform_adjoint_residual_bound (adjust_residue_coordinates X₁ E X') ω := by
      rw [← key]
      exact polynomial_bound_by_sixth_power
    intro eva_108
    apply eva_108
    rw [h3]
    push_cast
    ring
  · refine (add_le_add p1 h_le_8510).trans ?_
    have hnn : 0 ≤ (bounded_range_condition : ℝ) * q' / q := by positivity
    have e2 : 2 * (bounded_range_condition : ℝ) * q' / q = (bounded_range_condition : ℝ) * q' / q + (bounded_range_condition : ℝ) * q' / q := by ring
    push_cast
    linarith [e2]

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.ResidueMeasure_17
