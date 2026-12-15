module

public import P.ProductTransferLeft_M99404
public import P.ExistsUniformEventualBound_M92021

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.polynomial_specialization_condition

variable {A B ι κ : Type} {F F' : Flat} {s G : ℝ}

theorem dual_block_involutive (p : double_block_equiv) : dual_block (dual_block p) = p := by
  ext i
  fin_cases i <;> simp [dual_block]

theorem dual_block_smul (t : ℝ) (p : double_block_equiv) : dual_block (t • p) = t • dual_block p := by
  ext i
  fin_cases i <;> simp [dual_block]

theorem edge_swap_involutive (e : Moc_101 A) : e.flat_condition_transpose.flat_condition_transpose = e :=
  congrArg (fun d => { e with d := d }) (funext fun l => dual_block_involutive (e.d l))

theorem transpose_scale (e : Moc_101 A) (t : ℝ) : (e.eval_weighted_homogeneous_scale t).flat_condition_transpose = e.flat_condition_transpose.eval_weighted_homogeneous_scale t :=
  congrArg (fun d => { e.eval_weighted_homogeneous_scale t with d := d }) (funext fun l => dual_block_smul t (e.d l))

theorem flat_condition_transpose_mul (e : Moc_101 A) (f : Moc_101 B) : (e.mul f).flat_condition_transpose = e.flat_condition_transpose.mul f.flat_condition_transpose := by
  have hd : (e.mul f).flat_condition_transpose.d = (e.flat_condition_transpose.mul f.flat_condition_transpose).d := by
    funext l
    rcases l with l | l <;> rfl
  exact congrArg (fun d => { e.mul f with d := d }) hd

theorem up_zero (e : Moc_101 A) : e.up 0 = e := congrArg (fun w => { e with wei_121 := w }) (add_zero e.wei_121)

theorem valuation_transfer_equiv_refl (e : Moc_101 A) : e.Eqv e := ⟨Moc_101.labelled_configuration_relation.exists_root_reflection_matrix e, Moc_101.labelled_configuration_relation.exists_root_reflection_matrix e⟩

theorem eqv_symm {e e' : Moc_101 A} (h : e.Eqv e') : e'.Eqv e := ⟨h.2, h.1⟩

theorem eqv_trans {e e' e'' : Moc_101 A} (h : e.Eqv e') (h' : e'.Eqv e'') : e.Eqv e'' :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

variable [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

theorem equiv_up_1 {e e' : Moc_101 A} (h : e.Eqv e') (c : ℝ) : (e.up c).Eqv (e'.up c) := ⟨h.1.up le_rfl, h.2.up le_rfl⟩

theorem transpose_preserves_equivalence {e e' : Moc_101 A} (h : e.Eqv e') : e.flat_condition_transpose.Eqv e'.flat_condition_transpose := ⟨h.1.flat_condition_transpose, h.2.flat_condition_transpose⟩

theorem transfer_equiv_mul {e e' : Moc_101 A} {f f' : Moc_101 B} (h : e.Eqv e') (h' : f.Eqv f') : (e.mul f).Eqv (e'.mul f') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem integral_polynomial_data_transpose {e : Moc_101 A} (h : e.Int_103) : e.flat_condition_transpose.Int_103 := eqv_trans (transpose_preserves_equivalence h) Moc_101.transpose_family_integral_polynomial_data

theorem trace_exponent_independent (hG : 0 < G) {t t' u u' : Moc_101 A} (ht : t.Eqv t') (hu : u.Eqv u') :
    (exi_114 s t u).ex F G = (exi_114 s t' u').ex F G :=
  le_antisymm ((interpolate_congr ht.1 hu.1).ex_le_exp_mul F hG) ((interpolate_congr ht.2 hu.2).ex_le_exp_mul F hG)

theorem ex_congr (hG : 0 < G) {b b' : κ → Moc_101 A} {a a' : ι → Moc_101 A} (hb : ∀ k, (b k).Eqv (b' k))
    (ha : ∀ i, (a i).Eqv (a' i)) (m : Matrix κ ι ℚ) : (homogeneous_zero_of_linear_tests s b a m).ex F G = (homogeneous_zero_of_linear_tests s b' a' m).ex F G :=
  le_antisymm ((matrix_configuration_congr (fun k => (hb k).1) (fun i => (ha i).1) m).ex_le_exp_mul F hG)
    ((matrix_configuration_congr (fun k => (hb k).2) (fun i => (ha i).2) m).ex_le_exp_mul F hG)

theorem trace_ex_transpose (hm : flat_compatible F F') (t u : Moc_101 A) : (exi_114 s t u.flat_condition_transpose).ex F G = (exi_114 s u t.flat_condition_transpose).ex F' G := by
  rw [← unit_trace_pairing_eq, ← unit_trace_pairing_eq, ex_transpose hm, Matrix.transpose_one]
  simp only [edge_swap_involutive]

theorem trace_ex_le_curried (hG : 0 < G) {τ : Moc_101 A} (hτ : τ.local_exponent_sum_sub_correction F ≤ 0) (u : Moc_101 A) :
    (exi_114 s τ u).ex F G ≤ (exi_114 s (Moc_101.finite_family_of_curried_bounds A) u).ex F G := by
  have h_loc_11894 : ((exi_114 0 τ (Moc_101.finite_family_of_curried_bounds A)).shift !₂[0, s]).ex F G ≤ 1 := by
    unfold FiniteVariableFamily.ex
    split_ifs with h
    · exact zero_le_one
    · rw [FiniteVariableFamily.shift_preserves_linear_forms F (exi_114 0 τ (Moc_101.finite_family_of_curried_bounds A)) h]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hτ hG.le)
  refine ((trace_shift_relation s τ u).ex_le_exp_mul F hG).trans ?_
  rw [FiniteVariableFamily.exp_mul_of_sq_mul_eq_zero]
  exact mul_le_of_le_one_right (FiniteVariableFamily.ex_nonneg F G _) h_loc_11894

theorem tendsto_iterated_snd {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) :
    Tendsto Prod.snd (iterated_finite_family_bound 𝒟 𝒱 : Filter (D × S)) 𝒱 :=
  fun _ hp => eventually_product_iff.2 (Eventually.of_forall fun _ => hp)

theorem transfer_filter_le_at_top : (bounded_polynomial_field_transfer : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

variable {C R : Type} (r : FinitelyGeneratedRelAlgClosedBase C R)

theorem valuation_pair_symm (c : C) (k : R) : r.flat_condition_transpose.tendsto_of_flat_valuation_transfer ⟨c, 0⟩ ⟨k, 0⟩ = r.tendsto_of_flat_valuation_transfer ⟨k, 0⟩ ⟨c, 0⟩ := by
  simp only [FilteredMatrixGauge.tendsto_of_flat_valuation_transfer, FilteredMatrixGauge.dual_norm_eq_transpose, Matrix.transpose_one, Function.comp_def, Tag.exi_106, neg_zero]

end Ari_102.FiniteConfigurations.polynomial_specialization_condition
