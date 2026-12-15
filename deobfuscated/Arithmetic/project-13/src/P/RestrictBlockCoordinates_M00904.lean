module

public import P.ExistsUniformTraceBound_M08877

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing
variable {R N ι B : Type} [Fintype ι] [Fintype B] {M S c c' : ℕ} {ν : (R → F) → N}

lemma Pol_101.polynomial_family_complexity_bound (h : Pol_101 M S ν) (r : ι → B → R) (f : ι → N → (B → F) → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → B → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    Pol_101 (2 ^ (w + 1)) (S + 400 * (card ι + 1) * (2 ^ card B * M) * 2 ^ (w + 1)) fun ω =>
            ∑ j, f j (ν ω) fun b => ω (r j b) := by
  obtain ⟨I, _, μ, d, hI, hν, hμ⟩ := h
  have hf : ∀ j n t, f j n t < 2 ^ (w + 1) := fun j n t =>
    (single_le_sum (f := fun j => f j n t) (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw n fun _ => t)
  refine ⟨Fin (w + 1), inferInstance, fun ω => valuation_nat_cast_eq_one_of_ne_zero _ (∑ j, f j (ν ω) fun b => ω (r j b)), integral_field_realization_norm_of_coords, by simp,
    fun ω => (decode_encode_of_lt_two_pow (hw _ _)).symm, ?_⟩
  have encode_role_coordinates := joint_weight_filtration_forall fun j : ι => coordinate_dependence_scalar_condition (K := B ⊕ I ⊕ Fin (w + 1))
    (g := fun (x : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F) k =>
      x (k.elim (fun b => .inl (.inl (.inl (r j b)))) fun k => k.map Sum.inr (j, ·)))
    (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
    fun u => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (fun i => u (.inr (.inr i))) = f j (d fun i => u (.inr (.inl i))) fun b => u (.inl b))
  have k := Mie_100.use (g := fun (x : R ⊕ Fin (w + 1) → F) => μ fun i => x (.inl i)) (joint_weight_filtration_reindex hμ (Sum.map Sum.inl id))
    (independence_of_coordinate_norms (G := ι) (v := fun x j => f j (d fun i => x (.inr i)) fun b => x (.inl (.inl (r j b))))
      (p := fun x v => integral_field_realization_norm_of_coords (fun i => x (.inl (.inr i))) = ∑ j, v j) (fun _ _ => hf _ _ _) encode_role_coordinates
      (residual_independence_bound (fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _))
  refine joint_weight_filtration_congr (growth_le_of_power_bound k ?_) fun x => indicator_congr ?_
  · have h1 : card I < 2 ^ card I := Nat.lt_two_pow_self
    have h2 : w + 1 < 2 ^ (w + 1) := Nat.lt_two_pow_self
    have h0 : 0 < 2 ^ card B := by positivity
    simp only [Fintype.card_sum, Fintype.card_fin, pow_add 2 (card B), pow_add 2 (card I)]
    generalize 2 ^ (w + 1) = t at *
    have hM : M ≤ 2 ^ card B * M := Nat.le_mul_of_pos_left _ h0
    have h5 : 2 ^ card B * (2 ^ card I * t) ≤ 2 ^ card B * M * t := by rw [mul_assoc]; gcongr
    generalize 2 ^ card B * (2 ^ card I * t) = u at *
    generalize 2 ^ card B * M = M' at *
    have h3 : t ≤ M' * t := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : M' ≤ M' * t := Nat.le_mul_of_pos_right _ (by omega)
    rw [mul_assoc (400 * _)]
    generalize M' * t = q at *
    nlinarith [Nat.mul_le_mul_left (card ι) h5, Nat.mul_le_mul_left (card ι) (h2.trans_le h3)]
  · simp only [Sum.elim_inl, Sum.elim_inr, ← hν]
    exact ⟨fun h => h ▸ decode_encode_of_lt_two_pow (hw _ _), tuple_eq_of_code⟩

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : BlockMatrixModel (Fin z) z}

lemma fin_orthonormal_basis.weighted_cardinality_bound (h : fin_orthonormal_basis Γ c ν) (r : ι → B → R) (p : ι → N → (B → F) → Prop) (hι : WeightedIrreducibilityBounds z c' ι) :
    fin_orthonormal_basis Γ (2 * c + 2 * c' + card B + 410) fun ω => #{j | p j (ν ω) fun b => ω (r j b)} := by
  simp only [card_filter]
  have h0 : 0 < z ^ c' := padic_matrix_norm_le_one (c := 0) zero_le
  have k : 2 ^ (Nat.log 2 (z ^ c') + 1) ≤ 2 * z ^ c' := by have := Nat.pow_log_le_self 2 h0.ne'; omega
  have k' : 2 ^ (Nat.log 2 (z ^ c') + 1) ≤ z ^ (2 + c') := k.trans (int_cast_matrix_mul (le_pow_self 2) le_rfl)
  have hB : 2 ^ card B ≤ z ^ card B := Nat.pow_le_pow_left hz.out _
  refine (Pol_101.polynomial_family_complexity_bound h r (fun j n t => if p j n t then 1 else 0) (Nat.log 2 (z ^ c')) fun n b => ?_).mono
    (k'.trans (padic_matrix_norm_le_one (by omega))) ?_
  · rw [← card_filter]
    exact ((card_le_univ _).trans hι).trans_lt (Nat.lt_pow_succ_log_self one_lt_two _)
  · exact (integral_polynomial_comparison le_rfl ((int_cast_matrix_mul (int_cast_matrix_mul (int_cast_matrix_mul (le_pow_self 400) (normalized_inverse_data_add_1 hι (padic_matrix_norm_le_one (c := 0) le_rfl))) (int_cast_matrix_mul hB le_rfl)) k').trans
      pow_le_homogeneous_vanishing_bound)).trans (homogeneous_vanishing_bound_mono (by omega))

lemma fin_orthonormal_basis.restrict_block_coordinates (r : B → R) : fin_orthonormal_basis Γ (card B * 414 + 412) fun ω b => ω (r b) := fin_orthonormal_basis.wei_100 fun b => fin_orthonormal_basis.relative_differential_annulus_bound (r b)

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
