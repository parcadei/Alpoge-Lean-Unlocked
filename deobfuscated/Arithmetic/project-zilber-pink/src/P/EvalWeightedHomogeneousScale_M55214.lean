module
public import P.BaseChangeCompatibility_M95510
public import P.HomogeneousSpanEqCoreRelation_M00286
public import P.UniformFamilyIntegralBound_M08896
public import P.PrimeFamilyEstimate_M49943
import P.SumCharacterMap_M52599
import P.TendstoOfFlatValuationTransfer_M08107

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem FlatUltrafilterModel.prime_weight_estimate.mono {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → characteristic_locus → 𝓞 L} {R R' B B' e e' : ℝ} (h : w.prime_weight_estimate ω S n a V R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.prime_weight_estimate ω S n a V R' B' e' := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  exact ⟨y, f, hy.mono hR hB, hf, hs.trans he, hd⟩

theorem FlatUltrafilterModel.prime_weight_estimate_1.mono {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → characteristic_locus → 𝓞 L} {B B' e e' : ℝ} (h : w.prime_weight_estimate_1 ω S n a V B e) (hB : B ≤ B') (he : e ≤ e') :
    w.prime_weight_estimate_1 ω S n a V B' e' := by
  exact com_125.Field.Quantitative_1.FlatUltrafilterModel.prime_weight_estimate.mono (w := w) h le_rfl hB he

theorem FlatUltrafilterModel.prime_weight_estimate_zero (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) {S : ℝ} (hS : 0 ≤ S) (n : ℕ) (V : σ → characteristic_locus → 𝓞 L) :
    w.prime_weight_estimate_1 ω S n 0 V 0 0 := by
  refine ⟨0, fun _ => 0, (show w.IsRat (0 : w.W.M.F) 0 0 from Ext.IsRat.exists_bounded_local_ideal_expansion ..).mono (pow_nonneg hS 3) le_rfl,
    fun _ => le_rfl, by simp, ?_⟩
  intro P hP E hE
  have h7 : 7 ≤ (P : ℕ) := ω.seven_le_mem P hP
  have hz : w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ((0 : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) P) E = 0 := w.exists_derivation_over_algebraic_extension.cone_bound_zero P h7 hE.1
  rw [hz]
  show isi_100 (w.dist_le_of_rare_residue_error P 0) ≤ 0
  unfold FlatUltrafilterModel.dist_le_of_rare_residue_error
  split_ifs with hSp
  · rw [(w.residue_map_preserves_invariants _ 0).2, prime_local_map_zero]
  · rw [prime_local_map_zero]

private theorem prime_power_condition_reindex_1 (w : FlatUltrafilterModel L) {P : Nat.Primes} {n : ℕ} {τ : ℝ}
    {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)} {V : σ → characteristic_locus → 𝓞 L} (hV : ∀ α, Loc (V α)) (g : residue_coordinate_space)
    (h : w.prime_power_residue_condition_1 P n τ E fun α => prime_power_lift_condition_reindex g (V α)) : w.prime_power_residue_condition_1 P n τ (fun α => prime_power_lift_condition_reindex g⁻¹ (E α)) V := by
  refine ⟨h.1.prime_power_lift_condition_reindex g⁻¹, fun α => ?_⟩
  have hE : Loc (E α) := Loc.comp h.1.1 fun v => v α
  have hA : Loc fun o => E α o ≠ w.pow_100 P n (prime_power_lift_condition_reindex g (V α) o) := by
    obtain ⟨I, hI⟩ := hE
    obtain ⟨J, blo_104⟩ := (hV α).prime_power_lift_condition_reindex g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E α o = E α o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : prime_power_lift_condition_reindex g (V α) o = prime_power_lift_condition_reindex g (V α) o' :=
      blo_104 fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [h1, h2]
  have e : (fun o => prime_power_lift_condition_reindex g⁻¹ (E α) o ≠ w.pow_100 P n (V α o)) =
      prime_power_lift_condition_reindex g⁻¹ (fun o => E α o ≠ w.pow_100 P n (prime_power_lift_condition_reindex g (V α) o)) := by
    conv_lhs => rw [← FiniteMeasureModels.reindex_inv_cancel g⁻¹ (V α), inv_inv]
    rfl
  rw [e, frame_matrix_reindex_eq g⁻¹ hA]
  exact h.2 α

theorem FlatUltrafilterModel.prime_weight_estimate_1.move {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : prime_family_estimate ω S n a) (hω : w.GeneratedFunctionAlgebra ω) {V : σ → characteristic_locus → 𝓞 L} (hV : ∀ α, Loc (V α)) {B e : ℝ}
    (h : w.prime_weight_estimate_1 ω S n a V B e) (g : residue_coordinate_space) : w.prime_weight_estimate_1 ω S n a (fun α => prime_power_lift_condition_reindex g (V α)) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨w.W.aeval_preserves_congruence g y, f, hy.aeval_preserves_congruence g, hf, hs, fun P hP E hE => ?_⟩
  have hSp : P ∈ w.GermExpressionBound := hω hP
  have hle_121 := prime_power_condition_reindex_1 w hV g hE
  have hm : g • w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (fun α => prime_power_lift_condition_reindex g⁻¹ (E α)) = w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E := by
    rw [w.exists_derivation_over_algebraic_extension.residue_reindex_bound_1 P (ω.seven_le_mem P hP) (hst.1 P hP).1 g hle_121.1]
    simp only [FiniteMeasureModels.reindex_inv_cancel]
  have hr : w.dist_le_of_rare_residue_error P (w.W.aeval_preserves_congruence g y) = g • w.dist_le_of_rare_residue_error P y := by
    unfold FlatUltrafilterModel.dist_le_of_rare_residue_error
    rw [dif_pos hSp, dif_pos hSp, MaskedCoefficientBounds.residue_map_permute]
    rfl
  rw [hr, ← hm]
  exact (_root_.dist_smul g _ _).trans_le (hd P hP _ hle_121)

theorem FlatUltrafilterModel.coordinate_extension_uniformization {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : prime_family_estimate ω S n a) (hω : w.GeneratedFunctionAlgebra ω) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → characteristic_locus → mem_of_coordinate_extension w.D (q α)} (hX : siegel_uniformization_1 fun o α => X α o) {B e : ℝ}
    (h : w.prime_weight_estimate_1 ω S n a (fun α => w.conjugate_integer_family β (X α)) B e) : w.BaseChangeCompatibility ω S n a β q B e := by
  intro X' hX'
  obtain ⟨g, hg⟩ := siegel_uniformization_1.conj hX hX'
  have hV : ∀ α, Loc (w.conjugate_integer_family β (X α)) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α
    exact ⟨I, fun o o' ho => by
      have h' : X α o = X α o' := hI ho
      show exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X α o) = exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X α o')
      rw [h']⟩
  have key := FlatUltrafilterModel.prime_weight_estimate_1.move hst hω hV h g
  have e : (fun α o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X' α o)) = fun α => prime_power_lift_condition_reindex g (w.conjugate_integer_family β (X α)) := by
    funext α
    have hx : X' α = fun o => (prime_power_lift_condition_reindex g fun o α => X α o) o α := by rw [hg]
    rw [hx]
    rfl
  rw [e]
  exact key

theorem FlatUltrafilterModel.prime_weight_estimate_1.exists_integral_reindexing {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : prime_family_estimate ω S n a) {V : σ → characteristic_locus → 𝓞 L} {B e : ℝ} (h : w.prime_weight_estimate_1 ω S n a V B e) {σ' : Type} [Fintype σ']
    [DecidableEq σ'] (eq : σ ≃ σ') :
    w.prime_weight_estimate_1 ω S n (fun P => a P ∘ eq.symm) (V ∘ eq.symm) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨y, f, hy, hf, hs, fun P hP E hE => ?_⟩
  have h7 : 7 ≤ (P : ℕ) := ω.seven_le_mem P hP
  have h_loc_16118 : w.prime_power_residue_condition_1 P n (local_component_lifting S) (fun α => E (eq α)) V :=
    ⟨siegel_uniformization_1.exists_integral_reindexing hE.1 eq.injective, fun α => by simpa using hE.2 (eq α)⟩
  have hm : w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P ∘ eq.symm) E = w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) fun α => E (eq α) := by
    rw [w.exists_derivation_over_algebraic_extension.homogeneous_span_eq_core_relation P h7, w.exists_derivation_over_algebraic_extension.homogeneous_span_eq_core_relation P h7]
    congr 1
    obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := (w.exists_derivation_over_algebraic_extension.sys P h7).exists_additive_pairing_cone_2 (E := fun α o => E α o) hE.1
    have hu : ∀ α', sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P h7) n ((a P ∘ eq.symm) α') (fun o => E α' o) ∈ ℒ :=
      fun α' => hmem α' _ (Cone.cone_of_nonnegative_family _ ((hst.1 P hP).1 _))
    unfold Cone.homogeneous_mem_span_of_degree_gt
    rw [← Finset.map_univ_equiv eq, h_arg_13434.sum_character_map eq.toEmbedding fun i _ => hu _]
    simp
  rw [hm]
  exact hd P hP _ h_loc_16118

theorem FlatUltrafilterModel.prime_weight_estimate_1.eval_weighted_homogeneous_scale {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S₁ S : ℝ} (h₁ : 1 ≤ S₁) (h_arg_12895 : S₁ ≤ S) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → characteristic_locus → 𝓞 L} {B e : ℝ} (h : w.prime_weight_estimate_1 ω S₁ n a V B e) :
    w.prime_weight_estimate_1 ω S n a V B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  have hS0 : 0 ≤ S₁ := by linarith
  have hτ : local_component_lifting S ≤ local_component_lifting S₁ := by
    unfold local_component_lifting
    have h1 : S⁻¹ ≤ S₁⁻¹ := inv_anti₀ (by linarith) h_arg_12895
    exact pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) h1 20
  refine ⟨y, f, hy.mono (pow_le_pow_left₀ hS0 h_arg_12895 3) le_rfl, hf, hs, fun P hP E hE => ?_⟩
  exact hd P hP E ⟨hE.1, fun α => (hE.2 α).trans hτ⟩

end com_125.Field.Quantitative_1
