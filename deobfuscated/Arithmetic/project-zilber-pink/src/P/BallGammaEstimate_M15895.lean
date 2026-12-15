module
public import P.FiniteGroupCoordinateComparison_M87540
public import P.TraceObservableEquivalence_M90421

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.subspace_bound_condition.GaloisSample
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125.Field com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ball_gamma_estimate {w : FlatUltrafilterModel L} {c₂ cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c₂ cF sc g measure_eq_2 σ p κ) (hΓ : 1 < K.Γ) {N : ℕ} [NeZero N]
    (hN : K.RelativeDifferentialPointData N) {X : characteristic_locus → mem_of_coordinate_extension w.D N} (hX : siegel_uniformization_1 X) :
    ∃ (m : ℕ) (R : characteristic_locus → Fin m), siegel_uniformization_1 R ∧ Indep (residue_coordinates p X) R ∧
      Setoid.ker (exi_114 (residue_coordinates p X) R) = Setoid.ker X ∧ (m : ℝ) ≤ (N : ℝ) ^ Fintype.card w.D := by
  classical
  have hPN : (p.1.P : ℕ) ∣ N := by
    obtain ⟨k, hk⟩ := K.exists_place_index_pow
    have matrix_comparison_of_local_data : k ≠ 0 := by
      rintro rfl
      rw [hk, pow_zero] at hΓ
      exact lt_irrefl _ hΓ
    have h1 : (p.1.P : ℕ) ∣ K.Γ := by
      rw [hk]
      exact dvd_pow_self _ matrix_comparison_of_local_data
    exact h1.trans ((dvd_pow_self _ two_ne_zero).trans hN.2.1)
  let φ : mem_of_coordinate_extension w.D N →+ prime_field_alg_closure p.1.P :=
    { toFun := fun x => ∑ c, ZMod.castHom hPN (prime_field_alg_closure p.1.P) (x c) * p.1.ι (w.is_transcendence_basis_sum_elim 1 c)
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] }
  have hcap : ∀ o, residue_coordinates p X o = φ (X o) := by
    intro o
    simp only [residue_coordinates, FlatUltrafilterModel.conjugate_integer_family, exists_uniform_adjoint_residual_bound, map_sum, zsmul_eq_mul, Int.cast_natCast, φ,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.castHom_apply, ZMod.cast_eq_val, map_mul, map_natCast]
  let f : mem_of_coordinate_extension w.D N →+ φ.range := φ.rangeRestrict
  let E : characteristic_locus → φ.range := fun o => f (X o)
  have hE : siegel_uniformization_1 E := hX.comp (prime_condition_of_surjective f φ.rangeRestrict_surjective)
  have h_loc_6935 : ∀ o, residue_coordinates p X o = (E o : prime_field_alg_closure p.1.P) := fun o => hcap o
  have h_cont_17 : 0 < Fintype.card (mem_of_coordinate_extension w.D N) := Fintype.card_pos_iff.2 ⟨X (Classical.arbitrary characteristic_locus)⟩
  have h_loc_1830 : 0 < Fintype.card φ.range := Fintype.card_pos_iff.2 ⟨E (Classical.arbitrary characteristic_locus)⟩
  have hlo_133 : ∀ d, Fintype.card {a // f a = d} * Fintype.card φ.range = Fintype.card (mem_of_coordinate_extension w.D N) := by
    intro d
    have h1 : thi_100 (fun ω => E ω = d) = 1 / Fintype.card φ.range := hE.2 d
    rw [uniform_event_pullback_eq hX (fun a => f a = d), complex_function_condition_2.thi_100] at h1
    rw [Fintype.card_subtype]
    have h_loc_13802 : (0 : ℝ) < Fintype.card (mem_of_coordinate_extension w.D N) := by exact_mod_cast h_cont_17
    have h_loc_23720 : (0 : ℝ) < Fintype.card φ.range := by exact_mod_cast h_loc_1830
    rw [div_eq_div_iff h_loc_13802.ne' h_loc_23720.ne', one_mul] at h1
    norm_cast at h1
    convert h1 using 3
    ext a
    simp only [Finset.mem_filter]
  set m := Fintype.card (mem_of_coordinate_extension w.D N) / Fintype.card φ.range with h_arg_5314
  have hm : ∀ d, Fintype.card {a // f a = d} = m := fun d => Nat.eq_div_of_mul_eq_left h_loc_1830.ne' (hlo_133 d)
  let e : ∀ d, {a // f a = d} ≃ Fin m := fun d => Fintype.equivFinOfCardEq (hm d)
  let Φ : mem_of_coordinate_extension w.D N ≃ φ.range × Fin m :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd _ (Fin m)))
  have hΦ : ∀ a, (Φ a).1 = f a := fun a => rfl
  set R : characteristic_locus → Fin m := fun ω => (Φ (X ω)).2 with h_loc_18331
  have hp : exi_114 E R = fun ω => Φ (X ω) := by
    funext ω
    exact Prod.ext (hΦ (X ω)).symm rfl
  have hu : siegel_uniformization_1 (exi_114 E R) := by
    rw [hp]
    exact FiniteMeasureModels.siegel_uniformization_comp_equiv hX Φ
  obtain ⟨-, hR, h_loc_3017⟩ := uniform_pair_iff.1 hu
  refine ⟨m, R, hR, ?_, ?_, ?_⟩
  · refine h_loc_3017.mono ?_ (random_variable_relation_refl R)
    intro ω ω' h
    rw [h_loc_6935, h_loc_6935, h]
  · ext ω ω'
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      simp only [exi_114, Prod.mk.injEq] at h
      apply Φ.injective
      refine Prod.ext ?_ h.2
      rw [hΦ, hΦ]
      apply Subtype.ext
      have := h.1
      rw [h_loc_6935, h_loc_6935] at this
      exact this
    · intro h
      simp only [exi_114, Prod.mk.injEq]
      exact ⟨by rw [h_loc_6935, h_loc_6935]; simp only [E, h], by simp only [h_loc_18331, h]⟩
  · have h1 : m ≤ Fintype.card (mem_of_coordinate_extension w.D N) := Nat.div_le_self _ _
    have h2 : Fintype.card (mem_of_coordinate_extension w.D N) = N ^ Fintype.card w.D := by
      rw [Fintype.card_fun, ZMod.card]
    rw [h2] at h1
    exact_mod_cast h1

end com_125.Field.Quantitative_1.subspace_bound_condition.GaloisSample
