module

public import P.ExistsBoundAfterMatrixMap_M75375
public import P.NormKroneckerEqMul_M25147
import P.IndicatorZeroOfDisjoint_M54727
import P.SubmoduleFiltrationUnit_M04798

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Fin_101
variable {R : Type} [CommRing R] {M : Fin_101.{u} R} {ι : Type} [Fintype ι]
open MetricCone
theorem exists_orthogonal_filtration_projections {x x' : M.F} (h : Mri_100.compatible_ring_filtrations x x') (a : ℝ) (ha : x.exists_computable_theta_level {a} = 0) :
    ∃ e : M.toint_102.admissible_endomorphisms, e * e = e ∧ int_102.Sub.transform_submodule e ⊤ = x.step a ∧
      int_102.Sub.transform_submodule (1 - e) ⊤ = x'.step (-a) :=
  int_102.exists_complementary_projection (h.is_compl_step_of_mass_zero ha)
theorem filtration_split_iff {x x' : M.F} (h : Mri_100.compatible_ring_filtrations x x') (_hm : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (S : M.Sub Unit) :
    Mri_100.filtration_pair_compatible_1 x x' S ↔
    ∀ a, x.exists_computable_theta_level {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) :=
  h.com_101 S
def exi_111 (f : M.toint_102.admissible_endomorphisms) : ℝ := eta_100 (int_102.Sub.transform_submodule f (⊤ : M.Sub Unit))
theorem rel_100 (f : M.toint_102.admissible_endomorphisms) : 0 ≤ exi_111 f := ENNReal.toReal_nonneg
theorem minor_rank_eq_zero_iff {f : M.toint_102.admissible_endomorphisms} : exi_111 f = 0 ↔ f = 0 := by
  rw [exi_111, ← MatrixMeasure_10.transform_top_eq_bot_iff]
  exact ⟨fun h => of_not_not fun eva_108 =>
    (subspace_measure_strict_mono (bot_lt_iff_ne_bot.2 eva_108)).ne (bottom_weight_eq_zero.trans h.symm), fun h => by rw [h, bottom_weight_eq_zero]⟩
theorem rank_add_le_of_sup_le (f g : M.toint_102.admissible_endomorphisms) : exi_111 (f + g) ≤ exi_111 f + exi_111 g :=
  (subspace_measure_strict_mono.monotone (int_102.Sub.transform_add_le_sup f g ⊤)).trans (MatrixMeasure_10.sup_bound_le_add _ _)
theorem minor_rank_neg (f : M.toint_102.admissible_endomorphisms) : exi_111 (-f) = exi_111 f :=
  congrArg eta_100 (MatrixMeasure_10.transform_submodule_neg f ⊤)
theorem rank_mul_le_both (f g : M.toint_102.admissible_endomorphisms) : exi_111 (f * g) ≤ exi_111 f ∧ exi_111 (f * g) ≤ exi_111 g := by
  refine ⟨subspace_measure_strict_mono.monotone (MatrixMeasure_10.transform_mul_le_transform f g), ?_⟩
  rw [exi_111, exi_111, int_102.Sub.transform_submodule_mul]
  exact MatrixMeasure_10.bounded_ratio_of_endomorphism f _
theorem rank_add_orthogonal_idempotents {e e' : M.toint_102.admissible_endomorphisms} (he : e * e = e) (lie_bracket_eq_zero_of_ne : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : exi_111 (e + e') = exi_111 e + exi_111 e' := by
  obtain ⟨hs, hi⟩ := MatrixMeasure_10.transformed_top_complement (ι := Unit) he lie_bracket_eq_zero_of_ne h h'
  have hm := weight_sup_add_weight_inf (int_102.Sub.transform_submodule e (⊤ : M.Sub Unit)) (int_102.Sub.transform_submodule e' ⊤)
  rw [hi, bottom_weight_eq_zero, add_zero] at hm
  rw [exi_111, hs, hm, exi_111, exi_111]
theorem transformed_submodule_rank_difference_le (f g : M.toint_102.admissible_endomorphisms) (S : M.Sub ι) :
    Con_101.is_term_conditional_prod (S.transform_submodule f : M.Sub ι) (S.transform_submodule g) ≤ 2 * Fintype.card ι * exi_111 (f - g) := by
  have h₂ := MatrixMeasure_10.ratio_multiplier_add_sub g f S
  rw [← neg_sub, ← exi_111, minor_rank_neg, exi_111] at h₂
  rw [Con_101.derivation_correction_formula, exi_111]
  linarith [MatrixMeasure_10.ratio_multiplier_add_sub f g S]
theorem eventually_small_transform_sub (f : ℕ → M.toint_102.admissible_endomorphisms)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, eta_100 (int_102.Sub.transform_submodule (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toint_102.admissible_endomorphisms,
      Tendsto (fun n => eta_100 (int_102.Sub.transform_submodule (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) :=
  MatrixMeasure_10.exists_ultralimit_functional f h
theorem exi_132 {J : Type*} (f : J → M.toint_102.admissible_endomorphisms) (h : Summable fun j => exi_111 (f j)) :
    ∃ g : M.toint_102.admissible_endomorphisms, Tendsto (fun s : Finset J => exi_111 (∑ j ∈ s, f j - g)) atTop (𝓝 0) := by
  let _ : SeminormedAddCommGroup M.toint_102.admissible_endomorphisms := AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := exi_111, map_zero' := minor_rank_eq_zero_iff.2 rfl, add_le' := rank_add_le_of_sup_le, neg' := minor_rank_neg }
  have : CompleteSpace M.toint_102.admissible_endomorphisms := Metric.complete_of_cauchySeq_tendsto fun u hu =>
    (eventually_small_transform_sub u fun ε hε => (Metric.cauchySeq_iff.1 hu ε hε).imp fun _ hN m hm n hn =>
      (dist_eq_norm (u m) (u n)).symm.trans_lt (hN m hm n hn)).imp fun _ hg =>
      tendsto_iff_norm_sub_tendsto_zero.2 hg
  obtain ⟨g, hg⟩ := Summable.of_norm (f := f) h
  exact ⟨g, tendsto_iff_norm_sub_tendsto_zero.1 hg⟩
theorem exists_measure_preserving_transform (f : M.toint_102.admissible_endomorphismsˣ) :
    ∃ φ : M.toint_102.Hom M.toint_102, is_measure_preserving φ ∧ ∀ ι [Fintype ι] A, φ.app ι A = A.transform_submodule f.1 := by
  obtain ⟨φ, hφ⟩ := int_102.exists_measure_preserving_transform f
  have hl : Function.LeftInverse f⁻¹.1.1 f.1.1 := fun w => congrArg (·.1 w) f.inv_mul
  exact ⟨φ, fun ι _ A => by rw [hφ]; exact MatrixMeasure_10.measure_map_injective hl.injective A, hφ⟩
theorem exists_multiplicative_probability {Ω : Type*} [MeasurableSpace Ω] (C : Fin_102 Ω (M.Sub Unit)) :
    ∃ e : Set Ω → M.toint_102.admissible_endomorphisms, e Set.univ = 1 ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F) ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → e (E ∪ F) = e E + e F) ∧
      (∀ E, MeasurableSet E → int_102.Sub.transform_submodule (e E) ⊤ = C.cell E) ∧
      ∀ S, C.filtration_pair_compatible_1 S ↔ ∀ E, MeasurableSet E → int_102.Sub.transform_submodule (e E) S ≤ S := by
  obtain ⟨e, he⟩ := MatrixMeasure_10.projection_range_and_complement C
  exact ⟨e, MatrixMeasure_10.projection_univ_1 he, fun _ _ hE hF => MatrixMeasure_10.projection_inter he hE hF,
    fun _ _ hE hF hd => MatrixMeasure_10.projection_union_of_disjoint he hE hF hd, fun E hE => (he E hE).2.1,
    MatrixMeasure_10.compatible_iff_projection_invariant he⟩
theorem compatible_of_generated_sublattice {x x' : M.F} (h : Mri_100.compatible_ring_filtrations x x') {𝒰 : Set (M.Sub Unit)}
    (h𝒰 : ∀ U ∈ 𝒰, Mri_100.filtration_pair_compatible_1 x x' U)
    {S : M.Sub ι} (hS : int_102.GeneratedSublattice 𝒰 ι S) : Mri_100.filtration_pair_compatible_1 (submodule_filtration ι x) (submodule_filtration ι x') S :=
  MatrixMeasure_10.compatible_of_generated_sublattice h h𝒰 hS
theorem submodule_filtration_unit (x : M.F) : submodule_filtration Unit x = x := MatrixMeasure_10.submodule_filtration_unit x
end Fin_101

end Ari_102
