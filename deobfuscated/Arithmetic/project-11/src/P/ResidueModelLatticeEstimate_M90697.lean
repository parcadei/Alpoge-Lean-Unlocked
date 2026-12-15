import P.AdmissibleScale_M54950

open Filter
open scoped NNReal
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone
open w_arith.Pri_100 (Ari_100 hom_200 eval_append_rename_right)
open w_arith.E.PrimePowerResidues (residue_model_condition_1 BoundedAdjointLattice PairedFiltrationBreakpoints degree_height_condition)

namespace admissible_scale_prime_residue_criterion

variable [K : Ari_100] {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n : ℕ} {s : Sc} [Pri_100.has_normalized_inverse_data (n : ℝ)]
  [Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ)] [Pri_100.has_normalized_inverse_data C]

theorem residue_model_lattice_estimate (num : PrimePowerResidues.residue_configuration_condition_1) (zero : PrimePowerResidues.residue_count_condition) (succ : PrimePowerResidues.degree_height_successor_step)
    (small : PrimePowerResidues.exists_rational_compatible_reduction_lift) (𝒮 : w_arith.Pri_100.Inv_100 A n 10 s) (hA : d.UniformBoxBounds C) (adm : BoundedAdjointLattice n 6 s)
    (h_arg_627 : ∀ p, residue_model_condition_1 (𝒮 p)) {j : ℕ} (hj : j ≤ n) (V : characteristic_locus → ℤ) (hV : EncodingSizeBounds s n 10 V)
    (sz : ∀ ω, |(V ω : ℝ)| ≤ s.hom_100 n 10 (ex n j)) :
    ∃ y, IsRat d y (hom_200 s + 1) (s.lam ^ 256) ∧ w_arith.Pri_100.CompatibleReductionLift 𝒮 (eval_append_rename_right s 6) (eval_append_rename_right s 6) y (fun p => (𝒮 p).T.G j) V := by
  have pos := w_arith.Pri_100.eventually_iff_affine_relations.1 w_arith.Pri_100.eventually_scale_bounds s adm.ok
  have e : ((s.height_one_prime_weight : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have low : ∀ p, ∃ (D : CommonMeasureFamily (𝒮 p).W) (L : FiltrationBreakpoints D (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.height_one_prime_weight), ∀ j, (𝒮 p).T.G j = (L.G j).up n :=
    fun p => by rw [e]; exact h_arg_627 p
  choose D L link using low
  let T : PairedFiltrationBreakpoints 6 𝒮 := ⟨D, L, fun p => (exists_additive_lp_isometry (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → degree_height_condition d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  exact small T hA adm j hj (all j j le_rfl hj) V hV sz

end admissible_scale_prime_residue_criterion

theorem prime_residue_test : admissible_scale_prime_residue_criterion := by
  intro num zero succ small K A d C n s _ _ _ 𝒮 hA adm h_arg_627 j hj z hz hz'
  have facts := w_arith.Pri_100.eventually_iff_affine_relations.1 ((w_arith.Pri_100.eventually_siegel_family_estimate (n := n) hA (le_refl 10)).and
    ((w_arith.Pri_100.encoding_size_of_weight_bound n (C₀ := 10) (by omega)).and ((w_arith.Pri_100.eventually_pairing_and_power_bounds n (C₀ := 10) (by omega)).and
    ((w_arith.Pri_100.eventually_scale_multiple_le 1 6 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (by have := adm.exponent; omega)).and
    (w_arith.Pri_100.eventually_pos_and_antitone.and (w_arith.Pri_100.eventually_le_scale 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)))))))) s adm.ok
  obtain ⟨trace_bound_of_entry_bounds, lie_representation_subquotient, ⟨hΔ, -, hbase⟩, hti, ⟨pos, -⟩, blo_104⟩ := facts
  have hL := exp_satisfies_measure_bound (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.exists_valuation_adapted_coordinates n 10 := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := 10) blo_104])) (one_le_pow₀ blo_104)) hbase
  have size : Real.exp z ≤ s.hom_100 n 10 (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.FinitePlacePairing n 10) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.exists_valuation_adapted_coordinates n 10 : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.FinitePlacePairing, Real.exp_log (by linarith)]
      _ ≤ (s.exists_valuation_adapted_coordinates n 10 : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := admissible_scale_prime_residue_criterion.residue_model_lattice_estimate num zero succ small 𝒮 hA adm h_arg_627 hj _ (lie_representation_subquotient z _ hz hL)
    fun ω => (sized_mono_1 (by linarith) 0 ω).trans size
  exact trace_bound_of_entry_bounds 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.equivariant_filtration_of_le j hj).eqv, (𝒮 p).T.g_mono_of_inseparable_residue_comparison j hj⟩) hz hL hy hl
    (by linarith [pos 6]) (by linarith)

end w_arith.E.PrimeResidueEstimates
