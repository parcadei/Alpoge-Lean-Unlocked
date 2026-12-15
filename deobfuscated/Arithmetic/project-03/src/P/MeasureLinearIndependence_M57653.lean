import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm

theorem periodic_submodule_zero {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (Z : σ → augmented_index_sum) (p m : ℝ) (hm : 0 ≤ m) : PeriodicSubmodule S Z 0 0 0 p m := by
  refine ⟨∅, by simpa using hm, fun P hP _ E hE => ?_⟩
  have hζ := (S.moment_bounds_of_normalization P hP).smul E 0 0 hE.1
  simp only [_root_.smul_zero, MetricCone.zero_smul'] at hζ
  have hr := DenseRationalPlaceSystem.map_to_residue_field_smul_2 P (0 : ℝ≥0) (0 : A.M.F)
  simp only [MetricCone.zero_smul'] at hr
  simp [hζ, hr]

theorem measure_linear_independence : disjoint_blocks_core_compatibility_condition := by
  intro logarithmic_bound_data sequence_level_and_generated_sublattice A d n K hN σ _ _
  have hL := sequence_level_and_generated_sublattice K hN
  obtain ⟨-, -, -, -, -, -, -, -, -, paired_weight_condition_holds, finite_type_theorem, -, -, h_loc_14841, finite_property_of_residue_measure, -, -, -, -, -, -, h_loc_15496, -, -,
    h_loc_21854, h_loc_3369, -⟩ := logarithmic_bound_data.rep
  obtain ⟨-, -, -, -, -, -, -, -, h_arg_14052, -⟩ := logarithmic_bound_data.eventually_transfer_to_alg_closed_fields
  have hπ : 0 < K.π := hN.analytic_component_size.1
  have hμ : 0 ≤ K.μ := hN.first_scale_nonneg
  have finset_bound_1 : ∀ {Z : σ → augmented_index_sum} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e p m e' p' m' : ℝ},
      PeriodicSubmodule K.S Z a y e p m → e ≤ e' → p' ≤ p → m ≤ m' → PeriodicSubmodule K.S Z a y e' p' m' :=
    fun h he hp hm => finite_type_theorem K.S _ _ _ _ _ _ _ _ _ h he hp hm
  refine
    { mono := ?_, mv := ?_, off := ?_, box := ?_, smul := ?_, dist_segment_le_max := ?_, zero := ?_, ext := ?_, rescaled_level_condition := ?_ }
  · intro Z a y e e' i i' c c' h he hi hc
    exact ⟨hL.mono c c' y h.1 hc, finset_bound_1 h.2 he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ)⟩
  · intro Z a y e i c g hloc h
    exact ⟨(hL.mv g y h.1.1).2.2.1 c h.1,
      h_loc_14841 K.S Z (fun P E => K.S.ζ P E a) y e _ _ g h.2 (paired_weight_condition_holds K.S a).1 hloc⟩
  · intro Z Z' a y e i c hoff h
    refine ⟨h.1, ?_⟩
    have h' := finite_property_of_residue_measure K.S Z (fun P E => K.S.ζ P E a) y e _ _ Z' K.π h.2 hoff
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = (i : ℝ) * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro Z a b y y' e e' i c c' h h' hcc
    have hlo : K.S.wit_100 y := hL.low c y h.1 (le_trans (Nat.le_add_right c c') hcc)
    have h_loc_22453 : K.S.wit_100 y' := hL.low c' y' h'.1 (le_trans (Nat.le_add_left c' c) hcc)
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, ?_⟩
    exact finset_bound_1 (h_loc_21854 K.S Z a b y y' e e' _ _ _ h.2 h'.2 hlo h_loc_22453) (by linarith [hN.valuation_bound_le_one]) le_rfl
      (by push_cast; linarith [hN.prime_density_constant.2.1])
  · intro Z a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1) (Nat.mul_le_mul_right c (Nat.le_succ N)), ?_⟩
    have h' := h_loc_3369 K.S Z a y e _ _ (N : ℝ≥0) h.2
    rw [NNReal.coe_natCast] at h'
    have lie_103 : (0 : ℝ) ≤ N * c * K.μ := mul_nonneg (by positivity) hμ
    exact finset_bound_1 h' le_rfl le_rfl (by push_cast; linarith)
  · intro Z a y e i hs h
    refine ⟨hL.dist_segment_le_max y h.1.1 hs, ?_⟩
    have h' := h_loc_3369 K.S Z a y e _ _ (K.k : ℝ≥0) h.2
    rwa [NNReal.coe_natCast] at h'
  · intro Z i
    exact ⟨hL.zero, periodic_submodule_zero K.S Z _ _ (by simp)⟩
  · intro τ _ _ f Z a b y e i c hf hab hoff h
    refine ⟨h.1, h_loc_15496 K.S ⟨f, hf⟩ Z a y e _ _ ?_ hoff⟩
    have hb : (fun x : τ × Fin n => a (f x.1, x.2)) = b := funext fun x => hab x.1 x.2
    show PeriodicSubmodule K.S (Z ∘ f) (fun x : τ × Fin n => a (f x.1, x.2)) y e _ _
    rw [hb]
    exact h.2
  · intro Z a y e i c h
    have hs := h_arg_14052 K.S Z Z (fun P E => K.S.ζ P E a) y e _ _ 0 (fun _ => AddMonoidHom.id _) h.2
      (paired_weight_condition_holds K.S a).1 ⟨∅, by simp, fun P _ _ => ⟨fun x => ⟨x, rfl⟩, fun ω => rfl⟩⟩
    rwa [add_zero] at hs

end w_arith.E.RationalUltrascale
