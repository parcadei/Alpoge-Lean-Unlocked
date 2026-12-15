module
public import P.SquareCornerBounds_M08298
public import P.NegMulErrorBound_M48366
import P.IndependentFactorEstimate_M13521
import P.PairingSingletonEqIntegral_M94734
import P.BoundedMultiplierOfCellBounds_M26407
import P.ResidueWeightEqSucc_M71103
import P.FinitePolynomialSystemEstimate_M26091

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

def invariant_family_of_zero_projection {Γ : Type} [Fintype Γ] {V : characteristic_locus → Γ} (hV : siegel_uniformization_1 V) {u : w.A.M.F} (hu : bou_100 V u)
    (hm : u.mul_volume_ball_le_lintegral_of_circle_average = 0) : Inv_100 w Γ where
  Y := transport_along_observable V u
  eqv := (equivariant_extension_spec hV hu).1
  mean := fun E hE => by
    obtain ⟨g, rfl⟩ := siegel_uniformization_1.conj hV hE
    rw [residue_reindex_eq_smul hu g, (smul_preserves_invariants (W := w.A.toNormalizedMeasureAction) g u).2]
    exact hm
  fix := fun E hE => (equivariant_extension_spec hV hu).1.exists_base_coordinates_of_galois_stable_line hE

theorem bilinear_form_le_of_smul {u s v : w.A.M.F}
    (h : ∀ t : ℝ≥0, 0 < t → dist s (t • v) ≤ dist u (t • v)) : matrix_family_bilinear_form u v ≤ matrix_family_bilinear_form s v := by
  by_contra hlt
  push_neg at hlt
  set d := matrix_family_bilinear_form u v - matrix_family_bilinear_form s v with hd
  have has_matrix_derivative_at_ratio : 0 < d := by rw [hd]; linarith
  set t : ℝ≥0 := ⟨(isi_100 u ^ 2 + 1) / (2 * d), div_nonneg (by positivity) (by linarith)⟩ with ht
  have h_lt_269 : (0 : ℝ) < t := by simp only [ht, NNReal.coe_mk]; exact div_pos (by positivity) (by linarith)
  have h1 := h t (by exact_mod_cast h_lt_269)
  have h2 : dist s (t • v) ^ 2 ≤ dist u (t • v) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h1 2
  rw [MetricCone.dist_sq_eq_symm_integral, MetricCone.dist_sq_eq_symm_integral, MetricCone.matrix_family_bilinear_form_smul_right, MetricCone.matrix_family_bilinear_form_smul_right] at h2
  have h3 : (t : ℝ) * (2 * d) = isi_100 u ^ 2 + 1 := by
    show (isi_100 u ^ 2 + 1) / (2 * d) * (2 * d) = _
    exact div_mul_cancel₀ _ (mul_pos two_pos has_matrix_derivative_at_ratio).ne'
  have h4 : 0 ≤ isi_100 s ^ 2 := sq_nonneg _
  nlinarith

theorem residue_midpoint_dist_bound {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o))
    {y₀ : Inv_100 w (ZMod q × ZMod q')} {y : Inv_100 w (ZMod q)} {weighted_irreducibility_bounds : w.A.M.F} {ε ε' δ : ℝ}
    (hmid : dist ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd y₀).Y fun o => (Z o, X' o)) weighted_irreducibility_bounds ≤ ε)
    (hy : ∀ v : w.A.M.F, bou_100 Z v → v.mul_volume_ball_le_lintegral_of_circle_average = 0 → matrix_family_bilinear_form weighted_irreducibility_bounds v ≤ matrix_family_bilinear_form (y.Y Z) v + ε' * isi_100 v)
    (hxl : isi_100 (y.Y Z) ^ 2 - δ ≤ matrix_family_bilinear_form (y₀.Y fun o => (Z o, X' o)) (y.Y Z)) :
    dist (filtration_level_condition_bounded_filtration_map Z (y₀.Y fun o => (Z o, X' o))) (y.Y Z) ^ 2 ≤
      (ε + ε') * isi_100 (filtration_level_condition_bounded_filtration_map Z (y₀.Y fun o => (Z o, X' o))) + δ := by
  set V : characteristic_locus → ZMod q × ZMod q' := fun o => (Z o, X' o) with h_arg_13208
  have hV : siegel_uniformization_1 V := h_loc_11117
  have hp3 := uniform_pair_iff.mp (show siegel_uniformization_1 (exi_114 Z X') from h_loc_11117)
  have int_109 : siegel_uniformization_1 Z := hp3.1
  have hI : Indep Z X' := hp3.2.2
  set x := y₀.Y V with h_arg_1444
  set m := filtration_level_condition_bounded_filtration_map Z x with h_arg_5314
  set l := y.Y Z with h_arg_66
  have hx0 : x.mul_volume_ball_le_lintegral_of_circle_average = 0 := y₀.mean V hV
  have hp := closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2 x
  have h_loc_17113 : bou_100 Z m := hp.1
  have hm0 : m.mul_volume_ball_le_lintegral_of_circle_average = 0 := SiegelGeneratorStep.projection_zero_bounded_map (W := w.A.toNormalizedMeasureAction) Z hx0
  have h_loc_17006 : bou_100 Z l := y.fix Z int_109
  have hxm : matrix_family_bilinear_form x m = isi_100 m ^ 2 := hp.2.1
  have h_le_6518 : matrix_family_bilinear_form x l ≤ matrix_family_bilinear_form m l := hp.2.2.1 l h_loc_17006
  have h_subset_68 : bou_100 V m := h_loc_17113.mono (fun ω ω' e => congrArg Prod.fst e)
  have htV : ∀ t : ℝ≥0, bou_100 V (t • m) := fun t => (box_cone_and_is_closed_of_bounded_parameters V).1.smul t _ h_subset_68
  have htm : ∀ t : ℝ≥0, (t • m).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun t => by rw [Mri_100.residue_weight_eq_succ, hm0, mul_zero]
  have hinj : Function.Injective fun a : ZMod q × ZMod q' => (a.1, a.2) := fun a b e => by
    simpa using e
  have h_loc_17860 : ∀ t : ℝ≥0, (invariant_family_of_zero_projection hV (htV t) (htm t)).Y V = t • m := fun t =>
    (equivariant_extension_spec hV (htV t)).2
  have h_loc_15813 : ∀ t : ℝ≥0, (exists_annihilator_mod_principal 2 Prod.fst Prod.snd (invariant_family_of_zero_projection hV (htV t) (htm t))).Y V = t • m := by
    intro t
    refine (independent_factor_estimate 2 hinj (invariant_family_of_zero_projection hV (htV t) (htm t)) V hV hI
      ((box_cone_and_is_closed_of_bounded_parameters Z).1.smul t _ h_loc_17113) ((box_cone_and_is_closed_of_bounded_parameters X').1.zero) (htm t) projection_zero ?_).trans (h_loc_17860 t)
    rw [h_loc_17860 t, MetricCone.box_zero_eq_top]
  have h_loc_24452 : ∀ t : ℝ≥0, dist ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd y₀).Y V) (t • m) ≤ dist x (t • m) := by
    intro t
    have key : dist ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd y₀).Y V)
        ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd (invariant_family_of_zero_projection hV (htV t) (htm t))).Y V) ≤
        dist x ((invariant_family_of_zero_projection hV (htV t) (htm t)).Y V) := by
      show dist (mat_100 w.A.toNormalizedMeasureAction 2 ((square_corner_bounds_map 2 Prod.snd (square_corner_bounds_map 2 Prod.fst y₀)).Y V))
        (mat_100 w.A.toNormalizedMeasureAction 2 ((square_corner_bounds_map 2 Prod.snd (square_corner_bounds_map 2 Prod.fst (invariant_family_of_zero_projection hV (htV t) (htm t)))).Y V)) ≤ _
      refine (dist_local_mean_le (((square_corner_bounds_map 2 Prod.snd (square_corner_bounds_map 2 Prod.fst y₀)).fix V hV).parameter_condition_of_local hV.1)
        (((square_corner_bounds_map 2 Prod.snd (square_corner_bounds_map 2 Prod.fst (invariant_family_of_zero_projection hV (htV t) (htm t)))).fix V hV).parameter_condition_of_local hV.1) 2).trans ?_
      show dist ((x ⊞₂ _) ⊞₂ _) (((invariant_family_of_zero_projection hV (htV t) (htm t)).Y V ⊞₂ _) ⊞₂ _) ≤ _
      refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
      rw [dist_self, add_zero]
    rwa [h_loc_15813 t, h_loc_17860 t] at key
  have eval2_smul_of_is_homogeneous : matrix_family_bilinear_form x m ≤ matrix_family_bilinear_form ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd y₀).Y V) m :=
    bilinear_form_le_of_smul (fun t _ => h_loc_24452 t)
  have hlip : matrix_family_bilinear_form m ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd y₀).Y V) - matrix_family_bilinear_form m weighted_irreducibility_bounds ≤
      isi_100 m * dist ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd y₀).Y V) weighted_irreducibility_bounds := MetricCone.pairing_sub_le_dist_mul_norm _ _ _
  have h_loc_19254 : isi_100 m * dist ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd y₀).Y V) weighted_irreducibility_bounds ≤ isi_100 m * ε :=
    mul_le_mul_of_nonneg_left hmid (MetricCone.matrix_norm_nonneg m)
  have h_mem_436 : matrix_family_bilinear_form weighted_irreducibility_bounds m ≤ matrix_family_bilinear_form l m + ε' * isi_100 m := hy m h_loc_17113 hm0
  have hd := MetricCone.dist_sq_eq_symm_integral m l
  rw [MetricCone.matrix_family_pairing_comm m ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd y₀).Y V), MetricCone.matrix_family_pairing_comm m weighted_irreducibility_bounds] at hlip
  rw [MetricCone.matrix_family_pairing_comm l m] at h_mem_436
  nlinarith

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures
