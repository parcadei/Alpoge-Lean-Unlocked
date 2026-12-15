import P.HasBoundedResidueWeight_M97865
import P.LieEquationsBaseChange_M61824
import P.ExistsTranslateDistSq_M50402
import P.PrimeCongruence_M98300

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace has_residue_weight
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem smul_glued_coordinate (ok : AffineRelationSystem p (recursive_weight_bound U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (g : PrimeLocalAnalysis.residue_coordinate_space) {a : weighted_polynomial_submodule_of_lattice_pairs p m}
    (ha : matrix_absolute_value_condition_1 a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change a i) = S.G (recursive_weight_bound U) (m + 1) i (PrimeLocalAnalysis.prime_power_lift_condition_reindex g (exists_valuation_comparison_family ι a)) := by
  rw [S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg a i), S.gluing_component_eq_comparison ok.pf ha hi, (S.equivariant_filtration_of_le ok.pf hi).eqv g _ (uniformization_of_residue_condition ha)]

theorem open_affine_chart_condition (hU : IsOpen U) (hI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) {o : ℕ} (ι : ℕ ↪ ℕ) {a : weighted_polynomial_submodule_of_lattice_pairs p o}
    (ha : a 0 = 1) (N' : Sig_100 W.M) (hu : N'.up = S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)))
    (hd : N'.exi_145 = S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p o) 0)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, N'.local_approximation_bound p D c (S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le a)) := by
  obtain ⟨Ω, X, φ, hφ, e⟩ := S.indexed_lift_measure_bound hU hI ok o ι
  have hN : N' = (X.padic_value_prime_zpow 0).map hφ := Sig_100.ext
    (by rw [hu, ← e _ (.inl (Submodule.fg_span_singleton _)), ← X.padic_value_prime_zpow_up]; rfl)
    (by rw [hd, ← e _ (.inr (hyp_satisfies_condition _ _)), ← X.prime_power_component_eq_zeta]; rfl)
  obtain ⟨c, hc⟩ := X.single_support_of_eval_eq_one ha
  refine ⟨c, hc.mono fun D hD => ?_⟩
  rw [hN, ← e _ (.inl (Submodule.fg_span_singleton _))]
  exact (Sig_100.local_approximation_bound.local_approximation_map_iff hφ).2 (hD ())

end has_residue_weight

open has_residue_weight in
theorem eventually_local_approximation_of_witt_lift : has_residue_weight := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c coordinate_coefficient_family N' _ h_loc_10644 _ h_le_3876 h_arg_7687
  have hle : o + 1 ≤ m + 1 := ho
  set I := ({signed_matrix_term p o ι 1, signed_matrix_term p m ι 1} : Finset _)
  have h_loc_19242 : PrimeLocalAnalysis.siegel_uniformization_1 fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) ω) := by
    have := (lie_equations_uniformization (ι := ι) (l := 1) (m := m)).comp
      (PrimeLocalAnalysis.prime_condition_of_surjective (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (o + 1)))).toAddMonoidHom
        (ZMod.castHom_surjective (pow_dvd_pow p hle)))
    simp only [PrimeLocalAnalysis.prime_power_reduction_eq_cast_hom hle]
    exact this
  obtain ⟨g, hg, h_loc_6259⟩ := PrimeLocalAnalysis.conj (Z := exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o))
    (Z' := fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) ω)) (I := I)
    (depends_on_of_index_mem (by simp [I]))
    (fun _ _ h => congrArg (PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1)) (depends_on_of_index_mem (by simp [I]) h))
    (PrimeLocalAnalysis.FiniteMeasureModels.uniformizations_equivalent lie_equations_uniformization h_loc_19242)
  have hd : Disjoint {signed_matrix_term p o ι 0} I := Finset.disjoint_singleton_left.2 (by
    simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => zero_ne_one (ι.injective (congrArg Prod.snd e)),
      fun e => zero_ne_one (ι.injective (congrArg Prod.snd e))⟩)
  have h_loc_24125 : PrimeLocalAnalysis.prime_power_lift_condition_reindex g (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) = exists_valuation_comparison_family ι (lie_preservation_equations 0) :=
    discriminant_error_bound.exists_fixed_index_outside_finset.reindex_eq_self_of_depends_on_1 hg hd (depends_on_of_index_mem (Finset.mem_singleton_self _))
  set a : weighted_polynomial_submodule_of_lattice_pairs p o := lie_preservation_equations 0 + (p : ZMod (p ^ (o + 1))) ^ c • lie_preservation_equations 1
  have ha : a 0 = 1 := by simp [a]
  have hy : S.G (recursive_weight_bound U) (o + 1) (o + 1) (fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω + (p : ZMod (p ^ (m + 1))) ^ c *
      exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) ω)) = g • S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le a) := by
    rw [show map_aeval_eq_zero_of_ker_le a = homogeneous_gluing_base_change a (o + 1) from (gluing_at_succ a).symm, smul_glued_coordinate S ok ι g (primitive_of_coordinate_one ha) le_rfl]
    congr 1
    funext ω
    have e0 := congrFun h_loc_24125 ω
    have e1 := congrFun h_loc_6259 ω
    have specialize_integer_variables := congrFun h_loc_10644 ω
    simp only [PrimeLocalAnalysis.prime_power_lift_condition_reindex, Function.comp_apply] at e0 e1 specialize_integer_variables ⊢
    simp only [a, exists_valuation_comparison_family, PrimeLocalAnalysis.form_add_period, PrimeLocalAnalysis.gram_form_smul] at e0 e1 ⊢
    have hp : PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) ((p : ZMod (p ^ (m + 1))) ^ c) = (p : ZMod (p ^ (o + 1))) ^ c := by
      rw [PrimeLocalAnalysis.prime_power_reduction_eq_cast_hom hle, map_pow, map_natCast]
    rw [PrimeLocalAnalysis.residue_reduction_add hle, PrimeLocalAnalysis.reduce_prime_pow_mul hle, specialize_integer_variables, e0, e1, hp]
  have up := (discriminant_error_bound.weighted_chart_criterion p W Dg S U lam o hU hI ok ι 0 (o + 1) le_rfl).2 g I hg hd
  have exi_145 := (prime_congruence p W Dg S U lam o ι 0 hU hI ok).2 g I hg hd
  have hfix : N'.map (W.ratio_multiplier_eq g) = N' := Sig_100.ext (by show g • N'.up = N'.up; rw [h_le_3876]; exact up)
    (by show g • N'.exi_145 = N'.exi_145; rw [h_arg_7687]; exact exi_145)
  obtain ⟨c', hc'⟩ := open_affine_chart_condition S hU hI ok ι ha N' h_le_3876 h_arg_7687
  refine ⟨c', hc'.mono fun D hD => ?_⟩
  have key := (Sig_100.local_approximation_bound.local_approximation_map_iff (W.ratio_multiplier_eq g)).2 hD
  rw [hfix] at key
  rw [hy]
  exact key

end w_arith.AllDegreesForm_1.ExactFibreBounds
