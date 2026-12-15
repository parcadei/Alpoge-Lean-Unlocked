module
public import P.AdjointRelationOfTraceSqEq_M12741
public import P.MapPreservesBilinearForm_M69934

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone PrimeLocalAnalysis Fin_101
variable {p m : ℕ} [Fact p.Prime] {Ω M : Fin_101.{0} (padic_matrix_set_transform p)} (φ : Ω.toint_102.Hom M.toint_102)
  (h : ∀ A : Ω.Sub Unit, eta_100 (M := M) (φ.app Unit A) = eta_100 A)

theorem local_scale_map (x : Ω.F) : isi_100 (map_mem_cone_of_maps_generators φ h x) = isi_100 x := by
  rw [isi_100, isi_100, ← (isometry_cone_map φ h).dist_eq x 0, Fin_101.cone_map_zero]

theorem related_matrix_images_map_iff {x : Ω.F} : RelatedMatrixImages (map_mem_cone_of_maps_generators φ h x) ↔ RelatedMatrixImages x := by
  rw [RelatedMatrixImages, RelatedMatrixImages, Fin_101.map_preserves_theta_level, local_scale_map]

theorem Cone.map_mem_cone_of_maps_generators {gen : Set Ω.F} {adjoint_mul_vec_eq_zero : Set M.F} (e : ∀ y ∈ gen, map_mem_cone_of_maps_generators φ h y ∈ adjoint_mul_vec_eq_zero)
    {y : Ω.F} (hy : Cone gen y) : Cone adjoint_mul_vec_eq_zero (map_mem_cone_of_maps_generators φ h y) := by
  induction hy with
  | gen hg => exact .gen (e _ hg)
  | zero => exact Fin_101.cone_map_zero φ h ▸ .zero
  | box _ _ ih ih' => exact Fin_101.map_binary_sum φ h _ _ ▸ .box ih ih'
  | smul c _ ih => exact Fin_101.map_cone_smul φ h c _ ▸ .smul c ih

theorem cone_map_compatibility (a b c : Ω.F) :
    (fun v => map_mem_cone_of_maps_generators φ h (theta_triple_profile a b c v)) = theta_triple_profile (map_mem_cone_of_maps_generators φ h a) (map_mem_cone_of_maps_generators φ h b) (map_mem_cone_of_maps_generators φ h c) := by
  ext1 v; unfold theta_triple_profile; split_ifs <;> rfl

theorem linear_relation_space_eq_of_compatible {N : Finset (OnePoint (padic_matrix_set_transform p))} {z z' : OnePoint (padic_matrix_set_transform p) → Ω.F}
    (e : linear_relation_space p N (fun v => map_mem_cone_of_maps_generators φ h (z v)) = linear_relation_space p N fun v => map_mem_cone_of_maps_generators φ h (z' v)) :
    linear_relation_space p N z = linear_relation_space p N z' := by
  refine weighted_atlas_transform.TranscendentalParameter.ext_of_fiber_eq _ _ fun s => (isometry_cone_map φ h).injective ?_
  simpa only [finite_fiber_map_eq_modification, measure_hom_of_singleton_bounds] using congrArg (weighted_atlas_transform.TranscendentalParameter.exi_113 · s) e

omit [Fact p.Prime] in
theorem weighted_bound_span_finite {s : Set (weighted_polynomial_submodule_of_lattice_pairs p m)} (hs : s.Finite) : weighted_bound_condition (Submodule.span _ s : WeightedIrreducibilityBounds p m) :=
  Or.inl (Submodule.fg_def.2 ⟨s, hs, rfl⟩)

omit [Fact p.Prime] in
theorem fiber_residue_weight_bound (g : fib_100 p m) (s : ZMod (p ^ (m + 1))) : weighted_bound_condition (fiber_residue_data g s) :=
  weighted_bound_span_finite ((Set.finite_singleton _).insert _)

variable {κ : ℝ} {h_loc_4676 : WeightedIrreducibilityBounds p m → Ω.F} {ζ : WeightedIrreducibilityBounds p m → M.F}
  (e : ∀ N, weighted_bound_condition N → map_mem_cone_of_maps_generators φ h (h_loc_4676 N) = ζ N)
include e

private theorem pull_eq_reindexed_family {N : WeightedIrreducibilityBounds p m} (hN : weighted_bound_condition N) {y : Ω.F} (hy : ζ N = map_mem_cone_of_maps_generators φ h y) :
    h_loc_4676 N = y :=
  (isometry_cone_map φ h).injective ((e N hN).trans hy)

private theorem matrix_family_bilinear_form_eq {N N' : WeightedIrreducibilityBounds p m} (hN : weighted_bound_condition N) (hN' : weighted_bound_condition N') :
    matrix_family_bilinear_form (h_loc_4676 N) (h_loc_4676 N') = matrix_family_bilinear_form (ζ N) (ζ N') := by
  rw [← e N hN, ← e N' hN', Fin_101.pairing_map_map]

private theorem cone_map_span_generators (s : Set (weighted_polynomial_submodule_of_lattice_pairs p m)) [Finite s] :
    map_mem_cone_of_maps_generators φ h (h_loc_4676 (Submodule.span _ s)) = ζ (Submodule.span _ s) :=
  e _ (weighted_bound_span_finite (Set.toFinite s))

theorem NormalizedWeightHypotheses.pull (mass : Ω.paired_integrals_eq_diagonal = M.paired_integrals_eq_diagonal) (z : NormalizedWeightHypotheses m κ ζ) : NormalizedWeightHypotheses m κ h_loc_4676 where
  mass := mass.trans z.mass
  pos := z.pos
  bot := pull_eq_reindexed_family φ h e (.inl Submodule.fg_bot) (z.bot.trans (Fin_101.cone_map_zero φ h).symm)
  top := pull_eq_reindexed_family φ h e (.inr finite_index_stabilizer_top) (z.top.trans (Fin_101.cone_map_zero φ h).symm)
  mod N N' hN hN' := (isometry_cone_map φ h).injective <| by
    rw [Fin_101.map_binary_sum, Fin_101.map_binary_sum, e N hN, e N' hN', e _ (hN.ana_100 hN'), e _ (hN.log_quadratic_bound hN')]
    exact z.mod N N' hN hN'
  pairing_eq_scaled_inf N N' hN hN' := (matrix_family_bilinear_form_eq φ h e (.inl hN) (.inl hN')).trans (z.pairing_eq_scaled_inf N N' hN hN')
  bilinear_form_prime_submodules N C hN hC := (matrix_family_bilinear_form_eq φ h e (.inl hN) (.inr hC)).trans (z.bilinear_form_prime_submodules N C hN hC)
  bilinear_form_eq_profile_mul_join C C' hC hC' := (matrix_family_bilinear_form_eq φ h e (.inr hC) (.inr hC')).trans (z.bilinear_form_eq_profile_mul_join C C' hC hC')

theorem etale_chart_pair_compatibility (g : fib_100 p m) {y : Ω.F} (hy : Cone (h_loc_4676 '' {N | MatrixSplittingConditions g N}) y) :
    Cone (ζ '' {N | MatrixSplittingConditions g N}) (map_mem_cone_of_maps_generators φ h y) := by
  refine Cone.map_mem_cone_of_maps_generators φ h ?_ hy
  rintro _ ⟨N, hN, rfl⟩
  exact ⟨N, hN, (e N hN.weighted_bound_of_irreducibility).symm⟩

theorem FlatNormalSpectralCones.pull (mass : Ω.paired_integrals_eq_diagonal = M.paired_integrals_eq_diagonal) (z : FlatNormalSpectralCones m κ ζ) : FlatNormalSpectralCones m κ h_loc_4676 where
  toNormalizedWeightHypotheses := NormalizedWeightHypotheses.pull φ h e mass z.toNormalizedWeightHypotheses
  flat g :=
    { zero := .zero
      smul a _ := .smul a
      box _ hx _ := .box hx
      add _ hx _ hy _ hw := by
        simpa only [← Fin_101.map_binary_sum, Fin_101.pairing_map_map] using (z.flat g).add _
          (etale_chart_pair_compatibility φ h e g hx) _ (etale_chart_pair_compatibility φ h e g hy) _ (etale_chart_pair_compatibility φ h e g hw) }
  normal g y hy := (related_matrix_images_map_iff φ h).1 (z.normal g _ (etale_chart_pair_compatibility φ h e g hy))
  base g := linear_relation_space_eq_of_compatible φ h <| by
    simpa only [cone_map_compatibility, fiber_residue_data, cone_map_span_generators φ h e] using z.base g
  residue_condition_1 g s := (isometry_cone_map φ h).injective <| by
    simpa only [← measure_hom_of_singleton_bounds, cone_map_compatibility, Fin_101.map_binary_sum, fiber_residue_data, cone_map_span_generators φ h e] using
      z.residue_condition_1 g s

end Ari_102.Pri_101
