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
  rw [isi_100, ← Fin_101.cone_map_zero φ h, (isometry_cone_map φ h).dist_eq, isi_100]

theorem related_matrix_images_map_iff {x : Ω.F} : RelatedMatrixImages (map_mem_cone_of_maps_generators φ h x) ↔ RelatedMatrixImages x := by
  rw [RelatedMatrixImages, RelatedMatrixImages, Fin_101.map_preserves_theta_level, local_scale_map]

theorem Cone.map_mem_cone_of_maps_generators {gen : Set Ω.F} {adjoint_mul_vec_eq_zero : Set M.F} (e : ∀ y ∈ gen, map_mem_cone_of_maps_generators φ h y ∈ adjoint_mul_vec_eq_zero) {y : Ω.F} (hy : Cone gen y) :
    Cone adjoint_mul_vec_eq_zero (map_mem_cone_of_maps_generators φ h y) := by
  induction hy with
  | gen hy => exact .gen (e _ hy)
  | zero => rw [Fin_101.cone_map_zero]; exact .zero
  | box _ _ a b => rw [Fin_101.map_binary_sum]; exact .box a b
  | smul c _ a => rw [Fin_101.map_cone_smul]; exact .smul c a

theorem cone_map_compatibility (a b c : Ω.F) :
    (fun v => map_mem_cone_of_maps_generators φ h (theta_triple_profile a b c v)) = theta_triple_profile (map_mem_cone_of_maps_generators φ h a) (map_mem_cone_of_maps_generators φ h b) (map_mem_cone_of_maps_generators φ h c) := by
  funext v
  simp only [theta_triple_profile, apply_ite (map_mem_cone_of_maps_generators φ h)]

theorem linear_relation_space_eq_of_compatible {N : Finset (OnePoint (padic_matrix_set_transform p))} {z z' : OnePoint (padic_matrix_set_transform p) → Ω.F}
    (e : linear_relation_space p N (fun v => map_mem_cone_of_maps_generators φ h (z v)) = linear_relation_space p N fun v => map_mem_cone_of_maps_generators φ h (z' v)) : linear_relation_space p N z = linear_relation_space p N z' :=
  weighted_atlas_transform.TranscendentalParameter.ext_of_fiber_eq _ _ fun s => (isometry_cone_map φ h).injective <| by
    rw [finite_fiber_map_eq_modification, finite_fiber_map_eq_modification, ← measure_hom_of_singleton_bounds, ← measure_hom_of_singleton_bounds, ← finite_fiber_map_eq_modification, ← finite_fiber_map_eq_modification, e]

omit [Fact p.Prime] in
theorem weighted_bound_span_finite {s : Set (weighted_polynomial_submodule_of_lattice_pairs p m)} (hs : s.Finite) : weighted_bound_condition (Submodule.span _ s : WeightedIrreducibilityBounds p m) :=
  .inl (Submodule.fg_span hs)

omit [Fact p.Prime] in
theorem fiber_residue_weight_bound (g : fib_100 p m) (s : ZMod (p ^ (m + 1))) : weighted_bound_condition (fiber_residue_data g s) := weighted_bound_span_finite (Set.toFinite _)

variable {κ : ℝ} {h_loc_4676 : WeightedIrreducibilityBounds p m → Ω.F} {ζ : WeightedIrreducibilityBounds p m → M.F} (e : ∀ N, weighted_bound_condition N → map_mem_cone_of_maps_generators φ h (h_loc_4676 N) = ζ N)
include e

theorem NormalizedWeightHypotheses.pull (mass : Ω.paired_integrals_eq_diagonal = M.paired_integrals_eq_diagonal) (z : NormalizedWeightHypotheses m κ ζ) : NormalizedWeightHypotheses m κ h_loc_4676 where
  mass := mass.trans z.mass
  pos := z.pos
  bot := (isometry_cone_map φ h).injective (by rw [e _ (.inl Submodule.fg_bot), z.bot, Fin_101.cone_map_zero])
  top := (isometry_cone_map φ h).injective (by rw [e _ (.inr finite_index_stabilizer_top), z.top, Fin_101.cone_map_zero])
  mod N N' a b := (isometry_cone_map φ h).injective <| by
    rw [Fin_101.map_binary_sum, Fin_101.map_binary_sum, e _ a, e _ b, e _ (a.ana_100 b), e _ (a.log_quadratic_bound b), z.mod N N' a b]
  pairing_eq_scaled_inf N N' a b := by rw [← Fin_101.map_preserves_bilinear_form_1 φ h, e _ (.inl a), e _ (.inl b), z.pairing_eq_scaled_inf N N' a b]
  bilinear_form_prime_submodules N N' a b := by rw [← Fin_101.map_preserves_bilinear_form_1 φ h, e _ (.inl a), e _ (.inr b), z.bilinear_form_prime_submodules N N' a b]
  bilinear_form_eq_profile_mul_join N N' a b := by rw [← Fin_101.map_preserves_bilinear_form_1 φ h, e _ (.inr a), e _ (.inr b), z.bilinear_form_eq_profile_mul_join N N' a b]

theorem etale_chart_pair_compatibility (g : fib_100 p m) {y : Ω.F} (hy : Cone (h_loc_4676 '' {N | MatrixSplittingConditions g N}) y) :
    Cone (ζ '' {N | MatrixSplittingConditions g N}) (map_mem_cone_of_maps_generators φ h y) :=
  hy.map_mem_cone_of_maps_generators φ h (by rintro _ ⟨N, hN, rfl⟩; exact ⟨N, hN, (e N hN.weighted_bound_of_irreducibility).symm⟩)

theorem FlatNormalSpectralCones.pull (mass : Ω.paired_integrals_eq_diagonal = M.paired_integrals_eq_diagonal) (z : FlatNormalSpectralCones m κ ζ) : FlatNormalSpectralCones m κ h_loc_4676 where
  toNormalizedWeightHypotheses := z.toNormalizedWeightHypotheses.pull φ h e mass
  flat g :=
    { zero := .zero
      smul := fun a _ hx => .smul a hx
      box := fun _ hx _ hy => .box hx hy
      add := fun x hx y hy w hw => by
        rw [← Fin_101.map_preserves_bilinear_form_1 φ h, ← Fin_101.map_preserves_bilinear_form_1 φ h w x, ← Fin_101.map_preserves_bilinear_form_1 φ h w y, Fin_101.map_binary_sum]
        exact (z.flat g).add _ (etale_chart_pair_compatibility φ h e g hx) _ (etale_chart_pair_compatibility φ h e g hy) _ (etale_chart_pair_compatibility φ h e g hw) }
  normal g y hy := (related_matrix_images_map_iff φ h).1 (z.normal g _ (etale_chart_pair_compatibility φ h e g hy))
  base g := by
    refine linear_relation_space_eq_of_compatible φ h ?_
    rw [cone_map_compatibility, cone_map_compatibility, e _ (fiber_residue_weight_bound g 0), e _ (fiber_residue_weight_bound g 1), e _ (weighted_bound_span_finite (Set.finite_singleton _)),
      e _ (weighted_bound_span_finite (Set.finite_singleton _)), e _ (weighted_bound_span_finite (Set.finite_singleton _))]
    exact z.base g
  residue_condition_1 g s := by
    refine (isometry_cone_map φ h).injective ?_
    rw [← measure_hom_of_singleton_bounds, cone_map_compatibility, Fin_101.map_binary_sum, e _ (fiber_residue_weight_bound g _), e _ (fiber_residue_weight_bound g _),
      e _ (weighted_bound_span_finite (Set.finite_singleton _)), e _ (weighted_bound_span_finite (Set.finite_singleton _)),
      e _ (weighted_bound_span_finite (Set.toFinite _))]
    exact z.residue_condition_1 g s

end Ari_102.Pri_101
