import P.BihomogeneousAtlasHypotheses_M32477
set_option autoImplicit false

namespace ProjectiveVarieties_1.D
open MvPolynomial IsLocalRing
theorem differential_regularity_6.on {N : ℕ} {A B k : Type} [CommRing A] [CommRing B] [Field k] (ψ : A →+* B) (J : Ideal (is_polynomial_map N A)) (φ : B →+* k) (x : Fin N → k) : power_series_evaluation_condition (J.map (map ψ)) φ x ↔ power_series_evaluation_condition J (φ.comp ψ) x :=
  and_congr_right fun _ => (Ideal.map_le_iff_le_comap (f := map ψ) (I := J) (K := RingHom.ker (eval₂Hom φ x))).trans (forall₂_congr fun f _ => Eq.congr_left (eval₂_map ψ x φ f))
theorem valuation_ideal_of_finite_indices : BihomogeneousAtlasHypotheses → specialization_valuation_extension_condition → valuation_elimination_condition → polynomial_family_bound_of_fiberwise_presentation → ideal_equality_of_residue_equality → exists_exponential_integrability_bounds → uniform_projective_family_and_good_reduction := by
  rintro o exists_injective_matrix_extension ⟨c, -, hc⟩ trace_mul_nilpotent_eq_zero cut ge N d
  replace hc := hc (N + d)
  generalize c (N + d) = D at hc
  have cartan_type_d_apply : d ≤ D := (Nat.le_add_left d N).trans hc.1
  refine ⟨D, fun n a b K _ _ I m => ⟨((o.exists_bihomogeneous_coordinates N n K I).1 d a b m).2.2 _ cartan_type_d_apply, fun O ⟨g, cont_diff_at_smul_fderiv_apply⟩ => ⟨g, ?_⟩⟩⟩
  have m' : IntegralProjectiveFamily n d a b (move g I) := (o.ideal_field_of_smooth_hypersurface N n a b K I g).2 d m
  obtain ⟨G, e⟩ := (exists_injective_matrix_extension N D K O (move g I)).1
  have g1 := fun j => (e (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  have u : Ideal.span {f | f ∈ (move g I).comap (map O.subtype) ∧ f.IsHomogeneous D} = gen G := le_antisymm
    (Ideal.span_le.2 fun f v => Submodule.span_subset_span O _ _ ((e f).2 v)) (Ideal.span_mono (Set.range_subset_iff.2 g1))
  obtain ⟨rk, on⟩ := hc.2 N n d a b K O _ le_rfl m' cont_diff_at_smul_fderiv_apply _ G e
  obtain ⟨evr_100, -, blm_100, -⟩ := (o.gen N O _ G).2.2.2 _ (residue O)
  have st := cut N n d a b K O _ m' cont_diff_at_smul_fderiv_apply _ D G g1 (trace_mul_nilpotent_eq_zero N n _ _ _ (eval_eq_zero_of_aeval_eq_zero_of_indep (residue O) G) (((o.exists_bihomogeneous_coordinates N n O _).2 cont_diff_at_smul_fderiv_apply).2.1 _ (residue O)) (fun j => Ideal.mem_map_of_mem _ (g1 j).1) ((blm_100 _).1 rk)
    fun k _ φ x h => (differential_regularity_6.on _ _ φ x).2 (on k φ x ((differential_regularity_6.on _ _ φ x).1 (evr_100 ▸ h)))).2
  refine ⟨fun f => ?_, cont_diff_at_smul_fderiv_apply.integral, ge N n D a b K O _ (((o.exists_bihomogeneous_coordinates N n K _).1 d a b m').2.2 _ cartan_type_d_apply) cont_diff_at_smul_fderiv_apply _ G (fun j => (g1 j).2) rk st⟩
  rw [u]
  exact (SetLike.ext_iff.1 st f).symm
end ProjectiveVarieties_1.D
