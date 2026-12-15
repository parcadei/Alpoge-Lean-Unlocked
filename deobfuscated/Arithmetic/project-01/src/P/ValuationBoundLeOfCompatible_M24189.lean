import P.ExistsGeometricBoundOfGenerators_M57893
import P.MRingComplexityFiltration_M47911

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.L
open Matrix Module
open Complex Filter Topology
variable {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {x y b : complex_coordinate_condition D.n ℝ}

variable (D y) in
def complexify_coordinates_1 : complex_coordinate_condition D.n ℝ →ₗ[ℝ] complex_coordinate_condition D.n ℂ where
  toFun := Lie.hermitian_pairing_eq_twice_norm_sq D.L y
  map_add' a b := funext fun i => by simp [Lie.hermitian_pairing_eq_twice_norm_sq, Lie.exists_integral_commutator_expansion, block_mem_lie_algebra_iff, mulVec_add]; ring
  map_smul' t a := funext fun i => by simp [Lie.hermitian_pairing_eq_twice_norm_sq, Lie.exists_integral_commutator_expansion, block_mem_lie_algebra_iff, mulVec_smul]; ring
theorem hermitian_pairing_re (b : complex_coordinate_condition D.n ℝ) (i) : (Lie.hermitian_pairing_eq_twice_norm_sq D.L y b i).re = b i := by
  simp [Lie.hermitian_pairing_eq_twice_norm_sq, block_mem_lie_algebra_iff]
theorem hermitian_pairing_injective : Function.Injective (Lie.hermitian_pairing_eq_twice_norm_sq D.L y) :=
  fun a b e => funext fun i => by rw [← hermitian_pairing_re (y := y) a, e, hermitian_pairing_re]
theorem complex_structure_mul_vec (u v : complex_coordinate_condition D.n ℝ) : D.complex_structure_intertwine y *ᵥ (block_mem_lie_algebra_iff u + I • block_mem_lie_algebra_iff v) = block_mem_lie_algebra_iff (ad D.L ℝ y *ᵥ u) + I • block_mem_lie_algebra_iff (ad D.L ℝ y *ᵥ v) := by
  rw [mulVec_add, mulVec_smul, IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification, ← complexify_mul_vec_1, ← complexify_mul_vec_1]
theorem pm_mul_vec_eq_self (h : y ∈ D.X) (a : b ∈ D.pp y) : D.pm y *ᵥ Lie.hermitian_pairing_eq_twice_norm_sq D.L y b = Lie.hermitian_pairing_eq_twice_norm_sq D.L y b := by
  rw [IsHypersurfacePresentation.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, Lie.hermitian_pairing_eq_twice_norm_sq, Lie.exists_integral_commutator_expansion, complex_structure_mul_vec, complex_structure_mul_vec, ad_sq_eq_neg h a,
    mulVec_neg]
  exact funext fun i => Complex.ext (by simp [block_mem_lie_algebra_iff]; ring) (by simp [block_mem_lie_algebra_iff]; ring)
theorem exists_nearby_lie_point (hc : Lie.bounded_convex_lie_chart_laws) (co : Lie.matrix_extension_property) (ch : N.analytic_matrix_condition_17) (h : y ∈ D.X) {O} (hO : O ∈ 𝓝[D.X] y) (a : b ∈ D.pp y) :
    ∃ x ∈ O, x ∈ D.X ∧ ∀ W, Lie.Sub D.L W → (∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) → (x - y ∈ W ↔ b ∈ W) := by
  obtain ⟨shifted_commutator_sandwich_eq_zero, -, -, -, -, -, mul_106⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h)
  have e : D.co y y = (0 : ℝ) • complexify_coordinates_1 D y b := by
    rw [IsHypersurfacePresentation.co, show D.pm y *ᵥ block_mem_lie_algebra_iff y = 0 by rw [IsHypersurfacePresentation.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec,
      IsHypersurfacePresentation.complex_structure_intertwine, ad_mul_vec_self_1, mulVec_zero, smul_zero, sub_zero, smul_zero], mulVec_zero, smul_zero, zero_smul]
  have t : Tendsto (fun t : ℝ => t • complexify_coordinates_1 D y b) (𝓝[≠] 0) (𝓝[{ξ | D.pm y *ᵥ ξ = ξ}] D.co y y) :=
    tendsto_nhdsWithin_iff.2 ⟨e ▸ ((continuous_id.smul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds,
      .of_forall fun t => map_smul (complexify_coordinates_1 D y) t b ▸ pm_mul_vec_eq_self h ((D.pp y).smul_mem t a)⟩
  obtain ⟨t, ⟨x, ⟨x1, deformed_anticommutator⟩, cubic_parameter_bound⟩, t0⟩ := ((t.eventually_mem ((((ch D).1 y h).2 y h).2.2.2 _
    (inter_mem hO self_mem_nhdsWithin))).and self_mem_nhdsWithin).exists
  obtain ⟨c, c1, rfl⟩ := shifted_commutator_sandwich_eq_zero.surjOn ((co D y h).1.ge deformed_anticommutator)
  obtain rfl := hermitian_pairing_injective ((((co D y h).2.2 c c1).1.symm.trans cubic_parameter_bound).trans (map_smul (complexify_coordinates_1 D y) t b).symm)
  exact ⟨_, x1, deformed_anticommutator, fun W w w' => ((mul_106 _ c1).2.2 W w w').trans (W.smul_mem_iff t0)⟩
theorem quadratic_form_neg (h : y ∈ D.X) {w : complex_coordinate_condition D.n ℝ} (wei_121 : w ≠ 0) :
    w ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ (w + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ w) < 0 := by
  have := (connectedComponentIn_subset _ _ h).2.dotProduct_mulVec_pos wei_121
  rwa [star_trivial, neg_mulVec, dotProduct_neg, neg_pos, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two,
    ← mulVec_mulVec] at this
theorem valuation_bound_le_of_compatible (h : D.lie_subspace_compatible U y) (a : x ∈ D.X) : D.dyadic_quadratic_valuation_bound U x ≤ D.dyadic_quadratic_valuation_bound U y := by
  refine Nat.div_le_div_right (LinearMap.finrank_le_finrank_of_injective (f := (ad D.L ℝ y).mulVecLin.restrict
    fun z c => ⟨ad_mem_of_mem_derivation_residue h.2.2 z c.1, z, rfl⟩) ((injective_iff_map_eq_zero _).2 fun z e => Subtype.ext
      (by_contra fun z0 => ?_)))
  have h1 := quadratic_form_neg h.1 z0
  have h2 := quadratic_form_neg a z0
  rw [show ad D.L ℝ y *ᵥ z.1 = 0 from congrArg Subtype.val e, mulVec_zero, smul_zero, add_zero] at h1
  rw [ad_sq_eq_neg a z.2.2, two_smul, add_neg_cancel_left, mulVec_neg, dotProduct_neg] at h2
  linarith
theorem lie_subspace_compatibility_transfer (h : D.lie_subspace_compatible U y) (a : x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y) : D.lie_subspace_compatible U x := ⟨a.1, h.2.1, fun z c => by
  rw [← sub_add_cancel x y, ad_add_3, add_mulVec]
  exact add_mem (lie_sub_of_sub h.2.1 _ a.2 _ (rational_cast_mem_real_span c)) (h.2.2 z c)⟩
theorem analytic_sequence_mono (hc : Lie.bounded_convex_lie_chart_laws) (co : Lie.matrix_extension_property) {V : RootCorootAxioms D.n} (h : D.lie_subspace_compatible U y) (h' : D.lie_subspace_compatible V y) (l : derivation_residue_set U ⊓ D.pp y ≤ derivation_residue_set V) :
    D.analytic_sequence_of_auxiliary_hypotheses U y ⊆ D.analytic_sequence_of_auxiliary_hypotheses V y := by
  intro x a
  obtain ⟨b, evr_100, blm_100⟩ := exists_geometric_bound_of_generators hc co h.1 a.1
  exact ⟨a.1, (blm_100 _ (lie_sub_of_sub h'.2.1) (ad_mem_of_mem_derivation_residue h'.2.2)).2 (l ⟨(blm_100 _ (lie_sub_of_sub h.2.1) (ad_mem_of_mem_derivation_residue h.2.2)).1 a.2, evr_100⟩)⟩

theorem polynomial_continuity_of_lie_extension (hc : Lie.bounded_convex_lie_chart_laws) (co : Lie.matrix_extension_property) (ch : N.analytic_matrix_condition_17) : F.polynomial_continuity_condition_17 := by
  refine fun D U y h => ⟨fun x a => ⟨lie_subspace_compatibility_transfer h a, (valuation_bound_le_of_compatible h a.1).antisymm (valuation_bound_le_of_compatible (lie_subspace_compatibility_transfer h a) h.1)⟩, fun V h' s => ?_,
    fun O 𝒳 def_101 ist_100 f k s => ?_⟩
  · have l : derivation_residue_set U ⊓ D.pp y ≤ derivation_residue_set V ⊓ D.pp y := fun b a => by
      obtain ⟨x, -, x1, deformed_anticommutator⟩ := exists_nearby_lie_point hc co ch h.1 univ_mem a.2
      exact ⟨(deformed_anticommutator _ (lie_sub_of_sub h'.2.1) (ad_mem_of_mem_derivation_residue h'.2.2)).1 (s ⟨x1, (deformed_anticommutator _ (lie_sub_of_sub h.2.1) (ad_mem_of_mem_derivation_residue h.2.2)).2 a.1⟩).2, a.2⟩
    exact ⟨Nat.div_le_div_right (Submodule.finrank_mono l), fun c => s.antisymm (analytic_sequence_mono hc co h' h
      ((Submodule.eq_of_le_of_finrank_le l (by rw [finrank_residue_inf_plane h, finrank_residue_inf_plane h']; omega)).ge.trans inf_le_left))⟩
  classical
  choose! V z shifted_commutator_sandwich_eq_zero mul_106 using k
  have n : ∀ S ∈ 𝒳, y ∈ S → D.lie_subspace_compatible (V S) y ∧ S = D.analytic_sequence_of_auxiliary_hypotheses (V S) y := fun S a c =>
    have m := (mul_106 S a).le c
    ⟨lie_subspace_compatibility_transfer (shifted_commutator_sandwich_eq_zero S a) m, (mul_106 S a).trans (Set.ext fun x => and_congr_right' (by
      rw [← sub_add_sub_cancel x y, Submodule.add_mem_iff_left _ m.2]))⟩
  have e : ∀ᶠ x in 𝓝 y, ∀ S ∈ 𝒳, x ∈ S → y ∈ S := (eventually_all_finite f).2 fun S a => by
    by_cases c : y ∈ S
    · exact .of_forall fun _ _ => c
    · exact (((derivation_residue_set (V S)).closed_of_finiteDimensional.preimage (continuous_sub_right (z S))).isOpen_compl.eventually_mem
        fun m => c ((mul_106 S a).ge ⟨h.1, m⟩)).mono fun x m m' => (m ((mul_106 S a).le m').2).elim
  obtain ⟨S, a, c⟩ := Finset.mem_image.1 (Subspace.top_mem_of_biUnion_eq_univ (s := (f.toFinset.filter (y ∈ ·)).image
    fun S => (derivation_residue_set (V S)).comap (derivation_residue_set U ⊓ D.pp y).subtype) (Set.eq_univ_of_forall fun b => by
      obtain ⟨x, ⟨x0, cubic_parameter_bound⟩, x1, deformed_anticommutator⟩ := exists_nearby_lie_point hc co ch h.1 (mem_nhdsWithin_of_mem_nhds (inter_mem (def_101.mem_nhds ist_100) e)) b.2.2
      obtain ⟨S, a, c⟩ := s ⟨x0, x1, (deformed_anticommutator _ (lie_sub_of_sub h.2.1) (ad_mem_of_mem_derivation_residue h.2.2)).2 b.2.1⟩
      obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := n S a (cubic_parameter_bound S a c)
      exact Set.mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨f.mem_toFinset.2 a, cubic_parameter_bound S a c⟩),
        (deformed_anticommutator _ (lie_sub_of_sub n1.2.1) (ad_mem_of_mem_derivation_residue n1.2.2)).1 (power_growth_estimate_of_le_pow.le c).2⟩))
  rw [Finset.mem_filter, f.mem_toFinset] at a
  exact ⟨S, a.1, (analytic_sequence_mono hc co h (n S a.1 a.2).1 (Submodule.comap_subtype_eq_top.1 c)).trans (n S a.1 a.2).2.ge⟩

end finite_scale_index.L
