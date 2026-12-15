import P.RadicalModuleHypotheses_M20782

noncomputable section

open MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1

namespace prime_local_pairing_lower_bounds

theorem up {N n a : ℕ} {L k : Type} [CommRing L] [Field k] {e : ℕ} (f : ℕ) {δ : map_111 N n a L} {φ : L →+* k}
    {x : Fin N → k} {w : Fin (n + 1) → Fin N → k} {c : k} (h : Val e δ φ x w c) :
    Val (e + f) (fun l S => X l ^ f * δ l S) φ x w c := by
  intro l S
  rw [eval₂_mul, eval₂_pow, eval₂_X, h l S]
  ring

theorem exists_rescaled_parameter_bounds (exists_map_of_projective_relations : RadicalIdealCriteria) (vb : nonzero_val_witness_condition) (hc : number_field_ideal_hypothesis_2) {N n d a b e f : ℕ} {L : Type} [Field L] {J : Ideal (is_polynomial_map N L)}
    {β δ : map_111 N n a L} (hs : exists_nsmul_mem_lattice_span J = J) (hM : IntegralProjectiveFamily n d a b J) (h1 : ExponentialIntegrabilityBounds n a b e J β)
    (h2 : ExponentialIntegrabilityBounds n a b f J δ) : ∃ c₀ : L, ∀ (k : Type) [Field k] (φ : L →+* k) x w c c', power_series_evaluation_condition J φ x →
      LinearIndependent k w → Val e β φ x w c → Val f δ φ x w c' → c' = φ c₀ * c := by
  obtain ⟨P, hP, hPJ, -⟩ := hM.integral L (RingHom.id L)
  have local_valuation_transfer_of_variable_family : (map (RingHom.id L) : is_polynomial_map N L →+* is_polynomial_map N L) = RingHom.id _ := RingHom.ext map_id
  rw [local_valuation_transfer_of_variable_family, Ideal.map_id] at hPJ
  have h_iff_46 : ∀ p, p ∈ P ↔ p ∈ J := fun p => by
    rw [hPJ]
    conv_rhs => rw [← hs]
    rfl
  obtain ⟨c₀, abv_100⟩ := hc N n d a b L (Fin N × (Fin a → Fin (n + 1) → Fin N)) J (fun i => X i.1 ^ e * δ i.1 i.2)
    (fun i => X i.1 ^ f * β i.1 i.2) (e + f + a * (n + 1) + b) hM (fun i => by
      constructor
      · have h := ((isHomogeneous_X L i.1).pow e).mul (h2.1 i.1 i.2)
        convert h using 1
        ring
      · have h := ((isHomogeneous_X L i.1).pow f).mul (h1.1 i.1 i.2)
        convert h using 1
        ring) (fun i j => by
      rw [← hs]
      intro l
      obtain ⟨r, hr⟩ := (exists_map_of_projective_relations.sat N L J).2.2.2.2.1 (X i.1 ^ e * δ i.1 i.2 * (X j.1 ^ f * β j.1 j.2) -
        X j.1 ^ e * δ j.1 j.2 * (X i.1 ^ f * β i.1 i.2)) (fun k _ φ x hx => by
          obtain ⟨w, c, tez_100, twm_100, -, wed_100⟩ := h1.2 k φ x hx.1 hx.2
          obtain ⟨c', -, hv'⟩ := ((vb N n a f L k δ φ x w).2.2 b J h2).2 hx ⟨tez_100, twm_100⟩
          simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, wed_100, hv' i.1 i.2, hv' j.1 j.2]
          ring) l
      refine ⟨1, ?_⟩
      rw [pow_one]
      exact (h_iff_46 _).1 (hP.mem_of_pow_mem r ((h_iff_46 _).2 hr))) (fun k _ φ x hx => by
      by_contra h0
      push Not at h0
      obtain ⟨w, c, tez_100, twm_100, hc0, wed_100⟩ := h1.2 k φ x hx.1 hx.2
      refine hc0 ((vb N n a (e + f) L k (fun l S => X l ^ f * β l S) φ x w).2.1 hx.1 tez_100 c 0 (up f wed_100) fun l S => ?_)
      rw [h0 (l, S)]
      ring)
  refine ⟨c₀, fun k _ φ x w c c' hx hw wed_100 hv' => ?_⟩
  refine (vb N n a (f + e) L k (fun l S => X l ^ e * δ l S) φ x w).2.1 hx.1 hw _ _ (up e hv') fun l S => ?_
  have h7 := hx.2 _ (abv_100 (l, S))
  rw [eval₂_sub, sub_eq_zero] at h7
  rw [h7, eval₂_mul, eval₂_C, up f wed_100 l S]
  ring

end prime_local_pairing_lower_bounds

theorem ideal_field_condition_of_linear_independence : RadicalIdealCriteria → nonzero_val_witness_condition → number_field_ideal_hypothesis_2 → characteristic_radius_condition := by
  intro exists_map_of_projective_relations vb hc N n d a b e e' A L _ _ ι I I' γ γ' g h1 h2 hM blo_104
  have pt : ∀ (I : Ideal (is_polynomial_map N A)) (k : Type) [Field k] (φ : L →+* k) x,
      (power_series_evaluation_condition (exists_nsmul_mem_lattice_span (I.map (map ι))) φ x ↔ power_series_evaluation_condition I (φ.comp ι) x) ∧
        (power_series_evaluation_condition I (φ.comp ι) x → tangent_1 (exists_nsmul_mem_lattice_span (I.map (map ι))) φ x = tangent_1 I (φ.comp ι) x) := by
    intro I k _ φ x
    have s1 := (exists_map_of_projective_relations.sat N L (I.map (map ι))).2.2.2.1 k φ x
    have s2 := ((exists_map_of_projective_relations.sat N A I).2.2.2.2.2.2 L ι).2.1 k φ x
    exact ⟨s1.1.trans s2.1, fun h => (s1.2 (s2.1.2 h)).trans (s2.2 h)⟩
  have can : ∀ (I : Ideal (is_polynomial_map N A)) (e : ℕ) (γ : map_111 N n a A), ExponentialIntegrabilityBounds n a b e I γ →
      ExponentialIntegrabilityBounds n a b e (exists_nsmul_mem_lattice_span (I.map (map ι))) fun l S => map ι (γ l S) := fun I e γ h =>
    ((exists_map_of_projective_relations.sat N L _).2.2.2.2.2.1 n a b e _).2 (((exists_map_of_projective_relations.sat N A I).2.2.2.2.2.2 L ι).2.2.1 n a b e γ h)
  have val : ∀ (e : ℕ) (γ : map_111 N n a A) (k : Type) [Field k] (φ : L →+* k) x w c,
      Val e (fun l S => map ι (γ l S)) φ x w c ↔ Val e γ (φ.comp ι) x w c := by
    intro e γ k _ φ x w c
    simp only [Val, eval₂_map]
  obtain ⟨f, δ, h3, h4⟩ := (exists_map_of_projective_relations.ideal_field_of_smooth_hypersurface N n a b L _ g).1 e' _ (can I' e' γ' h2)
  rw [← blo_104] at h3
  obtain ⟨c₀, h5⟩ := prime_local_pairing_lower_bounds.exists_rescaled_parameter_bounds exists_map_of_projective_relations vb hc (exists_map_of_projective_relations.sat N L _).2.1 hM (can I e γ h1) h3
  refine ⟨c₀, fun k _ φ x w hx hw => ?_⟩
  have mv := (exists_map_of_projective_relations.move N L (exists_nsmul_mem_lattice_span (I'.map (map ι))) g).2.2.2.2.2.2.1 k φ x
  rw [← blo_104] at mv
  have hx1 := (pt I k φ x).1.2 hx
  have hx' := (pt I' k φ _).1.1 (mv.1.1 hx1)
  have hu : IsUnit (g.val.map φ) := g.isUnit.map φ.mapMatrix
  have hi : Function.Injective (g.val.map φ).mulVecLin := Matrix.mulVec_injective_iff_isUnit.2 hu
  have hw' : IntegralDifferentialBasis I' (φ.comp ι) ((g.val.map φ).mulVec x) fun i => (g.val.map φ).mulVec (w i) := by
    refine ⟨hw.1.map' (g.val.map φ).mulVecLin (LinearMap.ker_eq_bot.2 hi), ?_⟩
    ext y
    obtain ⟨z, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hu y
    rw [← (pt I' k φ _).2 hx', ← mv.2, (pt I k φ x).2 hx, ← hw.2, SetLike.mem_coe, SetLike.mem_coe,
      ← Submodule.apply_mem_span_image_iff_mem_span (x := z) hi, ← Set.range_comp]
    rfl
  refine ⟨hx', hw', fun c wed_100 => ?_⟩
  obtain ⟨c', -, hv'⟩ := ((vb N n a e' A k γ' (φ.comp ι) _ _).2.2 b I' h2).2 hx' hw'
  rw [← h5 k φ x w c c' hx1 hw.1 ((val e γ k φ x w c).2 wed_100) (h4 k φ x w c' ((val e' γ' k φ _ _ c').2 hv'))]
  exact hv'

end ProjectiveVarieties_1
