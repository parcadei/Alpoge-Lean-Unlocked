import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2
open scoped NNReal Classical

namespace valued_tower_condition_2

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem semilinear_symm_algebra_map (j : SemilinearFieldEquiv Ω F F) (a : Ω) : j.σ.symm (algebraMap Ω F a) = algebraMap Ω F (j.τ.symm a) :=
  j.symm.comm a

theorem matrix_pullback_comp (σ : F ≃+* F) (V : ValuationSubring F) :
    (V.comap σ.symm.toRingHom).comap σ.toRingHom = V := by
  ext a
  simp [ValuationSubring.mem_comap]

theorem exists_max_valuation_comap (V : ValuationSubring F) (f : F →+* F) (x : F) :
    ∃ w, max 1 ((V.comap f).valuation x) = (V.comap f).valuation w ∧
      max 1 (V.valuation (f x)) = V.valuation (f w) := by
  by_cases h : V.valuation (f x) ≤ V.valuation (f 1)
  · have h' := (valuation_comap_le_iff_map_le V f x 1).2 h
    simp only [map_one] at h h'
    exact ⟨1, by rw [max_eq_left h', map_one], by rw [max_eq_left h, map_one, map_one]⟩
  · have h' : ¬ (V.comap f).valuation x ≤ (V.comap f).valuation 1 := fun h' => h ((valuation_comap_le_iff_map_le V f x 1).1 h')
    simp only [map_one] at h h'
    exact ⟨x, max_eq_right (not_le.1 h').le, max_eq_right (not_le.1 h).le⟩

theorem comap_valuation_eq_sup (W : ValuationSubring F) (f : F →+* F) {ι : Type} (s : Finset ι) (g : ι → F) (q : F)
    (h : W.valuation (f q) = s.sup fun i => W.valuation (f (g i))) :
    (W.comap f).valuation q = s.sup fun i => (W.comap f).valuation (g i) := by
  obtain ⟨a, -, h0, h1⟩ := exists_common_valuation_max W f s g
  rw [h0, comap_valuation_eq_iff_image_valuation_eq, ← h1, h]

variable [IsCurveFunctionField Ω F] (hC : Bou_101) (j : SemilinearFieldEquiv Ω F F)

include hC in
theorem finrank_bound_transport_iff (P : Place_1 Ω F) (m : ℤ) (f : F) : (P.eventually_siegel_family_estimate j).finrank_le_sum_local_contributions m (j.σ f) ↔ P.finrank_le_sum_local_contributions m f := by
  have h := (hC.intermediate_algebra_condition Ω F F j P f).1
  rw [Place_1.finrank_le_sum_local_contributions, Place_1.finrank_le_sum_local_contributions, h, EmbeddingLike.map_eq_zero_iff]

include hC in
theorem frame_derivation_commutes_with_equiv (X : Frame Ω F) (hx : j.σ X.x = X.x) (f : F) : X.D (j.σ f) = j.σ (X.D f) := by
  let D' : Derivation Ω F F :=
    { toFun := fun g => j.σ (X.D (j.σ.symm g))
      map_add' := fun g g' => by simp
      map_smul' := fun c g => by
        simp only [Algebra.smul_def, map_mul, semilinear_symm_algebra_map, Derivation.leibniz, X.D.map_algebraMap, RingHom.id_apply]
        simp [j.comm]
      map_one_eq_zero' := by simp
      leibniz' := fun g g' => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
          RingEquiv.apply_symm_apply] }
  have hx' : j.σ.symm X.x = X.x := j.σ.symm_apply_eq.2 hx.symm
  have h1 : D' X.x = 1 := by
    change j.σ (X.D (j.σ.symm X.x)) = 1
    rw [hx', X.hD, map_one]
  have h := hC.field_algebra_condition_10 Ω F X.D D' X.x X.hD
  rw [h1, one_smul] at h
  have := congrArg (fun δ : Derivation Ω F F => δ (j.σ f)) h
  change j.σ (X.D (j.σ.symm (j.σ f))) = X.D (j.σ f) at this
  rw [RingEquiv.symm_apply_apply] at this
  exact this.symm

include hC in
theorem place_invariant_map (X : Frame Ω F) (hx : j.σ X.x = X.x) (P : Place_1 Ω F) : X.K (P.eventually_siegel_family_estimate j) = X.K P := by
  have hz := P.rec_101 hC.algebraic_extension_condition_3
  have hz' : (P.eventually_siegel_family_estimate j).valuation_pow_degree_le_of_total_degree_le (j.σ P.exists_bounded_homogeneous_reduction) = 1 := by rw [(hC.intermediate_algebra_condition Ω F F j P _).1, hz]
  rw [hC.field_extension_condition_11 Ω F X P _ hz, hC.field_extension_condition_11 Ω F X _ _ hz', frame_derivation_commutes_with_equiv hC j X hx, (hC.intermediate_algebra_condition Ω F F j P _).1]

include hC in
theorem mem_place_ring_iff (X : Frame Ω F) (hx : j.σ X.x = X.x) (m : ℤ) (q : F) : j.σ q ∈ X.R m 0 ↔ q ∈ X.R m 0 := by
  simp only [Frame.R, add_zero]
  rw [hC.algebraic_extension_condition_1 Ω F, hC.algebraic_extension_condition_1 Ω F]
  constructor
  · intro h P
    have := h (P.eventually_siegel_family_estimate j)
    rwa [Finsupp.smul_apply, place_invariant_map hC j X hx, ← Finsupp.smul_apply, finrank_bound_transport_iff hC j] at this
  · intro h P'
    obtain ⟨P, rfl⟩ := (Place_1.place_map_bijective j).2 P'
    rw [Finsupp.smul_apply, place_invariant_map hC j X hx, ← Finsupp.smul_apply, finrank_bound_transport_iff hC j]
    exact h P

include hC in
theorem moment_sum_equiv (X : Frame Ω F) (hx : j.σ X.x = X.x) (μ : Place_1 Ω F → ℝ) (m : ℤ) {q : F} (hq : q ≠ 0) :
    sum_eq_zero_of_moments_eq_zero X (fun y => μ (y.eventually_siegel_family_estimate j.symm)) m (j.σ q) = sum_eq_zero_of_moments_eq_zero X μ m q := by
  have hinj := (Place_1.place_map_bijective j).1
  have hq' : j.σ q ≠ 0 := by simpa using hq
  have key : hol_100 Ω (j.σ q) + m • X.K = Finsupp.mapDomain (Place_1.eventually_siegel_family_estimate j) (hol_100 Ω q + m • X.K) := by
    ext P'
    obtain ⟨P, rfl⟩ := (Place_1.place_map_bijective j).2 P'
    rw [Finsupp.mapDomain_apply_of_injective hinj, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, place_invariant_map hC j X hx, holomorphic_order_eq_valuation_exponent hC.algebraic_relation hq', holomorphic_order_eq_valuation_exponent hC.algebraic_relation hq,
      (hC.intermediate_algebra_condition Ω F F j P q).1]
  unfold sum_eq_zero_of_moments_eq_zero
  rw [key, Finsupp.sum_mapDomain_index_inj hinj]
  simp only [Place_1.transport_place_symm]

end valued_tower_condition_2

open valued_tower_condition_2 in
theorem finsupp_valuation_criterion : valuation_comparison_property_3 := by
  intro kt L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ j hj b b' n d μ 𝒱 z h_cont_63 hc
  have hC := kt.has_100
  have hx : j.σ E.X.x = E.X.x := hj.x
  have hl : ∀ W : ValuationSubring F, E.l.sup W.valuation = E.l.sup fun q => W.valuation (j.σ q) :=
    fun W => Finset.sup_congr rfl fun q hq => by rw [hj.l q hq]
  have back : ∀ {ι : Type} (s : Finset ι) (g : ι → F) (q : F) (V : ValuationSubring F),
      (V.comap j.σ.symm.toRingHom).valuation (j.σ q) =
        (s.sup fun i => (V.comap j.σ.symm.toRingHom).valuation (j.σ (g i))) →
      V.valuation q = s.sup fun i => V.valuation (g i) := by
    intro ι s g q V h
    have := comap_valuation_eq_sup (V.comap j.σ.symm.toRingHom) j.σ.toRingHom s g q h
    rwa [matrix_pullback_comp] at this
  refine ⟨fun y => μ (y.eventually_siegel_family_estimate j.symm), 𝒱.image fun V => V.comap j.σ.symm.toRingHom,
    ⟨?_, ?_, ?_, ?_, ?_⟩, fun m q hq => moment_sum_equiv hC j E.X hx μ m hq⟩
  ·
    intro V hV a ha
    obtain ⟨V₀, h_ne_zero_1096, rfl⟩ := Finset.mem_image.1 hV
    rw [ValuationSubring.mem_comap]
    change j.σ.symm (algebraMap Ω F a) ∈ V₀
    rw [semilinear_symm_algebra_map]
    apply hc.statement_proved_2 V₀ h_ne_zero_1096
    rw [h_cont_63, RingEquiv.apply_symm_apply]
    exact ha
  ·
    intro y V hV
    have hy : (y.eventually_siegel_family_estimate j.symm).eventually_siegel_family_estimate j = y := Place_1.transport_symm_transport j y
    have h_ne_zero_1096 : ∀ f, f ∈ V.comap j.σ.toRingHom ↔ (y.eventually_siegel_family_estimate j.symm).finrank_le_sum_local_contributions 0 f ∧
        b'.1 ((y.eventually_siegel_family_estimate j.symm).val f) ≤ 1 := by
      intro f
      have h1 := finrank_bound_transport_iff hC j (y.eventually_siegel_family_estimate j.symm) 0 f
      have h2 := (hC.intermediate_algebra_condition Ω F F j (y.eventually_siegel_family_estimate j.symm) f).2
      rw [hy] at h1 h2
      rw [ValuationSubring.mem_comap]
      change j.σ f ∈ V ↔ _
      rw [hV, h1, h2, h_cont_63]
    obtain ⟨c, hc0, hlg, hle⟩ := hc.depth _ _ h_ne_zero_1096
    refine ⟨j.τ c, (map_ne_zero j.τ).2 hc0, ?_, ?_⟩
    · rw [← h_cont_63]
      exact hlg
    · obtain ⟨as, -, hs0, hs1⟩ := exists_common_valuation_max V j.σ.toRingHom d fun i => i.s
      obtain ⟨integral_projection_criterion, -, hg0, hg1⟩ := exists_common_valuation_max V j.σ.toRingHom d fun i => i.g.2
      obtain ⟨al, -, hlo_200, level_ne_one⟩ := exists_common_valuation_max V j.σ.toRingHom E.l id
      obtain ⟨w, hw0, hw1⟩ := exists_max_valuation_comap V j.σ.toRingHom (algebraMap Ω F t)
      have ht : algebraMap Ω F t = j.σ (algebraMap Ω F t) := by rw [j.comm, hj.base]
      have key : (V.comap j.σ.toRingHom).valuation ((algebraMap Ω F c * as) ^ 3 * al) ≤
          (V.comap j.σ.toRingHom).valuation (integral_projection_criterion ^ 3 * w ^ E.k) := by
        simp only [map_mul, map_pow]
        rw [← hs0, ← hg0, ← hw0, ← hlo_200]
        exact hle
      have commutator_of_weight_vector := (valuation_comap_le_iff_map_le V j.σ.toRingHom _ _).1 key
      simp only [map_mul, map_pow] at commutator_of_weight_vector
      change (V.valuation (algebraMap Ω F (j.τ c)) * exists_injective_matrix_extension (d.image (ValuedLinearData.aeval_preserves_congruence j)) V) ^ 3 * E.l.sup V.valuation ≤
        exists_combined_theta_data (d.image (ValuedLinearData.aeval_preserves_congruence j)) V ^ 3 * (max 1 (V.valuation (algebraMap Ω F t))) ^ E.k
      rw [exists_injective_matrix_extension, exists_combined_theta_data, Finset.sup_image, Finset.sup_image, hl V, ← j.comm]
      conv_rhs => rw [ht]
      exact (le_of_eq_of_le (by rw [← hs1, ← level_ne_one]; rfl) commutator_of_weight_vector).trans (le_of_eq (by rw [← hg1, ← hw1]; rfl))
  ·
    intro q hq tan_101 hV
    have hq' : j.σ (j.σ.symm q) = q := RingEquiv.apply_symm_apply _ _
    have eva_108 : j.σ.symm q ≠ 0 := by simpa using tan_101
    rw [← hq', moment_sum_equiv hC j E.X hx μ _ eva_108]
    refine hc.top _ ((mem_place_ring_iff hC j E.X hx _ _).1 (by rw [hq']; exact hq)) eva_108 fun V h_ne_zero_1096 => back d _ _ V ?_
    rw [hq', hV _ (Finset.mem_image_of_mem _ h_ne_zero_1096), exists_combined_theta_data, Finset.sup_image]
    rfl
  ·
    intro q hq tan_101 hV
    have hq' : j.σ (j.σ.symm q) = q := RingEquiv.apply_symm_apply _ _
    have eva_108 : j.σ.symm q ≠ 0 := by simpa using tan_101
    rw [← hq', moment_sum_equiv hC j E.X hx μ _ eva_108]
    refine hc.twist _ ((mem_place_ring_iff hC j E.X hx _ _).1 (by rw [hq']; exact hq)) eva_108 fun V h_ne_zero_1096 => back d _ _ V ?_
    rw [hq', hV _ (Finset.mem_image_of_mem _ h_ne_zero_1096), exists_injective_matrix_extension, Finset.sup_image]
    rfl
  ·
    intro q hq tan_101 hV
    have hq' : j.σ (j.σ.symm q) = q := RingEquiv.apply_symm_apply _ _
    have eva_108 : j.σ.symm q ≠ 0 := by simpa using tan_101
    rw [← hq', moment_sum_equiv hC j E.X hx μ _ eva_108]
    refine hc.can _ ((mem_place_ring_iff hC j E.X hx _ _).1 (by rw [hq']; exact hq)) eva_108 fun V h_ne_zero_1096 => ?_
    have := back E.l id (j.σ.symm q) V (by rw [hq', hV _ (Finset.mem_image_of_mem _ h_ne_zero_1096), hl]; rfl)
    exact this

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
