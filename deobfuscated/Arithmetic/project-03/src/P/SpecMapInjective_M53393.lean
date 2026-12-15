import P.FrobeniusScalingOfPowMemSubring_M11475

noncomputable section

namespace w_arith.AbelianHeights_1.WeierstrassModelHeights

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron_1

namespace finite_field_characteristic_condition

open FiniteField

variable {k : Type} [Field k]

theorem spec_map_comp_2 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (σ : S →ₐ[k] T) (τ : R →ₐ[k] S) :
    specMap_1 σ ≫ specMap_1 τ = specMap_1 (σ.comp τ) := by
  apply Over.OverMorphism.ext
  simp only [specMap_1, Over.comp_left, Over.homMk_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    AlgHom.comp_toRingHom]

theorem spec_map_id {R : Type} [CommRing R] [Algebra k R] : specMap_1 (AlgHom.id k R) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  simp only [specMap_1, Over.homMk_left, Over.id_left]
  exact Spec.map_id _

theorem spec_map_injective {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    {σ τ : R →ₐ[k] S} (h : (specMap_1 σ).left = (specMap_1 τ).left) : σ = τ := by
  simp only [specMap_1, Over.homMk_left] at h
  have h' := Spec.map_injective h
  exact AlgHom.ext fun x => congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of S => g.hom x) h'

theorem automorphism_fixes_generated_elements {s : Set (field_extension_type k)} (σ : pointwise_stabilizer_1 s) {x : field_extension_type k}
    (hx : x ∈ insert (exists_complex_lattice_realization k) s ∪ {x | IsAlgebraic k x}) : σ.1 x = x :=
  (mem_fixingSubgroup_iff _).1 σ.2 x hx

theorem algebraic_mem_finite_place_subring_1 {x : field_extension_type k} (hx : IsAlgebraic k x) : x ∈ finite_place_subring (exists_complex_lattice_realization k) := by
  show x ∈ integralClosure _ _
  rw [mem_integralClosure_iff]
  exact hx.isIntegral.tower_top

theorem algebraic_nonunit_eq_zero {O : ValuationSubring (field_extension_type k)} (hO : ∀ y, IsAlgebraic k y → y ∈ O)
    {d : field_extension_type k} (hd : IsAlgebraic k d) (hn : d ∈ O.nonunits) : d = 0 := by
  have hinv : d⁻¹ ∈ O :=
    hO _ (mem_algebraicClosure_iff.1 (inv_mem (mem_algebraicClosure_iff.2 hd)))
  rcases (ValuationSubring.mem_nonunits_iff_or _).1 hn with h | h
  · exact h
  · exact (h hinv).elim

theorem map_algebraic_eq_pow {O : ValuationSubring (field_extension_type k)} (hO : ∀ y, IsAlgebraic k y → y ∈ O)
    (φ : field_extension_type k ≃ₐ[k] field_extension_type k) (n : ℕ) (hφ : congruent_mod_valuation O φ (· ^ n)) {x : field_extension_type k}
    (hx : IsAlgebraic k x) : φ x = x ^ n := by
  have h1 : φ x - x ^ n ∈ O.nonunits := (hφ x (hO x hx)).2.2
  have a1 : φ x ∈ algebraicClosure k (field_extension_type k) :=
    mem_algebraicClosure_iff.2 (hx.algHom (φ : field_extension_type k →ₐ[k] field_extension_type k))
  have a2 : x ∈ algebraicClosure k (field_extension_type k) := mem_algebraicClosure_iff.2 hx
  exact sub_eq_zero.1 (algebraic_nonunit_eq_zero hO (mem_algebraicClosure_iff.1 (sub_mem a1 (pow_mem a2 n))) h1)

variable [Fintype k]

theorem frobenius_iterate_apply {Ω : Type} [Field Ω] [Algebra k Ω] (m : ℕ) (x : Ω) :
    (frobeniusAlgHom k Ω ^ m) x = x ^ (Fintype.card k ^ m) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgHom.mul_apply, ih, coe_frobeniusAlgHom]
    show (x ^ _) ^ Fintype.card k = _
    rw [← pow_mul, ← pow_succ]

theorem frobenius_scaling_commute {Ω : Type} [Field Ω] [Algebra k Ω] {X : Over (Spec (.of k))} (m : ℕ)
    (ψ : Ω →ₐ[k] Ω) (c : spec k Ω ⟶ X) :
    frobenius_scaling_of_pow_mem_subring k Ω m ≫ specMap_1 ψ ≫ c = specMap_1 ψ ≫ frobenius_scaling_of_pow_mem_subring k Ω m ≫ c := by
  have e : (frobeniusAlgHom k Ω ^ m).comp ψ = ψ.comp (frobeniusAlgHom k Ω ^ m) :=
    AlgHom.ext fun x => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, frobenius_iterate_apply, frobenius_iterate_apply, map_pow]
  simp only [frobenius_scaling_of_pow_mem_subring, ← Category.assoc, spec_map_comp_2, e]

theorem frobenius_invariant_map (exists_symmetric_coordinate_maps : affine_ratio_cover_point_coordinates) {Ω : Type} [Field Ω] [Algebra k Ω]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] {m : ℕ} (hm : 0 < m)
    (c : spec k Ω ⟶ X) (hc : frobenius_scaling_of_pow_mem_subring k Ω m ≫ c = c) (ψ : Ω →ₐ[k] Ω)
    (hψ : ∀ x, IsAlgebraic k x → ψ x = x) : specMap_1 ψ ≫ c = c := by
  obtain ⟨s, -, hs⟩ := exists_symmetric_coordinate_maps k Ω X c inferInstance
  have h1 := (hs (frobeniusAlgHom k Ω ^ m) (AlgHom.id k Ω)).1
    (by rw [spec_map_id, Category.id_comp]; exact hc)
  have h2 := (hs ψ (AlgHom.id k Ω)).2 fun x hx => by
    apply hψ
    have hx' : x ^ (Fintype.card k ^ m) = x := by simpa [frobenius_iterate_apply] using h1 x hx
    refine ⟨Polynomial.X ^ (Fintype.card k ^ m) - Polynomial.X,
      FiniteField.X_pow_card_sub_X_ne_zero k (Nat.one_lt_pow hm.ne' Fintype.one_lt_card), ?_⟩
    simp [hx']
  rwa [spec_map_id, Category.id_comp] at h2

open MonObj in
theorem spec_map_over_base (integral_coordinate_specialization : intermediate_valuation_restriction_condition) (ranked_height_criterion : intermediate_valuation_lifting_condition) (exists_symmetric_coordinate_maps : affine_ratio_cover_point_coordinates) (lan : Lang_1)
    (red : ResidueFieldSpecialization) {p : ℕ} [Fact p.Prime] [CharP k p] (B : AbelianVariety_1 k) {R : Type}
    [CommRing R] [Algebra k R] (j : spec k R ⟶ B.toOver) (f : R →ₐ[k] field_extension_type k)
    (hj : IsImmersion j.left) (h_le_639 : j ^ p = 1) (hf : extension_point_condition f) : False := by
  obtain ⟨hfin, hrange, hint⟩ := hf
  obtain ⟨y₀, hy₀⟩ := (AlgHom.mem_range f).1 hrange
  obtain ⟨t, ht⟩ := hfin.out
  set s : Set (field_extension_type k) := f '' (t : Set R) with h_arg_4937
  have hs : s.Finite := t.finite_toSet.image f
  have hfix : ∀ ψ : field_extension_type k →ₐ[k] field_extension_type k, (∀ x ∈ s, ψ x = x) → ψ.comp f = f :=
    fun ψ hψ => AlgHom.ext_of_adjoin_eq_top ht fun x hx => by
      simp only [AlgHom.comp_apply]
      exact hψ _ ⟨x, hx, rfl⟩
  set P : spec k (field_extension_type k) ⟶ B.toOver := specMap_1 f ≫ j with h_arg_7160
  have h_loc_138 : ∀ ψ : field_extension_type k →ₐ[k] field_extension_type k, (∀ x ∈ s, ψ x = x) → specMap_1 ψ ≫ P = P :=
    fun ψ hψ => by rw [h_arg_7160, ← Category.assoc, spec_map_comp_2, hfix ψ hψ]
  have hPp : P ^ p = 1 := by rw [h_arg_7160, ← MonObj.comp_pow, h_le_639, MonObj.comp_one]
  obtain ⟨r, hr⟩ := integral_coordinate_specialization k p s hs
  obtain ⟨m, a, O, φ, hm, ha, hφ⟩ := ranked_height_criterion k s (r + 1) hs
  obtain ⟨Q, hQ⟩ := lan k (field_extension_type k) B m P hm
  have h_loc_16946 : ∀ c : spec k (field_extension_type k) ⟶ B.toOver, frobenius_scaling_of_pow_mem_subring k _ m ≫ c = c →
      ∀ σ : pointwise_stabilizer_1 s, specMap_1 (σ.1 : field_extension_type k →ₐ[k] field_extension_type k) ≫ c = c := fun c hc σ =>
    frobenius_invariant_map exists_symmetric_coordinate_maps hm c hc _ fun x hx => automorphism_fixes_generated_elements σ (Or.inr hx)
  have h_loc_18027 : ∀ ψ : field_extension_type k →ₐ[k] field_extension_type k, (∀ x ∈ s, ψ x = x) →
      frobenius_scaling_of_pow_mem_subring k _ m ≫ ((specMap_1 ψ ≫ Q) / Q) = (specMap_1 ψ ≫ Q) / Q := fun ψ hψ => by
    rw [GrpObj.comp_div, frobenius_scaling_commute, hQ, MonObj.comp_mul, h_loc_138 ψ hψ, mul_div_mul_left_eq_div]
  have hQp : frobenius_scaling_of_pow_mem_subring k _ m ≫ Q ^ p = Q ^ p := by
    rw [MonObj.comp_pow, hQ, _root_.mul_pow, hPp, _root_.one_mul]
  have hgs : ∀ σ : pointwise_stabilizer_1 s, ∀ x ∈ s, (σ.1 : field_extension_type k →ₐ[k] field_extension_type k) x = x :=
    fun σ x hx => automorphism_fixes_generated_elements σ (Or.inl (Set.mem_insert_of_mem _ hx))
  let χ : pointwise_stabilizer_1 s →* (spec k (field_extension_type k) ⟶ B.toOver) :=
    { toFun := fun σ => (specMap_1 (σ.1 : field_extension_type k →ₐ[k] field_extension_type k) ≫ Q) / Q
      map_one' := by
        have e : ((1 : pointwise_stabilizer_1 s).1 : field_extension_type k →ₐ[k] field_extension_type k) = AlgHom.id k _ :=
          AlgHom.ext fun _ => rfl
        simp only [e, spec_map_id, Category.id_comp, div_self']
      map_mul' := fun σ τ => by
        have e : ((σ * τ).1 : field_extension_type k →ₐ[k] field_extension_type k) =
            (σ.1 : field_extension_type k →ₐ[k] field_extension_type k).comp (τ.1 : field_extension_type k →ₐ[k] field_extension_type k) :=
          AlgHom.ext fun _ => rfl
        have hτ := h_loc_16946 _ (h_loc_18027 _ (hgs τ)) σ
        rw [e, ← spec_map_comp_2, Category.assoc]
        conv_lhs => rw [← div_mul_cancel (specMap_1 (τ.1 : field_extension_type k →ₐ[k] field_extension_type k) ≫ Q) Q]
        rw [MonObj.comp_mul, hτ, _root_.mul_div_assoc, _root_.mul_comm] }
  have hχ : ∀ σ, χ σ = (specMap_1 (σ.1 : field_extension_type k →ₐ[k] field_extension_type k) ≫ Q) / Q := fun _ => rfl
  have h_loc_447 : ∀ σ, χ σ ^ p = 1 := fun σ => by
    rw [hχ, div_pow, ← MonObj.comp_pow, h_loc_16946 _ hQp σ, div_self']
  have h_loc_23147 : valuation_subfield_element_condition χ := by
    refine ⟨?_, ?_⟩
    · obtain ⟨s', hs', hQs⟩ := exists_symmetric_coordinate_maps k (field_extension_type k) B.toOver Q inferInstance
      refine ⟨s', hs', fun σ hσ => ?_⟩
      rw [hχ, (hQs _ (AlgHom.id k _)).2 (fun x hx => hσ x hx), spec_map_id, Category.id_comp,
        div_self']
    · intro σ O' h_loc_12522 hc
      obtain ⟨N, hN1, hN2⟩ := red k (field_extension_type k) B O' h_loc_12522
      have hmem : χ σ ∈ N := by
        have := hN1 (σ.1 : field_extension_type k →ₐ[k] field_extension_type k) (AlgHom.id k _) Q hc
        rwa [spec_map_id, Category.id_comp] at this
      exact (hN2 m (χ σ) hm (h_loc_18027 _ (hgs σ))).1 hmem
  have h_loc_23113 := hr _ χ h_loc_447 h_loc_23147
  have h_iff_12 : ∀ i, ∀ y, IsAlgebraic k y → y ∈ O i := fun i y hy =>
    (hφ i).2.1 y (algebraic_mem_finite_place_subring_1 hy)
  have hφc : ∀ i, ∀ x, IsAlgebraic k x → φ i x = x ^ (Fintype.card k ^ m) := fun i x hx =>
    map_algebraic_eq_pow (h_iff_12 i) (φ i) _ (hφ i).2.2.2.2 hx
  have h_mem_2221 : ∀ i, (φ 0)⁻¹ * φ i ∈ pointwise_stabilizer_1 s := fun i => by
    rw [pointwise_stabilizer_1, mem_fixingSubgroup_iff]
    intro y hy
    rw [AlgEquiv.smul_def, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
    rcases hy with hy | hy
    · rw [(hφ i).2.2.2.1 y hy, (hφ 0).2.2.2.1 y hy]
    · rw [hφc i y hy, hφc 0 y hy]
  have hg : ∀ i, ∃ g : R →ₐ[k] field_extension_type k,
      specMap_1 g ≫ j = (specMap_1 (φ i : field_extension_type k →ₐ[k] field_extension_type k) ≫ Q) / Q ∧
        ∀ y, IsAlgebraic k (g y) ∧ f y - g y ∈ (O i).nonunits := fun i => by
    obtain ⟨N, hN1, hN2⟩ := red k (field_extension_type k) B (O i) fun c => h_iff_12 i _ (isAlgebraic_algebraMap c)
    have h_mem_2528 : ∀ x ∈ s, (φ i : field_extension_type k →ₐ[k] field_extension_type k) x = x := fun x hx =>
      (hφ i).2.2.2.1 x (Set.mem_insert_of_mem _ hx)
    have e : ⇑(frobeniusAlgHom k (field_extension_type k) ^ m) = (· ^ (Fintype.card k ^ m)) :=
      funext (frobenius_iterate_apply m)
    have hcong : congruent_mod_valuation (O i) (φ i : field_extension_type k →ₐ[k] field_extension_type k)
        ((frobeniusAlgHom k (field_extension_type k) ^ m : field_extension_type k →ₐ[k] field_extension_type k)) := by
      rw [AlgEquiv.coe_toAlgHom, e]
      exact (hφ i).2.2.2.2
    have h1 := hN1 _ _ Q hcong
    change (specMap_1 _ ≫ Q) / (frobenius_scaling_of_pow_mem_subring k _ m ≫ Q) ∈ N at h1
    rw [hQ] at h1
    have h2 : (specMap_1 f ≫ j) / ((specMap_1 (φ i : field_extension_type k →ₐ[k] field_extension_type k) ≫ Q) / Q) ∈ N := by
      have e2 : ∀ x : spec k (field_extension_type k) ⟶ B.toOver, P / (x / Q) = (x / (P * Q))⁻¹ := fun x => by
        rw [_root_.inv_div, _root_.div_div_eq_mul_div]
      rw [← h_arg_7160, e2]
      exact inv_mem h1
    exact (hN2 m _ hm (h_loc_18027 _ h_mem_2528)).2 R j f hj (fun y => (hφ i).2.1 _ (hint y)) h2
  choose g h_ne_zero_181 h_loc_6259 using hg
  have hga : ∀ i, g i y₀ = a i := fun i => by
    have h1 := (h_loc_6259 i y₀).2
    rw [hy₀] at h1
    have h3 : g i y₀ - a i ∈ (O i).nonunits := by
      have := sub_mem (hφ i).2.2.1 h1
      rwa [sub_sub_sub_cancel_left] at this
    have halg : IsAlgebraic k (g i y₀ - a i) := mem_algebraicClosure_iff.1
      (sub_mem (mem_algebraicClosure_iff.2 (h_loc_6259 i y₀).1) (mem_algebraicClosure_iff.2 (hφ i).1))
    exact sub_eq_zero.1 (algebraic_nonunit_eq_zero (h_iff_12 i) halg h3)
  let τ : Fin (r + 1) → pointwise_stabilizer_1 s := fun i => ⟨_, h_mem_2221 i⟩
  have hnot : ¬ Function.Injective (χ ∘ τ) := fun hinj => by
    have h1 := hinj.encard_range
    have h2 : (Set.range (χ ∘ τ)).encard ≤ (Set.range χ).encard :=
      Set.encard_le_encard (Set.range_comp_subset_range τ χ)
    rw [h1, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h2
    have h3 := h2.trans h_loc_23113
    norm_cast at h3
    omega
  simp only [Function.Injective, not_forall] at hnot
  obtain ⟨i, i', hii, eva_108⟩ := hnot
  have hc : ∀ l, specMap_1 (φ l : field_extension_type k →ₐ[k] field_extension_type k) ≫ Q =
      specMap_1 (φ 0 : field_extension_type k →ₐ[k] field_extension_type k) ≫ (χ (τ l) * Q) := fun l => by
    have e : (φ l : field_extension_type k →ₐ[k] field_extension_type k) =
        (φ 0 : field_extension_type k →ₐ[k] field_extension_type k).comp ((τ l).1 : field_extension_type k →ₐ[k] field_extension_type k) :=
      AlgHom.ext fun x => by simp [τ, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
    rw [hχ, _root_.div_mul_cancel, e, ← spec_map_comp_2, Category.assoc]
  have hcc : specMap_1 (g i) ≫ j = specMap_1 (g i') ≫ j := by
    rw [h_ne_zero_181, h_ne_zero_181, hc i, hc i']
    simp only [Function.comp_apply] at hii
    rw [hii]
  have := hj
  have hl := congrArg (fun h => h.left) hcc
  simp only [Over.comp_left] at hl
  have hgg := spec_map_injective ((cancel_mono j.left).1 hl)
  exact eva_108 (ha (by rw [← hga i, ← hga i', hgg]))

end finite_field_characteristic_condition

theorem valuation_height_bound_holds_1 : valuation_height_bound_2 := by
  intro integral_coordinate_specialization ranked_height_criterion h_arg_7098 exists_symmetric_coordinate_maps lan red k _ _ p _ _ B
  rcases h_arg_7098 k (.mk B.toOver) p ⟨inferInstance, inferInstance⟩ with
    h | ⟨R, _, _, j, f, hj, h_le_639, hf⟩
  · exact h
  · exact (finite_field_characteristic_condition.spec_map_over_base integral_coordinate_specialization ranked_height_criterion exists_symmetric_coordinate_maps lan red B j f hj h_le_639 hf).elim

end w_arith.AbelianHeights_1.WeierstrassModelHeights
