import P.Closed_M25736

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Scheme

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace conjugate_bound_holds

theorem mul_mem_nonunits {K : Type} [Field K] (A : ValuationSubring K) {x y : K} (hx : x ∈ A)
    (hy : y ∈ A.nonunits) : x * y ∈ A.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hy ⊢
  rw [map_mul]
  have hx' := (A.valuation_le_one_iff x).2 hx
  calc A.valuation x * A.valuation y ≤ 1 * A.valuation y := by gcongr
    _ < 1 := by rwa [one_mul]

theorem mem_comap_nonunits_iff {K L : Type} [Field K] [Field L] (f : K →+* L) (V : ValuationSubring L)
    (x : K) : x ∈ (V.comap f).nonunits ↔ f x ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem inv_mem_of_not_mem_nonunits {K : Type} [Field K] (A : ValuationSubring K) {x : K}
    (hx : x ∉ A.nonunits) : x ≠ 0 ∧ x⁻¹ ∈ A := by
  rw [ValuationSubring.mem_nonunits_iff_or] at hx
  push Not at hx
  exact hx

theorem valuation_tower_membership {F K : Type} [Field F] [Field K] [Algebra F base_field] [Algebra base_field K] [Algebra F K]
    [IsScalarTower F base_field K] (O : ValuationSubring F) (V : ValuationSubring K)
    (hV : ∀ a : O, algebraMap F K a ∈ V) (b : K) (hb : b ∈ V) (p : Polynomial O) (hp : p.Monic)
    (hpb : p.eval₂ ((algebraMap F K).comp O.subtype) b ∈ V.nonunits) :
    ∃ a : base_field, b - algebraMap base_field K a ∈ V.nonunits := by
  set q := p.map ((algebraMap F base_field).comp O.subtype) with hq
  have hqm : q.Monic := hp.map _
  have hcomp : (algebraMap base_field K).comp ((algebraMap F base_field).comp O.subtype) =
      (algebraMap F K).comp O.subtype := by
    ext a; simp [IsScalarTower.algebraMap_apply F base_field K]
  have hsplit : q = (q.roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
    (IsAlgClosed.splits q).eq_prod_roots_of_monic hqm
  have heval : p.eval₂ ((algebraMap F K).comp O.subtype) b =
      (q.roots.map fun r => b - algebraMap base_field K r).prod := by
    rw [← hcomp, ← Polynomial.eval₂_map, ← hq]
    conv_lhs => rw [hsplit]
    rw [Polynomial.eval₂_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro r _
    simp
  have scaled_root_bound : ∀ r ∈ q.roots, algebraMap base_field K r ∈ V := by
    intro r hr
    have hr0 : q.eval r = 0 := (Polynomial.mem_roots hqm.ne_zero).1 hr
    let φ : O →+* V := ((algebraMap F K).comp O.subtype).codRestrict V.toSubring hV
    have hint : IsIntegral V (algebraMap base_field K r) := by
      refine ⟨p.map φ, hp.map φ, ?_⟩
      rw [Polynomial.eval₂_map]
      have : (algebraMap V K).comp φ = (algebraMap F K).comp O.subtype := by
        ext a; rfl
      rw [this, ← hcomp, ← Polynomial.eval₂_map, ← hq]
      have h2 := Polynomial.hom_eval₂ q (RingHom.id base_field) (algebraMap base_field K) r
      rw [RingHom.comp_id] at h2
      rw [← h2]
      change algebraMap base_field K (q.eval r) = 0
      simp [hr0]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← hy]; exact y.2
  by_contra eva_108
  push Not at eva_108
  have bounded_field_representation_one : V.valuation (q.roots.map fun r => b - algebraMap base_field K r).prod = 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have hmem : b - algebraMap base_field K r ∈ V := V.sub_mem hb (scaled_root_bound r hr)
    have hle := (V.valuation_le_one_iff _).2 hmem
    have hnl : ¬ V.valuation (b - algebraMap base_field K r) < 1 := by
      rw [← ValuationSubring.mem_nonunits_iff]; exact eva_108 r
    exact le_antisymm hle (not_lt.1 hnl)
  rw [heval, ValuationSubring.mem_nonunits_iff, bounded_field_representation_one] at hpb
  exact lt_irrefl _ hpb


section basis

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  (d : Derivation F K K) {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K)

theorem sum_smul_div_pow_mem {w N : ℕ} {G : Fin N → K} (hG : Dua_100 O d B θ w G) (c : Fin N → O) (i : Fin n) :
    (∑ j, ((c j : O) : F) • G j) / θ i ^ w ∈ B i :=
  (hG.2.2 (fun j => (c j : F))).1 (fun j => (c j).2) i

theorem dual_tangent_ratio_mem {w N : ℕ} {G : Fin N → K} (hG : Dua_100 O d B θ w G) (j : Fin N)
    (i : Fin n) : G j / θ i ^ w ∈ B i := by
  have h := sum_smul_div_pow_mem O d B θ hG (Pi.single j 1) i
  have hs : ∑ k, (((Pi.single j 1 : Fin N → O) k : O) : F) • G k = G j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  rwa [hs] at h

theorem weighted_laurent_linear_combination {N : ℕ} (G : Fin N → K) (γ : Matrix (Fin N) (Fin N) F) (c : Fin N → F) :
    ∑ j, c j • ∑ k, γ j k • G k = ∑ k, (Matrix.vecMul c γ) k • G k := by
  simp only [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
  exact Finset.sum_comm

theorem modular_row_congruence {N : ℕ} (γ : Matrix (Fin N) (Fin N) O) (c : Fin N → F)
    (hc : ∀ j, c j ∈ O) (k : Fin N) : Matrix.vecMul c (γ.map (↑)) k ∈ O := by
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
  exact O.sum_mem fun j _ => O.mul_mem _ _ (hc j) (γ j k).2

theorem dual_tangent_family_change_basis {w N : ℕ} {G : Fin N → K} (hG : Dua_100 O d B θ w G)
    (γ : Matrix (Fin N) (Fin N) O) (hγ : IsUnit γ.det) :
    Dua_100 O d B θ w (fun j => ∑ k, ((γ j k : O) : F) • G k) := by
  set h_loc_14258 : Matrix (Fin N) (Fin N) F := γ.map (↑) with h_mem_239
  set h_loc_9929 : Matrix (Fin N) (Fin N) F := γ⁻¹.map (↑) with h_loc_19958
  have is_unit_of_matrix_base_change : ∀ M M' : Matrix (Fin N) (Fin N) O,
      (M * M').map (fun x : O => (x : F)) = M.map (↑) * M'.map (↑) := fun M M' =>
    Matrix.map_mul (f := O.subtype)
  have h1 : h_loc_14258 * h_loc_9929 = 1 := by
    rw [h_mem_239, h_loc_19958, ← is_unit_of_matrix_base_change, Matrix.mul_nonsing_inv _ hγ]; simp
  have h2 : h_loc_9929 * h_loc_14258 = 1 := by
    rw [h_mem_239, h_loc_19958, ← is_unit_of_matrix_base_change, Matrix.nonsing_inv_mul _ hγ]; simp
  have hsum : ∀ c : Fin N → F, ∑ j, c j • (fun j => ∑ k, ((γ j k : O) : F) • G k) j =
      ∑ k, (Matrix.vecMul c h_loc_14258) k • G k := fun c => weighted_laurent_linear_combination G h_loc_14258 c
  have hlo_120 : ∀ c : Fin N → F, Matrix.vecMul (Matrix.vecMul c h_loc_14258) h_loc_9929 = c := by
    intro c; rw [Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]
  have h_loc_18132 : ∀ c : Fin N → F, Matrix.vecMul (Matrix.vecMul c h_loc_9929) h_loc_14258 = c := by
    intro c; rw [Matrix.vecMul_vecMul, h2, Matrix.vecMul_one]
  have hlo_136 : ∀ φ, φ ∈ Submodule.span F (Set.range G) ↔
      φ ∈ Submodule.span F (Set.range fun j => ∑ k, ((γ j k : O) : F) • G k) := by
    intro φ
    rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨Matrix.vecMul b h_loc_9929, by rw [hsum, h_loc_18132]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨Matrix.vecMul c h_loc_14258, (hsum c).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [hsum] at hc
    have h0 := Fintype.linearIndependent_iff.1 hG.1 _ hc
    have : Matrix.vecMul c h_loc_14258 = 0 := funext h0
    intro j
    rw [← hlo_120 c, this, Matrix.zero_vecMul]; rfl
  · intro φ
    rw [hG.2.1 φ, hlo_136]
  · intro a
    rw [hsum, ← hG.2.2]
    constructor
    · intro ha k; exact modular_row_congruence O γ a ha k
    · intro ha j
      rw [← hlo_120 a]
      exact modular_row_congruence O γ⁻¹ _ ha j

end basis


section lam

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  (d : Derivation F K K) {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K)
  (ch : ValuationSubring K → Fin n)

def lam {N : ℕ} (G : Fin N → K) (w : ℕ) : Submodule O (Fin N → O) where
  carrier := {c | padic_matrix_polynomial_condition O d B θ ch (fun i => (∑ k, ((c k : O) : F) • G k) / θ i ^ w)}
  add_mem' := by
    intro c c' hc hc' W hW hs
    have h1 := hc W hW hs
    have h2 := hc' W hW hs
    simp only [Pi.add_apply]
    push_cast
    simp only [add_smul, Finset.sum_add_distrib, add_div]
    exact W.nonunits.add_mem h1 h2
  zero_mem' := by
    intro W _ _
    simp
  smul_mem' := by
    intro c x hx W hW hs
    have h1 := hx W hW hs
    have heq : (∑ k, (((c • x) k : O) : F) • G k) / θ (ch W) ^ w =
        algebraMap F K c * ((∑ k, ((x k : O) : F) • G k) / θ (ch W) ^ w) := by
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      simp only [mul_smul, ← Finset.smul_sum]
      rw [Algebra.smul_def, mul_div_assoc]
    simp only at h1 ⊢
    rw [heq]
    exact mul_mem_nonunits W ((hW c).2 c.2) h1

theorem exists_padic_polynomial_family (valuation_test_element : InvariantSpanningFamily) {ν N w : ℕ} (hA : SmoothValuationAtlas O d B θ ch ν)
    {G : Fin N → K} (hG : Dua_100 O d B θ w G) :
    ∃ G' : Fin N → K, Dua_100 O d B θ w G' ∧
      ∀ j : Fin N, ν ≤ j → padic_matrix_polynomial_condition O d B θ ch (fun i => G' j / θ i ^ w) := by
  obtain ⟨γ, hγ, height_bihomogeneous_le⟩ := valuation_test_element O N ν (lam O d B θ ch G w) (by
    intro h
    obtain ⟨a, hu, wed_100⟩ := hA.count (fun k i => (∑ j, ((h k j : O) : F) • G j) / θ i ^ w)
      (fun k i => sum_smul_div_pow_mem O d B θ hG (h k) i)
    refine ⟨a, hu, ?_⟩
    change padic_matrix_polynomial_condition O d B θ ch (fun i => (∑ j, (((∑ k, a k • h k) j : O) : F) • G j) / θ i ^ w)
    have heq : (fun i => (∑ j, (((∑ k, a k • h k) j : O) : F) • G j) / θ i ^ w) =
        ∑ k, a k • (fun i => (∑ j, ((h k j : O) : F) • G j) / θ i ^ w) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      simp only [Algebra.smul_def, map_sum, map_mul, Finset.sum_mul, Finset.sum_div,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show algebraMap O K (a x) = algebraMap F K (a x) from rfl]
      ring
    rw [heq]; exact wed_100)
  exact ⟨_, dual_tangent_family_change_basis O d B θ hG γ hγ, fun j hj => height_bihomogeneous_le j hj⟩

end lam

theorem span_scalar_extension {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F base_field] [Algebra K₀ K]
    [Algebra base_field K] [Algebra F K₀] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F base_field K]
    {N : ℕ} (G : Fin N → K₀) :
    Submodule.span base_field (algebraMap K₀ K '' (Submodule.span F (Set.range G) : Set K₀)) =
      Submodule.span base_field (Set.range (algebraMap K₀ K ∘ G)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hx
    rw [map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have : algebraMap K₀ K (c j • G j) = algebraMap F base_field (c j) • algebraMap K₀ K (G j) := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨G j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩

end conjugate_bound_holds
theorem conjugate_bound_holds : conjugate_bound := by
  intro h_le_7493 h_loc_12504 valuation_test_element h_arg_7377 h_loc_13832 h_arg_4195 F K₀ _ _ _ _ h_mem_1663 K _ _ _ _ _ _ _ _ X d hadj hx hD n' C l O n ν
    B θ ch hg hO h_loc_22492 hA
  have h_ne_111 : O ≠ ⊤ := by
    obtain ⟨x, hxm, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot l.maximalIdeal.ne_bot
    have hlt : l (algebraMap (𝓞 F) F x) < 1 := by
      rw [← NumberField.FinitePlace.norm_embedding_eq]
      exact (NumberField.FinitePlace.norm_lt_one_iff_mem F l.maximalIdeal x).2 hxm
    have hy0 : algebraMap (𝓞 F) F x ≠ 0 := fun h =>
      hx0 (IsFractionRing.injective (𝓞 F) F (by rw [h, map_zero]))
    have hpos : 0 < l (algebraMap (𝓞 F) F x) := NumberField.FinitePlace.pos_iff.2 hy0
    intro htop
    have hmem : (algebraMap (𝓞 F) F x)⁻¹ ∈ O := htop ▸ ValuationSubring.mem_top _
    have hle := (hO _).1 hmem
    rw [map_inv₀] at hle
    have := (one_lt_inv₀ hpos).2 hlt
    linarith
  have hd : d ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hx
    have h1 := hD t
    rw [ht, X.hD] at h1
    simp at h1
  have hB : ∀ w, ∃ G : Fin (dim (IntermediateFieldIndependence_2.prime_matrix_condition_of_siegel_geometry base_field K) w) → K₀,
      (2 ≤ w → Dua_100 O d B θ w G) ∧
      (2 ≤ w → ∀ j : Fin (dim (IntermediateFieldIndependence_2.prime_matrix_condition_of_siegel_geometry base_field K) w), ν ≤ j →
        padic_matrix_polynomial_condition O d B θ ch (fun i => G j / θ i ^ w)) := by
    intro w
    by_cases hw : 2 ≤ w
    · obtain ⟨e, he, hlo_136⟩ := (h_loc_13832 F K₀ h_mem_1663 K X d hadj hx hD w).2.2 hw hg
      obtain ⟨G, hG⟩ := h_loc_12504 F K₀ h_mem_1663 O d h_ne_111 hd n ν B θ ch hA w _ e he hlo_136
      obtain ⟨G', hG', h_mem_816⟩ := conjugate_bound_holds.exists_padic_polynomial_family O d B θ ch valuation_test_element hA hG
      exact ⟨G', fun _ => hG', fun _ => h_mem_816⟩
    · exact ⟨0, fun h => absurd h hw, fun h => absurd h hw⟩
  choose minpoly_estimate h_loc_1919 using hB
  choose relation_witness_compatible hme_102 using fun i => h_arg_7377 F K₀ h_mem_1663 O d h_ne_111 hd (B i) (θ i) (hA.patch i)
  refine ⟨fun w j => algebraMap K₀ K (minpoly_estimate w j),
    (Finset.univ.biUnion relation_witness_compatible).image
      (fun W : ValuationSubring K₀ => (algebraMap K₀ K '' (W : Set K₀))),
    ?_, ?_⟩
  · intro w hw
    refine ⟨?_, fun j => (h_loc_22492 _).2 ⟨_, rfl⟩⟩
    rw [(h_loc_13832 F K₀ h_mem_1663 K X d hadj hx hD w).1]
    have h_loc_4613 : {φ | EquivariantDomainMap d w φ} = (Submodule.span F (Set.range (minpoly_estimate w)) : Set K₀) := by
      ext φ; exact ((h_loc_1919 w).1 hw).2.1 φ
    rw [h_loc_4613, conjugate_bound_holds.span_scalar_extension]; rfl
  intro v wed_100
  have h_iff_47 : ∀ a : F, v (up a) ≤ 1 ↔ a ∈ O := fun a => (wed_100 a).trans (hO a).symm
  refine ⟨fun w hw a U harnack_imaginary_part polynomial_differentiation => h_arg_4195 F K₀ h_mem_1663 K X d hadj hx hD O n B θ h_ne_111 hA.patch w _ (minpoly_estimate w)
    ((h_loc_1919 w).1 hw) v h_iff_47 a U harnack_imaginary_part polynomial_differentiation, ?_⟩
  intro V hV
  set W := V.comap (algebraMap K₀ K) with h_loc_14994
  have h_iff_27 : ∀ f, f ∈ W ↔ algebraMap K₀ K f ∈ V := fun f => ValuationSubring.mem_comap
  have h_le_6571 : ∀ a : F, algebraMap F K a ∈ V ↔ a ∈ O := by
    intro a; rw [IsScalarTower.algebraMap_apply F base_field K, hV]; exact h_iff_47 a
  have h_mem_566 : UniformSectionFrameBounds O W := by
    intro a; rw [h_iff_27, ← IsScalarTower.algebraMap_apply]; exact h_le_6571 a
  set i := ch W with hi
  have h_mem_1894 : (B i : Set K₀) ⊆ W := hA.cover W h_mem_566
  have P := hA.patch i
  obtain ⟨c, h_loc_17032, u, hθ⟩ := P.log W h_mem_1894
  have h_loc_16114 : algebraMap K₀ K (θ i) =
      algebraMap K₀ K c * (X.D (algebraMap K₀ K u) / algebraMap K₀ K u) := by
    rw [hθ, map_mul, map_div₀, hD]
  have h_ne_zero_749 : algebraMap K₀ K (θ i) ≠ 0 := (map_ne_zero _).2 P.ne
  have h_mem_389 : ∀ w, 2 ≤ w → ∀ j, minpoly_estimate w j / θ i ^ w ∈ B i := fun w hw j =>
    conjugate_bound_holds.dual_tangent_ratio_mem O d B θ ((h_loc_1919 w).1 hw) j i
  have is_unit_of_matrix_base_change : ∀ w j, algebraMap K₀ K (minpoly_estimate w j) / algebraMap K₀ K (θ i) ^ w =
      algebraMap K₀ K (minpoly_estimate w j / θ i ^ w) := by
    intro w j; rw [map_div₀, map_pow]
  refine ⟨algebraMap K₀ K (θ i), h_ne_zero_749,
    ⟨algebraMap K₀ K c, (h_iff_27 c).1 h_loc_17032, algebraMap K₀ K u, by rw [pow_one]; exact h_loc_16114⟩, ?_, ?_⟩
  · intro w hw j
    rw [is_unit_of_matrix_base_change]; exact (h_iff_27 _).1 (h_mem_1894 (h_mem_389 w hw j))
  intro hT
  have h_le_8599 : W ∉ relation_witness_compatible i := by
    intro h_integrable_60
    apply hT
    have h_loc_4613 : {φ ∈ V | C.cartier_image_condition F φ} = algebraMap K₀ K '' (W : Set K₀) := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, h_loc_22492]
      constructor
      · rintro ⟨hφ, f, rfl⟩; exact ⟨f, (h_iff_27 f).2 hφ, rfl⟩
      · rintro ⟨f, hf, rfl⟩; exact ⟨(h_iff_27 f).1 hf, f, rfl⟩
    rw [h_loc_4613]
    exact Finset.mem_image.2 ⟨W, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h_integrable_60⟩, rfl⟩
  have nonvanishing_on_closed_ball_of_frequently := hme_102 i W h_le_8599 h_mem_566 h_mem_1894
  have h_loc_19040 : ∀ b ∈ B i, ∃ a : base_field, algebraMap K₀ K b - algebraMap base_field K a ∈ V.nonunits := by
    intro b hb
    obtain ⟨p, projection_intertwines_matrix, hpb⟩ := nonvanishing_on_closed_ball_of_frequently b hb
    refine conjugate_bound_holds.valuation_tower_membership O V (fun a => (h_le_6571 a).2 a.2) _ ((h_iff_27 b).1 (h_mem_1894 hb)) p projection_intertwines_matrix ?_
    rw [h_loc_14994, conjugate_bound_holds.mem_comap_nonunits_iff] at hpb
    have heq : Polynomial.eval₂ ((algebraMap F K).comp O.subtype) (algebraMap K₀ K b) p =
        algebraMap K₀ K (Polynomial.aeval b p) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      ext a
      simp [IsScalarTower.algebraMap_apply F K₀ K]
      rfl
    rw [heq]; exact hpb
  refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
  · obtain ⟨a, ha⟩ := h_loc_19040 _ (h_mem_389 w hw j)
    exact ⟨a, by rw [is_unit_of_matrix_base_change]; exact ha⟩
  have h_loc_7428 : algebraMap K₀ K (minpoly_estimate 2 j) =
      algebraMap K₀ K (minpoly_estimate 2 j / θ i ^ 2) * algebraMap K₀ K (θ i) ^ 2 := by
    rw [← is_unit_of_matrix_base_change, div_mul_cancel₀ _ (pow_ne_zero _ h_ne_zero_749)]
  have hq : algebraMap K₀ K (minpoly_estimate 2 j / θ i ^ 2) ∈ V := (h_iff_27 _).1 (h_mem_1894 (h_mem_389 2 le_rfl j))
  by_cases h_loc_13305 : ∀ b ∈ B i, d b / θ i ∈ W.nonunits
  ·
    have h_mem_816 : minpoly_estimate 2 j / θ i ^ 2 ∈ W.nonunits := (h_loc_1919 2).2 le_rfl j hj W h_mem_566 h_loc_13305
    rw [h_loc_14994, conjugate_bound_holds.mem_comap_nonunits_iff] at h_mem_816
    have h2 := conjugate_bound_holds.mul_mem_nonunits V (V.pow_mem ((h_iff_27 c).1 h_loc_17032) 2) h_mem_816
    refine ⟨algebraMap K₀ K (minpoly_estimate 2 j / θ i ^ 2) * algebraMap K₀ K c ^ 2, ?_, algebraMap K₀ K u, ?_⟩
    · rw [mul_comm]; exact h2
    · beta_reduce; rw [h_loc_7428, h_loc_16114]; ring
  ·
    push Not at h_loc_13305
    obtain ⟨b, hb, admissible_forms_criterion⟩ := h_loc_13305
    obtain ⟨a, ha⟩ := h_loc_19040 b hb
    set u' := algebraMap K₀ K b - algebraMap base_field K a with hu'
    have h_loc_14607 : X.D u' = algebraMap K₀ K (d b) := by
      rw [hu', map_sub, hD, Derivation.map_algebraMap, sub_zero]
    rw [h_loc_14994, conjugate_bound_holds.mem_comap_nonunits_iff] at admissible_forms_criterion
    obtain ⟨hs0, h_mem_1493⟩ := conjugate_bound_holds.inv_mem_of_not_mem_nonunits V admissible_forms_criterion
    have hs : algebraMap K₀ K (d b / θ i) = X.D u' / algebraMap K₀ K (θ i) := by
      rw [map_div₀, h_loc_14607]
    have h_ne_zero_393 : X.D u' ≠ 0 := by intro h0; apply hs0; rw [hs, h0, zero_div]
    have hu0 : u' ≠ 0 := by intro h0; apply h_ne_zero_393; rw [h0, map_zero]
    have hc' : u' * (algebraMap K₀ K (d b / θ i))⁻¹ ∈ V.nonunits := by
      rw [mul_comm]; exact conjugate_bound_holds.mul_mem_nonunits V h_mem_1493 ha
    have h_loc_10794 : algebraMap K₀ K (θ i) =
        u' * (algebraMap K₀ K (d b / θ i))⁻¹ * (X.D u' / u') := by
      rw [hs]; field_simp
    have h1 := conjugate_bound_holds.mul_mem_nonunits V hq hc'
    have h2 := conjugate_bound_holds.mul_mem_nonunits V (ValuationSubring.nonunits_subset hc') h1
    refine ⟨algebraMap K₀ K (minpoly_estimate 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2, ?_,
      u', ?_⟩
    · have e : algebraMap K₀ K (minpoly_estimate 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2 =
          u' * (algebraMap K₀ K (d b / θ i))⁻¹ *
            (algebraMap K₀ K (minpoly_estimate 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹)) := by
        ring
      rw [e]; exact h2
    · beta_reduce; rw [h_loc_7428, h_loc_10794]; ring

end w_arith.ValuedFieldExtensions_5.Scheme
