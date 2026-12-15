import P.Closed_M25736

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Scheme

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace absolute_value_of_ring_of_integers

open Height Finset

theorem prod_infinite_places_eq_prod_embeddings_3 {K : Type} [Field K] [NumberField K] (g : InfinitePlace K → ℝ) :
    ∏ w : InfinitePlace K, g w ^ w.mult = ∏ φ : K →+* ℂ, g (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => g (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => g w) (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, InfinitePlace.card_filter_mk_eq]

theorem card_embeddings_extending_eq_finrank {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    (ψ : L →+* ℂ) :
    Nat.card {φ : F →+* ℂ // φ.comp (algebraMap L F) = ψ} = finrank L F := by
  let _ : Algebra L ℂ := ψ.toAlgebra
  rw [← AlgHom.card L F ℂ, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun φ => { toRingHom := φ.1, commutes' := fun a => RingHom.congr_fun φ.2 a }
      invFun := fun f => ⟨f.toRingHom, by ext a; exact f.commutes a⟩
      left_inv := fun φ => rfl
      right_inv := fun f => rfl }

theorem prod_infinite_places_comap_1 {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    (f : InfinitePlace L → ℝ) :
    ∏ w : InfinitePlace F, f (w.comap (algebraMap L F)) ^ w.mult =
      (∏ v : InfinitePlace L, f v ^ v.mult) ^ finrank L F := by
  classical
  rw [prod_infinite_places_eq_prod_embeddings_3 (fun w => f (w.comap (algebraMap L F))), prod_infinite_places_eq_prod_embeddings_3 f, ← Finset.prod_pow]
  simp_rw [InfinitePlace.comap_mk]
  rw [← Finset.prod_fiberwise Finset.univ (fun φ : F →+* ℂ => φ.comp (algebraMap L F))
    (fun φ => f (InfinitePlace.mk (φ.comp (algebraMap L F))))]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => f (InfinitePlace.mk ψ))
    (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const]
  congr 1
  rw [← card_embeddings_extending_eq_finrank (F := F) ψ, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem mul_height_integral_base_change {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    {ι : Type} [Finite ι] (y : ι → 𝓞 L) (hy : y ≠ 0) :
    mulHeight (fun i => algebraMap L F (y i)) = mulHeight (fun i => (y i : L)) ^ finrank L F := by
  classical
  set y' : ι → 𝓞 F := fun i => algebraMap (𝓞 L) (𝓞 F) (y i) with hy'
  have hc : ∀ i, ((y' i : 𝓞 F) : F) = algebraMap L F (y i) := fun i => rfl
  have hyL : (fun i => (y i : L)) ≠ 0 := by
    intro h; apply hy; funext i; exact RingOfIntegers.coe_injective (by simpa using congrFun h i)
  have definable_irreducible_chart_criterion : (fun i => algebraMap L F (y i)) ≠ 0 := by
    intro h; apply hyL; funext i; exact (algebraMap L F).injective (by simpa using congrFun h i)
  have h_ne_zero_1007 : y' ≠ 0 := by
    intro h; apply definable_irreducible_chart_criterion; funext i; rw [← hc i, congrFun h i]; simp
  have h1 := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy
  have h2 := NumberField.absNorm_mul_finprod_finitePlace_eq_one h_ne_zero_1007
  have hlo_136 : Ideal.span (Set.range y') =
      Ideal.map (algebraMap (𝓞 L) (𝓞 F)) (Ideal.span (Set.range y)) := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  rw [hlo_136, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 L) L (𝓞 F) F] at h2
  rw [NumberField.mulHeight_eq definable_irreducible_chart_criterion, NumberField.mulHeight_eq hyL]
  have hinf := prod_infinite_places_comap_1 (F := F) (fun v : InfinitePlace L => ⨆ i, v (y i : L))
  simp only [InfinitePlace.comap_apply] at hinf
  rw [hinf]
  set N : ℝ := (Ideal.absNorm (Ideal.span (Set.range y)) : ℝ)
  have hN : N ≠ 0 := by
    intro h0; rw [h0] at h1; simp at h1
  have e1 : ∏ᶠ (v : FinitePlace L), ⨆ i, v (y i : L) = N⁻¹ := eq_inv_of_mul_eq_one_right h1
  have e2 : ∏ᶠ (v : FinitePlace F), ⨆ i, v (algebraMap L F (y i)) = (N ^ finrank L F)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    push_cast at h2; simpa [hc, N] using h2
  rw [e1, e2, mul_pow, inv_pow]

theorem mul_height_base_change {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    {ι : Type} [Fintype ι] (x : ι → L) :
    mulHeight (fun i => algebraMap L F (x i)) = mulHeight x ^ finrank L F := by
  classical
  by_cases hx : x = 0
  · subst hx; simp [mulHeight_zero]
  have hint : ∀ i, ∃ n : ℕ, n ≠ 0 ∧ IsIntegral ℤ ((n : L) * x i) := fun i => by
    obtain ⟨n, hn, -, h⟩ := NumberField.exists_nat_le_mulHeight₁ (x i); exact ⟨n, hn, h⟩
  choose n hn hni using hint
  set M : ℕ := ∏ i, n i
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hn i
  have h_loc_12217 : ∀ i, IsIntegral ℤ ((M : L) * x i) := fun i => by
    have : (M : L) * x i = ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : L) * ((n i : L) * x i) := by
      rw [← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    rw [this]; exact IsIntegral.mul (isIntegral_natCast _) (hni i)
  let y : ι → 𝓞 L := fun i => ⟨(M : L) * x i, h_loc_12217 i⟩
  have hy : y ≠ 0 := by
    intro h; apply hx; funext i
    have h3 : (M : L) * x i = 0 := by
      have := congrArg (fun t : 𝓞 L => (t : L)) (congrFun h i)
      exact this.trans (by simp)
    exact (mul_eq_zero.mp h3).resolve_left (by exact_mod_cast hM)
  have eL : (fun i => (y i : L)) = (M : L) • x := by funext i; rfl
  have upper_half_plane_twist : (fun i => algebraMap L F (y i)) = (M : F) • fun i => algebraMap L F (x i) := by
    funext i
    show algebraMap L F ((M : L) * x i) = (M : F) * algebraMap L F (x i)
    rw [map_mul, map_natCast]
  have h := mul_height_integral_base_change (F := F) y hy
  rw [eL, upper_half_plane_twist, mulHeight_smul_eq_mulHeight _ (by exact_mod_cast hM),
    mulHeight_smul_eq_mulHeight _ (by exact_mod_cast hM)] at h
  exact h

theorem log_height_base_change {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    {ι : Type} [Fintype ι] (x : ι → L) :
    logHeight (fun i => algebraMap L F (x i)) = finrank L F * logHeight x := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mul_height_base_change, Real.log_pow]

theorem log_height_le_sum_coordinate_heights {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
    (b : ι → F) : logHeight (fun o : Option ι => o.elim 1 b) ≤ ∑ i, logHeight₁ (b i) := by
  classical
  have h0 : ∀ i, (![b i, 1] : Fin 2 → F) ≠ 0 := fun i h => by simpa using congrFun h 1
  have height_bound_prod := logHeight_fun_prod_eq (x := fun i => (![b i, 1] : Fin 2 → F)) h0
  simp only [← logHeight₁_eq_logHeight] at height_bound_prod
  rw [← height_bound_prod]
  let f : Option ι → ι → Fin 2 := fun o a => o.elim 1 fun i => if a = i then 0 else 1
  have hf : (fun o : Option ι => o.elim 1 b) =
      (fun I : ι → Fin 2 => ∏ a, (![b a, 1] : Fin 2 → F) (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [f]
    | some i =>
      simp only [Function.comp_apply, f, Option.elim_some]
      rw [Finset.prod_eq_single i]
      · simp
      · intro a _ ha; simp [ha]
      · simp
  rw [hf]
  exact logHeight_comp_le _ _

end absolute_value_of_ring_of_integers

namespace absolute_value_of_ring_of_integers

open Height Finset

def pull {A B C : Type} [Ring A] [Ring B] [Ring C] (ι : B →+* C) (hι : Function.Injective ι)
    (f : A →+* C) (h : ∀ a, ∃ b, f a = ι b) : A →+* B where
  toFun a := (h a).choose
  map_one' := hι (by rw [← (h 1).choose_spec, map_one, map_one])
  map_mul' a b := by
    have hs : ∀ a, ι (h a).choose = f a := fun a => (h a).choose_spec.symm
    exact hι (by rw [hs (a * b), map_mul ι, hs a, hs b, map_mul f])
  map_zero' := hι (by rw [← (h 0).choose_spec, map_zero, map_zero])
  map_add' a b := by
    have hs : ∀ a, ι (h a).choose = f a := fun a => (h a).choose_spec.symm
    exact hι (by rw [hs (a + b), map_add ι, hs a, hs b, map_add f])

theorem embedding_pull_eq {A B C : Type} [Ring A] [Ring B] [Ring C] (ι : B →+* C)
    (hι : Function.Injective ι) (f : A →+* C) (h : ∀ a, ∃ b, f a = ι b) (a : A) :
    ι (pull ι hι f h a) = f a := (h a).choose_spec.symm

theorem prime_parameter_growth_bound {F : Type} [Field F] [NumberField F] [Algebra F base_field] {ι : Type} [Fintype ι]
    (b : ι → F) :
    (finrank ℚ F : ℝ) * DynamicalSetting_1.height_1 (fun o : Option ι => o.elim 1 fun i => algebraMap F base_field (b i))
      ≤ ∑ i, logHeight₁ (b i) := by
  classical
  set x : Option ι → base_field := fun o => o.elim 1 fun i => algebraMap F base_field (b i) with h_arg_1444
  let φ : F →ₐ[ℚ] base_field := (algebraMap F base_field).toRatAlgHom
  have hle : DynamicalSetting_1.coordinate_field_2 x ≤ φ.fieldRange := by
    rw [DynamicalSetting_1.coordinate_field_2, IntermediateField.adjoin_le_iff]
    rintro _ ⟨o, rfl⟩
    rw [SetLike.mem_coe, AlgHom.mem_fieldRange]
    cases o with
    | none => exact ⟨1, map_one φ⟩
    | some i => exact ⟨b i, rfl⟩
  have hpre : ∀ l : DynamicalSetting_1.coordinate_field_2 x, ∃ a : F, algebraMap (DynamicalSetting_1.coordinate_field_2 x) base_field l =
      algebraMap F base_field a := fun l => by
    obtain ⟨a, ha⟩ := AlgHom.mem_fieldRange.mp (hle l.2)
    exact ⟨a, ha.symm⟩
  let e : DynamicalSetting_1.coordinate_field_2 x →+* F :=
    pull (algebraMap F base_field) (algebraMap F base_field).injective (algebraMap (DynamicalSetting_1.coordinate_field_2 x) base_field) hpre
  let _ : Algebra (DynamicalSetting_1.coordinate_field_2 x) F := e.toAlgebra
  have : IsScalarTower ℚ (DynamicalSetting_1.coordinate_field_2 x) F := IsScalarTower.of_algebraMap_eq fun r =>
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ F)
      ((algebraMap (DynamicalSetting_1.coordinate_field_2 x) F).comp (algebraMap ℚ (DynamicalSetting_1.coordinate_field_2 x)))) r
  let shifted_weierstrass_value : Option ι → DynamicalSetting_1.coordinate_field_2 x := fun o =>
    ⟨x o, IntermediateField.subset_adjoin ℚ _ ⟨o, rfl⟩⟩
  have hxL : (fun o => algebraMap (DynamicalSetting_1.coordinate_field_2 x) F (shifted_weierstrass_value o)) =
      fun o : Option ι => o.elim 1 b := by
    funext o
    apply (algebraMap F base_field).injective
    rw [show algebraMap (DynamicalSetting_1.coordinate_field_2 x) F (shifted_weierstrass_value o) = e (shifted_weierstrass_value o) from rfl, embedding_pull_eq]
    cases o with
    | none => simp [shifted_weierstrass_value, x]
    | some i => rfl
  have is_unit_of_matrix_base_change := log_height_base_change (F := F) shifted_weierstrass_value
  rw [hxL] at is_unit_of_matrix_base_change
  have hH : DynamicalSetting_1.height_1 x = logHeight shifted_weierstrass_value / (finrank ℚ (DynamicalSetting_1.coordinate_field_2 x) : ℝ) := rfl
  have hrank := Module.finrank_mul_finrank ℚ (DynamicalSetting_1.coordinate_field_2 x) F
  have hpos : (0 : ℝ) < finrank ℚ (DynamicalSetting_1.coordinate_field_2 x) := by exact_mod_cast Module.finrank_pos
  calc (finrank ℚ F : ℝ) * DynamicalSetting_1.height_1 x
      = finrank (DynamicalSetting_1.coordinate_field_2 x) F * logHeight shifted_weierstrass_value := by
        rw [hH, ← hrank]; push_cast; field_simp
    _ = logHeight (fun o : Option ι => o.elim 1 b) := is_unit_of_matrix_base_change.symm
    _ ≤ ∑ i, logHeight₁ (b i) := log_height_le_sum_coordinate_heights b

theorem trace_span_of_paired_scalars {K : Type} [Field K] [Algebra base_field K] (j : K →+* K) (c : base_field) :
    ∃ c', j (algebraMap base_field K c) = algebraMap base_field K c' := by
  obtain ⟨p, hp0, hpc⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ base_field).mpr
    (Algebra.IsAlgebraic.isAlgebraic c)
  set q : Polynomial base_field := p.map (Int.castRingHom base_field)
  have tan_101 : q ≠ 0 := by
    simpa [q] using (Polynomial.map_ne_zero_iff (Int.castRingHom base_field).injective_int).mpr hp0
  have scaled_root_bound : (q.map (algebraMap base_field K)).eval (j (algebraMap base_field K c)) = 0 := by
    rw [Polynomial.map_map, Polynomial.eval_map]
    have : (algebraMap base_field K).comp (Int.castRingHom base_field) = j.comp (Int.castRingHom K) :=
      RingHom.ext_int _ _
    rw [this, ← Polynomial.hom_eval₂]
    have h2 : Polynomial.eval₂ (Int.castRingHom K) (algebraMap base_field K c) p =
        algebraMap base_field K (Polynomial.eval₂ (Int.castRingHom base_field) c p) := by
      rw [Polynomial.hom_eval₂]; congr 1; exact RingHom.ext_int _ _
    rw [h2]
    have h3 : Polynomial.eval₂ (Int.castRingHom base_field) c p = 0 := by
      rw [Polynomial.aeval_def] at hpc
      rwa [show algebraMap ℤ base_field = Int.castRingHom base_field from RingHom.ext_int _ _] at hpc
    rw [h3, map_zero, map_zero]
  have hmem : j (algebraMap base_field K c) ∈ (q.map (algebraMap base_field K)).roots := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero tan_101)]; exact scaled_root_bound
  rw [(IsAlgClosed.splits q).roots_map (algebraMap base_field K), Multiset.mem_map] at hmem
  obtain ⟨c', -, hc'⟩ := hmem
  exact ⟨c', hc'.symm⟩

theorem scalar_tower_action_extension {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F base_field]
    [Algebra K₀ K] [Algebra base_field K] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F base_field K]
    (ρ : (base_field ≃ₐ[F] base_field) →* (K ≃+* K))
    (h_le_5827 : ∀ γ c, ρ γ (algebraMap base_field K c) = algebraMap base_field K (γ c))
    (h_le_2977 : ∀ γ a, ρ γ (algebraMap K₀ K a) = algebraMap K₀ K a)
    (hadj : IntermediateField.adjoin base_field (Set.range (algebraMap K₀ K)) = ⊤)
    (j : K ≃+* K) (hj : ∀ a, j (algebraMap K₀ K a) = algebraMap K₀ K a) :
    ∃ γ : base_field ≃ₐ[F] base_field, ∀ y, j y = ρ γ y := by
  have hi : Function.Injective (algebraMap base_field K) := (algebraMap base_field K).injective
  let g := pull (algebraMap base_field K) hi ((j : K →+* K).comp (algebraMap base_field K))
    (trace_span_of_paired_scalars (j : K →+* K))
  let g' := pull (algebraMap base_field K) hi ((j.symm : K →+* K).comp (algebraMap base_field K))
    (trace_span_of_paired_scalars (j.symm : K →+* K))
  have hg : ∀ c, algebraMap base_field K (g c) = j (algebraMap base_field K c) := fun c =>
    embedding_pull_eq _ hi _ _ c
  have hg' : ∀ c, algebraMap base_field K (g' c) = j.symm (algebraMap base_field K c) := fun c =>
    embedding_pull_eq _ hi _ _ c
  have h1 : g.comp g' = RingHom.id base_field := by
    ext c; apply hi; simp only [RingHom.comp_apply, RingHom.id_apply, hg, hg',
      RingEquiv.apply_symm_apply]
  have h2 : g'.comp g = RingHom.id base_field := by
    ext c; apply hi; simp only [RingHom.comp_apply, RingHom.id_apply, hg, hg',
      RingEquiv.symm_apply_apply]
  let γ : base_field ≃ₐ[F] base_field := AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom g g' h1 h2) fun a => by
    apply hi
    show algebraMap base_field K (g _) = _
    rw [hg, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F K₀ K, hj]
  refine ⟨γ, fun y => ?_⟩
  have hle : Subfield.closure (Set.range (algebraMap base_field K) ∪ Set.range (algebraMap K₀ K)) ≤
      RingHom.eqLocusField (j : K →+* K) ((ρ γ : K ≃+* K) : K →+* K) := by
    rw [Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
    · show j (algebraMap base_field K c) = ρ γ (algebraMap base_field K c)
      rw [h_le_5827, ← hg]; rfl
    · show j (algebraMap K₀ K a) = ρ γ (algebraMap K₀ K a)
      rw [hj, h_le_2977]
  rw [← IntermediateField.adjoin_toSubfield, hadj, IntermediateField.top_toSubfield] at hle
  exact hle (Subfield.mem_top y)

end absolute_value_of_ring_of_integers

theorem absolute_value_of_ring_of_integers : closed_place_bound := by
  intro h_loc_22745 F K₀ _ _ _ _ h_mem_1663 K _ _ _ _ _ _ _ _ X d hadj hx hD n z G hP
  obtain ⟨⟨ρ, h_le_5827, h_le_2977⟩, hfix, -⟩ := h_loc_22745 F K₀ h_mem_1663 K X d hadj hx hD
  obtain ⟨h_arg_9524, hne_106, h_loc_3456, exists_weighted_homogeneous_monic_relation⟩ := hP
  have hinj : Function.Injective (algebraMap F base_field) := (algebraMap F base_field).injective
  have hsupp : (G.map (algebraMap F base_field)).support = G.support :=
    MvPolynomial.support_map_of_injective G hinj
  have h_loc_20923 : SmoothCurve_1.QuadraticAlgebraPresentation n (fun i => algebraMap K₀ K (z i))
      (G.map (algebraMap F base_field)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      have ha : a ∈ IntermediateField.adjoin F (Set.range z) := h_arg_9524 ▸ IntermediateField.mem_top
      let φ := IsScalarTower.toAlgHom F K₀ K
      have h1 : φ a ∈ (IntermediateField.adjoin F (Set.range z)).map φ := ⟨a, ha, rfl⟩
      rw [IntermediateField.adjoin_map, ← Set.range_comp] at h1
      have hle : IntermediateField.adjoin F (Set.range (φ ∘ z)) ≤
          (IntermediateField.adjoin base_field
            (Set.range fun i => algebraMap K₀ K (z i))).restrictScalars F := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        exact IntermediateField.subset_adjoin base_field _ hy
      exact hle h1
    · intro h
      exact hne_106 (MvPolynomial.map_injective _ hinj (by rw [h, map_zero]))
    · rw [MvPolynomial.aeval_map_algebraMap]
      show MvPolynomial.aeval (algebraMap K₀ K ∘ z) G = 0
      rw [MvPolynomial.aeval_algebraMap_apply, h_loc_3456, map_zero]
    · unfold MvPolynomial.totalDegree
      rw [hsupp]
      exact exists_weighted_homogeneous_monic_relation
  let C : GaloisEquivariantPlaneData F K n :=
    { ρ := ρ
      z := fun i => algebraMap K₀ K (z i)
      G := G.map (algebraMap F base_field)
      map_aeval_eq_aeval_map_of_compatible := h_le_5827
      fix := fun γ i => h_le_2977 γ (z i)
      energy_gap_le_perturbed_norm_sq := h_loc_20923
      rat := fun m => ⟨G.coeff m, (MvPolynomial.coeff_map _ _ _).symm⟩ }
  have hH : C.H = DynamicalSetting_1.height_1 (fun o : Option (G.map (algebraMap F base_field)).support =>
      o.elim 1 fun m => algebraMap F base_field (G.coeff m)) := by
    show ht _ = _
    unfold ht
    congr 1
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · rw [hH]
    refine (absolute_value_of_ring_of_integers.prime_parameter_growth_bound (fun m : (G.map (algebraMap F base_field)).support => G.coeff m)).trans
      (le_of_eq ?_)
    rw [Finset.sum_coe_sort (G.map (algebraMap F base_field)).support
      (fun m => Height.logHeight₁ (G.coeff m)),
      hsupp]
    rfl
  · rw [hH]
    unfold DynamicalSetting_1.height_1
    exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)
  · intro y
    constructor
    · intro hy
      refine hfix y fun j hj => ?_
      obtain ⟨γ, hγ⟩ := absolute_value_of_ring_of_integers.scalar_tower_action_extension ρ h_le_5827 h_le_2977 hadj j hj
      rw [hγ]
      exact hy γ fun a => γ.commutes a
    · rintro ⟨a, rfl⟩ γ _
      exact h_le_2977 γ a
  · intro E _ _ y hy γ hγ
    have hle : Subfield.closure (Set.range (algebraMap K₀ K) ∪
        Set.range fun a : E => algebraMap base_field K (up a)) ≤
        RingHom.eqLocusField ((ρ γ : K ≃+* K) : K →+* K) (RingHom.id K) := by
      rw [Subfield.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact h_le_2977 γ a
      · show ρ γ (algebraMap base_field K (up a)) = algebraMap base_field K (up a)
        rw [h_le_5827, hγ]
    exact hle hy

end w_arith.ValuedFieldExtensions_5.Scheme
