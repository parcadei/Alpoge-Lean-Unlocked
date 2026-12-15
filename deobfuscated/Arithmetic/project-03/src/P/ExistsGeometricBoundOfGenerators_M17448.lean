import P.WeierstrassPrimeSpecialization_M89001

noncomputable section
namespace w_arith.AbelianHeights_1.bombieri_lang_height_hypothesis
open CategoryTheory Limits AlgebraicGeometry Algebra CommRingCat

variable {R L B : Type} [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L] [IsFractionRing R L] [CommRing B]
  {E S Y Y' : Scheme.{0}}

theorem ext {f g : Y ⟶ E} (s : E ⟶ S) [IsSeparated s] (h : f ≫ s = g ≫ s) (ι : Y' ⟶ Y)
    [IsSchemeTheoreticallyDominant ι] (e : ι ≫ f = ι ≫ g) : f = g := by
  let f' : Over.mk (f ≫ s) ⟶ Over.mk s := Over.homMk f
  let g' : Over.mk (f ≫ s) ⟶ Over.mk s := Over.homMk g
  let ι' : Over.mk (ι ≫ f ≫ s) ⟶ Over.mk (f ≫ s) := Over.homMk ι
  have : IsSeparated (Over.mk s).hom := ‹_›
  have : IsIso (equalizer.ι f' g').left := IsClosedImmersion.isIso_iff_ker_eq_bot.2 (le_bot_iff.1
    ((Scheme.Hom.le_ker_comp (equalizer.lift (f := f') (g := g') ι' (by ext1; exact e)).left _).trans_eq
      (by rw [← Over.comp_left, equalizer.lift_ι]; exact ι.ker_eq_bot)))
  rw [← cancel_epi (equalizer.ι f' g').left]
  exact congr($(equalizer.condition f' g').left)

theorem aeval_aeval_eq_zero_or_pow_mul_unit {F : Type} [Field F] {c : B →+* F} (h : Function.Injective c) :
    IsSchemeTheoreticallyDominant (Spec.map (ofHom c)) :=
  have := h.isDomain
  have : IsDominant (Spec.map (ofHom c)) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical c).2
    (((RingHom.injective_iff_ker_eq_bot c).1 h).trans_le bot_le)⟩
  .of_isDominant _

theorem spec_map_comp_assoc {A A' : Type} [CommRing A] [CommRing A'] (u : B →+* A) (v : A →+* A') :
    Spec.map (ofHom v) ≫ Spec.map (ofHom u) = Spec.map (ofHom (v.comp u)) := (Spec.map_comp _ _).symm

theorem exists_rational_specialization_ring (q : Spec (of B)) {t : B} (h : t ∉ q.asIdeal) :
    ∃ q', Spec.map (ofHom (algebraMap B (Localization.Away t))) q' = q :=
  (PrimeSpectrum.localization_away_comap_range (Localization.Away t) t).ge h

theorem localization_away_map_injective {t : B} (c : Localization.Away t →ₐ[B] FractionRing B) : Function.Injective c :=
  (IsLocalization.injective_iff_map_algebraMap_eq (.powers t) c.toRingHom).2 fun a b => ⟨congrArg _, fun k =>
    congrArg _ (IsFractionRing.injective B _ ((c.commutes a).symm.trans (k.trans (c.commutes b))))⟩

theorem exists_common_number_field {A : Type} [CommRing A] [IsLocalRing B] (g : Spec (of B) ⟶ E) (χ : Spec (of A) ⟶ E)
    [IsOpenImmersion χ]
    (h : g (IsLocalRing.closedPoint B) ∈ Set.range χ) : ∃ α : A →+* B, Spec.map (ofHom α) ≫ χ = g := by
  obtain ⟨a, e⟩ := Spec.map_surjective (IsOpenImmersion.lift χ g (Set.range_subset_iff.2 fun x =>
    ((IsLocalRing.specializes_closedPoint x).map g.continuous).mem_open χ.isOpenEmbedding.isOpen_range h))
  exact ⟨a.hom, by rw [ofHom_hom, e, IsOpenImmersion.lift_fac]⟩

theorem exists_siegel_combination_matrix (y : Y ⟶ Spec (of R)) [Smooth y] (x : Y) : ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B)
    (_ : Algebra R B) (_ : IsStandardSmooth R B) (κ : Spec (of B) ⟶ Y) (q : Spec (of B)), IsOpenImmersion κ ∧ κ q = x ∧
      κ ≫ y = Spec.map (ofHom (algebraMap R B)) := by
  obtain ⟨A, κ, _, ⟨q, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (x := x) (U := ⊤) trivial
  obtain ⟨r, e⟩ := Spec.map_surjective (κ ≫ y)
  have : r.hom.Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)).1 (e ▸ inferInstance)
  algebraize [r.hom]
  have := q.2
  obtain ⟨t, m, _⟩ := IsSmoothAt.exists_notMem_isStandardSmooth R q.asIdeal
  obtain ⟨q, rfl⟩ := exists_rational_specialization_ring q m
  let B := Localization.Away t
  have := q.2
  have := localization_at_prime_is_domain R q.asIdeal
  have := FiniteType.isNoetherianRing R B
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker (algebraMap B (Localization.AtPrime q.asIdeal)))
  choose! u hu using fun b (h : b ∈ s) => (IsLocalization.map_eq_zero_iff q.asIdeal.primeCompl _ b).1
    (hs.le (Submodule.subset_span h))
  obtain ⟨q', e'⟩ := exists_rational_specialization_ring q (∏ b ∈ s, u b).2
  have := IsStandardSmooth.localization_away (S := Localization.Away (∏ b ∈ s, u b).1) (∏ b ∈ s, u b).1
  refine ⟨Localization.Away (∏ b ∈ s, u b).1, inferInstance, Function.Injective.isDomain (IsLocalization.Away.lift _
    (IsLocalization.map_units (Localization.AtPrime q.asIdeal) (∏ b ∈ s, u b)))
    ((IsLocalization.injective_iff_map_algebraMap_eq (.powers (∏ b ∈ s, u b).1) _).2 fun b c => ⟨congrArg
        _, fun h => ?_⟩), inferInstance, .trans R B _,
    Spec.map (ofHom (algebraMap B _)) ≫ Spec.map (ofHom (algebraMap A B)) ≫ κ, q', inferInstance, by
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, e'], by
      rw [Category.assoc, Category.assoc, ← e, ← Spec.map_comp, ← Spec.map_comp]; rfl⟩
  rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, ← RingHom.sub_mem_ker_iff, ← hs] at h
  exact (RingHom.sub_mem_ker_iff _).1 (Submodule.span_le.2 (fun b m => (IsLocalization.map_eq_zero_iff
    (.powers (∏ b ∈ s, u b).1) _ b).2 ⟨⟨_, Submonoid.mem_powers _⟩, zero_dvd_iff.1 ((hu b m).symm.dvd.trans
      (mul_dvd_mul_right (map_dvd (Submonoid.subtype _) (Finset.dvd_prod_of_mem u m)) b))⟩) h)

def edge_embedding_compatible (s : E ⟶ S) : Prop := ∀ (R L : Type) [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
  [IsFractionRing R L] (z : Spec (of R) ⟶ S) (Y Y' : Scheme.{0}) (y : Y ⟶ Spec (of R)) (y' : Y' ⟶ Spec (of
      L)) (j : Y' ⟶ Y),
  Smooth y → IsPullback j y' y (Spec.map (ofHom (algebraMap R L))) → ∀ φ : Y' ⟶ E, φ ≫ s = j ≫ y ≫ z →
    ∃! f : Y ⟶ E, f ≫ s = y ≫ z ∧ j ≫ f = φ

def StableLiftFamily (B A : Type) [CommRing B] [CommRing A] [Algebra B A] (Q : Spec (of (FractionRing B)) ⟶ E) : Prop :=
  ∃ (c : A →ₐ[B] FractionRing B) (g : Spec (of A) ⟶ E), Spec.map (ofHom c.toRingHom) ≫ g = Q

theorem extension_of_standard_smooth_lifting (s : E ⟶ S) [IsSeparated s] [S.IsSeparated] (h : ∀ (R B : Type) [CommRing R] [IsDedekindDomain R]
    [CommRing B] [IsDomain B] [Algebra R B] [IsStandardSmooth R B] (z : Spec (of R) ⟶ S) (Q : Spec (of
        (FractionRing B)) ⟶ E),
    Q ≫ s = Spec.map (ofHom (algebraMap R _)) ≫ z → (∀ (p : Ideal B) [p.IsPrime], p.under R = ⊥ →
      StableLiftFamily B (Localization.AtPrime p) Q) → ∀ q : Ideal B, q.IsPrime → ∃ t ∉ q, StableLiftFamily B (Localization.Away t) Q) :
    edge_embedding_compatible s := by
  intro R L _ _ _ _ _ z Y Y' y y' j _ pb φ hφ
  have := aeval_aeval_eq_zero_or_pow_mul_unit (IsFractionRing.injective R L)
  have : IsSchemeTheoreticallyDominant j := .of_isPullback pb.flip
  have : QuasiCompact j := MorphismProperty.of_isPullback pb.flip inferInstance
  have : IsPreimmersion j := MorphismProperty.of_isPullback pb.flip (.of_isLocalization (nonZeroDivisors R))
  have : Flat j := MorphismProperty.of_isPullback pb.flip ((HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat L (nonZeroDivisors R))))
  refine existsUnique_of_exists_of_unique ?_ fun f g a b => ext s (a.1.trans b.1.symm) j (a.2.trans b.2.symm)
  have loc : ∀ x : Y, ∃ (U : Scheme.{0}) (κ : U ⟶ Y) (g : U ⟶ E), IsOpenImmersion κ ∧ (∃ u, κ u = x) ∧ g ≫
      s = κ ≫ y ≫ z ∧
      ∀ (W : Scheme.{0}) (a : W ⟶ U) (b : W ⟶ Y'), a ≫ κ = b ≫ j → a ≫ g = b ≫ φ := fun x => by
    obtain ⟨B, _, _, _, _, κ, q, _, rfl, e⟩ := exists_siegel_combination_matrix y x
    have up : ∀ (A : Type) [CommRing A] [Algebra B A], (∀ r : nonZeroDivisors R, IsUnit ((algebraMap B A).comp
        (algebraMap R B) r)) → ∃ ι, ι ≫ j = Spec.map (ofHom (algebraMap B A)) ≫ κ := fun A _ _ u =>
      ⟨pb.lift _ (Spec.map (ofHom (IsLocalization.lift u))) (by
        rw [Category.assoc, e, spec_map_comp_assoc, spec_map_comp_assoc, IsLocalization.lift_comp]), pb.lift_fst _ _ _⟩
    have cm : ∀ {A : Type} [CommRing A] [Algebra B A] (c : A →ₐ[B] FractionRing B), Spec.map (ofHom c.toRingHom) ≫
        Spec.map (ofHom (algebraMap B A)) ≫ κ = Spec.map (ofHom (algebraMap B _)) ≫ κ := fun c => by
      rw [← Category.assoc, spec_map_comp_assoc]; exact congrArg (fun r => Spec.map (ofHom r) ≫ κ) c.comp_algebraMap
    obtain ⟨ι, hι⟩ := up (FractionRing B) fun r => Ne.isUnit ((map_ne_zero_iff (algebraMap R (FractionRing B))
      (FaithfulSMul.algebraMap_injective _ _)).2 (nonZeroDivisors.ne_zero r.2))
    obtain ⟨t, m, c, g, hg⟩ := h R B z (ι ≫ φ) (by
      rw [Category.assoc, hφ, reassoc_of% hι, reassoc_of% e, ← Category.assoc, spec_map_comp_assoc]) (fun p _ b => by
        obtain ⟨ι', k⟩ := up (Localization.AtPrime p) fun r => IsLocalization.map_units _
          (⟨_, fun m => nonZeroDivisors.ne_zero r.2 (b.le m)⟩ : p.primeCompl)
        exact ⟨Algebra.ofId _ _ |>.restrictScalars B, ι' ≫ φ, by
          rw [← Category.assoc, (cancel_mono j).1 (((Category.assoc _ _ _).trans (k ▸ cm _)).trans
              hι.symm)]⟩) q.asIdeal q.2
    obtain ⟨q, rfl⟩ := exists_rational_specialization_ring q m
    have := aeval_aeval_eq_zero_or_pow_mul_unit (c := c.toRingHom) (localization_away_map_injective c)
    have w := (cm c).trans hι.symm
    generalize Spec.map (ofHom c.toRingHom) = γ at *
    have o : g ≫ s = (Spec.map (ofHom (algebraMap B _)) ≫ κ) ≫ y ≫ z := ext (terminal.from S)
        (terminal.hom_ext _ _) γ (by
      rw [reassoc_of% hg, hφ, ← Category.assoc γ, w, Category.assoc])
    refine ⟨_, _, g, inferInstance, ⟨q, Scheme.Hom.comp_apply _ _ _⟩, o, fun W a b k => ?_⟩
    have : IsSchemeTheoreticallyDominant (pullback.lift γ ι w) :=
      .of_isPullback (.of_horiz_isIso_mono (fst := 𝟙 _) ⟨(Category.id_comp _).trans (pullback.lift_fst _ _ _).symm⟩)
    rw [← pullback.lift_fst a b k, Category.assoc, ext s (f := pullback.fst _ _ ≫ g) (g := pullback.snd _ _ ≫ φ) (by
      rw [Category.assoc, o, pullback.condition_assoc, Category.assoc, hφ]) (pullback.lift γ ι w) (by
      rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, hg]), pullback.lift_snd_assoc]
  choose U κ g op local_orbit_comparison o c using loc
  have cp : ∀ a b, pullback.fst (κ a) (κ b) ≫ g a = pullback.snd _ _ ≫ g b := fun a b => ext s (by
    rw [Category.assoc, Category.assoc, o, o, pullback.condition_assoc]) (pullback.fst (pullback.fst _ _ ≫ κ a) j) (by
      rw [← Category.assoc, ← Category.assoc, c a _ _ (pullback.snd _ _) ((Category.assoc _ _ _).trans
          pullback.condition),
        c b _ _ (pullback.snd _ _) ((Category.assoc _ _ _).trans ((congrArg _ pullback.condition.symm).trans
          pullback.condition))])
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers Y U κ (fun x => ⟨x, local_orbit_comparison x⟩) op
  have e : ∀ a : Y, κ a ≫ _ = g a := 𝒰.ι_glueMorphisms g cp
  exact ⟨_, 𝒰.hom_ext _ _ fun a => ((reassoc_of% (e a)) s).trans (o a), Scheme.Cover.hom_ext (𝒰.pullback₁
      j) _ _ fun a =>
    (pullback.condition_assoc _).trans ((congrArg _ (e a)).trans (c a _ _ _ pullback.condition.symm))⟩

theorem identity_embedding_compatible : edge_embedding_compatible (𝟙 S) := fun _ _ _ _ _ _ _ z _ _ y _ _ _ _ φ e =>
  ⟨y ≫ z, ⟨Category.comp_id _, e.symm.trans (Category.comp_id φ)⟩, fun f h => (Category.comp_id f).symm.trans h.1⟩

theorem edge_embedding_compatible.witt_filtration_finset_prod {E' : Scheme.{0}} {s : E ⟶ S} {s' : E' ⟶ S} (h : edge_embedding_compatible s) (h' : edge_embedding_compatible s') :
    edge_embedding_compatible (pullback.fst s s' ≫ s) := by
  intro R L _ _ _ _ _ z Y Y' y y' j cont_diff_at_smul_fderiv_apply pb φ e
  obtain ⟨f, a, u⟩ := h R L z Y Y' y y' j cont_diff_at_smul_fderiv_apply pb (φ ≫ pullback.fst _ _) (by simpa using e)
  obtain ⟨f', a', u'⟩ := h' R L z Y Y' y y' j cont_diff_at_smul_fderiv_apply pb (φ ≫ pullback.snd _ _) (by simpa [pullback.condition] using e)
  exact ⟨pullback.lift f f' (a.1.trans a'.1.symm), ⟨by rw [pullback.lift_fst_assoc, a.1], pullback.hom_ext
    (by rw [Category.assoc, pullback.lift_fst, a.2]) (by rw [Category.assoc, pullback.lift_snd, a'.2])⟩, fun g k =>
    pullback.hom_ext ((u _ ⟨by simpa using k.1, by simp [← k.2]⟩).trans (pullback.lift_fst _ _ _).symm)
      ((u' _ ⟨by simpa [pullback.condition] using k.1, by simp [← k.2]⟩).trans (pullback.lift_snd _ _ _).symm)⟩

theorem edge_embedding_compatible.base_change_of_pullback {s : E ⟶ S} (h : edge_embedding_compatible s) {N A : Scheme.{0}} {p : N ⟶ E} {n : N ⟶ Spec (of R)} {z}
    (eval_eq_zero_of_aeval_eq_zero_of_indep : IsPullback p n s z) {g : A ⟶ N} {a : A ⟶ Spec (of L)} (w : g ≫ n = a ≫ Spec.map (ofHom (algebraMap R L)))
    (Y Y' : Scheme.{0}) (y : Y ⟶ Spec (of R)) (y' : Y' ⟶ Spec (of L)) (j : Y' ⟶ Y) (cont_diff_at_smul_fderiv_apply : Smooth y)
    (pb : IsPullback j y' y (Spec.map (ofHom (algebraMap R L)))) (φ : Y' ⟶ A) (e : φ ≫ a = y') :
    ∃! f : Y ⟶ N, f ≫ n = y ∧ j ≫ f = φ ≫ g := by
  have c : (φ ≫ g) ≫ n = j ≫ y := by rw [Category.assoc, w, reassoc_of% e, pb.w]
  obtain ⟨f, k, u⟩ := h R L z Y Y' y y' j cont_diff_at_smul_fderiv_apply pb ((φ ≫ g) ≫ p) (by rw [Category.assoc, eval_eq_zero_of_aeval_eq_zero_of_indep.w,
      ← Category.assoc, c, Category.assoc])
  exact ⟨eval_eq_zero_of_aeval_eq_zero_of_indep.lift f y k.1, ⟨eval_eq_zero_of_aeval_eq_zero_of_indep.lift_snd _ _ _, eval_eq_zero_of_aeval_eq_zero_of_indep.hom_ext (by rw [Category.assoc, eval_eq_zero_of_aeval_eq_zero_of_indep.lift_fst, k.2])
    (by rw [Category.assoc, eval_eq_zero_of_aeval_eq_zero_of_indep.lift_snd, c])⟩, fun f' k' => eval_eq_zero_of_aeval_eq_zero_of_indep.hom_ext ((u _ ⟨by rw [Category.assoc, eval_eq_zero_of_aeval_eq_zero_of_indep.w,
        reassoc_of% k'.1],
      by rw [← k'.2, Category.assoc]⟩).trans (eval_eq_zero_of_aeval_eq_zero_of_indep.lift_fst _ _ _).symm) (k'.1.trans (eval_eq_zero_of_aeval_eq_zero_of_indep.lift_snd _ _ _).symm)⟩

def SmoothCoordinateFrame (A : Type) [CommRing A] [Algebra B A] (y : Fin 3 → FractionRing B) : Prop :=
  ∃ (c : A →ₐ[B] FractionRing B) (v : Fin 3 → A) (k : Fin 3) (t : FractionRing B), v k = 1 ∧ c ∘ v = t • y

theorem exists_geometric_bound_of_generators [IsDomain B] [Algebra R B] [IsStandardSmooth R B] {a : R} (hΔ : IsUnit (commuting_span_involution_bound a).Δ)
    {y : Fin 3 → FractionRing B} (y₀ : y ≠ 0) (eq : ((commuting_span_involution_bound a).map (algebraMap R _)).Equation y)
    (gen : ∀ (p : Ideal B) [p.IsPrime], p.under R = ⊥ → SmoothCoordinateFrame (Localization.AtPrime p) y) (q : Ideal B) [q.IsPrime] :
    ∃ t ∉ q, SmoothCoordinateFrame (Localization.Away t) y := by
  have inj := IsFractionRing.injective B (FractionRing B)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors B) y
  choose x hx using hd
  simp only [Algebra.smul_def] at hx
  have d₀ := IsLocalization.map_units (FractionRing B) d
  obtain ⟨i, yi⟩ := Function.ne_iff.1 y₀
  obtain ⟨z, par, k, rational_box_approximation_of_definable_1⟩ := weierstrass_prime_specialization R hΔ (y := x) (fun h => mul_ne_zero d₀.ne_zero yi (by rw [← hx, h]; exact map_zero _))
    ((WeierstrassCurve.Projective.map_equation _ inj x).1 (by
      rw [show algebraMap B _ ∘ x = algebraMap B (FractionRing B) d • y from funext hx]
      exact (WeierstrassCurve.Projective.equation_smul y d₀).2 eq)) (fun p _ b => by
      obtain ⟨c, v, k, t, one, e⟩ := gen p b
      obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite p.primeCompl v
      choose z hz using hs
      have : ∀ u, algebraMap B _ (z u) = algebraMap B _ s * (t * y u) := fun u => by
        rw [← c.commutes, hz, map_smul, Algebra.smul_def]; exact congrArg _ (congrFun e u)
      exact ⟨z, fun u u' => inj (by simp only [map_mul, hx, this]; ring), k,
        (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p _).1 (by
          rw [hz, one, ← Algebra.algebraMap_eq_smul_one]; exact IsLocalization.map_units _ s)⟩) q
  let c : Localization.Away (z k) →ₐ[B] FractionRing B := ⟨IsLocalization.Away.lift (z k) ((map_ne_zero_iff _ inj).2
    (ne_of_mem_of_not_mem (zero_mem q) rational_box_approximation_of_definable_1).symm).isUnit, IsLocalization.Away.lift_eq _ _⟩
  refine ⟨z k, rational_box_approximation_of_definable_1, c, fun u => algebraMap B _ (z u) * IsLocalization.Away.invSelf (z k), k,
    algebraMap B _ (z i) / y i * c (IsLocalization.Away.invSelf (z k)), IsLocalization.Away.mul_invSelf _,
        funext fun u => ?_⟩
  have := congrArg (algebraMap B (FractionRing B)) (par i u)
  rw [map_mul, map_mul, hx, hx, mul_assoc, mul_assoc, d₀.mul_right_inj] at this
  rw [Function.comp_apply, map_mul, c.commutes, Pi.smul_apply, smul_eq_mul, mul_right_comm,
      div_mul_eq_mul_div, mul_comm _ (y u),
    ← this, mul_div_cancel_left₀ _ yi]

theorem weierstrass_affine_point_lift [IsDomain B] [Algebra R B] [IsStandardSmooth R B] {O : Type} [CommRing O] (r : O →+* R) {a : O}
    (hΔ : IsUnit (commuting_span_involution_bound a).Δ) {y : Fin 3 → FractionRing B} (y₀ : y ≠ 0)
    (eq : (commuting_span_involution_bound a).polynomial.eval₂ ((algebraMap R _).comp r) y = 0)
    (gen : ∀ (p : Ideal B) [p.IsPrime], p.under R = ⊥ → SmoothCoordinateFrame (Localization.AtPrime p) y) (q : Ideal B) [q.IsPrime] :
    ∃ t ∉ q, ∃ (c : Localization.Away t →ₐ[B] FractionRing B) (ψ : MvPolynomial (Fin 3) O →+* Localization.Away t)
      (k : Fin 3) (u : FractionRing B), ψ (.X k) = 1 ∧ (∀ p ∈ Ideal.span {(commuting_span_involution_bound a).polynomial}, ψ p = 0) ∧
      (∀ o, c (ψ (.C o)) = algebraMap R _ (r o)) ∧ (fun i => c (ψ (.X i))) = u • y := by
  have m : commuting_span_involution_bound (r a) = (commuting_span_involution_bound a).map r := by ext <;> simp [commuting_span_involution_bound]
  obtain ⟨t, n, c, v, k, u, one, e⟩ := exists_geometric_bound_of_generators (a := r a) (by rw [m, WeierstrassCurve.map_Δ]; exact hΔ.map r) y₀ (by
    rwa [WeierstrassCurve.Projective.Equation, m, WeierstrassCurve.Projective.map_polynomial,
      WeierstrassCurve.Projective.map_polynomial, MvPolynomial.map_map, MvPolynomial.eval_map]) gen q
  have o := fun o => (c.restrictScalars R).commutes (r o)
  have w : ∀ i, c (v i) = u * y i := congrFun e
  refine ⟨t, n, c, MvPolynomial.eval₂Hom ((algebraMap R _).comp r) v, k, u, by simpa, (Ideal.span_singleton_le_iff_mem
    (RingHom.ker _)).2 (localization_away_map_injective c ?_), by simpa using o, funext fun i => by simpa using w i⟩
  simp only [AlgHom.restrictScalars_apply] at o
  simp [WeierstrassCurve.Projective.polynomial, commuting_span_involution_bound, w, o] at eq ⊢
  linear_combination u ^ 3 * eq

end w_arith.AbelianHeights_1.bombieri_lang_height_hypothesis
