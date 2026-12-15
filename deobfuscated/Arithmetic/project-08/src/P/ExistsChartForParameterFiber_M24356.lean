import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

open Polynomial

namespace ring_property_of_valuation_1

lemma valuation_eq_one_iff_unit {L : Type} [Field L] (A : ValuationSubring L) (x : L) :
    A.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ A ∧ x⁻¹ ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_inv₀]
  constructor
  · intro hx
    refine ⟨fun h0 => ?_, hx.le, by simp [hx]⟩
    simp [h0] at hx
  · rintro ⟨h0, h1, h2⟩
    have wed_100 : A.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr wed_100)).mp h2)

lemma comap_valuation_eq_one_iff_2 {L M : Type} [Field L] [Field M] (W : ValuationSubring M)
    (φ : L →+* M) (x : L) : (W.comap φ).valuation x = 1 ↔ W.valuation (φ x) = 1 := by
  rw [valuation_eq_one_iff_unit, valuation_eq_one_iff_unit, ValuationSubring.mem_comap, ValuationSubring.mem_comap,
    map_inv₀, _root_.map_ne_zero]

section pushout

variable {R R' B T : Type} [CommRing R] [CommRing R'] [CommRing B] [CommRing T] [Algebra R R']
  [Algebra R B] [Algebra R T] [Algebra R' T] [Algebra B T] [IsScalarTower R R' T]
  [IsScalarTower R B T]

lemma is_pushout_of_mapped_basis {ι : Type} [Fintype ι] (b : Module.Basis ι R R')
    (c : Module.Basis ι B T) (hc : ∀ j, c j = algebraMap R' T (b j)) :
    Algebra.IsPushout R B R' T := by
  refine ⟨?_⟩
  have h1 := IsBaseChange.comp_equiv b.equivFun _ (IsBaseChange.of_fintype_basis R c)
  convert h1 using 1
  refine b.ext fun j => ?_
  classical
  simp [hc, Fintype.linearCombination_apply, Finsupp.single_apply]

lemma etale_aeval_of_base_change [Algebra.IsPushout R B R' T] (z : B)
    (hz : (aeval z : R[X] →ₐ[R] B).toRingHom.Etale) :
    (aeval (algebraMap B T z) : R'[X] →ₐ[R'] T).toRingHom.Etale := by
  let _ : Algebra R[X] R'[X] := Polynomial.algebra R R'
  let _ : Algebra R[X] B := (aeval z).toRingHom.toAlgebra
  let _ : Algebra R'[X] T := (aeval (algebraMap B T z)).toRingHom.toAlgebra
  let _ : Algebra R[X] T :=
    ((aeval (algebraMap B T z)).toRingHom.comp (mapRingHom (algebraMap R R'))).toAlgebra
  have _ : IsScalarTower R[X] R'[X] T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower R R[X] B := IsScalarTower.of_algebraMap_eq fun r => by
    simp [RingHom.algebraMap_toAlgebra]
  have _ : IsScalarTower R R'[X] T := IsScalarTower.of_algebraMap_eq fun r => by
    simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]
  have _ : IsScalarTower R' R'[X] T := IsScalarTower.of_algebraMap_eq fun r => by
    simp [RingHom.algebraMap_toAlgebra]
  have _ : IsScalarTower R[X] B T := IsScalarTower.of_algebraMap_eq' <| by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]
    · simp [RingHom.algebraMap_toAlgebra]
  have _ : Algebra.IsPushout R[X] B R'[X] T :=
    (Algebra.IsPushout.comp_iff R R[X] R' R'[X] (T := B) (T' := T)).mp inferInstance
  exact RingHom.Etale.isStableUnderBaseChange R[X] B R'[X] T hz

end pushout

section exists_chart_for_parameter_fiber

variable {R K K' : Type} [CommRing R] [Field K] [Algebra R K] [Field K'] {h : R[X]}
  [Algebra (AdjoinRoot h) K'] (i : AdjoinRoot (h.map (algebraMap R K)) ≃+* K')

def exists_map_of_aeval_eq_zero_iff : K →+* K' := i.toRingHom.comp (AdjoinRoot.of _)

omit [Algebra (AdjoinRoot h) K'] in
@[simp] lemma initial_term_apply (f : K) : exists_map_of_aeval_eq_zero_iff i f = i (AdjoinRoot.of _ f) := rfl

abbrev homogeneous_relations_change_basis (B : Subalgebra R K) : Subalgebra (AdjoinRoot h) K' :=
  Algebra.adjoin (AdjoinRoot h) ((fun f => i (AdjoinRoot.of _ f)) '' (B : Set K))

lemma adjoin_root_equiv_symm_mk
    (h_loc_9962 : ∀ a, algebraMap _ K' (AdjoinRoot.of h a) = i (AdjoinRoot.of _ (algebraMap R K a)))
    (scaled_root_bound : algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _)) (p : R[X]) :
    i.symm (algebraMap _ K' (AdjoinRoot.mk h p)) = AdjoinRoot.mk _ (p.map (algebraMap R K)) := by
  induction p using Polynomial.induction_on with
  | C a => simp [h_loc_9962]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n a _ => simp [h_loc_9962, scaled_root_bound]

lemma adjoin_root_mem_change_basis (B : Subalgebra R K)
    (scaled_root_bound : algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _)) (q : B[X]) :
    i (AdjoinRoot.mk _ (q.map (algebraMap B K))) ∈ homogeneous_relations_change_basis i B := by
  have hr : i (AdjoinRoot.root _) ∈ homogeneous_relations_change_basis i B := scaled_root_bound ▸ Subalgebra.algebraMap_mem _ _
  have ha : ∀ a : B, i (AdjoinRoot.of _ (a : K)) ∈ homogeneous_relations_change_basis i B :=
    fun a => Algebra.subset_adjoin ⟨(a : K), a.2, rfl⟩
  induction q using Polynomial.induction_on with
  | C a => simpa using ha a
  | add p q hp hq => simpa only [Polynomial.map_add, map_add] using add_mem hp hq
  | monomial n a _ => simpa using mul_mem (ha a) (pow_mem hr (n + 1))

lemma mem_adjoin_root_of_map (B : Subalgebra R K)
    (h_loc_9962 : ∀ a, algebraMap _ K' (AdjoinRoot.of h a) = i (AdjoinRoot.of _ (algebraMap R K a)))
    (scaled_root_bound : algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _)) {y : K'}
    (hy : y ∈ homogeneous_relations_change_basis i B) : ∃ q : B[X], i.symm y = AdjoinRoot.mk _ (q.map (algebraMap B K)) := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    exact ⟨C ⟨f, hf⟩, by simp⟩
  | algebraMap r =>
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
    refine ⟨p.map (algebraMap R B), ?_⟩
    rw [adjoin_root_equiv_symm_mk i h_loc_9962 scaled_root_bound, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  | add x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, by simp [hp, hq]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p * q, by simp [hp, hq]⟩

lemma exists_chart_for_parameter_fiber (B : Subalgebra R K) (hm : h.Monic)
    (h_loc_9962 : ∀ a, algebraMap _ K' (AdjoinRoot.of h a) = i (AdjoinRoot.of _ (algebraMap R K a)))
    (scaled_root_bound : algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _)) (z : K)
    (hc : AnalyticGroupCoordinatesAtOne B z) : AnalyticGroupCoordinatesAtOne (homogeneous_relations_change_basis i B) (i (AdjoinRoot.of _ z)) := by
  obtain ⟨hfr, hz, het⟩ := hc
  have h_mem_290 : ∀ f ∈ B, i (AdjoinRoot.of _ f) ∈ homogeneous_relations_change_basis i B :=
    fun f hf => Algebra.subset_adjoin ⟨f, hf, rfl⟩
  have exists_valuation_extension_adjoin : IsFractionRing (homogeneous_relations_change_basis i B) K' := by
    have := hfr
    refine IsFractionRing.of_field _ _ fun y => ?_
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (i.symm y)
    obtain ⟨d, h_loc_23842, hd⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) p
    have eva_108 : i (AdjoinRoot.of _ (d : K)) ≠ 0 := by
      rw [← initial_term_apply, _root_.map_ne_zero]
      exact_mod_cast nonZeroDivisors.ne_zero h_loc_23842
    refine ⟨⟨_, adjoin_root_mem_change_basis i B scaled_root_bound (IsLocalization.integerNormalization (nonZeroDivisors B) p)⟩,
      ⟨_, h_mem_290 _ d.2⟩, ?_⟩
    show y = i (AdjoinRoot.mk _ _) / i (AdjoinRoot.of _ (d : K))
    rw [eq_div_iff eva_108, hd]
    simp [Algebra.smul_def, hp, mul_comm]
  let g : B →+* homogeneous_relations_change_basis i B :=
    ((exists_map_of_aeval_eq_zero_iff i).comp (algebraMap B K)).codRestrict (homogeneous_relations_change_basis i B) fun x => h_mem_290 x.1 x.2
  let _ : Algebra B (homogeneous_relations_change_basis i B) := g.toAlgebra
  let _ : Algebra R (homogeneous_relations_change_basis i B) :=
    ((algebraMap (AdjoinRoot h) (homogeneous_relations_change_basis i B)).comp (algebraMap R (AdjoinRoot h))).toAlgebra
  have _ : IsScalarTower R (AdjoinRoot h) (homogeneous_relations_change_basis i B) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower R B (homogeneous_relations_change_basis i B) := IsScalarTower.of_algebraMap_eq fun r => Subtype.ext <| by
    show algebraMap (AdjoinRoot h) K' (algebraMap R (AdjoinRoot h) r) =
      i (AdjoinRoot.of _ (algebraMap R K r))
    rw [AdjoinRoot.algebraMap_eq]
    exact h_loc_9962 r
  have hdim : h.natDegree = (h.map (algebraMap R K)).natDegree := (hm.natDegree_map _).symm
  let h_loc_2308 := AdjoinRoot.powerBasis' (hm.map (algebraMap R K))
  let b : Module.Basis (Fin h_loc_2308.dim) R (AdjoinRoot h) :=
    (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hdim)
  have hb : ∀ j, b j = AdjoinRoot.root h ^ (j : ℕ) := by
    intro j
    simp [b, PowerBasis.coe_basis]
    all_goals rfl
  let c : Fin h_loc_2308.dim → homogeneous_relations_change_basis i B := fun j => algebraMap (AdjoinRoot h) (homogeneous_relations_change_basis i B) (b j)
  have hsum : ∀ w : Fin h_loc_2308.dim → B, ((∑ j, w j • c j : homogeneous_relations_change_basis i B) : K') =
      i (∑ j, ((w j : B) : K) • h_loc_2308.basis j) := by
    intro w
    simp [c, hb, Algebra.smul_def, g, RingHom.algebraMap_toAlgebra, scaled_root_bound, map_sum,
      AdjoinRoot.algebraMap_eq, h_loc_2308, PowerBasis.coe_basis]
    all_goals rfl
  have li : LinearIndependent B c := by
    rw [Fintype.linearIndependent_iff]
    intro w hw j
    have h0 : ∑ k, ((w k : B) : K) • h_loc_2308.basis k = 0 := by
      have := congrArg Subtype.val hw
      rw [hsum, ZeroMemClass.coe_zero] at this
      exact (map_eq_zero_iff i i.injective).mp this
    have := Fintype.linearIndependent_iff.mp h_loc_2308.basis.linearIndependent _ h0 j
    exact Subtype.ext (by simpa using this)
  have sp : ⊤ ≤ Submodule.span B (Set.range c) := by
    rintro ⟨y, hy⟩ -
    obtain ⟨q, hq⟩ := mem_adjoin_root_of_map i B h_loc_9962 scaled_root_bound hy
    have h_le_1496 : (h.map (algebraMap R B)).Monic := hm.map _
    let w : Fin h_loc_2308.dim → B := fun j => (q %ₘ h.map (algebraMap R B)).coeff j
    have e : q.map (algebraMap B K) %ₘ h.map (algebraMap R K) =
        (q %ₘ h.map (algebraMap R B)).map (algebraMap B K) := by
      rw [Polynomial.map_modByMonic _ h_le_1496, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    have hr : i.symm y = ∑ j, ((w j : B) : K) • h_loc_2308.basis j := by
      rw [hq]
      conv_lhs => rw [← h_loc_2308.basis.sum_repr (AdjoinRoot.mk _ (q.map (algebraMap B K)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have hj := AdjoinRoot.powerBasisAux'_repr_apply_to_fun (hm.map (algebraMap R K))
        (AdjoinRoot.mk _ (q.map (algebraMap B K))) j
      rw [AdjoinRoot.modByMonicHom_mk, e, Polynomial.coeff_map] at hj
      exact hj
    have hw : (⟨y, hy⟩ : homogeneous_relations_change_basis i B) = ∑ j, w j • c j := by
      apply Subtype.ext
      rw [hsum, ← hr, i.apply_symm_apply]
    rw [hw]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let coordinate_transform : Module.Basis (Fin h_loc_2308.dim) B (homogeneous_relations_change_basis i B) := Module.Basis.mk li sp
  have _ : Algebra.IsPushout R B (AdjoinRoot h) (homogeneous_relations_change_basis i B) :=
    is_pushout_of_mapped_basis b coordinate_transform fun j => by simp [coordinate_transform, c]
  have h_loc_21322 :=
    etale_aeval_of_base_change (R := R) (R' := AdjoinRoot h) (B := B) (T := homogeneous_relations_change_basis i B) ⟨z, hz⟩ het
  exact ⟨exists_valuation_extension_adjoin, h_mem_290 z hz, h_loc_21322⟩

end exists_chart_for_parameter_fiber

end ring_property_of_valuation_1

theorem ring_property_of_valuation_1 : dedekind_factorization_condition_2 := by
  intro R K K' _ _ _ _ h _ i 𝒜 hm h_loc_9962 scaled_root_bound hA
  have over_object : ∀ W : ValuationSubring K', Over (AdjoinRoot h) W →
      Over R (W.comap (ring_property_of_valuation_1.exists_map_of_aeval_eq_zero_iff i)) := by
    intro W hW r
    rw [ValuationSubring.mem_comap, ring_property_of_valuation_1.initial_term_apply, ← h_loc_9962]
    exact hW _
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact ring_property_of_valuation_1.exists_chart_for_parameter_fiber i c.1 hm h_loc_9962 scaled_root_bound c.2 (hA.exists_chart_for_parameter_fiber c hc)
  · intro W hW
    obtain ⟨c, hc, hsub⟩ := hA.cover _ (over_object W hW)
    refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
    intro x hx
    dsimp only at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      exact hsub hf
    | algebraMap r => exact hW r
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · rintro W _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ h1 h2 b hb
    dsimp only at h1 h2 hb ⊢
    have s1 : (c.1 : Set K) ⊆ W.comap (ring_property_of_valuation_1.exists_map_of_aeval_eq_zero_iff i) :=
      fun f hf => h1 (Algebra.subset_adjoin ⟨f, hf, rfl⟩)
    have s2 : (c'.1 : Set K) ⊆ W.comap (ring_property_of_valuation_1.exists_map_of_aeval_eq_zero_iff i) :=
      fun f hf => h2 (Algebra.subset_adjoin ⟨f, hf, rfl⟩)
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      obtain ⟨s, hs, wed_100, finite_place_sum_of_projective_image⟩ := hA.separated _ c hc c' hc' s1 s2 f hf
      refine ⟨i (AdjoinRoot.of _ s), Algebra.subset_adjoin ⟨s, hs, rfl⟩,
        (ring_property_of_valuation_1.comap_valuation_eq_one_iff_2 W _ s).mp wed_100, ?_⟩
      rw [← map_mul, ← map_mul]
      exact Algebra.subset_adjoin ⟨_, finite_place_sum_of_projective_image, rfl⟩
    | algebraMap r =>
      exact ⟨1, one_mem _, by simp, by rw [one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs, wed_100, hsx⟩ := hx
      obtain ⟨t, ht, hw, h_loc_18247⟩ := hy
      refine ⟨s * t, mul_mem hs ht, by rw [map_mul, wed_100, hw, one_mul], ?_⟩
      have e : s * t * (x + y) = t * (s * x) + s * (t * y) := by ring
      rw [e]
      exact add_mem (mul_mem ht hsx) (mul_mem hs h_loc_18247)
    | mul x y _ _ hx hy =>
      obtain ⟨s, hs, wed_100, hsx⟩ := hx
      obtain ⟨t, ht, hw, h_loc_18247⟩ := hy
      refine ⟨s * t, mul_mem hs ht, by rw [map_mul, wed_100, hw, one_mul], ?_⟩
      have e : s * t * (x * y) = (s * x) * (t * y) := by ring
      rw [e]
      exact mul_mem hsx h_loc_18247

end w_arith.SmoothCurve_1
