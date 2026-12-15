module

public import P.DedekindIntegralityCondition_M09629

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
namespace NumberFieldValuation_4

open IntermediateField w_arith.V TensorProduct

section Injective

variable {k S M : Type} [Field k] [CommRing S] [Algebra k S] [Field M] [Algebra k M]

private lemma linear_independent_of_fin_independent {β : Type} (b : Module.Basis β k S) (y : S →ₐ[k] M)
    (E : IntermediateField k M)
    (hy : ∀ (n : ℕ) (f : Fin n → S), LinearIndependent k f → LinearIndependent E (y ∘ f)) :
    LinearIndependent E (y ∘ b) := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let φ := (Fintype.equivFin s).symm
  have h := hy _ (b ∘ Subtype.val ∘ φ)
    (b.linearIndependent.comp _ (Subtype.val_injective.comp φ.injective))
  exact (linearIndependent_equiv φ).mp h

private theorem linear_independent_scalar_tower {R : Type} [CommRing R] [Algebra k R] (θ : R →ₐ[k] M)
    (hθ : Function.Injective θ) (y : S →ₐ[k] M) (E : IntermediateField k M) (hE : ∀ r, θ r ∈ E)
    (hy : ∀ (n : ℕ) (f : Fin n → S), LinearIndependent k f → LinearIndependent E (y ∘ f)) :
    Function.Injective (Algebra.TensorProduct.productMap θ y) := by
  let b := Module.Free.chooseBasis k S
  let B := Algebra.TensorProduct.basis R b
  have hb := linear_independent_of_fin_independent b y E hy
  rw [injective_iff_map_eq_zero]
  intro t ht
  have hsum : t = ∑ β ∈ (B.repr t).support, B.repr t β • B β := by
    conv_lhs => rw [← B.linearCombination_repr t]
    rfl
  have himage : Algebra.TensorProduct.productMap θ y t =
      ∑ β ∈ (B.repr t).support, (⟨θ (B.repr t β), hE _⟩ : E) • (y ∘ b) β := by
    conv_lhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def]
    rfl
  have house_zero_2 := linearIndependent_iff'.mp hb _ (fun β => (⟨θ (B.repr t β), hE _⟩ : E))
    (himage ▸ ht)
  have h_loc_10914 : B.repr t = 0 := by
    ext β
    by_cases hβ : β ∈ (B.repr t).support
    · have := congrArg Subtype.val (house_zero_2 β hβ)
      exact hθ (by simpa using this)
    · simpa using hβ
  simpa using h_loc_10914

end Injective

section exists_normalized_local_denominator

variable {F L : Type} [Field F] [Field L] [Algebra F L] (R : Subalgebra F L) (ev : R →ₐ[F] F)

private def localRing_1 : Subring L where
  carrier := {a | ∃ r s : R, ev s ≠ 0 ∧ a * s = r}
  mul_mem' := by
    rintro a b ⟨r, s, hs, h⟩ ⟨r', s', hs', h'⟩
    refine ⟨r * r', s * s', by simp [hs, hs'], ?_⟩
    simp only [MulMemClass.coe_mul]
    rw [← h, ← h']
    ring
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨r, s, hs, h⟩ ⟨r', s', hs', h'⟩
    refine ⟨r * s' + r' * s, s * s', by simp [hs, hs'], ?_⟩
    simp only [MulMemClass.coe_mul, AddMemClass.coe_add]
    rw [← h, ← h']
    ring
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro a ⟨r, s, hs, h⟩
    refine ⟨-r, s, hs, ?_⟩
    simp only [NegMemClass.coe_neg]
    rw [← h]
    ring

private theorem exists_local_fraction_representation {a : L} :
    a ∈ localRing_1 R ev ↔ ∃ r s : R, ev s ≠ 0 ∧ a * s = r := Iff.rfl

open Classical in
private def scalar_projection (a : L) : F :=
  if h : ∃ p : R × R, ev p.2 ≠ 0 ∧ a * p.2 = p.1 then ev h.choose.1 / ev h.choose.2 else 0

private theorem eval_eq_div_of_mul_eq {a : L} {r s : R} (hs : ev s ≠ 0) (h : a * s = r) :
    scalar_projection R ev a = ev r / ev s := by
  have hx : ∃ p : R × R, ev p.2 ≠ 0 ∧ a * p.2 = p.1 := ⟨(r, s), hs, h⟩
  rw [scalar_projection, dite_eq_left hx]
  obtain ⟨hp, hp'⟩ := hx.choose_spec
  have hrs : hx.choose.1 * s = r * hx.choose.2 := Subtype.ext (by
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, ← hp', ← h]
    ring)
  rw [div_eq_div_iff hp hs, ← map_mul, ← map_mul, hrs]

private theorem coe_mem_local_ring (r : R) : (r : L) ∈ localRing_1 R ev :=
  (exists_local_fraction_representation R ev).2 ⟨r, 1, by simp, by simp⟩

private theorem local_eval_coe (r : R) : scalar_projection R ev r = ev r := by
  rw [eval_eq_div_of_mul_eq R ev (r := r) (s := 1) (by simp) (by simp), map_one, div_one]

private def local_eval_hom : localRing_1 R ev →+* F where
  toFun a := scalar_projection R ev a.1
  map_one' := by
    change scalar_projection R ev 1 = 1
    rw [eval_eq_div_of_mul_eq R ev (r := 1) (s := 1) (by simp) (by simp), map_one, div_one]
  map_mul' a b := by
    change scalar_projection R ev (a.1 * b.1) = scalar_projection R ev a.1 * scalar_projection R ev b.1
    obtain ⟨r, s, hs, h⟩ := (exists_local_fraction_representation R ev).1 a.2
    obtain ⟨r', s', hs', h'⟩ := (exists_local_fraction_representation R ev).1 b.2
    have hss : ev (s * s') ≠ 0 := by simp [hs, hs']
    have hab : a.1 * b.1 * ((s * s' : R) : L) = ((r * r' : R) : L) := by
      simp only [MulMemClass.coe_mul]
      rw [← h, ← h']
      ring
    rw [eval_eq_div_of_mul_eq R ev hss hab, eval_eq_div_of_mul_eq R ev hs h, eval_eq_div_of_mul_eq R ev hs' h',
      map_mul, map_mul,
      mul_div_mul_comm]
  map_zero' := by
    change scalar_projection R ev 0 = 0
    rw [eval_eq_div_of_mul_eq R ev (r := 0) (s := 1) (by simp) (by simp), map_zero, zero_div]
  map_add' a b := by
    change scalar_projection R ev (a.1 + b.1) = scalar_projection R ev a.1 + scalar_projection R ev b.1
    obtain ⟨r, s, hs, h⟩ := (exists_local_fraction_representation R ev).1 a.2
    obtain ⟨r', s', hs', h'⟩ := (exists_local_fraction_representation R ev).1 b.2
    have hss : ev (s * s') ≠ 0 := by simp [hs, hs']
    have hab : (a.1 + b.1) * ((s * s' : R) : L) = ((r * s' + r' * s : R) : L) := by
      simp only [MulMemClass.coe_mul, AddMemClass.coe_add]
      rw [← h, ← h']
      ring
    rw [eval_eq_div_of_mul_eq R ev hss hab, eval_eq_div_of_mul_eq R ev hs h, eval_eq_div_of_mul_eq R ev hs' h',
      map_add, map_mul,
      map_mul, map_mul, div_add_div _ _ hs hs']
    ring

private theorem transfer_of_surjective_reindexing {a : L} (ha : a ∈ localRing_1 R ev) :
    (⟨localRing_1 R ev, local_eval_hom R ev⟩ : FieldValuedPoint L F).val a = scalar_projection R ev a := by
  rw [FieldValuedPoint.val, dite_eq_left ha]
  rfl

end exists_normalized_local_denominator

section Points

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {D : Derivation F K K}
  {ι : Type} [DecidableEq ι] (P : DerivationEmbeddingFamily D ι) (O : ι → poi_100 F K)

private def point_subalgebra_2 (Q : poi_100 F K) : Subalgebra F K :=
  { (Q.1 : ValuationSubring K).toSubring with algebraMap_mem' := Q.2.1 }

private def point_value_alg_hom (Q : poi_100 F K) (φ : Q.1 →+* F) (hφ : ∀ f, φ f = value_1 Q f)
    (hc : ∀ c : F, value_1 Q (algebraMap F K c) = c) : point_subalgebra_2 Q →ₐ[F] F where
  toFun f := φ ⟨f.1, f.2⟩
  map_one' := φ.map_one
  map_mul' _ _ := φ.map_mul _ _
  map_zero' := φ.map_zero
  map_add' _ _ := φ.map_add _ _
  commutes' c := (hφ _).trans (hc c)

private def map_affine_weierstrass_point (j : ι) : point_subalgebra_2 (O j) →ₐ[F] P.L := (P.x j).comp (point_subalgebra_2 (O j)).val

private def generated_subalgebra (S : Set ι) : Subalgebra F P.L :=
  Algebra.adjoin F (⋃ j ∈ S, Set.range (map_affine_weierstrass_point P O j))

omit [NumberField F] in
private theorem map_affine_point_mem_generated_algebra {S : Set ι} {j : ι} (hj : j ∈ S) (f : point_subalgebra_2 (O j)) :
    map_affine_weierstrass_point P O j f ∈ generated_subalgebra P O S :=
  Algebra.subset_adjoin (Set.mem_biUnion hj ⟨f, rfl⟩)

omit [NumberField F] in
private theorem adjoin_le_of_subset {S T : Set ι} (h : S ⊆ T) :
    generated_subalgebra P O S ≤ (P.fg_adjoin_and_is_transcendence_basis T).toSubalgebra := by
  refine Algebra.adjoin_le ?_
  simp only [Set.iUnion_subset_iff, Set.range_subset_iff]
  intro j hj f
  exact subset_adjoin F _ (Set.mem_biUnion (h hj) ⟨f.1, rfl⟩)

omit [NumberField F] in
private theorem independent_coordinate_map (i : ι) (n : ℕ) (f : Fin n → point_subalgebra_2 (O i))
    (hf : LinearIndependent F f) : LinearIndependent (P.fg_adjoin_and_is_transcendence_basis {i}ᶜ) (map_affine_weierstrass_point P O i ∘ f) :=
  P.independent i n (Subtype.val ∘ f) (hf.map' (point_subalgebra_2 (O i)).val.toLinearMap
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective))

omit [NumberField F] in
private theorem eval_affine_coordinate_map (e : ∀ j, point_subalgebra_2 (O j) →ₐ[F] F) (S : Finset ι) :
    ∃ ev : generated_subalgebra P O (S : Set ι) →ₐ[F] F,
      ∀ j (hj : j ∈ (S : Set ι)) f, ev ⟨map_affine_weierstrass_point P O j f, map_affine_point_mem_generated_algebra P O hj f⟩ = e j f := by
  induction S using Finset.induction_on with
  | empty =>
    have h : generated_subalgebra P O ((∅ : Finset ι) : Set ι) = ⊥ := by simp [generated_subalgebra]
    exact ⟨(Algebra.botEquiv F P.L).toAlgHom.comp (Subalgebra.equivOfEq _ _ h).toAlgHom,
      fun j hj => by simp at hj⟩
  | insert i S hi ih =>
    obtain ⟨ev, exi_115⟩ := ih
    have hS : (S : Set ι) ⊆ {i}ᶜ := fun j hj h =>
      hi (by rw [Set.mem_singleton_iff.mp h] at hj; exact hj)
    let μ := Algebra.TensorProduct.productMap (generated_subalgebra P O (S : Set ι)).val (map_affine_weierstrass_point P O i)
    have hμ : Function.Injective μ := linear_independent_scalar_tower _ Subtype.val_injective (map_affine_weierstrass_point P O i)
      (P.fg_adjoin_and_is_transcendence_basis {i}ᶜ) (fun r => adjoin_le_of_subset P O hS r.2) (independent_coordinate_map P O i)
    have hrange : μ.range = generated_subalgebra P O (insert i S : Finset ι) := by
      rw [Algebra.TensorProduct.productMap_range, Subalgebra.range_val]
      unfold generated_subalgebra
      rw [Finset.coe_insert, Set.biUnion_insert, Algebra.adjoin_union, ← AlgHom.coe_range,
        Algebra.adjoin_eq, sup_comm]
    let E := (Subalgebra.equivOfEq _ _ hrange.symm).trans (AlgEquiv.ofInjective μ hμ).symm
    have hE : ∀ (r : generated_subalgebra P O ((insert i S : Finset ι) : Set ι)) t, μ t = r → E r = t :=
      fun r t h => hμ (by
        rw [h]
        change ((AlgEquiv.ofInjective μ hμ) ((AlgEquiv.ofInjective μ hμ).symm _) : P.L) = _
        rw [AlgEquiv.apply_symm_apply]
        rfl)
    refine ⟨(Algebra.TensorProduct.productMap ev (e i)).comp E.toAlgHom, fun j hj f => ?_⟩
    change Algebra.TensorProduct.productMap ev (e i) (E _) = _
    rw [Finset.coe_insert, Set.mem_insert_iff] at hj
    rcases hj with rfl | hj
    · rw [hE _ (1 ⊗ₜ f) (by simp [μ])]
      simp
    · rw [hE _ (⟨map_affine_weierstrass_point P O j f, map_affine_point_mem_generated_algebra P O hj f⟩ ⊗ₜ 1) (by simp [μ])]
      simp [exi_115 j hj f]

omit [NumberField F] in
private theorem pderiv_mem (hD : ∀ i, ∀ f ∈ (O i).1, D f ∈ (O i).1) (S : Set ι) (i : ι) {a : P.L}
    (ha : a ∈ generated_subalgebra P O S) : P.pd i a ∈ generated_subalgebra P O S := by
  unfold generated_subalgebra at ha ⊢
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    simp only [Set.mem_iUnion, Set.mem_range] at ha
    obtain ⟨j, hj, f, rfl⟩ := ha
    change P.pd i (P.x j f.1) ∈ _
    rw [P.partial_coordinate]
    split_ifs with h
    · subst h
      exact map_affine_point_mem_generated_algebra P O hj ⟨D f.1, hD i f.1 f.2⟩
    · exact zero_mem _
  | algebraMap c =>
    rw [Derivation.map_algebraMap]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | mul a b ha' hb' ha hb =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

end Points

end NumberFieldValuation_4

open NumberFieldValuation_4 w_arith.V in
theorem valuation_intermediate_field_property_3 : relative_basis_condition_1 := by
  intro h_subset_62 F K _ _ _ _ D ι _ _ P O hD
  choose φ hφ hc _ using fun i => (h_subset_62 F K).1 (O i)
  obtain ⟨ev, exi_115⟩ := eval_affine_coordinate_map P O (fun i => point_value_alg_hom (O i) (φ i) (hφ i) (hc i)) Finset.univ
  have hmem : ∀ i, ∀ f ∈ (O i).1, P.x i f ∈ generated_subalgebra P O ((Finset.univ : Finset ι) : Set ι) :=
    fun i f hf => map_affine_point_mem_generated_algebra P O (S := ((Finset.univ : Finset ι) : Set ι)) (by simp) ⟨f, hf⟩
  refine ⟨⟨localRing_1 _ ev, local_eval_hom _ ev⟩, ⟨fun i f hf => ?_, fun c => ?_, fun i a ha => ?_,
    fun a ha wed_100 => ?_⟩⟩
  · have hA := coe_mem_local_ring _ ev ⟨_, hmem i f hf⟩
    refine ⟨hA, ?_⟩
    rw [transfer_of_surjective_reindexing _ ev hA, local_eval_coe]
    exact (exi_115 i (by simp) ⟨f, hf⟩).trans (hφ i ⟨f, hf⟩)
  · have hA := coe_mem_local_ring _ ev (algebraMap F _ c)
    refine ⟨hA, ?_⟩
    exact (transfer_of_surjective_reindexing _ ev hA).trans ((local_eval_coe _ ev _).trans (AlgHom.commutes ev c))
  · obtain ⟨r, s, hs, h⟩ := (exists_local_fraction_representation _ ev).1 ha
    have h1 := congrArg (P.pd i) h
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    refine (exists_local_fraction_representation _ ev).2 ⟨⟨P.pd i r, pderiv_mem P O hD _ i r.2⟩ * s -
      r * ⟨P.pd i s, pderiv_mem P O hD _ i s.2⟩, s * s, by simp [hs], ?_⟩
    simp only [MulMemClass.coe_mul, AddSubgroupClass.coe_sub]
    rw [← h1, ← h]
    ring
  · obtain ⟨r, s, hs, h⟩ := (exists_local_fraction_representation _ ev).1 ha
    rw [transfer_of_surjective_reindexing _ ev ha, eval_eq_div_of_mul_eq _ ev hs h] at wed_100
    have hr : ev r ≠ 0 := fun h0 => wed_100 (by rw [h0, zero_div])
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at h
      exact hr (by rw [show r = 0 from Subtype.ext h.symm, map_zero])
    refine (exists_local_fraction_representation _ ev).2 ⟨s, r, hr, ?_⟩
    rw [← h, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]

end Corollaries_1.Curves_1
