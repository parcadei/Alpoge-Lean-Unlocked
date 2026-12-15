import Mathlib
import R.RestrictCoordinateIdeal_M86799
import R.ExistsGeometricBoundOfGenerators_M86160
import R.AppTopCompApply_M67315
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.MemSupportComapOfMemSupport_M17658

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem option_filter_eq_some_imp {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    {o : Option (Fin n)} {j : Fin n}
    (h : o.bind (fun eventually_eq_of_equal_invariants => if P eventually_eq_of_equal_invariants then none else some eventually_eq_of_equal_invariants) = some j) : o = some j ∧ ¬ P j := by
  cases o with
  | none => simp at h
  | some eventually_eq_of_equal_invariants =>
    by_cases hb : P eventually_eq_of_equal_invariants
    · simp [hb] at h
    · simp [hb] at h
      subst h
      exact ⟨rfl, hb⟩

private theorem pred_of_bind_eq_none {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    {o : Option (Fin n)} {j : Fin n} (hg : o = some j)
    (h : o.bind (fun eventually_eq_of_equal_invariants => if P eventually_eq_of_equal_invariants then none else some eventually_eq_of_equal_invariants) = none) : P j := by
  subst hg
  by_contra hb
  simp [hb] at h

private theorem eq_top_of_affine_ideals_eq_top {X : Scheme.{u}} (I : X.IdealSheafData)
    (h : ∀ W : X.affineOpens, I.ideal W = ⊤) : I = ⊤ := by
  have h_loc_24996 : I.ideal = (⊤ : X.IdealSheafData).ideal := by
    funext W
    have htop : (⊤ : X.IdealSheafData).ideal W = ⊤ := rfl
    rw [h W, htop]
  exact Scheme.IdealSheafData.ext h_loc_24996

private theorem mem_support_affine_iff {X : Scheme.{u}} (I : X.IdealSheafData)
    {x : ↥X} {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) :
    x ∈ I.support ↔ ∀ f ∈ I.ideal ⟨U, hU⟩, x ∉ X.basicOpen f := by
  have h0 : x ∈ I.support ↔
      x ∈ X.zeroLocus (↑(I.ideal ⟨U, hU⟩) : Set Γ(X, U)) :=
    Scheme.IdealSheafData.mem_support_iff_of_mem hx
  rw [h0, Scheme.mem_zeroLocus_iff]
  exact Iff.rfl

private theorem mem_basic_open_iff_not_mem_prime_2 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (f : Γ(X, U)) (x : ↥U) :
    (x : ↥X) ∈ X.basicOpen f ↔ f ∉ (hU.primeIdealOf x).asIdeal := by
  have h2 : (AlgebraicGeometry.IsAffineOpen.fromSpec hU).base
      (AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x) = (x : ↥X) :=
    AlgebraicGeometry.IsAffineOpen.fromSpec_primeIdealOf hU x
  have h1 : AlgebraicGeometry.IsAffineOpen.fromSpec hU ⁻¹ᵁ X.basicOpen f
      = PrimeSpectrum.basicOpen f :=
    AlgebraicGeometry.IsAffineOpen.fromSpec_preimage_basicOpen hU f
  constructor
  · intro hx
    have hmem : AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x
        ∈ AlgebraicGeometry.IsAffineOpen.fromSpec hU ⁻¹ᵁ X.basicOpen f := by
      show (AlgebraicGeometry.IsAffineOpen.fromSpec hU).base
        (AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x) ∈ X.basicOpen f
      rw [h2]
      exact hx
    rw [h1] at hmem
    exact (PrimeSpectrum.mem_basicOpen f _).mp hmem
  · intro hx
    have hmem : AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x ∈ PrimeSpectrum.basicOpen f :=
      (PrimeSpectrum.mem_basicOpen f _).mpr hx
    rw [← h1] at hmem
    have h3 : (AlgebraicGeometry.IsAffineOpen.fromSpec hU).base
        (AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x) ∈ X.basicOpen f := hmem
    rw [h2] at h3
    exact h3

private theorem mem_support_of_not_mem_basic_open {X : Scheme.{u}} (I : X.IdealSheafData) {x : ↥X}
    {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) (g : Γ(X, U))
    (hI : I.ideal ⟨U, hU⟩ = Ideal.span {g}) (hg : x ∉ X.basicOpen g) : x ∈ I.support := by
  rw [mem_support_affine_iff I hU hx]
  intro f hf
  rw [hI, Ideal.mem_span_singleton] at hf
  obtain ⟨a, rfl⟩ := hf
  have hle : X.basicOpen (g * a) ≤ X.basicOpen g := by
    rw [Scheme.basicOpen_mul]
    exact inf_le_left
  exact fun hc => hg (hle hc)

private theorem generator_mem_prime_of_support {X : Scheme.{u}} (I : X.IdealSheafData) {x : ↥X}
    {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) (g : Γ(X, U))
    (hI : I.ideal ⟨U, hU⟩ = Ideal.span {g}) (hs : x ∈ I.support) :
    g ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h := (mem_support_affine_iff I hU hx).mp hs g
    (by rw [hI]; exact Ideal.mem_span_singleton_self g)
  by_contra hc
  exact h ((mem_basic_open_iff_not_mem_prime_2 hU g ⟨x, hx⟩).mpr hc)

private theorem subscheme_point_mem_support_1 {W : Scheme.{u}} (Z : W.IdealSheafData)
    (z : ↥Z.subscheme) : Z.subschemeι.base z ∈ Z.support := by
  have h : Z.subschemeι.base z ∈ Set.range Z.subschemeι.base := ⟨z, rfl⟩
  rwa [Scheme.IdealSheafData.range_subschemeι] at h

private theorem restrict_eq_top_on_basic_open {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (I : X.IdealSheafData) (f : Γ(X, U))
    (hI : I.ideal ⟨U, hU⟩ = Ideal.span {f}) {V : X.Opens} (h_le_2148 : V ≤ X.basicOpen f) :
    restrict_ideal_sheaf I V = ⊤ := by
  have h_subset_15 : X.basicOpen f ≤ U := X.basicOpen_le f
  have hVU : V ≤ U := h_le_2148.trans h_subset_15
  rw [restrict_ideal_sheaf_eq_comap_1]
  refine eq_top_of_affine_ideals_eq_top _ ?_
  intro h_le_8770
  have e : (h_le_8770 : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ U := fun x _ => hVU x.2
  have e' : (h_le_8770 : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ X.basicOpen f := fun x _ => h_le_2148 x.2
  rw [Scheme.IdealSheafData.comap_span_on_open I V.ι ⟨U, hU⟩ h_le_8770 e {f} hI,
    Set.image_singleton, Ideal.span_singleton_eq_top]
  have hfac : V.ι.appLE U (h_le_8770 : (V.toScheme).Opens) e
      = X.presheaf.map (homOfLE h_subset_15).op ≫
        V.ι.appLE (X.basicOpen f) (h_le_8770 : (V.toScheme).Opens) e' := by
    rw [Scheme.Hom.map_appLE]
  have hcp : ((X.presheaf.map (homOfLE h_subset_15).op ≫
        V.ι.appLE (X.basicOpen f) (h_le_8770 : (V.toScheme).Opens) e').hom) f
      = (V.ι.appLE (X.basicOpen f) (h_le_8770 : (V.toScheme).Opens) e').hom
          ((X.presheaf.map (homOfLE h_subset_15).op).hom f) := rfl
  rw [hfac, hcp]
  exact IsUnit.map _ (X.toRingedSpace.isUnit_res_basicOpen f)

private def complement_index (m : ℕ) (S : Finset (Fin m)) (t : Fin m) : Option (Fin (m - S.card)) :=
  if h : t ∈ S then none else some (Classical.choose (exists_complement_index m S h))

private theorem complement_index_apply (m : ℕ) (S : Finset (Fin m)) (t : Fin m) :
    complement_index m S t =
      if h : t ∈ S then none else some (Classical.choose (exists_complement_index m S h)) :=
  rfl

private theorem complement_index_eq_some_iff (m : ℕ) (S : Finset (Fin m)) {t : Fin m}
    {j : Fin (m - S.card)} : complement_index m S t = some j ↔ complement_order_embedding m S j = t := by
  constructor
  · intro h
    by_cases ht : t ∈ S
    · rw [complement_index_apply, dif_pos ht] at h
      simp at h
    · rw [complement_index_apply, dif_neg ht] at h
      have hj : Classical.choose (exists_complement_index m S ht) = j := Option.some.inj h
      have hspec := Classical.choose_spec (exists_complement_index m S ht)
      rw [hj] at hspec
      exact hspec
  · intro h
    have ht : t ∉ S := by
      rw [← h]
      exact complement_embedding_not_mem m S j
    rw [complement_index_apply, dif_neg ht]
    have hspec := Classical.choose_spec (exists_complement_index m S ht)
    have heq : Classical.choose (exists_complement_index m S ht) = j :=
      (complement_order_embedding m S).injective (by rw [hspec, h])
    rw [heq]

private theorem bind_eq_some_complement_embedding (m : ℕ) (S : Finset (Fin m)) (o : Option (Fin m))
    (j : Fin (m - S.card)) (h : o.bind (complement_index m S) = some j) :
    o = some (complement_order_embedding m S j) := by
  cases o with
  | none => simp at h
  | some t =>
    have h' : complement_index m S t = some j := h
    rw [(complement_index_eq_some_iff m S).mp h']

private theorem eq_none_of_complement_bind_eq_none (m : ℕ) (S : Finset (Fin m)) (o : Option (Fin m))
    (hnot : ∀ t, o = some t → t ∉ S) (h : o.bind (complement_index m S) = none) : o = none := by
  cases o with
  | none => rfl
  | some t =>
    exfalso
    have h' : complement_index m S t = none := h
    rw [complement_index_apply, dif_neg (hnot t rfl)] at h'
    simp at h'

section Pullback

variable {Y Y' : Scheme.{u}} {k : Type u} [Field k] {p : Y ⟶ Spec (CommRingCat.of k)}
  {V : Y.Opens} {n : ℕ}

theorem restrict_chart_over_base (c : EtaleCoordinateChart p V n) (f : Y' ⟶ Y)
    [IsOpenImmersion f] :
    (morphismRestrict f V ≫ c.map) ≫ structure_morphism k n = (f ⁻¹ᵁ V).ι ≫ (f ≫ p) := by
  rw [Category.assoc, c.scheme_relation, ← Category.assoc, morphismRestrict_ι, Category.assoc]

theorem etale_restrict_chart (c : EtaleCoordinateChart p V n) (f : Y' ⟶ Y) [IsOpenImmersion f] :
    Etale (morphismRestrict f V ≫ c.map) := by
  have h0 : IsOpenImmersion (morphismRestrict f V ≫ V.ι) := by
    rw [morphismRestrict_ι]
    infer_instance
  have h1 : IsOpenImmersion (morphismRestrict f V) :=
    IsOpenImmersion.of_comp (morphismRestrict f V) V.ι
  have h2 : Etale c.map := c.scheme_compatibility_2
  have h3 : Etale (morphismRestrict f V) := inferInstance
  infer_instance

def EtaleCoordinateChart.pullback_open_chart (c : EtaleCoordinateChart p V n) (f : Y' ⟶ Y) [IsOpenImmersion f] :
    EtaleCoordinateChart (f ≫ p) (f ⁻¹ᵁ V) n :=
  ⟨morphismRestrict f V ≫ c.map, restrict_chart_over_base c f,
    etale_restrict_chart c f⟩

theorem EtaleCoordinateChart.restrict_chart_map (c : EtaleCoordinateChart p V n) (f : Y' ⟶ Y)
    [IsOpenImmersion f] :
    (c.pullback_open_chart f).map = morphismRestrict f V ≫ c.map :=
  rfl

private theorem coordinate_stratum_ideal_restrict (c : EtaleCoordinateChart p V n)
    (f : Y' ⟶ Y) [IsOpenImmersion f] (D : Y.IdealSheafData) (S : Finset (Fin n))
    (h : restrict_ideal_sheaf D V = c.coordinate_stratum_ideal_1 S) :
    restrict_ideal_sheaf (D.comap f) (f ⁻¹ᵁ V) = (c.pullback_open_chart f).coordinate_stratum_ideal_1 S := by
  have h1 : (c.pullback_open_chart f).coordinate_stratum_ideal_1 S
      = (c.coordinate_stratum_ideal_1 S).comap (morphismRestrict f V) := by
    rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap,
      EtaleCoordinateChart.restrict_chart_map, Scheme.IdealSheafData.comap_comp]
  rw [h1, ← h, restrict_ideal_sheaf_eq_comap_1, restrict_ideal_sheaf_eq_comap_1, ← Scheme.IdealSheafData.comap_comp,
    ← morphismRestrict_ι, Scheme.IdealSheafData.comap_comp]

end Pullback

theorem restrict_comap_eq_top {Y Y' : Scheme.{u}} (f : Y' ⟶ Y) (V : Y.Opens)
    (D : Y.IdealSheafData) (h : restrict_ideal_sheaf D V = ⊤) :
    restrict_ideal_sheaf (D.comap f) (f ⁻¹ᵁ V) = ⊤ := by
  have h1 : restrict_ideal_sheaf (D.comap f) (f ⁻¹ᵁ V)
      = (restrict_ideal_sheaf D V).comap (morphismRestrict f V) := by
    rw [restrict_ideal_sheaf_eq_comap_1, restrict_ideal_sheaf_eq_comap_1, ← Scheme.IdealSheafData.comap_comp,
      ← morphismRestrict_ι, Scheme.IdealSheafData.comap_comp]
  rw [h1, h, Scheme.IdealSheafData.comap_top]

theorem image_subset_closed_of_preirreducible {α : Type*} {β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {A O : Set α} {g : α → β} {C : Set β} (hA : IsIrreducible A)
    (hO : IsOpen O) (h_loc_7295 : (A ∩ O).Nonempty) (hg : Continuous g) (hC : IsClosed C)
    (h : g '' (A ∩ O) ⊆ C) : g '' A ⊆ C := by
  have hsub : A ⊆ closure (A ∩ O) := by
    intro x hx
    rw [mem_closure_iff]
    intro u hu hxu
    obtain ⟨z, hz⟩ := hA.2 u O hu hO ⟨x, hx, hxu⟩ h_loc_7295
    exact ⟨z, hz.2.1, hz.1, hz.2.2⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 : g x ∈ g '' closure (A ∩ O) := ⟨x, hsub hx, rfl⟩
  exact closure_minimal h hC (image_closure_subset_closure_image hg h1)

section Normalize

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}

theorem local_boundary_description (F : List X.IdealSheafData) (y : ↥X) (U : X.Opens)
    (hU : IsAffineOpen U) (hyU : y ∈ U) {n : ℕ} (c : EtaleCoordinateChart p U n) (γ : ℕ → Option (Fin n))
    (hdesc : ∀ i, ∀ hi : i < F.length,
      (γ i = none → restrict_ideal_sheaf (F[i]'hi) U = ⊤) ∧
        ∀ j, γ i = some j → restrict_ideal_sheaf (F[i]'hi) U = c.coordinate_stratum_ideal_1 {j})
    (hinj : ∀ i i', i < F.length → i' < F.length → ∀ j, γ i = some j → γ i' = some j → i = i') :
    ∃ (U' : X.Opens) (hU' : IsAffineOpen U') (hy' : y ∈ U') (n' : ℕ)
      (c' : EtaleCoordinateChart p U' n') (γ' : ℕ → Option (Fin n')),
      (∀ i, ∀ hi : i < F.length,
        (γ' i = none → restrict_ideal_sheaf (F[i]'hi) U' = ⊤) ∧
          ∀ j, γ' i = some j → restrict_ideal_sheaf (F[i]'hi) U' = c'.coordinate_stratum_ideal_1 {j}) ∧
      (∀ i i', i < F.length → i' < F.length → ∀ j, γ' i = some j → γ' i' = some j → i = i') ∧
      (∀ i, i < F.length → ∀ j, γ' i = some j →
        c'.exists_geometric_bound_of_generators j ∈ (hU'.primeIdealOf ⟨y, hy'⟩).asIdeal) := by
  classical
  set CoprimeTripleSequence : Finset (Fin n) :=
    Finset.univ.filter (fun j => c.exists_geometric_bound_of_generators j ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) with h_arg_358
  have h_loc_24408 : ∀ j : Fin n, j ∈ CoprimeTripleSequence ↔ c.exists_geometric_bound_of_generators j ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    intro j
    rw [h_arg_358]
    simp
  set t : Γ(X, U) := ∏ j ∈ CoprimeTripleSequence, c.exists_geometric_bound_of_generators j with h_arg_10601
  have ht : t ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    have hmem : ∀ j ∈ CoprimeTripleSequence, c.exists_geometric_bound_of_generators j ∈ Ideal.primeCompl (hU.primeIdealOf ⟨y, hyU⟩).asIdeal :=
      fun j hj => (h_loc_24408 j).mp hj
    have height_bound_prod := Submonoid.prod_mem (Ideal.primeCompl (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) hmem
    rw [← h_arg_10601] at height_bound_prod
    exact height_bound_prod
  have hUt : IsAffineOpen (X.basicOpen t) := hU.basicOpen t
  have hle : X.basicOpen t ≤ U := X.basicOpen_le t
  have hy' : y ∈ X.basicOpen t := (mem_basic_open_iff_not_mem_prime_2 hU t ⟨y, hyU⟩).mpr ht
  have h_le_4096 : ∀ j ∈ CoprimeTripleSequence, X.basicOpen t ≤ X.basicOpen (c.exists_geometric_bound_of_generators j) := by
    intro j hj
    have hsplit : t = c.exists_geometric_bound_of_generators j * ∏ i ∈ CoprimeTripleSequence.erase j, c.exists_geometric_bound_of_generators i := by
      rw [h_arg_10601]
      exact (Finset.mul_prod_erase CoprimeTripleSequence (fun i => c.exists_geometric_bound_of_generators i) hj).symm
    rw [hsplit, Scheme.basicOpen_mul]
    exact inf_le_left
  refine ⟨X.basicOpen t, hUt, hy', n, c.exists_algebraically_closed_lift hle,
    fun i => (γ i).bind (fun eventually_eq_of_equal_invariants => if eventually_eq_of_equal_invariants ∈ CoprimeTripleSequence then none else some eventually_eq_of_equal_invariants), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hA, hB⟩ := hdesc i hi
    constructor
    · intro hnone
      have h_loc_18803 : (γ i).bind (fun eventually_eq_of_equal_invariants => if eventually_eq_of_equal_invariants ∈ CoprimeTripleSequence then none else some eventually_eq_of_equal_invariants) = none := hnone
      by_cases hg : γ i = none
      · exact restrict_eq_top_of_le _ hle (hA hg)
      · obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ := Option.ne_none_iff_exists'.mp hg
        have hb : eventually_eq_of_equal_invariants ∈ CoprimeTripleSequence := pred_of_bind_eq_none (fun derivation_coordinate_eq_sum => derivation_coordinate_eq_sum ∈ CoprimeTripleSequence) hj0 h_loc_18803
        have h_loc_13933 : (F[i]'hi).ideal ⟨U, hU⟩ = Ideal.span {c.exists_geometric_bound_of_generators eventually_eq_of_equal_invariants} := by
          rw [c.ideal_eq_span_coordinates hU _ _ (hB eventually_eq_of_equal_invariants hj0), Finset.coe_singleton,
            Set.image_singleton]
        exact restrict_eq_top_on_basic_open hU _ (c.exists_geometric_bound_of_generators eventually_eq_of_equal_invariants) h_loc_13933 (h_le_4096 eventually_eq_of_equal_invariants hb)
    · intro j hj
      have hj' : (γ i).bind (fun eventually_eq_of_equal_invariants => if eventually_eq_of_equal_invariants ∈ CoprimeTripleSequence then none else some eventually_eq_of_equal_invariants) = some j := hj
      obtain ⟨hg, hb⟩ := option_filter_eq_some_imp (fun derivation_coordinate_eq_sum => derivation_coordinate_eq_sum ∈ CoprimeTripleSequence) hj'
      exact restrict_coordinate_ideal hle c _ _ (hB j hg)
  · intro i i' hi hi' j hj hj'
    have h_ne_28 : (γ i).bind (fun eventually_eq_of_equal_invariants => if eventually_eq_of_equal_invariants ∈ CoprimeTripleSequence then none else some eventually_eq_of_equal_invariants) = some j := hj
    have h_loc_6251 : (γ i').bind (fun eventually_eq_of_equal_invariants => if eventually_eq_of_equal_invariants ∈ CoprimeTripleSequence then none else some eventually_eq_of_equal_invariants) = some j := hj'
    exact hinj i i' hi hi' j (option_filter_eq_some_imp (fun derivation_coordinate_eq_sum => derivation_coordinate_eq_sum ∈ CoprimeTripleSequence) h_ne_28).1
      (option_filter_eq_some_imp (fun derivation_coordinate_eq_sum => derivation_coordinate_eq_sum ∈ CoprimeTripleSequence) h_loc_6251).1
  · intro i hi j hj
    obtain ⟨_, hB⟩ := hdesc i hi
    have hj' : (γ i).bind (fun eventually_eq_of_equal_invariants => if eventually_eq_of_equal_invariants ∈ CoprimeTripleSequence then none else some eventually_eq_of_equal_invariants) = some j := hj
    obtain ⟨hg, hb⟩ := option_filter_eq_some_imp (fun derivation_coordinate_eq_sum => derivation_coordinate_eq_sum ∈ CoprimeTripleSequence) hj'
    have h_loc_3566 : c.exists_geometric_bound_of_generators j ∈ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
      by_contra hcon
      exact hb ((h_loc_24408 j).mpr hcon)
    have h_loc_3125 : (F[i]'hi).ideal ⟨U, hU⟩ = Ideal.span {c.exists_geometric_bound_of_generators j} := by
      rw [c.ideal_eq_span_coordinates hU _ _ (hB j hg), Finset.coe_singleton, Set.image_singleton]
    have h_loc_4550 : y ∉ X.basicOpen (c.exists_geometric_bound_of_generators j) := fun hc =>
      (mem_basic_open_iff_not_mem_prime_2 hU (c.exists_geometric_bound_of_generators j) ⟨y, hyU⟩).mp hc h_loc_3566
    have h_mem_2014 : y ∈ (F[i]'hi).support :=
      mem_support_of_not_mem_basic_open _ hU hyU (c.exists_geometric_bound_of_generators j) h_loc_3125 h_loc_4550
    have h_loc_14426 : (F[i]'hi).ideal ⟨X.basicOpen t, hUt⟩
        = Ideal.span {(c.exists_algebraically_closed_lift hle).exists_geometric_bound_of_generators j} := by
      rw [(c.exists_algebraically_closed_lift hle).ideal_eq_span_coordinates hUt _ _
        (restrict_coordinate_ideal hle c _ _ (hB j hg)), Finset.coe_singleton,
        Set.image_singleton]
    exact generator_mem_prime_of_support _ hUt hy' _ h_loc_14426 h_mem_2014

end Normalize

section h_arg_10729

variable {W : Scheme.{u}} {k : Type u} [Field k]

theorem boundary_component_avoidance (q : W ⟶ Spec (CommRingCat.of k))
    (E : List W.IdealSheafData) (Z : W.IdealSheafData) (int_109 : boundary_resolution_condition q Z E)
    (T : Z.subscheme.Opens)
    (hcomp : ∀ D ∈ E, ∀ C ∈ irreducibleComponents ↥T.toScheme,
      ¬ ((T.ι ≫ Z.subschemeι).base '' C ⊆ (D.support : Set ↥W)))
    (y : ↥T.toScheme) :
    ∃ (U : T.toScheme.Opens) (_ : IsAffineOpen U) (_ : y ∈ U) (n : ℕ)
      (c : EtaleCoordinateChart (T.ι ≫ (Z.subschemeι ≫ q)) U n) (γ : ℕ → Option (Fin n)),
      (∀ i, ∀ hi : i < E.length,
        (γ i = none → restrict_ideal_sheaf ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = ⊤) ∧
          ∀ j, γ i = some j →
            restrict_ideal_sheaf ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = c.coordinate_stratum_ideal_1 {j}) ∧
      (∀ i i', i < E.length → i' < E.length → ∀ j, γ i = some j → γ i' = some j → i = i') := by
  classical
  have hbase : ∀ z : ↥T.toScheme,
      (T.ι ≫ Z.subschemeι).base z = Z.subschemeι.base (T.ι.base z) := fun _ => rfl
  have hcont : Continuous fun z : ↥T.toScheme => (T.ι ≫ Z.subschemeι).base z :=
    (T.ι ≫ Z.subschemeι).base.hom.continuous
  have hw : Z.subschemeι.base (T.ι.base y) ∈ Z.support := subscheme_point_mem_support_1 Z _
  obtain ⟨U, h_mem_1579, m, c, a, S, hainj, h_arg_3233, h_arg_2763, hZU⟩ := int_109.exists_siegel_combination_matrix hw
  obtain ⟨U₀, h_arg_1078, h_mem_976, h_arg_8718⟩ := exists_isAffineOpen_mem_and_subset h_mem_1579
  have h_loc_19609 : restrict_ideal_sheaf Z U₀ = (c.exists_algebraically_closed_lift h_arg_8718).coordinate_stratum_ideal_1 S :=
    restrict_coordinate_ideal h_arg_8718 c Z S hZU
  have h_loc_4160 : ∀ (i : ℕ) (hi : i < E.length), a i = none →
      restrict_ideal_sheaf (E[i]'hi) U₀ = ⊤ := fun i hi h =>
    restrict_eq_top_of_le _ h_arg_8718 (h_arg_3233 i hi h)
  have h_loc_21194 : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t →
      restrict_ideal_sheaf (E[i]'hi) U₀ = (c.exists_algebraically_closed_lift h_arg_8718).coordinate_stratum_ideal_1 {t} := fun i hi t h =>
    restrict_coordinate_ideal h_arg_8718 c _ _ (h_arg_2763 i hi t h)
  have h_loc_8171 : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t → t ∉ S := by
    intro i hi t hat htS
    have h_le_4664 : (E[i]'hi).ideal ⟨U₀, h_arg_1078⟩ ≤ Z.ideal ⟨U₀, h_arg_1078⟩ := by
      rw [(c.exists_algebraically_closed_lift h_arg_8718).ideal_eq_span_coordinates h_arg_1078 _ _ (h_loc_21194 i hi t hat),
        (c.exists_algebraically_closed_lift h_arg_8718).ideal_eq_span_coordinates h_arg_1078 _ _ h_loc_19609,
        Finset.coe_singleton, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨t, Finset.mem_coe.mpr htS, rfl⟩
    refine hcomp (E[i]'hi) (List.getElem_mem hi) (irreducibleComponent y)
      (irreducibleComponent_mem_irreducibleComponents y) ?_
    refine image_subset_closed_of_preirreducible isIrreducible_irreducibleComponent
      (U₀.2.preimage hcont) ⟨y, mem_irreducibleComponent, ?_⟩ hcont
      (E[i]'hi).support.2 ?_
    · show (T.ι ≫ Z.subschemeι).base y ∈ (U₀ : Set ↥W)
      rw [hbase y]
      exact h_mem_976
    · rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
      have h_mem_41 : (T.ι ≫ Z.subschemeι).base z ∈ U₀ := hz
      have h_loc_568 : (T.ι ≫ Z.subschemeι).base z ∈ Z.support := by
        rw [hbase z]
        exact subscheme_point_mem_support_1 Z _
      exact (mem_support_affine_iff _ h_arg_1078 h_mem_41).mpr
        (fun f hf => (mem_support_affine_iff Z h_arg_1078 h_mem_41).mp h_loc_568 f (h_le_4664 hf))
  have hyV : y ∈ T.ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U₀) := h_mem_976
  obtain ⟨U₁, h_arg_5335, h_arg_3562, h_arg_7866⟩ := exists_isAffineOpen_mem_and_subset hyV
  set d := (c.exists_algebraically_closed_lift h_arg_8718).restrict_etale_chart h_arg_1078 Z S h_loc_19609 with hd
  set d' := d.pullback_open_chart T.ι with hd'
  refine ⟨U₁, h_arg_5335, h_arg_3562, m - S.card, d'.exists_algebraically_closed_lift h_arg_7866,
    fun i => (a i).bind (complement_index m S), ?_, ?_⟩
  · intro i hi
    constructor
    · intro hnone
      have h_loc_18803 : (a i).bind (complement_index m S) = none := hnone
      have ha : a i = none :=
        eq_none_of_complement_bind_eq_none m S (a i) (fun t ht => h_loc_8171 i hi t ht) h_loc_18803
      have h1 := h_loc_4160 i hi ha
      have h2 : restrict_ideal_sheaf ((E[i]'hi).comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U₀) = ⊤ :=
        restrict_comap_top_of_restrict_top Z U₀ _ h1
      have h3 : restrict_ideal_sheaf (((E[i]'hi).comap Z.subschemeι).comap T.ι)
          (T.ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U₀)) = ⊤ :=
        restrict_comap_eq_top T.ι _ _ h2
      have h4 := restrict_eq_top_of_le _ h_arg_7866 h3
      rw [Scheme.IdealSheafData.comap_comp]
      exact h4
    · intro j hj
      have hj' : (a i).bind (complement_index m S) = some j := hj
      have ha : a i = some (complement_order_embedding m S j) := bind_eq_some_complement_embedding m S (a i) j hj'
      have h1 := h_loc_21194 i hi _ ha
      have h2 : restrict_ideal_sheaf ((E[i]'hi).comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U₀)
          = d.coordinate_stratum_ideal_1 {j} :=
        (c.exists_algebraically_closed_lift h_arg_8718).restrict_coordinate_to_stratum h_arg_1078 Z S h_loc_19609 j _ h1
      have h3 : restrict_ideal_sheaf (((E[i]'hi).comap Z.subschemeι).comap T.ι)
          (T.ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U₀)) = d'.coordinate_stratum_ideal_1 {j} :=
        coordinate_stratum_ideal_restrict d T.ι _ _ h2
      have h4 := restrict_coordinate_ideal h_arg_7866 d' _ _ h3
      rw [Scheme.IdealSheafData.comap_comp]
      exact h4
  · intro i i' hi hi' j hj hj'
    have h_ne_28 : (a i).bind (complement_index m S) = some j := hj
    have h_loc_6251 : (a i').bind (complement_index m S) = some j := hj'
    exact hainj i hi i' hi' (complement_order_embedding m S j) (bind_eq_some_complement_embedding m S (a i) j h_ne_28)
      (bind_eq_some_complement_embedding m S (a i') j h_loc_6251)

theorem clopen_boundary_compatibility (q : W ⟶ Spec (CommRingCat.of k)) [Smooth q]
    (E : List W.IdealSheafData) (h_arg_11938 : ideal_sheaves_over_field q E) (Z : W.IdealSheafData)
    (int_109 : boundary_resolution_condition q Z E) (T : Z.subscheme.Opens)
    (h_arg_7629 : IsClosed (T : Set ↥Z.subscheme))
    (hcomp : ∀ D ∈ E, ∀ C ∈ irreducibleComponents ↥T.toScheme,
      ¬ ((T.ι ≫ Z.subschemeι).base '' C ⊆ (D.support : Set ↥W)))
    (y : ↥T.toScheme) :
    ∃ (U : T.toScheme.Opens) (hU : IsAffineOpen U) (hy : y ∈ U) (n : ℕ)
      (c : EtaleCoordinateChart (T.ι ≫ (Z.subschemeι ≫ q)) U n) (γ : ℕ → Option (Fin n)),
      (∀ i, ∀ hi : i < E.length,
        (γ i = none → restrict_ideal_sheaf ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = ⊤) ∧
          ∀ j, γ i = some j →
            restrict_ideal_sheaf ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = c.coordinate_stratum_ideal_1 {j}) ∧
      (∀ i i', i < E.length → i' < E.length → ∀ j, γ i = some j → γ i' = some j → i = i') ∧
      (∀ i, i < E.length → ∀ j, γ i = some j → c.exists_geometric_bound_of_generators j ∈ (hU.primeIdealOf ⟨y, hy⟩).asIdeal) := by
  classical
  obtain ⟨U, hU, hy, n, c, γ, hdesc, hinj⟩ :=
    boundary_component_avoidance q E Z int_109 T hcomp y
  have hlen : (E.map fun D : W.IdealSheafData => D.comap (T.ι ≫ Z.subschemeι)).length
      = E.length := by
    simp
  have h_loc_8324 : ∀ i, ∀ hi : i < (E.map fun D : W.IdealSheafData =>
        D.comap (T.ι ≫ Z.subschemeι)).length,
      (γ i = none → restrict_ideal_sheaf ((E.map fun D : W.IdealSheafData =>
          D.comap (T.ι ≫ Z.subschemeι))[i]'hi) U = ⊤) ∧
        ∀ j, γ i = some j → restrict_ideal_sheaf ((E.map fun D : W.IdealSheafData =>
          D.comap (T.ι ≫ Z.subschemeι))[i]'hi) U = c.coordinate_stratum_ideal_1 {j} := by
    intro i hi
    have hi' : i < E.length := by rwa [hlen] at hi
    obtain ⟨hA, hB⟩ := hdesc i hi'
    simp only [List.getElem_map]
    exact ⟨hA, hB⟩
  have h_inj_67 : ∀ i i', i < (E.map fun D : W.IdealSheafData =>
      D.comap (T.ι ≫ Z.subschemeι)).length →
      i' < (E.map fun D : W.IdealSheafData => D.comap (T.ι ≫ Z.subschemeι)).length →
      ∀ j, γ i = some j → γ i' = some j → i = i' := by
    intro i i' hi hi' j h1 h2
    rw [hlen] at hi hi'
    exact hinj i i' hi hi' j h1 h2
  obtain ⟨U', hU', hy', n', c', γ', h1, h2, h3⟩ :=
    local_boundary_description
      (E.map fun D : W.IdealSheafData => D.comap (T.ι ≫ Z.subschemeι)) y U hU hy c γ
      h_loc_8324 h_inj_67
  refine ⟨U', hU', hy', n', c', γ', ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < (E.map fun D : W.IdealSheafData =>
        D.comap (T.ι ≫ Z.subschemeι)).length := by
      rw [hlen]; exact hi
    obtain ⟨hA, hB⟩ := h1 i hi'
    simp only [List.getElem_map] at hA hB
    exact ⟨hA, hB⟩
  · intro i i' hi hi' j hj hj'
    exact h2 i i' (by rw [hlen]; exact hi) (by rw [hlen]; exact hi') j hj hj'
  · intro i hi j hj
    exact h3 i (by rw [hlen]; exact hi) j hj

end h_arg_10729

end SchemeGeometry_7
