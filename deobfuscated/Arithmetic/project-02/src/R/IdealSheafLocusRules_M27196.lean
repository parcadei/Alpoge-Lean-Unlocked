import Mathlib
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.SupportComapEqPreimage_M12810
import R.MarkedIdealReductionOfTwoLe_M44920

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7.dual_number_valuation_condition

abbrev scheme_ideal_data := ∀ X : Scheme.{u}, Closeds ↥X → X.IdealSheafData

structure PairedSchemeLoci (W : Scheme.{u}) where
  S1 : Set ↥W
  paired_coordinate_locus_1 : Set ↥W
  point_1 : ↥W
  valuation_parameter_1 : ↥W
  pt : ↥W
  is_closed : IsClosed S1
  is_closed_paired_locus : IsClosed paired_coordinate_locus_1
  source_irreducible : IsIrreducible S1
  paired_locus_irreducible : IsIrreducible paired_coordinate_locus_1
  is_generic_point_1 : IsGenericPoint point_1 S1
  generic_point_locus : IsGenericPoint valuation_parameter_1 paired_coordinate_locus_1
  point_mem_first : pt ∈ S1
  pt_mem_locus : pt ∈ paired_coordinate_locus_1

def ideal_sheaf_relation_at {W : Scheme.{u}} (I J : W.IdealSheafData) (x : ↥W) : Prop :=
  ∃ U : W.Opens, x ∈ U ∧ I.comap U.ι = J.comap U.ι

theorem ideal_relation_iff_local_eq {W : Scheme.{u}} (I J : W.IdealSheafData) (x : ↥W) :
    ideal_sheaf_relation_at I J x ↔ ∃ U : W.Opens, x ∈ U ∧ I.comap U.ι = J.comap U.ι := Iff.rfl

theorem ideal_relation_symm {W : Scheme.{u}} {I J : W.IdealSheafData} {x : ↥W}
    (h : ideal_sheaf_relation_at I J x) : ideal_sheaf_relation_at J I x := by
  obtain ⟨U, hU, h_loc_5482⟩ := h
  exact ⟨U, hU, h_loc_5482.symm⟩

structure IdealSheafLocusRules (V : scheme_ideal_data.{u}) : Prop where
  ideal_comparison_on_open : ∀ (W : Scheme.{u}) (U : W.Opens) (I J : W.IdealSheafData)
      (y : ↥(U.toScheme)), ideal_sheaf_relation_at I J (U.ι.base y) →
      ideal_sheaf_relation_at (I.comap U.ι) (J.comap U.ι) y
  ideal_sheaf_stalk_condition : ∀ (W : Scheme.{u}) (I J K : W.IdealSheafData) (x : ↥W),
      ideal_sheaf_relation_at I J x → ideal_sheaf_relation_at J K x → ideal_sheaf_relation_at I K x
  ideal_sheaf_comap_mul : ∀ (W X : Scheme.{u}) (f : X ⟶ W) (I J : W.IdealSheafData),
      (I * J).comap f = I.comap f * J.comap f
  base_comp : ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (x : ↥X),
      (f ≫ g).base x = g.base (f.base x)
  isClosed_support : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      IsClosed (I.support : Set ↥W)
  ideal_sheaf_condition_1 : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      Topology.IsClosedEmbedding ⇑I.subschemeι.base
  is_embedding_open_inclusion : ∀ (W : Scheme.{u}) (U : W.Opens), Topology.IsEmbedding ⇑U.ι.base
  is_open_coe : ∀ (W : Scheme.{u}) (U : W.Opens), IsOpen (U : Set ↥W)
  ideal_order_at_smooth_comap : ∀ (W : Scheme.{u}) (U : W.Opens) (I : W.IdealSheafData)
      (y : ↥(U.toScheme)), ideal_order_at (I.comap U.ι) y = ideal_order_at I (U.ι.base y)
  order_eq_of_local_equivalence : ∀ (W : Scheme.{u}) (I J : W.IdealSheafData) (x : ↥W),
      ideal_sheaf_relation_at I J x → ideal_order_at I x = ideal_order_at J x
  scheme_field_eq_one : ∀ (k : Type u) [Field k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (D : (U.toScheme).IdealSheafData),
      ideal_sheaf_over_field_condition (U.ι ≫ p) D →
      ∀ (T : Closeds ↥(D.subscheme)) (y : ↥(D.subscheme)),
        IsGenericPoint y (T : Set ↥(D.subscheme)) →
        (T : Set ↥(D.subscheme)) ∉ irreducibleComponents ↥(D.subscheme) →
        ideal_order_at (V D.subscheme T) y = 1
  range_ι : ∀ (W : Scheme.{u}) (U : W.Opens), Set.range ⇑U.ι.base = (U : Set ↥W)
  range_subschemeι : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      Set.range ⇑I.subschemeι.base = (I.support : Set ↥W)
  support_mul : ∀ (W : Scheme.{u}) (I J : W.IdealSheafData),
      ((I * J).support : Set ↥W) = (I.support : Set ↥W) ∪ (J.support : Set ↥W)
  ideal_sheaf_compatibility : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      is_admissible_center I →
      ∀ T ∈ irreducibleComponents ↥W, ¬ T ⊆ (I.support : Set ↥W)
  closed_subset_condition : ∀ (W : Scheme.{u}) (T : Closeds ↥W),
      ((V W T).support : Set ↥W) = (T : Set ↥W)
  top_mul : ∀ (W : Scheme.{u}) (I : W.IdealSheafData), (⊤ : W.IdealSheafData) * I = I
  ideal_restriction_condition : ∀ (W : Scheme.{u}) (I : W.IdealSheafData) (U : W.Opens)
      (D : (U.toScheme).IdealSheafData) (T : Closeds ↥W) (T' : Closeds ↥(D.subscheme))
      (y : ↥(D.subscheme)),
      (T' : Set ↥(D.subscheme)) = (D.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
      (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (D.support : Set ↥(U.toScheme)) →
      ideal_sheaf_relation_at I (V W T) ((D.subschemeι ≫ U.ι).base y) →
      ideal_sheaf_relation_at ((I.comap U.ι).comap D.subschemeι) (V D.subscheme T') y
  closed_restriction_condition : ∀ (W : Scheme.{u}) (T : Closeds ↥W) (U : W.Opens)
      (T' : Closeds ↥(U.toScheme)),
      (T' : Set ↥(U.toScheme)) = U.ι.base ⁻¹' (T : Set ↥W) →
      (V W T).comap U.ι = V U.toScheme T'

theorem support_iff_of_stalk_relation {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    {W : Scheme.{u}} {I J : W.IdealSheafData} {x : ↥W} (h : ideal_sheaf_relation_at I J x) :
    x ∈ (I.support : Set ↥W) ↔ x ∈ (J.support : Set ↥W) := by
  have h1 := hV.order_eq_of_local_equivalence W I J x h
  constructor
  · intro hx
    have hx' : (1 : ℕ∞) ≤ ideal_order_at I x := (one_le_ideal_order_iff_mem_support I x).2 hx
    refine (one_le_ideal_order_iff_mem_support J x).1 ?_
    rw [← h1]
    exact hx'
  · intro hx
    have hx' : (1 : ℕ∞) ≤ ideal_order_at J x := (one_le_ideal_order_iff_mem_support J x).2 hx
    refine (one_le_ideal_order_iff_mem_support I x).1 ?_
    rw [h1]
    exact hx'

def ideal_sheaf_locus_condition (V : scheme_ideal_data.{u}) {k : Type u} [Field k] (W : Scheme.{u})
    (_p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  ∀ C : PairedSchemeLoci W, m = 1 → C.S1 ⊆ (Z.support : Set ↥W) →
    C.valuation_parameter_1 ∉ (Z.support : Set ↥W) → C.point_1 ∉ Mem → C.valuation_parameter_1 ∉ Mem →
    ideal_sheaf_relation_at I (V W ⟨C.S1, C.is_closed⟩) C.point_1 → ideal_order_at I C.point_1 = 1 →
    C.valuation_parameter_1 ∈ (I.support : Set ↥W) → False

def marked_transform_condition (V : scheme_ideal_data.{u}) {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  ideal_sheaf_locus_condition V W p N μ Mem Z

theorem ideal_condition_iff_locus (V : scheme_ideal_data.{u}) {k : Type u} [Field k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) :
    marked_transform_condition V W p N μ Mem Z ↔ ideal_sheaf_locus_condition V W p N μ Mem Z := Iff.rfl

theorem inducing_subscheme_open {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) :
    Topology.IsInducing ⇑(D.subschemeι ≫ U.ι).base := by
  have h1 : Topology.IsInducing ⇑D.subschemeι.base :=
    (hV.ideal_sheaf_condition_1 U.toScheme D).toIsEmbedding.toIsInducing
  have h2 : Topology.IsInducing ⇑U.ι.base := (hV.is_embedding_open_inclusion W U).toIsInducing
  have h_loc_24996 : ⇑(D.subschemeι ≫ U.ι).base = ⇑U.ι.base ∘ ⇑D.subschemeι.base := by
    funext y
    exact hV.base_comp _ _ _ D.subschemeι U.ι y
  rw [h_loc_24996]
  exact h2.comp h1

theorem generic_point_subscheme_preimage {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) (T : Set ↥W)
    (ξ : ↥W) (hξ : IsGenericPoint ξ T) (y : ↥(D.subscheme))
    (hy : (D.subschemeι ≫ U.ι).base y = ξ) :
    IsGenericPoint y ((D.subschemeι ≫ U.ι).base ⁻¹' T) :=
  generic_point_preimage_of_inducing (inducing_subscheme_open hV W U D) hξ hy

theorem closed_preimage_subscheme_open {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) (T : Set ↥W)
    (hT : IsClosed T) :
    IsClosed ((D.subschemeι ≫ U.ι).base ⁻¹' T) :=
  hT.preimage (inducing_subscheme_open hV W U D).continuous

theorem mem_support_of_local_restriction {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) (T : Set ↥W)
    (hT : U.ι.base ⁻¹' T ⊆ (D.support : Set ↥(U.toScheme)))
    (x : ↥W) (hxU : x ∈ (U : Set ↥W)) (h_loc_6446 : x ∈ T) :
    ∃ y : ↥(D.subscheme), (D.subschemeι ≫ U.ι).base y = x := by
  have hx : x ∈ Set.range ⇑U.ι.base := by
    rw [hV.range_ι W U]
    exact hxU
  obtain ⟨y₀, hy₀⟩ := hx
  have h_mem_2275 : y₀ ∈ (D.support : Set ↥(U.toScheme)) := by
    refine hT ?_
    have h' : U.ι.base y₀ ∈ T := by
      rw [hy₀]
      exact h_loc_6446
    exact h'
  have h_mem_719 : y₀ ∈ Set.range ⇑D.subschemeι.base := by
    rw [hV.range_subschemeι U.toScheme D]
    exact h_mem_2275
  obtain ⟨y, hy⟩ := h_mem_719
  refine ⟨y, ?_⟩
  rw [hV.base_comp _ _ _ D.subschemeι U.ι y, hy, hy₀]

theorem center_point_local_condition {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    (W : Scheme.{u}) (N Z : W.IdealSheafData) (C : PairedSchemeLoci W) (U : W.Opens)
    (H : (U.toScheme).IdealSheafData)
    (h_arg_10753 : C.pt ∈ (U : Set ↥W)) (h_mem_116 : C.pt ∈ (Z.support : Set ↥W))
    (h_arg_3038 : ((Z.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (h_loc_1383 : ((N.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (hopen : IsOpen (H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme))))
    (h_arg_9517 : C.valuation_parameter_1 ∉ (Z.support : Set ↥W))
    (h_arg_7257 : C.valuation_parameter_1 ∈ (N.support : Set ↥W)) : False := by
  have h_loc_6690 : IsOpen ((U : Set ↥W)) := hV.is_open_coe W U
  have h_mem_2470 : C.valuation_parameter_1 ∈ (U : Set ↥W) :=
    (C.generic_point_locus.mem_open_set_iff h_loc_6690).mpr ⟨C.pt, C.pt_mem_locus, h_arg_10753⟩
  have h_subset_17 : ⇑U.ι.base ⁻¹' (Z.support : Set ↥W) ⊆ (H.support : Set ↥(U.toScheme)) := by
    rw [← support_comap_eq_preimage_3]
    exact h_arg_3038
  have h_loc_21682 : ⇑U.ι.base ⁻¹' (N.support : Set ↥W) ⊆ (H.support : Set ↥(U.toScheme)) := by
    rw [← support_comap_eq_preimage_3]
    exact h_loc_1383
  obtain ⟨frame_residual, hy0⟩ := mem_support_of_local_restriction hV W U H (Z.support : Set ↥W) h_subset_17 C.pt h_arg_10753 h_mem_116
  obtain ⟨y2, hy2⟩ := mem_support_of_local_restriction hV W U H (N.support : Set ↥W) h_loc_21682 C.valuation_parameter_1 h_mem_2470 h_arg_7257
  have h_loc_6534 : IsGenericPoint y2 ((H.subschemeι ≫ U.ι).base ⁻¹' C.paired_coordinate_locus_1) :=
    generic_point_subscheme_preimage hV W U H C.paired_coordinate_locus_1 C.valuation_parameter_1 C.generic_point_locus y2 hy2
  have h_mem_453 : IsClosed (⇑H.subschemeι.base ⁻¹'
      ((Z.comap U.ι).support : Set ↥(U.toScheme))) :=
    (hV.isClosed_support U.toScheme (Z.comap U.ι)).preimage
      (hV.ideal_sheaf_condition_1 U.toScheme H).continuous
  have hA : IsClopen (⇑H.subschemeι.base ⁻¹'
      ((Z.comap U.ι).support : Set ↥(U.toScheme))) := ⟨h_mem_453, hopen⟩
  have hirr : IsIrreducible ((H.subschemeι ≫ U.ι).base ⁻¹' C.paired_coordinate_locus_1) := by
    rw [← h_loc_6534.def]
    exact isIrreducible_singleton.closure
  have h_mem_83 : frame_residual ∈ ⇑H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme)) := by
    rw [support_comap_eq_preimage_3]
    show U.ι.base (H.subschemeι.base frame_residual) ∈ (Z.support : Set ↥W)
    rw [← hV.base_comp _ _ _ H.subschemeι U.ι frame_residual, hy0]
    exact h_mem_116
  have h_mem_1632 : frame_residual ∈ (H.subschemeι ≫ U.ι).base ⁻¹' C.paired_coordinate_locus_1 := by
    show (H.subschemeι ≫ U.ι).base frame_residual ∈ C.paired_coordinate_locus_1
    rw [hy0]
    exact C.pt_mem_locus
  have hsub := hirr.isPreirreducible.isPreconnected.subset_isClopen hA ⟨frame_residual, h_mem_1632, h_mem_83⟩
  have h_mem_2257 : y2 ∈ ⇑H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme)) :=
    hsub h_loc_6534.mem
  apply h_arg_9517
  rw [support_comap_eq_preimage_3] at h_mem_2257
  have h' : U.ι.base (H.subschemeι.base y2) ∈ (Z.support : Set ↥W) := h_mem_2257
  rw [← hV.base_comp _ _ _ H.subschemeι U.ι y2, hy2] at h'
  exact h'

private theorem locus_condition_of_support_subset {V : scheme_ideal_data.{u}} {k : Type u} [Field k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (I : W.IdealSheafData) (m : ℕ)
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : (Z.support : Set ↥W) ⊆ Mem) :
    ideal_sheaf_locus_condition V W p I m Mem Z := by
  intro C _ hS1 _ h_arg_5879 _ _ _ _
  exact h_arg_5879 (h (hS1 C.is_generic_point_1.mem))

private theorem locus_condition_of_two_le {V : scheme_ideal_data.{u}} {k : Type u} [Field k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (I : W.IdealSheafData) (m : ℕ)
    {Mem : Set ↥W} {Z : W.IdealSheafData} (hm : 2 ≤ m) :
    ideal_sheaf_locus_condition V W p I m Mem Z := by
  intro _ hm1 _ _ _ _ _ _ _
  omega

private theorem marked_transform_congr {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (M N : W.IdealSheafData) (μ : ℕ) (hI : I = M * N)
    (hM : (M.support : Set ↥W) ⊆ Mem) (h_loc_24055 : m ≤ μ)
    (int_109 : (Z.support : Set ↥W) ⊆ order_at_least_locus N μ)
    (ih : ideal_sheaf_locus_condition V W p N μ Mem Z) : ideal_sheaf_locus_condition V W p I m Mem Z := by
  intro C hm1 hS1 h_arg_9517 h_arg_5879 h_arg_7747 h_loc_19329 h_loc_11950 h_arg_11002
  have h_mem_2309 : C.point_1 ∈ C.S1 := C.is_generic_point_1.mem
  have hM1 : C.point_1 ∉ (M.support : Set ↥W) := fun hh => h_arg_5879 (hM hh)
  have hM2 : C.valuation_parameter_1 ∉ (M.support : Set ↥W) := fun hh => h_arg_7747 (hM hh)
  obtain ⟨Uc, h_arg_9570, h_arg_1707⟩ : ∃ Uc : W.Opens, C.point_1 ∈ Uc ∧ M.comap Uc.ι = ⊤ :=
    ⟨⟨(M.support : Set ↥W)ᶜ, (hV.isClosed_support W M).isOpen_compl⟩, hM1,
      comap_open_eq_top_of_disjoint M _ disjoint_compl_left⟩
  have h_loc_7559 : ideal_sheaf_relation_at I N C.point_1 :=
    ⟨Uc, h_arg_9570, by rw [hI, hV.ideal_sheaf_comap_mul, h_arg_1707, hV.top_mul]⟩
  have hAN : ideal_sheaf_relation_at N (V W ⟨C.S1, C.is_closed⟩) C.point_1 :=
    hV.ideal_sheaf_stalk_condition W N I (V W ⟨C.S1, C.is_closed⟩) C.point_1 (ideal_relation_symm h_loc_7559) h_loc_19329
  have first_period_eq : ideal_order_at M C.point_1 = 0 := (ideal_order_zero_iff_not_mem_support M C.point_1).2 hM1
  have hle : ideal_order_at N C.point_1 ≤ 1 := by
    have h2 := order_add_le_order_mul M N C.point_1
    rw [first_period_eq, zero_add, ← hI, h_loc_11950] at h2
    exact h2
  have h_loc_14143 : (μ : ℕ∞) ≤ ideal_order_at N C.point_1 := (mem_order_at_least_locus N μ C.point_1).1 (int_109 (hS1 h_mem_2309))
  have h_le_122 : μ ≤ 1 := by exact_mod_cast le_trans h_loc_14143 hle
  have hμ1 : μ = 1 := by omega
  have h_loc_16834 : ideal_order_at N C.point_1 = 1 := by
    refine le_antisymm hle ?_
    rw [hμ1] at h_loc_14143
    exact_mod_cast h_loc_14143
  have h_mem_947 : C.valuation_parameter_1 ∈ (N.support : Set ↥W) := by
    rw [hI, hV.support_mul] at h_arg_11002
    rcases (Set.mem_union _ _ _).1 h_arg_11002 with h' | h'
    · exact absurd h' hM2
    · exact h'
  exact ih C hμ1 hS1 h_arg_9517 h_arg_5879 h_arg_7747 hAN h_loc_16834 h_mem_947

private theorem paired_loci_restrict {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U₀ : W.Opens) (C : PairedSchemeLoci W) (h_arg_10753 : C.pt ∈ (U₀ : Set ↥W))
    (key : ideal_sheaf_locus_condition V U₀.toScheme (U₀.ι ≫ p) (I.comap U₀.ι) m (⇑U₀.ι.base ⁻¹' Mem)
      (Z.comap U₀.ι))
    (hm1 : m = 1) (hS1 : C.S1 ⊆ (Z.support : Set ↥W)) (h_arg_9517 : C.valuation_parameter_1 ∉ (Z.support : Set ↥W))
    (h_arg_5879 : C.point_1 ∉ Mem) (h_arg_7747 : C.valuation_parameter_1 ∉ Mem)
    (h_loc_19329 : ideal_sheaf_relation_at I (V W ⟨C.S1, C.is_closed⟩) C.point_1) (h_loc_11950 : ideal_order_at I C.point_1 = 1)
    (h_arg_11002 : C.valuation_parameter_1 ∈ (I.support : Set ↥W)) : False := by
  have h_loc_6690 : IsOpen ((U₀ : Set ↥W)) := hV.is_open_coe W U₀
  have h_mem_264 : C.point_1 ∈ (U₀ : Set ↥W) :=
    (C.is_generic_point_1.mem_open_set_iff h_loc_6690).mpr ⟨C.pt, C.point_mem_first, h_arg_10753⟩
  have h_mem_2470 : C.valuation_parameter_1 ∈ (U₀ : Set ↥W) :=
    (C.generic_point_locus.mem_open_set_iff h_loc_6690).mpr ⟨C.pt, C.pt_mem_locus, h_arg_10753⟩
  have hrange : Set.range ⇑U₀.ι.base = (U₀ : Set ↥W) := hV.range_ι W U₀
  obtain ⟨x1, hx1⟩ : ∃ y, U₀.ι.base y = C.point_1 := by
    rw [← Set.mem_range, hrange]; exact h_mem_264
  obtain ⟨deformed_anticommutator, hx2⟩ : ∃ y, U₀.ι.base y = C.valuation_parameter_1 := by
    rw [← Set.mem_range, hrange]; exact h_mem_2470
  obtain ⟨x0, hx0⟩ : ∃ y, U₀.ι.base y = C.pt := by
    rw [← Set.mem_range, hrange]; exact h_arg_10753
  have hcont : Continuous ⇑U₀.ι.base := (hV.is_embedding_open_inclusion W U₀).continuous
  have hg1 : IsGenericPoint x1 (⇑U₀.ι.base ⁻¹' C.S1) :=
    generic_point_preimage_of_inducing (hV.is_embedding_open_inclusion W U₀).toIsInducing C.is_generic_point_1 hx1
  have hg2 : IsGenericPoint deformed_anticommutator (⇑U₀.ι.base ⁻¹' C.paired_coordinate_locus_1) :=
    generic_point_preimage_of_inducing (hV.is_embedding_open_inclusion W U₀).toIsInducing C.generic_point_locus hx2
  refine key
    { S1 := ⇑U₀.ι.base ⁻¹' C.S1
      paired_coordinate_locus_1 := ⇑U₀.ι.base ⁻¹' C.paired_coordinate_locus_1
      point_1 := x1
      valuation_parameter_1 := deformed_anticommutator
      pt := x0
      is_closed := C.is_closed.preimage hcont
      is_closed_paired_locus := C.is_closed_paired_locus.preimage hcont
      source_irreducible := by
        rw [← hg1.def]
        exact isIrreducible_singleton.closure
      paired_locus_irreducible := by
        rw [← hg2.def]
        exact isIrreducible_singleton.closure
      is_generic_point_1 := hg1
      generic_point_locus := hg2
      point_mem_first := by
        show U₀.ι.base x0 ∈ C.S1
        rw [hx0]; exact C.point_mem_first
      pt_mem_locus := by
        show U₀.ι.base x0 ∈ C.paired_coordinate_locus_1
        rw [hx0]; exact C.pt_mem_locus }
    hm1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [support_comap_eq_preimage_3]
    exact Set.preimage_mono hS1
  · rw [support_comap_eq_preimage_3]
    intro hcon
    apply h_arg_9517
    have h' : U₀.ι.base deformed_anticommutator ∈ (Z.support : Set ↥W) := hcon
    rwa [hx2] at h'
  · intro hcon
    apply h_arg_5879
    have h' : U₀.ι.base x1 ∈ Mem := hcon
    rwa [hx1] at h'
  · intro hcon
    apply h_arg_7747
    have h' : U₀.ι.base deformed_anticommutator ∈ Mem := hcon
    rwa [hx2] at h'
  · have h1 : ideal_sheaf_relation_at I (V W ⟨C.S1, C.is_closed⟩) (U₀.ι.base x1) := by
      rw [hx1]; exact h_loc_19329
    have h2 := hV.ideal_comparison_on_open W U₀ I (V W ⟨C.S1, C.is_closed⟩) x1 h1
    rw [hV.closed_restriction_condition W ⟨C.S1, C.is_closed⟩ U₀
      ⟨⇑U₀.ι.base ⁻¹' C.S1, C.is_closed.preimage hcont⟩ rfl] at h2
    exact h2
  · show ideal_order_at (I.comap U₀.ι) x1 = 1
    rw [hV.ideal_order_at_smooth_comap W U₀ I x1, hx1]
    exact h_loc_11950
  · show deformed_anticommutator ∈ ((I.comap U₀.ι).support : Set ↥(U₀.toScheme))
    rw [support_comap_eq_preimage_3]
    show U₀.ι.base deformed_anticommutator ∈ (I.support : Set ↥W)
    rw [hx2]
    exact h_arg_11002

private theorem locus_condition_of_local {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ideal_sheaf_locus_condition V (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
    ideal_sheaf_locus_condition V W p I m Mem Z := by
  intro C hm1 hS1 h_arg_9517 h_arg_5879 h_arg_7747 h_loc_19329 h_loc_11950 h_arg_11002
  have hz : C.pt ∈ Z.support := hS1 C.point_mem_first
  exact paired_loci_restrict hV (U C.pt hz) C (hU C.pt hz) (ih C.pt hz) hm1 hS1 h_arg_9517
    h_arg_5879 h_arg_7747 h_loc_19329 h_loc_11950 h_arg_11002

private theorem paired_loci_of_local {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (C : PairedSchemeLoci W) (U₀ : W.Opens) (H₀ : (U₀.toScheme).IdealSheafData)
    (ControlledLocalParameters : (H₀.subscheme).IdealSheafData)
    (h_arg_10753 : C.pt ∈ (U₀ : Set ↥W))
    (hH : ideal_sheaf_over_field_condition (U₀.ι ≫ p) H₀)
    (h_loc_1383 : ((N.comap U₀.ι).support : Set ↥(U₀.toScheme)) ⊆
      (H₀.support : Set ↥(U₀.toScheme)))
    (h_arg_3038 : ((Z.comap U₀.ι).support : Set ↥(U₀.toScheme)) ⊆
      (H₀.support : Set ↥(U₀.toScheme)))
    (hcomp : is_admissible_center ControlledLocalParameters)
    (hloc : ∀ x : ↥(H₀.subscheme), (H₀.subschemeι ≫ U₀.ι).base x ∉ Mem →
      ∃ V' : (H₀.subscheme).Opens, x ∈ V' ∧
        ControlledLocalParameters.comap V'.ι = ((N.comap U₀.ι).comap H₀.subschemeι).comap V'.ι)
    (key : ideal_sheaf_locus_condition V H₀.subscheme (H₀.subschemeι ≫ (U₀.ι ≫ p)) ControlledLocalParameters μ
      (⇑(H₀.subschemeι ≫ U₀.ι).base ⁻¹' Mem) ((Z.comap U₀.ι).comap H₀.subschemeι))
    (hm1 : μ = 1) (hS1 : C.S1 ⊆ (Z.support : Set ↥W)) (h_arg_9517 : C.valuation_parameter_1 ∉ (Z.support : Set ↥W))
    (h_arg_5879 : C.point_1 ∉ Mem) (h_arg_7747 : C.valuation_parameter_1 ∉ Mem)
    (h_loc_19329 : ideal_sheaf_relation_at N (V W ⟨C.S1, C.is_closed⟩) C.point_1) (h_arg_9887 : ideal_order_at N C.point_1 = 1)
    (h_arg_7257 : C.valuation_parameter_1 ∈ (N.support : Set ↥W)) : False := by
  have h_mem_116 : C.pt ∈ (Z.support : Set ↥W) := hS1 C.point_mem_first
  have h_loc_6690 : IsOpen ((U₀ : Set ↥W)) := hV.is_open_coe W U₀
  have h_mem_264 : C.point_1 ∈ (U₀ : Set ↥W) :=
    (C.is_generic_point_1.mem_open_set_iff h_loc_6690).mpr ⟨C.pt, C.point_mem_first, h_arg_10753⟩
  have h_mem_2470 : C.valuation_parameter_1 ∈ (U₀ : Set ↥W) :=
    (C.generic_point_locus.mem_open_set_iff h_loc_6690).mpr ⟨C.pt, C.pt_mem_locus, h_arg_10753⟩
  have h_subset_17 : ⇑U₀.ι.base ⁻¹' (Z.support : Set ↥W) ⊆ (H₀.support : Set ↥(U₀.toScheme)) := by
    rw [← support_comap_eq_preimage_3]
    exact h_arg_3038
  have h_loc_21682 : ⇑U₀.ι.base ⁻¹' (N.support : Set ↥W) ⊆ (H₀.support : Set ↥(U₀.toScheme)) := by
    rw [← support_comap_eq_preimage_3]
    exact h_loc_1383
  obtain ⟨mixed_anticommutator_eq_scaled_delta, hy1⟩ := mem_support_of_local_restriction hV W U₀ H₀ (Z.support : Set ↥W) h_subset_17 C.point_1 h_mem_264
    (hS1 C.is_generic_point_1.mem)
  obtain ⟨frame_residual, hy0⟩ := mem_support_of_local_restriction hV W U₀ H₀ (Z.support : Set ↥W) h_subset_17 C.pt h_arg_10753 h_mem_116
  obtain ⟨y2, hy2⟩ := mem_support_of_local_restriction hV W U₀ H₀ (N.support : Set ↥W) h_loc_21682 C.valuation_parameter_1 h_mem_2470
    h_arg_7257
  have h_loc_2328 : IsGenericPoint mixed_anticommutator_eq_scaled_delta ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1) :=
    generic_point_subscheme_preimage hV W U₀ H₀ C.S1 C.point_1 C.is_generic_point_1 mixed_anticommutator_eq_scaled_delta hy1
  have h_loc_6534 : IsGenericPoint y2 ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.paired_coordinate_locus_1) :=
    generic_point_subscheme_preimage hV W U₀ H₀ C.paired_coordinate_locus_1 C.valuation_parameter_1 C.generic_point_locus y2 hy2
  have h_loc_9540 : IsClosed ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1) :=
    closed_preimage_subscheme_open hV W U₀ H₀ C.S1 C.is_closed
  have h_loc_3732 : IsClosed ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.paired_coordinate_locus_1) :=
    closed_preimage_subscheme_open hV W U₀ H₀ C.paired_coordinate_locus_1 C.is_closed_paired_locus
  have hA1 : ideal_sheaf_relation_at ControlledLocalParameters ((N.comap U₀.ι).comap H₀.subschemeι) mixed_anticommutator_eq_scaled_delta := by
    refine hloc mixed_anticommutator_eq_scaled_delta ?_
    rw [hy1]
    exact h_arg_5879
  have hA2 : ideal_sheaf_relation_at ((N.comap U₀.ι).comap H₀.subschemeι)
      (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, h_loc_9540⟩) mixed_anticommutator_eq_scaled_delta := by
    refine hV.ideal_restriction_condition W N U₀ H₀ ⟨C.S1, C.is_closed⟩
      ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, h_loc_9540⟩ mixed_anticommutator_eq_scaled_delta rfl ?_ ?_
    · exact fun a ha => h_subset_17 (Set.preimage_mono hS1 ha)
    · rw [hy1]
      exact h_loc_19329
  have complex_derivative_eq : ideal_sheaf_relation_at ControlledLocalParameters (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, h_loc_9540⟩) mixed_anticommutator_eq_scaled_delta :=
    hV.ideal_sheaf_stalk_condition H₀.subscheme ControlledLocalParameters ((N.comap U₀.ι).comap H₀.subschemeι)
      (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, h_loc_9540⟩) mixed_anticommutator_eq_scaled_delta hA1 hA2
  have h_mem_968 : mixed_anticommutator_eq_scaled_delta ∈ (ControlledLocalParameters.support : Set ↥(H₀.subscheme)) := by
    refine (support_iff_of_stalk_relation hV complex_derivative_eq).2 ?_
    rw [hV.closed_subset_condition]
    exact h_loc_2328.mem
  have h_loc_21475 : ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1) ∉
      irreducibleComponents ↥(H₀.subscheme) := by
    intro hmem
    refine hV.ideal_sheaf_compatibility H₀.subscheme ControlledLocalParameters hcomp _ hmem ?_
    rw [← h_loc_2328.def]
    exact (hV.isClosed_support H₀.subscheme ControlledLocalParameters).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr h_mem_968)
  have h_loc_8376 : ideal_order_at (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, h_loc_9540⟩) mixed_anticommutator_eq_scaled_delta = 1 :=
    hV.scheme_field_eq_one k W p U₀ H₀ hH
      ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, h_loc_9540⟩ mixed_anticommutator_eq_scaled_delta h_loc_2328 h_loc_21475
  have h_loc_15720 : ideal_order_at ControlledLocalParameters mixed_anticommutator_eq_scaled_delta = 1 := by
    rw [hV.order_eq_of_local_equivalence H₀.subscheme ControlledLocalParameters
      (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, h_loc_9540⟩) mixed_anticommutator_eq_scaled_delta complex_derivative_eq]
    exact h_loc_8376
  have h_loc_11441 : ideal_sheaf_relation_at ControlledLocalParameters ((N.comap U₀.ι).comap H₀.subschemeι) y2 := by
    refine hloc y2 ?_
    rw [hy2]
    exact h_arg_7747
  have h_mem_1435 : y2 ∈ (ControlledLocalParameters.support : Set ↥(H₀.subscheme)) := by
    refine (support_iff_of_stalk_relation hV h_loc_11441).2 ?_
    rw [support_comap_eq_preimage_3, support_comap_eq_preimage_3]
    show U₀.ι.base (H₀.subschemeι.base y2) ∈ (N.support : Set ↥W)
    rw [← hV.base_comp _ _ _ H₀.subschemeι U₀.ι y2, hy2]
    exact h_arg_7257
  refine key
    { S1 := (H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1
      paired_coordinate_locus_1 := (H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.paired_coordinate_locus_1
      point_1 := mixed_anticommutator_eq_scaled_delta
      valuation_parameter_1 := y2
      pt := frame_residual
      is_closed := h_loc_9540
      is_closed_paired_locus := h_loc_3732
      source_irreducible := by
        rw [← h_loc_2328.def]
        exact isIrreducible_singleton.closure
      paired_locus_irreducible := by
        rw [← h_loc_6534.def]
        exact isIrreducible_singleton.closure
      is_generic_point_1 := h_loc_2328
      generic_point_locus := h_loc_6534
      point_mem_first := by
        show (H₀.subschemeι ≫ U₀.ι).base frame_residual ∈ C.S1
        rw [hy0]; exact C.point_mem_first
      pt_mem_locus := by
        show (H₀.subschemeι ≫ U₀.ι).base frame_residual ∈ C.paired_coordinate_locus_1
        rw [hy0]; exact C.pt_mem_locus }
    hm1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [support_comap_eq_preimage_3, support_comap_eq_preimage_3]
    intro a ha
    show U₀.ι.base (H₀.subschemeι.base a) ∈ (Z.support : Set ↥W)
    rw [← hV.base_comp _ _ _ H₀.subschemeι U₀.ι a]
    exact hS1 ha
  · rw [support_comap_eq_preimage_3, support_comap_eq_preimage_3]
    intro hcon
    apply h_arg_9517
    have h' : U₀.ι.base (H₀.subschemeι.base y2) ∈ (Z.support : Set ↥W) := hcon
    rw [← hV.base_comp _ _ _ H₀.subschemeι U₀.ι y2, hy2] at h'
    exact h'
  · intro hcon
    apply h_arg_5879
    have h' : (H₀.subschemeι ≫ U₀.ι).base mixed_anticommutator_eq_scaled_delta ∈ Mem := hcon
    rwa [hy1] at h'
  · intro hcon
    apply h_arg_7747
    have h' : (H₀.subschemeι ≫ U₀.ι).base y2 ∈ Mem := hcon
    rwa [hy2] at h'
  · exact complex_derivative_eq
  · exact h_loc_15720
  · exact h_mem_1435

private theorem marked_transform_of_open_cover {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (H : ∀ (z : ↥W) (hz : z ∈ Z.support), ((U z hz).toScheme).IdealSheafData)
    (hH : ∀ (z : ↥W) (hz : z ∈ Z.support), ideal_sheaf_over_field_condition ((U z hz).ι ≫ p) (H z hz))
    (h_loc_1383 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((N.comap (U z hz).ι).support : Set ↥((U z hz).toScheme)) ⊆
        ((H z hz).support : Set ↥((U z hz).toScheme)))
    (h_arg_3038 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((Z.comap (U z hz).ι).support : Set ↥((U z hz).toScheme)) ⊆
        ((H z hz).support : Set ↥((U z hz).toScheme)))
    (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (((H z hz)).subscheme).IdealSheafData)
    (h_arg_14573 : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = none →
      IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
        ((Z.comap (U z hz).ι).support : Set ↥((U z hz).toScheme))))
    (h_arg_14132 : ∀ (z : ↥W) (hz : z ∈ Z.support) (ControlledLocalParameters : ((H z hz).subscheme).IdealSheafData),
      J z hz = some ControlledLocalParameters → is_admissible_center ControlledLocalParameters)
    (h_mem_581 : ∀ (z : ↥W) (hz : z ∈ Z.support) (ControlledLocalParameters : ((H z hz).subscheme).IdealSheafData),
      J z hz = some ControlledLocalParameters → ∀ x : ↥((H z hz).subscheme),
        ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
        ∃ V' : ((H z hz).subscheme).Opens, x ∈ V' ∧
          ControlledLocalParameters.comap V'.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V'.ι)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (ControlledLocalParameters : ((H z hz).subscheme).IdealSheafData),
      J z hz = some ControlledLocalParameters →
      ideal_sheaf_locus_condition V ((H z hz).subscheme) ((H z hz).subschemeι ≫ ((U z hz).ι ≫ p)) ControlledLocalParameters μ
        (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
        ((Z.comap (U z hz).ι).comap (H z hz).subschemeι)) :
    ideal_sheaf_locus_condition V W p N μ Mem Z := by
  intro C hm1 hS1 h_arg_9517 h_arg_5879 h_arg_7747 h_loc_19329 h_loc_11950 h_arg_7257
  have hz : C.pt ∈ Z.support := hS1 C.point_mem_first
  have h_mem_116 : C.pt ∈ (Z.support : Set ↥W) := hS1 C.point_mem_first
  rcases h_le_2654 : J C.pt hz with _ | ControlledLocalParameters
  · exact center_point_local_condition hV W N Z C (U C.pt hz) (H C.pt hz) (hU C.pt hz) h_mem_116
      (h_arg_3038 C.pt hz) (h_loc_1383 C.pt hz) (h_arg_14573 C.pt hz h_le_2654) h_arg_9517 h_arg_7257
  · exact paired_loci_of_local hV C (U C.pt hz) (H C.pt hz) ControlledLocalParameters (hU C.pt hz) (hH C.pt hz)
      (h_loc_1383 C.pt hz) (h_arg_3038 C.pt hz) (h_arg_14132 C.pt hz ControlledLocalParameters h_le_2654) (h_mem_581 C.pt hz ControlledLocalParameters h_le_2654)
      (ih C.pt hz ControlledLocalParameters h_le_2654) hm1 hS1 h_arg_9517 h_arg_5879 h_arg_7747 h_loc_19329 h_loc_11950 h_arg_7257

theorem ideal_locus_of_marked_transform {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (h : MarkedIdealTransform W p I m Mem Z) : ideal_sheaf_locus_condition V W p I m Mem Z := by
  refine MarkedIdealTransform.rec
    (motive_1 := fun W' p' I' m' h_arg_2179 Z' _ => ideal_sheaf_locus_condition V W' p' I' m' h_arg_2179 Z')
    (motive_2 := fun W' p' N' μ' h_arg_2179 Z' _ => ideal_sheaf_locus_condition V W' p' N' μ' h_arg_2179 Z')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W' p' I' m' h_arg_2179 Z' hmem
    exact locus_condition_of_support_subset I' m' hmem
  · intro W' p' I' m' h_arg_2179 Z' hm
    exact locus_condition_of_two_le I' m' hm
  · intro W' p' I' m' h_arg_2179 Z' M' N' μ' hI' hM' h_loc_11663 hZ' h_arg_14601 h_loc_15080
    exact marked_transform_congr hV M' N' μ' hI' hM' h_loc_11663 hZ' h_loc_15080
  · intro W' p' I' m' h_arg_2179 Z' U' hU' h_arg_14601 h_loc_15080
    exact locus_condition_of_local hV U' hU' h_loc_15080
  · intro W' p' N' μ' h_arg_2179 Z' hmem
    exact locus_condition_of_support_subset N' μ' hmem
  · intro W' p' N' μ' h_arg_2179 Z' h_loc_24055
    exact locus_condition_of_two_le N' μ' h_loc_24055
  · intro W' p' N' μ' h_arg_2179 Z' U' hU' h_arg_14601 h_loc_15080
    exact locus_condition_of_local hV U' hU' h_loc_15080
  · intro W' p' N' μ' h_arg_2179 Z' U' hU' H' h_le_7456 h_mem_2291 h_mem_1627 J' h_arg_13073 h_arg_4634 h_arg_14312 h_arg_14071 h_loc_15080
    exact marked_transform_of_open_cover hV U' hU' H' h_le_7456 h_mem_2291 h_mem_1627 J' h_arg_13073 h_arg_4634 h_arg_14312 h_loc_15080

theorem ideal_condition_of_marked_reduction_1 {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (h : MarkedIdealReduction W p N μ Mem Z) : marked_transform_condition V W p N μ Mem Z := by
  show ideal_sheaf_locus_condition V W p N μ Mem Z
  refine MarkedIdealReduction.rec
    (motive_1 := fun W' p' I' m' h_arg_2179 Z' _ => ideal_sheaf_locus_condition V W' p' I' m' h_arg_2179 Z')
    (motive_2 := fun W' p' N' μ' h_arg_2179 Z' _ => ideal_sheaf_locus_condition V W' p' N' μ' h_arg_2179 Z')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W' p' I' m' h_arg_2179 Z' hmem
    exact locus_condition_of_support_subset I' m' hmem
  · intro W' p' I' m' h_arg_2179 Z' hm
    exact locus_condition_of_two_le I' m' hm
  · intro W' p' I' m' h_arg_2179 Z' M' N' μ' hI' hM' h_loc_11663 hZ' h_arg_14601 h_loc_15080
    exact marked_transform_congr hV M' N' μ' hI' hM' h_loc_11663 hZ' h_loc_15080
  · intro W' p' I' m' h_arg_2179 Z' U' hU' h_arg_14601 h_loc_15080
    exact locus_condition_of_local hV U' hU' h_loc_15080
  · intro W' p' N' μ' h_arg_2179 Z' hmem
    exact locus_condition_of_support_subset N' μ' hmem
  · intro W' p' N' μ' h_arg_2179 Z' h_loc_24055
    exact locus_condition_of_two_le N' μ' h_loc_24055
  · intro W' p' N' μ' h_arg_2179 Z' U' hU' h_arg_14601 h_loc_15080
    exact locus_condition_of_local hV U' hU' h_loc_15080
  · intro W' p' N' μ' h_arg_2179 Z' U' hU' H' h_le_7456 h_mem_2291 h_mem_1627 J' h_arg_13073 h_arg_4634 h_arg_14312 h_arg_14071 h_loc_15080
    exact marked_transform_of_open_cover hV U' hU' H' h_le_7456 h_mem_2291 h_mem_1627 J' h_arg_13073 h_arg_4634 h_arg_14312 h_loc_15080

end SchemeGeometry_7.dual_number_valuation_condition
