import Mathlib
import R.SchemeOverField_M99152

universe u v

open TopologicalSpace AlgebraicGeometry

namespace SchemeGeometry_7

open Order in
private theorem krull_dim_eq_sup_chain_length {Z : Type*} [TopologicalSpace Z] :
    topologicalKrullDim Z =
      ⨆ p : LTSeries (IrreducibleCloseds Z), (p.length : WithBot ℕ∞) := rfl

private def irreducible_closed_image {X : Type u} [TopologicalSpace X] {Y : Set X} (hY : IsClosed Y)
    (a : IrreducibleCloseds ↥Y) : IrreducibleCloseds X :=
  ⟨Subtype.val '' a.1, a.2.image _ continuous_subtype_val.continuousOn,
    hY.isClosedMap_subtype_val _ a.3⟩

private theorem coe_irreducible_closed_image {X : Type u} [TopologicalSpace X] {Y : Set X} (hY : IsClosed Y)
    (a : IrreducibleCloseds ↥Y) :
    ((irreducible_closed_image hY a : IrreducibleCloseds X) : Set X) = Subtype.val '' (a : Set ↥Y) := rfl

private theorem irreducible_closed_image_subset {X : Type u} [TopologicalSpace X] {Y : Set X} (hY : IsClosed Y)
    (a : IrreducibleCloseds ↥Y) :
    ((irreducible_closed_image hY a : IrreducibleCloseds X) : Set X) ⊆ Y := by
  rw [coe_irreducible_closed_image]
  rintro x ⟨y, -, rfl⟩
  exact y.2

private theorem strict_mono_irreducible_closed_inclusion {X : Type u} [TopologicalSpace X] {Y : Set X}
    (hY : IsClosed Y) : StrictMono (irreducible_closed_image hY) := by
  intro a b hab
  refine lt_of_le_of_ne ?_ ?_
  · rw [← SetLike.coe_subset_coe, coe_irreducible_closed_image, coe_irreducible_closed_image]
    exact Set.image_mono (SetLike.coe_subset_coe.mpr hab.le)
  · intro h
    have h1 : Subtype.val '' (a : Set ↥Y) = Subtype.val '' (b : Set ↥Y) := by
      rw [← coe_irreducible_closed_image hY a, ← coe_irreducible_closed_image hY b, h]
    exact hab.ne (SetLike.coe_injective (Set.image_injective.mpr Subtype.val_injective h1))

private theorem exists_irreducible_component_containing {X : Type u} [TopologicalSpace X] {s : Set X}
    (hs : IsIrreducible s) :
    ∃ C : Set X, C ∈ irreducibleComponents X ∧ IsIrreducible C ∧ IsClosed C ∧ s ⊆ C := by
  obtain ⟨t, ht, hst, hmax⟩ := exists_preirreducible s hs.2
  have h_irred_22 : IsIrreducible t := ⟨hs.1.mono hst, ht⟩
  have htc : closure t = t := hmax (closure t) ht.closure subset_closure
  exact ⟨t, ⟨h_irred_22, fun u hu htu => le_of_eq (hmax u hu.2 htu)⟩, h_irred_22,
    closure_eq_iff_isClosed.mp htc, hst⟩

private theorem irreducible_closeds_nonempty {Z : Type u} [TopologicalSpace Z] (z : Z) :
    Nonempty (IrreducibleCloseds Z) :=
  ⟨⟨closure {z}, ⟨⟨z, subset_closure rfl⟩, isPreirreducible_singleton.closure⟩,
    isClosed_closure⟩⟩

open Order in
theorem krull_dim_closed_lt
    {X : Type u} [TopologicalSpace X] (Y : Set X) (hY : IsClosed Y) (eva_108 : Y.Nonempty)
    (hcomp : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ Y)
    (hfin : topologicalKrullDim X < ⊤) :
    topologicalKrullDim ↥Y < topologicalKrullDim X := by
  have key : ∀ p : LTSeries (IrreducibleCloseds ↥Y),
      (((p.length + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim X := by
    intro p
    obtain ⟨q, h_arg_7015, h_arg_6110⟩ :
        ∃ q : LTSeries (IrreducibleCloseds X),
          q.length = p.length ∧ q.last = irreducible_closed_image hY p.last :=
      ⟨p.map (irreducible_closed_image hY) (strict_mono_irreducible_closed_inclusion hY), rfl, rfl⟩
    obtain ⟨C, h_mem_1238, h_loc_18062, h_subset_110, hsub⟩ := exists_irreducible_component_containing q.last.2
    have h_loc_2927 : ((q.last : IrreducibleCloseds X) : Set X)
        ⊆ ((⟨C, h_loc_18062, h_subset_110⟩ : IrreducibleCloseds X) : Set X) := hsub
    have hlt : q.last < (⟨C, h_loc_18062, h_subset_110⟩ : IrreducibleCloseds X) := by
      refine lt_of_le_of_ne (SetLike.coe_subset_coe.mp h_loc_2927) ?_
      intro h
      refine hcomp C h_mem_1238 ?_
      have hc : ((⟨C, h_loc_18062, h_subset_110⟩ : IrreducibleCloseds X) : Set X) ⊆ Y := by
        rw [← h, h_arg_6110]
        exact irreducible_closed_image_subset hY p.last
      exact hc
    have hs1 : (q.snoc (⟨C, h_loc_18062, h_subset_110⟩ : IrreducibleCloseds X) hlt).length = q.length + 1 := rfl
    have det_eq_weight_two_minor : (q.snoc (⟨C, h_loc_18062, h_subset_110⟩ : IrreducibleCloseds X) hlt).length = p.length + 1 := by
      omega
    have h1 : ((q.snoc (⟨C, h_loc_18062, h_subset_110⟩ : IrreducibleCloseds X) hlt).length : WithBot ℕ∞)
        ≤ ⨆ r : LTSeries (IrreducibleCloseds X), (r.length : WithBot ℕ∞) :=
      le_iSup (fun r : LTSeries (IrreducibleCloseds X) => (r.length : WithBot ℕ∞)) _
    rw [det_eq_weight_two_minor] at h1
    rw [krull_dim_eq_sup_chain_length, WithBot.coe_natCast]
    exact h1
  obtain ⟨frame_residual, hy0⟩ := eva_108
  obtain ⟨a0⟩ := irreducible_closeds_nonempty (⟨frame_residual, hy0⟩ : ↥Y)
  have hp0 : (((1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim X :=
    key ⟨0, fun _ => a0, fun i => i.elim0⟩
  have hbot : topologicalKrullDim X ≠ ⊥ := by
    intro hb
    rw [hb] at hp0
    exact WithBot.coe_ne_bot (le_bot_iff.mp hp0)
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hbot
  have h_ne_35 : e ≠ ⊤ := by
    rintro rfl
    rw [← he] at hfin
    exact lt_irrefl _ hfin
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp h_ne_35
  have hD : topologicalKrullDim X = (((N : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [← he, ← hN]
  rw [hD] at hp0
  have hN1 : 1 ≤ N := by
    have h2 := WithBot.coe_le_coe.mp hp0
    exact_mod_cast h2
  have hbound : (⨆ p : LTSeries (IrreducibleCloseds ↥Y), (p.length : WithBot ℕ∞))
      ≤ ((((N - 1 : ℕ)) : ℕ∞) : WithBot ℕ∞) := by
    refine iSup_le fun p => ?_
    show ((p.length : ℕ) : WithBot ℕ∞) ≤ ((((N - 1 : ℕ)) : ℕ∞) : WithBot ℕ∞)
    have hk := key p
    rw [hD] at hk
    have h3 : p.length + 1 ≤ N := by
      have h2 := WithBot.coe_le_coe.mp hk
      exact_mod_cast h2
    have h4 : p.length ≤ N - 1 := by omega
    rw [← WithBot.coe_natCast]
    exact WithBot.coe_le_coe.mpr (by exact_mod_cast h4)
  have h5 : N - 1 < N := by omega
  have abv_100 : (((N - 1 : ℕ)) : ℕ∞) < ((N : ℕ) : ℕ∞) := by exact_mod_cast h5
  rw [krull_dim_eq_sup_chain_length (Z := ↥Y), hD]
  exact lt_of_le_of_lt hbound (WithBot.coe_lt_coe.mpr abv_100)

private def map_irreducible_closed {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (a : IrreducibleCloseds X) : IrreducibleCloseds Y :=
  ⟨e '' a.1, a.2.image e e.continuous.continuousOn, e.isClosedMap _ a.3⟩

private theorem coe_irreducible_closed_image_1 {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (a : IrreducibleCloseds X) :
    ((map_irreducible_closed e a : IrreducibleCloseds Y) : Set Y) = e '' (a : Set X) := rfl

private theorem strict_mono_irreducible_closed_homeomorph {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : StrictMono (map_irreducible_closed e) := by
  intro a b hab
  refine lt_of_le_of_ne ?_ ?_
  · rw [← SetLike.coe_subset_coe, coe_irreducible_closed_image_1, coe_irreducible_closed_image_1]
    exact Set.image_mono (SetLike.coe_subset_coe.mpr hab.le)
  · intro h
    have h1 : e '' (a : Set X) = e '' (b : Set X) := by
      rw [← coe_irreducible_closed_image_1 e a, ← coe_irreducible_closed_image_1 e b, h]
    exact hab.ne (SetLike.coe_injective (Set.image_injective.mpr e.injective h1))

open Order in
private theorem krull_dim_le_of_homeomorph {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : topologicalKrullDim X ≤ topologicalKrullDim Y := by
  rw [krull_dim_eq_sup_chain_length (Z := X), krull_dim_eq_sup_chain_length (Z := Y)]
  refine iSup_le fun p => ?_
  have h := le_iSup (fun r : LTSeries (IrreducibleCloseds Y) => (r.length : WithBot ℕ∞))
    (p.map (map_irreducible_closed e) (strict_mono_irreducible_closed_homeomorph e))
  exact h

theorem krull_dim_eq_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    topologicalKrullDim X = topologicalKrullDim Y :=
  le_antisymm (krull_dim_le_of_homeomorph e) (krull_dim_le_of_homeomorph e.symm)

private theorem dimension_rank_lt_of_lt {a b : WithBot ℕ∞} (h : a < b) (hb : b < ⊤) :
    encode_extended_order a < encode_extended_order b := by
  induction b using WithBot.recBotCoe with
  | bot => exact absurd h not_lt_bot
  | coe n =>
    have hn : n ≠ ⊤ := by
      rintro rfl
      exact lt_irrefl _ hb
    induction a using WithBot.recBotCoe with
    | bot =>
      rw [dimension_index_bot, succ_bound_coe]
      omega
    | coe m =>
      have hmn : m < n := WithBot.coe_lt_coe.mp h
      have hm : m ≠ ⊤ := ne_top_of_lt hmn
      obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.mp hm
      obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp hn
      subst hM
      subst hN
      rw [succ_bound_coe, succ_bound_coe]
      have hMN : M < N := by exact_mod_cast hmn
      have e1 : ((M : ℕ∞)).toNat = M := by simp
      have e2 : ((N : ℕ∞)).toNat = N := by simp
      omega

theorem scheme_complexity_lt_of_dim_lt (Z X : Scheme.{u})
    (h : topologicalKrullDim ↥Z < topologicalKrullDim ↥X)
    (hfin : topologicalKrullDim ↥X < ⊤) :
    scheme_complexity Z < scheme_complexity X := dimension_rank_lt_of_lt h hfin

theorem krull_dim_lt_of_no_component (X Z : Scheme.{u}) (Y : Set ↥X)
    (hY : IsClosed Y) (eva_108 : Y.Nonempty)
    (hcomp : ∀ C ∈ irreducibleComponents ↥X, ¬ C ⊆ Y)
    (hfin : topologicalKrullDim ↥X < ⊤)
    (e : ↥Z ≃ₜ ↥Y) :
    scheme_complexity Z < scheme_complexity X := by
  have h := krull_dim_closed_lt Y hY eva_108 hcomp
    hfin
  refine scheme_complexity_lt_of_dim_lt Z X ?_ hfin
  rw [krull_dim_eq_of_homeomorph e]
  exact h

end SchemeGeometry_7
