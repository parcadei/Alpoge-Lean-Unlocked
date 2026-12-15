import Mathlib
import R.SchemeResolutionProperty_M25534
import R.LaurentCoefficientBound_M09965
import R.RestrictCoordinateIdeal_M86799
import R.ExistsGeometricBoundOfGenerators_M86160
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.IsSupportComponent_M42499
import R.NotMemSupportOfRestrictTop_M90830
import R.MemOrderAtLeastLocus_M29553
import R.ExistsAffineOpenMem_M62299
import R.MemSupportComapOfMemSupport_M17658
import R.MonomialIdealFactorization_M04777
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem cancel_pow_mem_principal {R : Type*} [CommRing R] (g h : R)
    (hcan : ∀ (n : ℕ) (z : R), h * z ∈ Ideal.span ({g ^ n} : Set R) →
      z ∈ Ideal.span ({g ^ n} : Set R)) (n m : ℕ) :
    ∀ z : R, h ^ m * z ∈ Ideal.span ({g ^ n} : Set R) → z ∈ Ideal.span ({g ^ n} : Set R) := by
  induction m with
  | zero =>
      intro z hz
      simpa using hz
  | succ m ih =>
      intro z hz
      refine ih z (hcan n (h ^ m * z) ?_)
      have hmul : h * (h ^ m * z) = h ^ (m + 1) * z := by ring
      rw [hmul]
      exact hz

private theorem cancel_coordinate_mod_span_pow {R : Type*} [CommRing R] {ι : Type*}
    (f : ι → R) (a : ι → ℕ) :
    ∀ (L : List ι), L.Nodup →
      (∀ i ∈ L, ∀ j ∈ L, i ≠ j → ∀ (n : ℕ) (z : R),
        f j * z ∈ Ideal.span ({f i ^ n} : Set R) → z ∈ Ideal.span ({f i ^ n} : Set R)) →
      ∀ x : R, (∀ i ∈ L, x ∈ Ideal.span ({f i ^ a i} : Set R)) →
        x ∈ Ideal.span ({(L.map (fun i => f i ^ a i)).prod} : Set R) := by
  intro L
  induction L with
  | nil =>
      intro _ _ x _
      rw [List.map_nil, List.prod_nil]
      exact Ideal.mem_span_singleton.mpr (one_dvd x)
  | cons i L ih =>
      intro hL h_loc_16477 x hx
      have h_loc_20896 : i ∉ L := (List.nodup_cons.mp hL).1
      have hL' : L.Nodup := (List.nodup_cons.mp hL).2
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (hx i (List.mem_cons.mpr (Or.inl rfl)))
      have hy' : ∀ j ∈ L, y ∈ Ideal.span ({f j ^ a j} : Set R) := by
        intro j hj
        have hji : j ≠ i := by
          rintro rfl
          exact h_loc_20896 hj
        have hxj : x ∈ Ideal.span ({f j ^ a j} : Set R) :=
          hx j (List.mem_cons.mpr (Or.inr hj))
        rw [hy] at hxj
        exact cancel_pow_mem_principal (f j) (f i)
          (h_loc_16477 j (List.mem_cons.mpr (Or.inr hj)) i (List.mem_cons.mpr (Or.inl rfl)) hji)
          (a j) (a i) y hxj
      have h_loc_2750 := ih hL'
        (fun p hp q hq hpq => h_loc_16477 p (List.mem_cons.mpr (Or.inr hp)) q
          (List.mem_cons.mpr (Or.inr hq)) hpq) y hy'
      have hdvd : (L.map (fun i => f i ^ a i)).prod ∣ y := Ideal.mem_span_singleton.mp h_loc_2750
      have h_loc_24136 : f i ^ a i * (L.map (fun i => f i ^ a i)).prod ∣ x := by
        rw [hy]
        exact mul_dvd_mul_left _ hdvd
      simp only [List.map_cons, List.prod_cons]
      exact Ideal.mem_span_singleton.mpr h_loc_24136

theorem cancel_coordinate_mod_power {R : Type*} [CommRing R] {ι : Type*} (f : ι → R)
    (a : ι → ℕ) (L : List ι) (hL : L.Nodup)
    (h_loc_16477 : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → ∀ (n : ℕ) (z : R),
      f j * z ∈ Ideal.span ({f i ^ n} : Set R) → z ∈ Ideal.span ({f i ^ n} : Set R))
    (x : R) (hx : ∀ i ∈ L, x ∈ Ideal.span ({f i ^ a i} : Set R)) :
    x ∈ Ideal.span ({(L.map (fun i => f i ^ a i)).prod} : Set R) :=
  cancel_coordinate_mod_span_pow f a L hL h_loc_16477 x hx

variable {X : Scheme.{u}}

theorem ideal_stalk_one (x : X) : ideal_sheaf_stalk (1 : X.IdealSheafData) x = ⊤ := by
  have h := ideal_sheaf_stalk_mul (1 : X.IdealSheafData) (⊤ : X.IdealSheafData) x
  rw [one_mul, ideal_sheaf_stalk_top] at h
  refine le_antisymm le_top ?_
  rw [h]
  exact Ideal.mul_le.mpr (fun r hr s _ => Ideal.mul_mem_right s _ hr)

theorem stalk_list_prod (L : List X.IdealSheafData) (x : X) :
    ideal_sheaf_stalk L.prod x = (L.map (fun I => ideal_sheaf_stalk I x)).prod := by
  induction L with
  | nil =>
      rw [List.prod_nil, List.map_nil, List.prod_nil, ideal_stalk_one x, Ideal.one_eq_top]
  | cons J L ih =>
      rw [List.prod_cons, ideal_sheaf_stalk_mul, ih, List.map_cons, List.prod_cons]

variable {k : Type u} [Field k]

@[reducible]
def relative_divisor_condition (p : X ⟶ Spec (CommRingCat.of k)) (D : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n),
    restrict_ideal_sheaf D U = ⊤ ∨ ∃ j : Fin n, restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {j}

theorem ideal_property_of_mem_boundary (p : X ⟶ Spec (CommRingCat.of k))
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E) (D : X.IdealSheafData) (hD : D ∈ E) :
    relative_divisor_condition p D := by
  obtain ⟨i, hi, reduce_prime_power⟩ := List.getElem_of_mem hD
  obtain ⟨-, hpos⟩ := (boundary_condition_iff p E).mp hE
  intro x
  obtain ⟨U, hxU, m, c, a, -, hnone, hsome⟩ := local_ideal_sheaf_condition.exists_siegel_combination_matrix (hpos x)
  refine ⟨U, hxU, m, c, ?_⟩
  cases hai : a i with
  | none =>
      left
      have h := hnone i hi hai
      rwa [reduce_prime_power] at h
  | some t =>
      right
      refine ⟨t, ?_⟩
      have h := hsome i hi t hai
      rwa [reduce_prime_power] at h

def order_along (I : X.IdealSheafData) {C : Set X} (hC : IsIrreducible C) : ℕ :=
  (ideal_order_at I hC.genericPoint).toNat

theorem order_along_eq_generic_order_1 (I : X.IdealSheafData) {C : Set X} (hC : IsIrreducible C) :
    order_along I hC = (ideal_order_at I hC.genericPoint).toNat := rfl

theorem order_along_eq_generic_order [IsLocallyNoetherian X] {D I : X.IdealSheafData} {C : Set X}
    (hC : IsSupportComponent D C) (hI : is_admissible_center I) :
    (order_along I hC.isIrreducible : ℕ∞) = ideal_order_at I hC.isIrreducible.genericPoint := by
  have h : ideal_order_at I hC.isIrreducible.genericPoint ≠ ⊤ :=
    hC.generic_order_ne_top I hI
  rw [order_along_eq_generic_order_1, ENat.natCast_toNat h]

def modify_ideal_on (I D : X.IdealSheafData) (C : Set X) : X.IdealSheafData :=
  letI : Decidable (IsSupportComponent D C) := Classical.propDecidable _
  if h : IsSupportComponent D C then
    Scheme.IdealSheafData.vanishingIdeal (⟨C, h.is_closed_of_scheme_subset⟩ : TopologicalSpace.Closeds ↥X) ^
      order_along I h.isIrreducible
  else ⊤

theorem modify_eq_top_of_not_component (I D : X.IdealSheafData) {C : Set X}
    (h : ¬ IsSupportComponent D C) : modify_ideal_on I D C = ⊤ :=
  @dif_neg (IsSupportComponent D C) (Classical.propDecidable (IsSupportComponent D C)) h
    X.IdealSheafData _ _

theorem modify_ideal_on_eq_pow (I D : X.IdealSheafData) {C : Set X}
    (h : IsSupportComponent D C) :
    modify_ideal_on I D C =
      Scheme.IdealSheafData.vanishingIdeal (⟨C, h.is_closed_of_scheme_subset⟩ : TopologicalSpace.Closeds ↥X) ^
        order_along I h.isIrreducible := by
  unfold modify_ideal_on
  exact dif_pos h

theorem modify_stalk_top_outside (I D : X.IdealSheafData) (C : Set X) {x : X}
    (hx : x ∉ C) : ideal_sheaf_stalk (modify_ideal_on I D C) x = ⊤ := by
  by_cases hC : IsSupportComponent D C
  · have htop : ideal_sheaf_stalk (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hC.is_closed_of_scheme_subset⟩ : TopologicalSpace.Closeds ↥X)) x = ⊤ := by
      by_contra h
      have hmem : x ∈ ((Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.is_closed_of_scheme_subset⟩ : TopologicalSpace.Closeds ↥X)).support : Set ↥X) :=
        (mem_support_iff_stalk_ne_top _ x).mpr h
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hmem
      exact hx hmem
    rw [modify_ideal_on_eq_pow I D hC, ideal_stalk_pow, htop, ← Ideal.one_eq_top,
      one_pow]
  · rw [modify_eq_top_of_not_component I D hC, ideal_sheaf_stalk_top]

theorem stalk_modify_ideal_on_component [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) {D : X.IdealSheafData}
    (hD : relative_divisor_condition p D) {C : Set X} (hC : IsSupportComponent D C) {x : X}
    (hx : x ∈ C) :
    ideal_sheaf_stalk (modify_ideal_on I D C) x =
      ideal_sheaf_stalk D x ^ order_along I hC.isIrreducible := by
  rw [modify_ideal_on_eq_pow I D hC, ideal_stalk_pow,
    hC.restrict_eq_top_or_coordinate p hD x hx]

def ideal_components [TopologicalSpace.NoetherianSpace ↥X] (D : X.IdealSheafData) :
    Finset (Set X) :=
  (finite_support_components D).toFinset

def ideal_sheaf_residual [TopologicalSpace.NoetherianSpace ↥X] (I D : X.IdealSheafData) :
    X.IdealSheafData :=
  (ideal_components D).inf (fun C => modify_ideal_on I D C)

theorem residual_eq_inf_components [TopologicalSpace.NoetherianSpace ↥X] (I D : X.IdealSheafData) :
    ideal_sheaf_residual I D = (ideal_components D).inf (fun C => modify_ideal_on I D C) := rfl

private theorem ideal_sheaf_mul_le_left_1 (a b : X.IdealSheafData) : a * b ≤ a := by
  rw [ideal_sheaf_le_iff_stalk_le]
  intro x
  rw [ideal_sheaf_stalk_mul]
  exact Ideal.mul_le.mpr fun r hr s _ => Ideal.mul_mem_right s _ hr

private theorem ideal_mul_le_right_1 (a b : X.IdealSheafData) : a * b ≤ b := by
  rw [ideal_sheaf_le_iff_stalk_le]
  intro x
  rw [ideal_sheaf_stalk_mul]
  exact Ideal.mul_le.mpr fun r _ s hs => Ideal.mul_mem_left _ r hs

private theorem stalk_inf_eq_top (a b : X.IdealSheafData) (x : X)
    (ha : ideal_sheaf_stalk a x = ⊤) (hb : ideal_sheaf_stalk b x = ⊤) :
    ideal_sheaf_stalk (a ⊓ b) x = ⊤ := by
  refine le_antisymm le_top ?_
  have hmono := ideal_sheaf_stalk_mono
    (le_inf (ideal_sheaf_mul_le_left_1 a b) (ideal_mul_le_right_1 a b)) x
  rw [ideal_sheaf_stalk_mul, ha, hb] at hmono
  have htop : (⊤ : Ideal (X.presheaf.stalk x)) * ⊤ = ⊤ := by
    rw [← Ideal.one_eq_top, one_mul]
  rwa [htop] at hmono

private theorem stalk_finset_inf_eq_top {β : Type u} (f : β → X.IdealSheafData) (x : X)
    (s : Finset β) : (∀ b ∈ s, ideal_sheaf_stalk (f b) x = ⊤) → ideal_sheaf_stalk (s.inf f) x = ⊤ := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.inf_empty]
    exact ideal_sheaf_stalk_top x
  · intro a t ha ih hs
    rw [Finset.inf_insert]
    exact stalk_inf_eq_top _ _ x (hs a (Finset.mem_insert_self a t))
      (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))

theorem residual_stalk_eq_top_off_support [TopologicalSpace.NoetherianSpace ↥X]
    (I D : X.IdealSheafData) {x : X} (hx : x ∉ (D.support : Set X)) :
    ideal_sheaf_stalk (ideal_sheaf_residual I D) x = ⊤ := by
  rw [residual_eq_inf_components]
  refine stalk_finset_inf_eq_top (fun C => modify_ideal_on I D C) x
    (ideal_components D) ?_
  intro C hC
  have h_mem_1238 : IsSupportComponent D C :=
    (Set.Finite.mem_toFinset (finite_support_components D)).mp hC
  exact modify_stalk_top_outside I D C (fun hxC => hx (h_mem_1238.subset_support hxC))

private theorem prod_le_of_mem :
    ∀ (L : List X.IdealSheafData) (a : X.IdealSheafData), a ∈ L → L.prod ≤ a := by
  intro L
  induction L with
  | nil =>
      intro a ha
      simp at ha
  | cons b L ih =>
      intro a ha
      rw [List.prod_cons]
      rcases List.mem_cons.mp ha with h | h
      · rw [h]
        exact ideal_sheaf_mul_le_left_1 _ _
      · exact le_trans (ideal_mul_le_right_1 _ _) (ih a h)

private theorem prod_map_eq_one {α : Type*} {M : Type*} [CommMonoid M]
    (g : α → M) (L : List α) (h : ∀ b ∈ L, g b = 1) : (L.map g).prod = 1 :=
  List.prod_eq_one fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact h a ha

private theorem prod_map_eq_single {α : Type*} {M : Type*} [CommMonoid M]
    (g : α → M) : ∀ (L : List α) (a : α), L.Nodup → a ∈ L →
      (∀ b ∈ L, b ≠ a → g b = 1) → (L.map g).prod = g a := by
  intro L
  induction L with
  | nil =>
      intro a _ ha _
      simp at ha
  | cons b L ih =>
      intro a hnd ha bounded_field_representation_one
      rw [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp ha with h | h
      · have hL : (L.map g).prod = 1 := by
          refine prod_map_eq_one g L ?_
          intro c hc
          refine bounded_field_representation_one c (List.mem_cons.mpr (Or.inr hc)) ?_
          intro hca
          exact absurd (show b ∈ L by rw [← h, ← hca]; exact hc) (List.nodup_cons.mp hnd).1
        rw [hL, mul_one, h]
      · have hb : g b = 1 := by
          refine bounded_field_representation_one b (List.mem_cons.mpr (Or.inl rfl)) ?_
          intro hba
          exact absurd (show b ∈ L by rw [hba]; exact h) (List.nodup_cons.mp hnd).1
        rw [hb, one_mul]
        exact ih a (List.nodup_cons.mp hnd).2 h
          (fun c hc => bounded_field_representation_one c (List.mem_cons.mpr (Or.inr hc)))

theorem residual_stalk_on_component [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) {D : X.IdealSheafData}
    (hD : relative_divisor_condition p D) {C : Set X} (hC : IsSupportComponent D C) {x : X}
    (hx : x ∈ C) :
    ideal_sheaf_stalk (ideal_sheaf_residual I D) x = ideal_sheaf_stalk D x ^ order_along I hC.isIrreducible := by
  classical
  have h_loc_3839 : ∀ C' : Set X, C' ∈ ideal_components D ↔ IsSupportComponent D C' := by
    intro C'
    simp only [ideal_components, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hCS : C ∈ ideal_components D := (h_loc_3839 C).mpr hC
  have h_loc_22094 : ideal_sheaf_stalk (modify_ideal_on I D C) x
      = ideal_sheaf_stalk D x ^ order_along I hC.isIrreducible :=
    stalk_modify_ideal_on_component p I hD hC hx
  refine le_antisymm ?_ ?_
  · have h1 : ideal_sheaf_residual I D ≤ modify_ideal_on I D C := by
      rw [residual_eq_inf_components]
      exact Finset.inf_le hCS
    have h2 := ideal_sheaf_stalk_mono h1 x
    rwa [h_loc_22094] at h2
  · have hle : ((ideal_components D).toList.map (fun C' => modify_ideal_on I D C')).prod
        ≤ ideal_sheaf_residual I D := by
      rw [residual_eq_inf_components]
      refine Finset.le_inf ?_
      intro C' hC'
      exact prod_le_of_mem _ (modify_ideal_on I D C')
        (List.mem_map.mpr ⟨C', Finset.mem_toList.mpr hC', rfl⟩)
    have height_bound_prod : ideal_sheaf_stalk
        ((ideal_components D).toList.map (fun C' => modify_ideal_on I D C')).prod x
        = ideal_sheaf_stalk (modify_ideal_on I D C) x := by
      rw [stalk_list_prod, List.map_map]
      refine prod_map_eq_single (fun C' => ideal_sheaf_stalk (modify_ideal_on I D C') x)
        ((ideal_components D).toList) C (Finset.nodup_toList _)
        (Finset.mem_toList.mpr hCS) ?_
      intro C' hC' eva_108
      show ideal_sheaf_stalk (modify_ideal_on I D C') x = 1
      have h_mem_2525 : IsSupportComponent D C' := (h_loc_3839 C').mp (Finset.mem_toList.mp hC')
      have hdisj : Disjoint C C' := hC.ideal_sheaf_local_coordinate_form h_mem_2525 p hD (Ne.symm eva_108)
      have h_mem_794 : x ∉ C' := Set.disjoint_left.mp hdisj hx
      rw [modify_stalk_top_outside I D C' h_mem_794, Ideal.one_eq_top]
    have h3 := ideal_sheaf_stalk_mono hle x
    rw [height_bound_prod, h_loc_22094] at h3
    exact h3

def combine_ideal_sheaves [TopologicalSpace.NoetherianSpace ↥X] (E : List X.IdealSheafData)
    (I : X.IdealSheafData) : X.IdealSheafData :=
  (E.map (fun D => ideal_sheaf_residual I D)).prod

theorem combine_eq_prod_residuals [TopologicalSpace.NoetherianSpace ↥X] (E : List X.IdealSheafData)
    (I : X.IdealSheafData) :
    combine_ideal_sheaves E I = (E.map (fun D => ideal_sheaf_residual I D)).prod := rfl

theorem combined_ideal_stalk [TopologicalSpace.NoetherianSpace ↥X]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) (x : X) :
    ideal_sheaf_stalk (combine_ideal_sheaves E I) x =
      (E.map (fun D => ideal_sheaf_stalk (ideal_sheaf_residual I D) x)).prod := by
  have h : combine_ideal_sheaves E I = (E.map (fun D => ideal_sheaf_residual I D)).prod := rfl
  rw [h, stalk_list_prod, List.map_map]
  rfl

private theorem mul_ideal_sections (I J : X.IdealSheafData) (W : X.affineOpens) :
    (I * J).ideal W = I.ideal W * J.ideal W := rfl

private theorem top_ideal_affine_1 (W : X.affineOpens) :
    (⊤ : X.IdealSheafData).ideal W = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr (by simp)

private theorem one_ideal_apply (W : X.affineOpens) :
    (1 : X.IdealSheafData).ideal W = 1 := by
  rw [Ideal.one_eq_top]
  exact top_ideal_affine_1 W

private theorem pow_ideal_on_affine (J : X.IdealSheafData) (n : ℕ)
    (W : X.affineOpens) : (J ^ n).ideal W = J.ideal W ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one_ideal_apply W
  | succ n ih => rw [pow_succ, pow_succ, mul_ideal_sections, ih]

private theorem prod_ideal_on_affine (L : List X.IdealSheafData) (W : X.affineOpens) :
    L.prod.ideal W = (L.map (fun J => J.ideal W)).prod := by
  induction L with
  | nil => rw [List.prod_nil, List.map_nil, List.prod_nil]; exact one_ideal_apply W
  | cons J L ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons, mul_ideal_sections, ih]

private theorem vanishing_ideal_eq_top_of_disjoint (C : Set X) (h_subset_110 : IsClosed C) (W : X.affineOpens)
    (h : ∀ y : X, y ∈ (W : X.Opens) → y ∉ C) :
    (Scheme.IdealSheafData.vanishingIdeal
      (⟨C, h_subset_110⟩ : TopologicalSpace.Closeds ↥X)).ideal W = ⊤ := by
  refine (Ideal.eq_top_iff_one _).mpr ?_
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
  intro q hq
  have h_loc_1915 : (W.2.fromSpec).base q ∈ C := hq
  have h_mem_2540 : (W.2.fromSpec).base q ∈ ((W : X.Opens) : Set ↥X) := by
    rw [← AlgebraicGeometry.IsAffineOpen.range_fromSpec W.2]
    exact Set.mem_range_self q
  have hmem : (W.2.fromSpec).base q ∈ (W : X.Opens) := h_mem_2540
  exact absurd h_loc_1915 (h _ hmem)

private theorem modified_ideal_eq_top_off_set (I D : X.IdealSheafData) (C : Set X)
    (W : X.affineOpens) (h : ∀ y : X, y ∈ (W : X.Opens) → y ∉ C) :
    (modify_ideal_on I D C).ideal W = ⊤ := by
  by_cases hC : IsSupportComponent D C
  · rw [modify_ideal_on_eq_pow I D hC, pow_ideal_on_affine,
      vanishing_ideal_eq_top_of_disjoint C hC.is_closed_of_scheme_subset W h, ← Ideal.one_eq_top, one_pow]
  · rw [modify_eq_top_of_not_component I D hC]
    exact top_ideal_affine_1 W

private theorem exists_local_nonzero_divisor_generator [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I D : X.IdealSheafData)
    (hD : relative_divisor_condition p D) (x : X) :
    ∃ Ω : X.Opens, x ∈ Ω ∧ ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
      ∃ g ∈ nonZeroDivisors Γ(X, (W : X.Opens)),
        (ideal_sheaf_residual I D).ideal W = Ideal.span {g} := by
  classical
  have h_loc_3839 : ∀ C' : Set X, C' ∈ ideal_components D ↔ IsSupportComponent D C' := by
    intro C'
    simp only [ideal_components, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h_le_8217 : ∀ W : X.affineOpens,
      (((ideal_components D).toList.map (fun C => modify_ideal_on I D C)).prod).ideal W
        ≤ (ideal_sheaf_residual I D).ideal W := by
    intro W
    have hle : ((ideal_components D).toList.map (fun C => modify_ideal_on I D C)).prod
        ≤ ideal_sheaf_residual I D := by
      rw [residual_eq_inf_components]
      refine Finset.le_inf ?_
      intro C' hC'
      exact prod_le_of_mem _ (modify_ideal_on I D C')
        (List.mem_map.mpr ⟨C', Finset.mem_toList.mpr hC', rfl⟩)
    exact hle W
  by_cases hx : ∃ C ∈ ideal_components D, x ∈ C
  · obtain ⟨C₀, h_arg_4090, h_arg_9542⟩ := hx
    have hC₀ : IsSupportComponent D C₀ := (h_loc_3839 C₀).mp h_arg_4090
    obtain ⟨V, hV, hxV, n, c, j, h_loc_3782, h_arg_5936, -, h_loc_19329, -⟩ :=
      hC₀.exists_coordinate_divisor_chart p hD x h_arg_9542
    refine ⟨V, hxV, ?_⟩
    intro W hWV
    refine ⟨(c.exists_algebraically_closed_lift hWV).exists_geometric_bound_of_generators j ^ order_along I hC₀.isIrreducible,
      pow_mem (coordinate_mem_non_zero_divisors W.2 (c.exists_algebraically_closed_lift hWV) j) _, ?_⟩
    have hres : restrict_ideal_sheaf D (W : X.Opens) = (c.exists_algebraically_closed_lift hWV).coordinate_stratum_ideal_1 {j} :=
      restrict_coordinate_ideal hWV c D {j} h_loc_3782
    have h_loc_2549 : D.ideal W = Ideal.span {(c.exists_algebraically_closed_lift hWV).exists_geometric_bound_of_generators j} := by
      have h1 := EtaleCoordinateChart.ideal_eq_span_coordinates (c.exists_algebraically_closed_lift hWV) W.2 D {j} hres
      simpa using h1
    have h_loc_19027 : (modify_ideal_on I D C₀).ideal W
        = Ideal.span {(c.exists_algebraically_closed_lift hWV).exists_geometric_bound_of_generators j ^ order_along I hC₀.isIrreducible} := by
      rw [modify_ideal_on_eq_pow I D hC₀, pow_ideal_on_affine,
        h_loc_19329 W hWV, h_loc_2549, Ideal.span_singleton_pow]
    have h_exists_14 : ∀ C : Set X, C ∈ (ideal_components D).toList → C ≠ C₀ →
        (modify_ideal_on I D C).ideal W = ⊤ := by
      intro C h_mem_1238 eva_108
      have h_loc_24457 : IsSupportComponent D C := (h_loc_3839 C).mp (Finset.mem_toList.mp h_mem_1238)
      refine modified_ideal_eq_top_off_set I D C W ?_
      intro y hy h_loc_14410
      have hyV : y ∈ V := hWV hy
      have h_mem_1263 : y ∈ (D.support : Set X) := h_loc_24457.subset_support h_loc_14410
      have h_mem_1462 : y ∈ C₀ := h_arg_5936 y hyV h_mem_1263
      have hdisj : Disjoint C C₀ := h_loc_24457.ideal_sheaf_local_coordinate_form hC₀ p hD eva_108
      exact (Set.disjoint_left.mp hdisj h_loc_14410) h_mem_1462
    have h_loc_7703 : (((ideal_components D).toList.map
        (fun C => modify_ideal_on I D C)).prod).ideal W = (modify_ideal_on I D C₀).ideal W := by
      rw [prod_ideal_on_affine, List.map_map]
      refine prod_map_eq_single (fun C => (modify_ideal_on I D C).ideal W)
        ((ideal_components D).toList) C₀ (Finset.nodup_toList _)
        (Finset.mem_toList.mpr h_arg_4090) ?_
      intro C' hC' eva_108
      show (modify_ideal_on I D C').ideal W = 1
      rw [Ideal.one_eq_top]
      exact h_exists_14 C' hC' eva_108
    refine le_antisymm ?_ ?_
    · rw [← h_loc_19027]
      have hle : ideal_sheaf_residual I D ≤ modify_ideal_on I D C₀ := by
        rw [residual_eq_inf_components]
        exact Finset.inf_le h_arg_4090
      exact hle W
    · rw [← h_loc_19027, ← h_loc_7703]
      exact h_le_8217 W
  · push Not at hx
    have hclosed : IsClosed (⋃ C ∈ (ideal_components D : Set (Set X)), C) := by
      refine Set.Finite.isClosed_biUnion (ideal_components D).finite_toSet ?_
      intro C hC
      exact ((h_loc_3839 C).mp (Finset.mem_coe.mp hC)).is_closed_of_scheme_subset
    refine ⟨⟨(⋃ C ∈ (ideal_components D : Set (Set X)), C)ᶜ, hclosed.isOpen_compl⟩, ?_, ?_⟩
    · intro hmem
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨C, hC, hxC⟩ := hmem
      exact hx C (Finset.mem_coe.mp hC) hxC
    · intro W h_ne_zero_542
      refine ⟨1, one_mem _, ?_⟩
      rw [Ideal.span_singleton_one]
      have szp_100 : ∀ C ∈ (ideal_components D).toList,
          (modify_ideal_on I D C).ideal W = 1 := by
        intro C hC
        rw [Ideal.one_eq_top]
        refine modified_ideal_eq_top_off_set I D C W ?_
        intro y hy h_loc_14410
        have hyS : y ∈ (⋃ C' ∈ (ideal_components D : Set (Set X)), C') :=
          Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_toList.mp hC)) h_loc_14410
        exact absurd hyS (h_ne_zero_542 hy)
      have h_loc_9641 : (((ideal_components D).toList.map
          (fun C => modify_ideal_on I D C)).prod).ideal W = ⊤ := by
        rw [prod_ideal_on_affine, List.map_map, ← Ideal.one_eq_top]
        exact prod_map_eq_one (fun C => (modify_ideal_on I D C).ideal W)
          ((ideal_components D).toList) szp_100
      refine le_antisymm le_top ?_
      rw [← h_loc_9641]
      exact h_le_8217 W

private theorem exists_affine_neighborhood_of_divisor [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (x : X) :
    ∀ L : List X.IdealSheafData, (∀ D ∈ L, relative_divisor_condition p D) →
      ∃ Ω : X.Opens, x ∈ Ω ∧ ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
        ∃ g ∈ nonZeroDivisors Γ(X, (W : X.Opens)),
          ((L.map (fun D => ideal_sheaf_residual I D)).prod).ideal W = Ideal.span {g} := by
  intro L
  induction L with
  | nil =>
      intro _
      refine ⟨⊤, trivial, ?_⟩
      intro W _
      refine ⟨1, one_mem _, ?_⟩
      rw [List.map_nil, List.prod_nil, Ideal.span_singleton_one]
      exact top_ideal_affine_1 W
  | cons D L ih =>
      intro hmem
      obtain ⟨Ω₁, h_arg_12981, h₁⟩ := exists_local_nonzero_divisor_generator p I D
        (hmem D (List.mem_cons.mpr (Or.inl rfl))) x
      obtain ⟨Ω₂, h_arg_1274, h₂⟩ := ih (fun D' hD' => hmem D' (List.mem_cons.mpr (Or.inr hD')))
      refine ⟨Ω₁ ⊓ Ω₂, ⟨h_arg_12981, h_arg_1274⟩, ?_⟩
      intro W hW
      obtain ⟨g₁, hg₁, he₁⟩ := h₁ W (le_trans hW inf_le_left)
      obtain ⟨g₂, hg₂, he₂⟩ := h₂ W (le_trans hW inf_le_right)
      refine ⟨g₁ * g₂, mul_mem hg₁ hg₂, ?_⟩
      rw [List.map_cons, List.prod_cons, mul_ideal_sections, he₁, he₂,
        Ideal.span_singleton_mul_span_singleton]

theorem combine_ideal_sheaves_condition [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (I : X.IdealSheafData)
    (hE : ideal_sheaves_over_field p E) : ideal_sheaf_condition_3 (combine_ideal_sheaves E I) := by
  intro x
  obtain ⟨Ω, h_mem_1366, h_mem_2487⟩ := exists_affine_neighborhood_of_divisor p I x E
    (fun D hD => ideal_property_of_mem_boundary p E hE D hD)
  obtain ⟨U, hxU⟩ := Scheme.exists_affine_open_mem x
  have hU : IsAffineOpen (U : X.Opens) := U.2
  obtain ⟨f, h_le_7658, hxf⟩ := hU.exists_basicOpen_le (⟨x, h_mem_1366⟩ : ↥Ω) hxU
  obtain ⟨g, hg, h_loc_14390⟩ := h_mem_2487 (X.affineBasicOpen f) h_le_7658
  refine ⟨X.affineBasicOpen f, g, hxf, hg, ?_⟩
  rw [combine_eq_prod_residuals]
  exact h_loc_14390

private theorem succ_le_of_not_le_enat (n : ℕ) (b : ℕ∞) (h : ¬ b ≤ (n : ℕ∞)) :
    ((n + 1 : ℕ) : ℕ∞) ≤ b := by
  rw [Nat.cast_succ]
  exact ENat.natCast_add_one_le_iff.2 (not_le.mp h)

private theorem list_prod_eq_unique_factor {α : Type*} {M : Type*} [CommMonoid M] (g : α → M) :
    ∀ (L : List α) (i : ℕ) (hi : i < L.length),
      (∀ (j : ℕ) (hj : j < L.length), j ≠ i → g L[j] = 1) → (L.map g).prod = g L[i] := by
  intro L
  induction L with
  | nil =>
      intro i hi
      exact absurd hi (by simp only [List.length_nil]; omega)
  | cons b L ih =>
      intro i hi bounded_field_representation_one
      cases i with
      | zero =>
          have h1 : (L.map g).prod = 1 := by
            refine prod_map_eq_one g L ?_
            intro y hy
            obtain ⟨j, hj, h_loc_10244⟩ := List.getElem_of_mem hy
            have h2 := bounded_field_representation_one (j + 1) (by simp only [List.length_cons]; omega) (by omega)
            rw [← h_loc_10244]
            simpa using h2
          show (List.map g (b :: L)).prod = g b
          rw [List.map_cons, List.prod_cons, h1, mul_one]
      | succ i =>
          have hi' : i < L.length := by
            simp only [List.length_cons] at hi
            omega
          have hb : g b = 1 := by
            have h0 := bounded_field_representation_one 0 (by simp only [List.length_cons]; omega) (by omega)
            simpa using h0
          have h_mem_588 : (L.map g).prod = g L[i] := by
            refine ih i hi' ?_
            intro j hj hji
            have h2 := bounded_field_representation_one (j + 1) (by simp only [List.length_cons]; omega) (by omega)
            simpa using h2
          show (List.map g (b :: L)).prod = g L[i]
          rw [List.map_cons, List.prod_cons, hb, one_mul]
          exact h_mem_588

private theorem coordinate_strata_distinct (p : X ⟶ Spec (CommRingCat.of k))
    {V : X.Opens} (hV : IsAffineOpen V) {m : ℕ} (c : EtaleCoordinateChart p V m)
    {D D' : X.IdealSheafData} {t s : Fin m} (polynomial_criterion_of_level_bounds : t ≠ s)
    (h_loc_3782 : restrict_ideal_sheaf D V = c.coordinate_stratum_ideal_1 {t})
    (h_arg_5259 : restrict_ideal_sheaf D' V = c.coordinate_stratum_ideal_1 {s})
    {x : ↥X} (hx : x ∈ V)
    (hmax : ideal_sheaf_stalk D x = IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    (h_mem_1651 : x ∈ D'.support) : False := by
  classical
  have h_loc_25076 : ideal_sheaf_stalk D x =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators t)} : Set (X.presheaf.stalk x)) :=
    stalk_eq_span_germ p hV c t D h_loc_3782 x hx
  have h_loc_20644 : ideal_sheaf_stalk D' x =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators s)} : Set (X.presheaf.stalk x)) :=
    stalk_eq_span_germ p hV c s D' h_arg_5259 x hx
  have hle : ideal_sheaf_stalk D' x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (mem_support_iff_stalk_le_maximal_ideal D' x).mp h_mem_1651
  have hmem : (X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators s) ∈ ideal_sheaf_stalk D x := by
    rw [hmax]
    refine hle ?_
    rw [h_loc_20644]
    exact Ideal.mem_span_singleton_self _
  rw [h_loc_25076, Ideal.mem_span_singleton'] at hmem
  obtain ⟨g, hg⟩ := hmem
  let : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  have h_loc_7425 : IsLocalization (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := hV.isLocalization_stalk ⟨x, hx⟩
  have halg : (algebraMap Γ(X, V) (X.presheaf.stalk x)) = (X.presheaf.germ V x hx).hom := rfl
  obtain ⟨w, hw⟩ := IsLocalization.surj
    (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) g
  have hw' : g * (X.presheaf.germ V x hx).hom (w.2 : Γ(X, V))
      = (X.presheaf.germ V x hx).hom w.1 := by
    rw [← halg]
    exact hw
  have heq : (algebraMap Γ(X, V) (X.presheaf.stalk x)) ((w.2 : Γ(X, V)) * c.exists_geometric_bound_of_generators s)
      = (algebraMap Γ(X, V) (X.presheaf.stalk x)) (w.1 * c.exists_geometric_bound_of_generators t) := by
    rw [map_mul, map_mul, halg, ← hg, ← hw']
    ring
  obtain ⟨v, wed_100⟩ : ∃ v : (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl,
      (v : Γ(X, V)) * ((w.2 : Γ(X, V)) * c.exists_geometric_bound_of_generators s)
        = (v : Γ(X, V)) * (w.1 * c.exists_geometric_bound_of_generators t) :=
    (IsLocalization.eq_iff_exists (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
      (S := X.presheaf.stalk x)).mp heq
  have hlo_136 : ((v : Γ(X, V)) * (w.2 : Γ(X, V))) ∈ Ideal.span ({c.exists_geometric_bound_of_generators t} : Set Γ(X, V)) := by
    refine mem_coordinate_span hV c polynomial_criterion_of_level_bounds ((v : Γ(X, V)) * (w.2 : Γ(X, V))) ?_
    have hmul : c.exists_geometric_bound_of_generators s * ((v : Γ(X, V)) * (w.2 : Γ(X, V)))
        = ((v : Γ(X, V)) * w.1) * c.exists_geometric_bound_of_generators t := by linear_combination wed_100
    rw [hmul]
    exact Ideal.mem_span_singleton'.mpr ⟨(v : Γ(X, V)) * w.1, rfl⟩
  have hunit : IsUnit ((X.presheaf.germ V x hx).hom ((v : Γ(X, V)) * (w.2 : Γ(X, V)))) := by
    rw [← halg, map_mul]
    exact (IsLocalization.map_units (X.presheaf.stalk x) v).mul
      (IsLocalization.map_units (X.presheaf.stalk x) w.2)
  have hfin : (X.presheaf.germ V x hx).hom ((v : Γ(X, V)) * (w.2 : Γ(X, V)))
      ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    rw [← hmax, h_loc_25076]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hlo_136
    refine Ideal.mem_span_singleton'.mpr ⟨(X.presheaf.germ V x hx).hom z, ?_⟩
    rw [← map_mul, hz]
  exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hfin)) hunit

private theorem residual_stalk_on_component_1 [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (I : X.IdealSheafData)
    (hE : ideal_sheaves_over_field p E) {D : X.IdealSheafData} (hD : D ∈ E) {C : Set X}
    (hC : IsSupportComponent D C) :
    ideal_sheaf_stalk (combine_ideal_sheaves E I) hC.isIrreducible.genericPoint =
      ideal_sheaf_stalk D hC.isIrreducible.genericPoint ^ order_along I hC.isIrreducible := by
  classical
  obtain ⟨i0, mul_vec_mem_kernel, h_mem_106⟩ := List.getElem_of_mem hD
  have hloc : relative_divisor_condition p D := ideal_property_of_mem_boundary p E hE D hD
  obtain ⟨-, hpos⟩ := (boundary_condition_iff p E).mp hE
  obtain ⟨U, h_mem_656, m, c, a, hinj, hnone, hsome⟩ :=
    local_ideal_sheaf_condition.exists_siegel_combination_matrix (hpos hC.isIrreducible.genericPoint)
  have h_irred_46 : ideal_sheaf_stalk D hC.isIrreducible.genericPoint
      = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    irreducible_subset_coordinate_support p D hloc hC.isIrreducible hC.subset_support hC.maximal
  have h_loc_7175 : hC.isIrreducible.genericPoint ∈ D.support := hC.generic_point_mem_support
  obtain ⟨t, hat⟩ : ∃ t : Fin m, a i0 = some t := by
    cases hai : a i0 with
    | none =>
        refine absurd h_loc_7175 (not_mem_support_of_restrict_top D U ?_ _ h_mem_656)
        rw [← h_mem_106]
        exact hnone i0 mul_vec_mem_kernel hai
    | some t =>
        refine ⟨t, ?_⟩
        simp
  have h_loc_16229 : restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {t} := by
    rw [← h_mem_106]
    exact hsome i0 mul_vec_mem_kernel t hat
  have h_exists_14 : ∀ (j : ℕ) (hj : j < E.length), j ≠ i0 →
      hC.isIrreducible.genericPoint ∉ (E[j].support : Set ↥X) := by
    intro j hj h_arg_2272 hmem
    cases haj : a j with
    | none =>
        exact not_mem_support_of_restrict_top E[j] U (hnone j hj haj) _ h_mem_656 hmem
    | some s =>
        have polynomial_criterion_of_level_bounds : t ≠ s := by
          intro h
          exact h_arg_2272 (hinj j hj i0 mul_vec_mem_kernel t (by rw [haj, h]) hat)
        have h_loc_11548 : hC.isIrreducible.genericPoint ∈ E[j].support := hmem
        have h_ne_58 : hC.isIrreducible.genericPoint ∈ (⨆ W : X.affineOpens, (W : X.Opens)) := by
          rw [AlgebraicGeometry.iSup_affineOpens_eq_top X]
          trivial
        obtain ⟨W, h_mem_50⟩ := TopologicalSpace.Opens.mem_iSup.mp h_ne_58
        obtain ⟨f, hfU, h_mem_1452⟩ :=
          W.2.exists_basicOpen_le (⟨hC.isIrreducible.genericPoint, h_mem_656⟩ : ↥U) h_mem_50
        have h_mem_2044 : hC.isIrreducible.genericPoint ∈ X.basicOpen f := h_mem_1452
        have h_loc_11180 : IsAffineOpen (X.basicOpen f) := W.2.basicOpen f
        exact coordinate_strata_distinct p h_loc_11180 (c.exists_algebraically_closed_lift hfU) polynomial_criterion_of_level_bounds
          (restrict_coordinate_ideal hfU c D {t} h_loc_16229)
          (restrict_coordinate_ideal hfU c E[j] {s} (hsome j hj s haj))
          h_mem_2044 h_irred_46 h_loc_11548
  have height_bound_prod : (E.map (fun D' => ideal_sheaf_stalk (ideal_sheaf_residual I D') hC.isIrreducible.genericPoint)).prod
      = ideal_sheaf_stalk (ideal_sheaf_residual I E[i0]) hC.isIrreducible.genericPoint := by
    refine list_prod_eq_unique_factor
      (fun D' => ideal_sheaf_stalk (ideal_sheaf_residual I D') hC.isIrreducible.genericPoint) E i0 mul_vec_mem_kernel ?_
    intro j hj h_arg_2272
    show ideal_sheaf_stalk (ideal_sheaf_residual I E[j]) hC.isIrreducible.genericPoint = 1
    have h1 : ideal_sheaf_stalk (ideal_sheaf_residual I E[j]) hC.isIrreducible.genericPoint = ⊤ :=
      residual_stalk_eq_top_off_support I E[j] (h_exists_14 j hj h_arg_2272)
    rw [h1, Ideal.one_eq_top]
  rw [combined_ideal_stalk, height_bound_prod, h_mem_106,
    residual_stalk_on_component p I hloc hC hC.generic_point_mem_open_of_mem]

theorem boundary_member_admissible [TopologicalSpace.NoetherianSpace ↥X]
    [IsLocallyNoetherian X] (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) (hE : ideal_sheaves_over_field p E)
    (hI : is_admissible_center I) {D : X.IdealSheafData} (hD : D ∈ E) {C : Set X}
    (hC : IsSupportComponent D C) :
    ideal_order_at (combine_ideal_sheaves E I) hC.isIrreducible.genericPoint =
      (order_along I hC.isIrreducible : ℕ∞) := by
  classical
  have hloc : relative_divisor_condition p D := ideal_property_of_mem_boundary p E hE D hD
  have h_irred_46 : ideal_sheaf_stalk D hC.isIrreducible.genericPoint
      = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    irreducible_subset_coordinate_support p D hloc hC.isIrreducible hC.subset_support hC.maximal
  have h_loc_4605 : ideal_sheaf_stalk (combine_ideal_sheaves E I) hC.isIrreducible.genericPoint
      = ideal_sheaf_stalk D hC.isIrreducible.genericPoint ^ order_along I hC.isIrreducible :=
    residual_stalk_on_component_1 p E I hE hD hC
  have hmono : ideal_sheaf_stalk (combine_ideal_sheaves E I) hC.isIrreducible.genericPoint
      = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
        ^ order_along I hC.isIrreducible := by
    rw [h_loc_4605, h_irred_46]
  have h_le_5750 : ideal_order_at I hC.isIrreducible.genericPoint
      = ((order_along I hC.isIrreducible : ℕ) : ℕ∞) :=
    (order_along_eq_generic_order hC hI).symm
  have h3 : ideal_sheaf_stalk I hC.isIrreducible.genericPoint
      ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
        ^ order_along I hC.isIrreducible := by
    rw [← h_irred_46]
    exact irreducible_subset_coordinate_support_1 p D hloc hC.isIrreducible
      hC.subset_support hC.maximal I (order_along I hC.isIrreducible)
      (le_of_eq h_le_5750.symm) hC.isIrreducible.genericPoint hC.generic_point_mem_open_of_mem
  refine le_antisymm ?_ ((stalk_le_maximal_ideal_pow _ _ _).mpr (le_of_eq hmono))
  by_contra hcon
  have h2 : ((order_along I hC.isIrreducible + 1 : ℕ) : ℕ∞)
      ≤ ideal_order_at (combine_ideal_sheaves E I) hC.isIrreducible.genericPoint :=
    succ_le_of_not_le_enat (order_along I hC.isIrreducible) _ hcon
  rw [stalk_le_maximal_ideal_pow, hmono] at h2
  exact component_order_of_coordinate_stratum p D hloc hC.isIrreducible hC.subset_support
    hC.maximal I (order_along I hC.isIrreducible) h_le_5750
    (by rw [h_irred_46]; exact le_trans h3 h2)

def boundary_residual_ideal [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  ideal_sheaf_quotient I (combine_ideal_sheaves E I)

theorem residual_eq_ideal_quotient [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) :
    boundary_residual_ideal E I = ideal_sheaf_quotient I (combine_ideal_sheaves E I) := rfl

private theorem span_product_of_pairwise_cancellation {R : Type*} [CommRing R] {α : Type*}
    (F : α → Ideal R) :
    ∀ (L : List α) (g : ℕ → R),
      (∀ (i : ℕ) (h : i < L.length), F L[i] = Ideal.span ({g i} : Set R)) →
      (∀ (i : ℕ), i < L.length → ∀ (j : ℕ), j < L.length → i ≠ j →
        ∀ (n : ℕ) (w : R), g j * w ∈ Ideal.span ({g i ^ n} : Set R) →
          w ∈ Ideal.span ({g i ^ n} : Set R)) →
      ∀ z : R, (∀ (i : ℕ), i < L.length → z ∈ Ideal.span ({g i} : Set R)) →
        z ∈ (L.map F).prod := by
  intro L
  induction L with
  | nil =>
      intro g _ _ z _
      rw [List.map_nil, List.prod_nil, Ideal.one_eq_top]
      exact Submodule.mem_top
  | cons b L ih =>
      intro g hF hcan z hz
      have analytic_polynomial_condition_of_special_linear : F b = Ideal.span ({g 0} : Set R) := by
        have h := hF 0 (by simp only [List.length_cons]; omega)
        simpa using h
      have h_loc_8439 : z ∈ Ideal.span ({g 0} : Set R) :=
        hz 0 (by simp only [List.length_cons]; omega)
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp h_loc_8439
      have hzy : z = g 0 * y := by rw [← hy]; ring
      have h_loc_2750 : y ∈ (L.map F).prod := by
        refine ih (fun i => g (i + 1)) ?_ ?_ y ?_
        · intro i h
          have h2 := hF (i + 1) (by simp only [List.length_cons]; omega)
          simpa using h2
        · intro i hi j hj hij n w hw
          exact hcan (i + 1) (by simp only [List.length_cons]; omega) (j + 1)
            (by simp only [List.length_cons]; omega) (by omega) n w hw
        · intro i h
          have hzi : z ∈ Ideal.span ({g (i + 1)} : Set R) :=
            hz (i + 1) (by simp only [List.length_cons]; omega)
          have h_mem_85 : g 0 * y ∈ Ideal.span ({g (i + 1) ^ 1} : Set R) := by
            rw [pow_one, ← hzy]
            exact hzi
          have h3 := hcan (i + 1) (by simp only [List.length_cons]; omega) 0
            (by simp only [List.length_cons]; omega) (by omega) 1 y h_mem_85
          rwa [pow_one] at h3
      have hg0 : g 0 ∈ F b := by
        rw [analytic_polynomial_condition_of_special_linear]
        exact Ideal.mem_span_singleton_self _
      rw [List.map_cons, List.prod_cons, hzy]
      exact Ideal.mul_mem_mul hg0 h_loc_2750

private theorem descend_principal_ideal_membership {S : Type*} [CommRing S] {q : Submonoid S}
    {A : Type*} [CommRing A] [Algebra S A] [IsLocalization q A] (b d : S)
    (hcan : ∀ w : S, b * w ∈ Ideal.span ({d} : Set S) → w ∈ Ideal.span ({d} : Set S))
    (z : A) (hz : algebraMap S A b * z ∈ Ideal.span ({algebraMap S A d} : Set A)) :
    z ∈ Ideal.span ({algebraMap S A d} : Set A) := by
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨⟨z₀, w₁⟩, hz₁⟩ := IsLocalization.surj (M := q) (S := A) z
  obtain ⟨⟨u₀, w₂⟩, hu₁⟩ := IsLocalization.surj (M := q) (S := A) u
  have key : algebraMap S A (b * z₀ * (w₂ : S)) = algebraMap S A (d * u₀ * (w₁ : S)) := by
    simp only [map_mul]
    linear_combination (-(algebraMap S A b) * algebraMap S A (w₂ : S)) * hz₁ +
      (algebraMap S A d * algebraMap S A (w₁ : S)) * hu₁ +
      (-(algebraMap S A (w₁ : S)) * algebraMap S A (w₂ : S)) * hu
  obtain ⟨cc, hcc⟩ := (IsLocalization.eq_iff_exists (M := q) (S := A)).mp key
  have hmem : b * (z₀ * (w₂ : S) * (cc : S)) ∈ Ideal.span ({d} : Set S) :=
    Ideal.mem_span_singleton'.mpr ⟨u₀ * (w₁ : S) * (cc : S), by linear_combination -hcc⟩
  obtain ⟨v, wed_100⟩ := Ideal.mem_span_singleton'.mp (hcan _ hmem)
  have exists_square_parameter_configuration : z * algebraMap S A ((w₁ : S) * (w₂ : S) * (cc : S)) ∈
      Ideal.span ({algebraMap S A d} : Set A) := by
    refine Ideal.mem_span_singleton'.mpr ⟨algebraMap S A v, ?_⟩
    have abv_100 : algebraMap S A (z₀ * (w₂ : S) * (cc : S)) = algebraMap S A (v * d) := by rw [wed_100]
    simp only [map_mul] at abv_100 ⊢
    linear_combination -abv_100 - (algebraMap S A (w₂ : S) * algebraMap S A (cc : S)) * hz₁
  have hunit : IsUnit (algebraMap S A ((w₁ : S) * (w₂ : S) * (cc : S))) := by
    have h1 := IsLocalization.map_units (M := q) (S := A) w₁
    have h2 := IsLocalization.map_units (M := q) (S := A) w₂
    have h3 := IsLocalization.map_units (M := q) (S := A) cc
    rw [map_mul, map_mul]
    exact (h1.mul h2).mul h3
  obtain ⟨map_partial_sum, h_mem_399⟩ := hunit
  have h7 := (Ideal.span ({algebraMap S A d} : Set A)).mul_mem_right ((map_partial_sum⁻¹ : Aˣ) : A) exists_square_parameter_configuration
  rw [mul_assoc, ← h_mem_399, Units.mul_inv, mul_one] at h7
  exact h7

private theorem cancel_coordinate_germ_mod_power (p : X ⟶ Spec (CommRingCat.of k))
    {V : X.Opens} (hV : IsAffineOpen V) {m : ℕ} (c : EtaleCoordinateChart p V m) {x : X} (hx : x ∈ V)
    {i j : Fin m} (hij : i ≠ j) (N : ℕ) (z : X.presheaf.stalk x)
    (hz : (X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators j) * z ∈
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators i) ^ N} : Set (X.presheaf.stalk x))) :
    z ∈ Ideal.span ({(X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators i) ^ N} :
      Set (X.presheaf.stalk x)) := by
  let : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  have : IsLocalization (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x) :=
    hV.isLocalization_stalk ⟨x, hx⟩
  have is_unit_of_matrix_base_change : ∀ y : Γ(X, V), algebraMap Γ(X, V) (X.presheaf.stalk x) y =
      (X.presheaf.germ V x hx).hom y := fun _ => rfl
  have ten_101 : algebraMap Γ(X, V) (X.presheaf.stalk x) (c.exists_geometric_bound_of_generators i ^ N) =
      (X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators i) ^ N := by
    rw [map_pow, is_unit_of_matrix_base_change]
  have h_loc_3471 := descend_principal_ideal_membership
    (q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) (c.exists_geometric_bound_of_generators j) (c.exists_geometric_bound_of_generators i ^ N)
    (fun w hw => coordinate_pow_cancel hV c hij N w hw) z
    (by rw [ten_101, is_unit_of_matrix_base_change]; exact hz)
  rwa [ten_101] at h_loc_3471

theorem combine_mul_residual_eq [TopologicalSpace.NoetherianSpace ↥X]
    [IsLocallyNoetherian X] (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) (hE : ideal_sheaves_over_field p E) :
    combine_ideal_sheaves E I * boundary_residual_ideal E I = I := by
  have hM : ideal_sheaf_condition_3 (combine_ideal_sheaves E I) :=
    combine_ideal_sheaves_condition p E I hE
  have hIM : I ≤ combine_ideal_sheaves E I := by
    rw [ideal_sheaf_le_iff_stalk_le]
    intro x
    obtain ⟨-, h_arg_5717⟩ := (boundary_condition_iff p E).mp hE
    obtain ⟨U, hxU, m, c, directional_valuation_bounds, hinj, hnone, hsome⟩ := local_ideal_sheaf_condition.exists_siegel_combination_matrix (h_arg_5717 x)
    obtain ⟨V, h_loc_11180, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hxU
    have hlo_122 : ∀ i : ℕ, ∃ eval_product_coeff_relation : X.presheaf.stalk x, ∀ h : i < E.length,
        ideal_sheaf_stalk (ideal_sheaf_residual I (E[i]'h)) x = Ideal.span ({eval_product_coeff_relation} : Set (X.presheaf.stalk x)) ∧
        ideal_sheaf_stalk I x ≤ Ideal.span ({eval_product_coeff_relation} : Set (X.presheaf.stalk x)) ∧
        (eval_product_coeff_relation = 1 ∨ ∃ (t : Fin m) (map_polynomial_family_comp : ℕ), directional_valuation_bounds i = some t ∧
          eval_product_coeff_relation = (X.presheaf.germ V x hxV).hom ((c.exists_algebraically_closed_lift hVU).exists_geometric_bound_of_generators t) ^ map_polynomial_family_comp) := by
      intro i
      by_cases hi : i < E.length
      · by_cases hxs : x ∈ (((E[i]'hi)).support : Set ↥X)
        · have h_loc_7832 : relative_divisor_condition p (E[i]'hi) :=
            ideal_property_of_mem_boundary p E hE (E[i]'hi) (List.getElem_mem hi)
          obtain ⟨C, hC, hxC⟩ := exists_support_component (E[i]'hi) x hxs
          have h_loc_20420 : ∃ t : Fin m, directional_valuation_bounds i = some t := by
            by_contra hcon
            push Not at hcon
            have h_loc_18803 : directional_valuation_bounds i = none := by
              cases hca : directional_valuation_bounds i with
              | none => rfl
              | some t => exact absurd hca (hcon t)
            exact absurd hxs (not_mem_support_of_restrict_top (E[i]'hi) U
              (hnone i hi h_loc_18803) x hxU)
          obtain ⟨t, idempotent_1⟩ := h_loc_20420
          have h_loc_16229 : restrict_ideal_sheaf (E[i]'hi) U = c.coordinate_stratum_ideal_1 {t} := hsome i hi t idempotent_1
          have h_loc_3782 : restrict_ideal_sheaf (E[i]'hi) V = (c.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 {t} :=
            restrict_coordinate_ideal hVU c (E[i]'hi) {t} h_loc_16229
          have hst : ideal_sheaf_stalk (E[i]'hi) x =
              Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.exists_algebraically_closed_lift hVU).exists_geometric_bound_of_generators t)} :
                Set (X.presheaf.stalk x)) :=
            stalk_eq_span_germ p h_loc_11180 (c.exists_algebraically_closed_lift hVU) t (E[i]'hi) h_loc_3782 x hxV
          have hA : ideal_sheaf_stalk (ideal_sheaf_residual I (E[i]'hi)) x =
              Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.exists_algebraically_closed_lift hVU).exists_geometric_bound_of_generators t) ^
                order_along I hC.isIrreducible} : Set (X.presheaf.stalk x)) := by
            rw [residual_stalk_on_component p I h_loc_7832 hC hxC, hst, Ideal.span_singleton_pow]
          have hB : ideal_sheaf_stalk I x ≤
              Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.exists_algebraically_closed_lift hVU).exists_geometric_bound_of_generators t) ^
                order_along I hC.isIrreducible} : Set (X.presheaf.stalk x)) := by
            have hn : ((order_along I hC.isIrreducible : ℕ) : ℕ∞) ≤
                ideal_order_at I hC.isIrreducible.genericPoint := by
              rw [order_along_eq_generic_order_1]
              exact ENat.natCast_toNat_le_self _
            have hle := irreducible_subset_coordinate_support_1 p (E[i]'hi) h_loc_7832
              hC.isIrreducible hC.subset_support hC.maximal I
              (order_along I hC.isIrreducible) hn x hxC
            rwa [hst, Ideal.span_singleton_pow] at hle
          exact ⟨(X.presheaf.germ V x hxV).hom ((c.exists_algebraically_closed_lift hVU).exists_geometric_bound_of_generators t) ^
            order_along I hC.isIrreducible,
            fun _ => ⟨hA, hB, Or.inr ⟨t, order_along I hC.isIrreducible, idempotent_1, rfl⟩⟩⟩
        · have hA : ideal_sheaf_stalk (ideal_sheaf_residual I (E[i]'hi)) x =
              Ideal.span ({1} : Set (X.presheaf.stalk x)) := by
            rw [residual_stalk_eq_top_off_support I (E[i]'hi) hxs,
              Ideal.span_singleton_one]
          have hB : ideal_sheaf_stalk I x ≤ Ideal.span ({1} : Set (X.presheaf.stalk x)) := by
            rw [Ideal.span_singleton_one]
            exact le_top
          exact ⟨1, fun _ => ⟨hA, hB, Or.inl rfl⟩⟩
      · exact ⟨1, fun h => absurd h hi⟩
    choose eval_product_coeff_relation hee using hlo_122
    have hcan : ∀ (i : ℕ), i < E.length → ∀ (j : ℕ), j < E.length → i ≠ j →
        ∀ (n : ℕ) (w : X.presheaf.stalk x),
          eval_product_coeff_relation j * w ∈ Ideal.span ({eval_product_coeff_relation i ^ n} : Set (X.presheaf.stalk x)) →
            w ∈ Ideal.span ({eval_product_coeff_relation i ^ n} : Set (X.presheaf.stalk x)) := by
      intro i hi j hj hij n w hw
      rcases (hee i hi).2.2 with hi1 | ⟨inu_100, bi, hai, five_dimensional_bracket⟩
      · rw [hi1, one_pow, Ideal.span_singleton_one]
        exact Submodule.mem_top
      · rcases (hee j hj).2.2 with hj1 | ⟨affine_row_derivative, exists_uniform_bound_of_bounded_displacement, haj, h_loc_24662⟩
        · rw [hj1, one_mul] at hw
          exact hw
        · have htne : inu_100 ≠ affine_row_derivative := by
            intro h_loc_16547
            refine hij ?_
            have h_loc_6564 : directional_valuation_bounds j = some inu_100 := by rw [h_loc_16547]; exact haj
            exact hinj i hi j hj inu_100 hai h_loc_6564
          have h_loc_6107 : ∀ (N : ℕ) (adjoint_conjugate_bracket_coordinates : X.presheaf.stalk x),
              (X.presheaf.germ V x hxV).hom ((c.exists_algebraically_closed_lift hVU).exists_geometric_bound_of_generators affine_row_derivative) * adjoint_conjugate_bracket_coordinates ∈
                Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.exists_algebraically_closed_lift hVU).exists_geometric_bound_of_generators inu_100) ^ N} :
                  Set (X.presheaf.stalk x)) →
              adjoint_conjugate_bracket_coordinates ∈ Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.exists_algebraically_closed_lift hVU).exists_geometric_bound_of_generators inu_100) ^ N} :
                  Set (X.presheaf.stalk x)) :=
            fun N adjoint_conjugate_bracket_coordinates h_loc_20426 =>
              cancel_coordinate_germ_mod_power p h_loc_11180 (c.exists_algebraically_closed_lift hVU) hxV htne N adjoint_conjugate_bracket_coordinates h_loc_20426
          rw [five_dimensional_bracket, h_loc_24662] at hw
          rw [five_dimensional_bracket]
          rw [← pow_mul] at hw ⊢
          exact cancel_pow_mem_principal _ _ h_loc_6107 (bi * n) exists_uniform_bound_of_bounded_displacement w hw
    rw [combined_ideal_stalk]
    intro z hz
    refine span_product_of_pairwise_cancellation (fun D => ideal_sheaf_stalk (ideal_sheaf_residual I D) x) E eval_product_coeff_relation ?_
      hcan z ?_
    · intro i h
      exact (hee i h).1
    · intro i h
      exact (hee i h).2.1 hz
  rw [residual_eq_ideal_quotient]
  exact hM.mul_ideal_quotient_eq hIM

private theorem exists_affine_refinement_restriction (Ω : X.Opens)
    (V : Ω.toScheme.affineOpens) :
    ∃ (W : X.affineOpens) (e : (V : Ω.toScheme.Opens) ≤
        (TopologicalSpace.Opens.map Ω.ι.base).obj (W : X.Opens)),
      (W : X.Opens) ≤ Ω ∧ ∀ A : X.IdealSheafData,
        (A.comap Ω.ι).ideal V
          = Ideal.map (Ω.ι.appLE (W : X.Opens) (V : Ω.toScheme.Opens) e).hom (A.ideal W) := by
  have h_loc_18154 : IsAffineOpen (Ω.ι ''ᵁ (V : Ω.toScheme.Opens)) :=
    V.2.image_of_isOpenImmersion Ω.ι
  have he : (V : Ω.toScheme.Opens) ≤
      (TopologicalSpace.Opens.map Ω.ι.base).obj (Ω.ι ''ᵁ (V : Ω.toScheme.Opens)) := by
    intro y hy
    exact ⟨y, hy, rfl⟩
  have hle : (Ω.ι ''ᵁ (V : Ω.toScheme.Opens)) ≤ Ω := by
    rintro z ⟨y, -, rfl⟩
    exact y.2
  exact ⟨⟨_, h_loc_18154⟩, he, hle, fun A =>
    Scheme.IdealSheafData.comap_ideal_affine A Ω.ι ⟨_, h_loc_18154⟩ V he⟩

private theorem comap_open_eq_of_affine_eq (A B : X.IdealSheafData) (Ω : X.Opens)
    (h : ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω → A.ideal W = B.ideal W) :
    A.comap Ω.ι = B.comap Ω.ι := by
  refine le_antisymm ?_ ?_
  · intro V
    obtain ⟨W, e, hW, complex_function_pairing⟩ := exists_affine_refinement_restriction Ω V
    rw [complex_function_pairing A, complex_function_pairing B, h W hW]
  · intro V
    obtain ⟨W, e, hW, complex_function_pairing⟩ := exists_affine_refinement_restriction Ω V
    rw [complex_function_pairing A, complex_function_pairing B, h W hW]

private theorem comap_open_one (Ω : X.Opens) :
    (1 : X.IdealSheafData).comap Ω.ι = 1 := by
  rw [Scheme.IdealSheafData.one_eq_top]
  exact Scheme.IdealSheafData.comap_top _

private theorem comap_finset_product (Ω : X.Opens) :
    ∀ (n : ℕ) (J : Fin n → X.IdealSheafData),
      (∏ i, J i).comap Ω.ι = ∏ i, (J i).comap Ω.ι := by
  intro n
  induction n with
  | zero =>
      intro J
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact comap_open_one Ω
  | succ n ih =>
      intro J
      rw [Fin.prod_univ_succ, Scheme.IdealSheafData.ideal_sheaf_comap_mul, ih (fun i => J i.succ),
        Fin.prod_univ_succ]

private theorem residual_locally_eq_power [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I D : X.IdealSheafData)
    (hD : relative_divisor_condition p D) (x : X) :
    ∃ Ω : X.Opens, x ∈ Ω ∧ ∃ a : ℕ, ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
      (ideal_sheaf_residual I D).ideal W = (D ^ a).ideal W := by
  classical
  have h_loc_3839 : ∀ C' : Set X, C' ∈ ideal_components D ↔ IsSupportComponent D C' := by
    intro C'
    simp only [ideal_components, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h_le_8217 : ∀ W : X.affineOpens,
      (((ideal_components D).toList.map (fun C => modify_ideal_on I D C)).prod).ideal W
        ≤ (ideal_sheaf_residual I D).ideal W := by
    intro W
    have hle : ((ideal_components D).toList.map (fun C => modify_ideal_on I D C)).prod
        ≤ ideal_sheaf_residual I D := by
      rw [residual_eq_inf_components]
      refine Finset.le_inf ?_
      intro C' hC'
      exact prod_le_of_mem _ (modify_ideal_on I D C')
        (List.mem_map.mpr ⟨C', Finset.mem_toList.mpr hC', rfl⟩)
    exact hle W
  by_cases hx : ∃ C ∈ ideal_components D, x ∈ C
  · obtain ⟨C₀, h_arg_4090, h_arg_9542⟩ := hx
    have hC₀ : IsSupportComponent D C₀ := (h_loc_3839 C₀).mp h_arg_4090
    obtain ⟨V, hV, hxV, n, c, j, h_loc_3782, h_arg_5936, -, h_loc_19329, -⟩ :=
      hC₀.exists_coordinate_divisor_chart p hD x h_arg_9542
    refine ⟨V, hxV, order_along I hC₀.isIrreducible, ?_⟩
    intro W hWV
    have hres : restrict_ideal_sheaf D (W : X.Opens) = (c.exists_algebraically_closed_lift hWV).coordinate_stratum_ideal_1 {j} :=
      restrict_coordinate_ideal hWV c D {j} h_loc_3782
    have h_loc_2549 : D.ideal W = Ideal.span {(c.exists_algebraically_closed_lift hWV).exists_geometric_bound_of_generators j} := by
      have h1 := EtaleCoordinateChart.ideal_eq_span_coordinates (c.exists_algebraically_closed_lift hWV) W.2 D {j} hres
      simpa using h1
    have h_loc_19027 : (modify_ideal_on I D C₀).ideal W
        = Ideal.span {(c.exists_algebraically_closed_lift hWV).exists_geometric_bound_of_generators j ^ order_along I hC₀.isIrreducible} := by
      rw [modify_ideal_on_eq_pow I D hC₀, pow_ideal_on_affine,
        h_loc_19329 W hWV, h_loc_2549, Ideal.span_singleton_pow]
    have h_irred_13 : (D ^ order_along I hC₀.isIrreducible).ideal W
        = Ideal.span {(c.exists_algebraically_closed_lift hWV).exists_geometric_bound_of_generators j ^ order_along I hC₀.isIrreducible} := by
      rw [pow_ideal_on_affine, h_loc_2549, Ideal.span_singleton_pow]
    have h_exists_14 : ∀ C : Set X, C ∈ (ideal_components D).toList → C ≠ C₀ →
        (modify_ideal_on I D C).ideal W = ⊤ := by
      intro C h_mem_1238 eva_108
      have h_loc_24457 : IsSupportComponent D C := (h_loc_3839 C).mp (Finset.mem_toList.mp h_mem_1238)
      refine modified_ideal_eq_top_off_set I D C W ?_
      intro y hy h_loc_14410
      have hyV : y ∈ V := hWV hy
      have h_mem_1263 : y ∈ (D.support : Set X) := h_loc_24457.subset_support h_loc_14410
      have h_mem_1462 : y ∈ C₀ := h_arg_5936 y hyV h_mem_1263
      have hdisj : Disjoint C C₀ := h_loc_24457.ideal_sheaf_local_coordinate_form hC₀ p hD eva_108
      exact (Set.disjoint_left.mp hdisj h_loc_14410) h_mem_1462
    have h_loc_7703 : (((ideal_components D).toList.map
        (fun C => modify_ideal_on I D C)).prod).ideal W = (modify_ideal_on I D C₀).ideal W := by
      rw [prod_ideal_on_affine, List.map_map]
      refine prod_map_eq_single (fun C => (modify_ideal_on I D C).ideal W)
        ((ideal_components D).toList) C₀ (Finset.nodup_toList _)
        (Finset.mem_toList.mpr h_arg_4090) ?_
      intro C' hC' eva_108
      show (modify_ideal_on I D C').ideal W = 1
      rw [Ideal.one_eq_top]
      exact h_exists_14 C' hC' eva_108
    rw [h_irred_13, ← h_loc_19027]
    refine le_antisymm ?_ ?_
    · have hle : ideal_sheaf_residual I D ≤ modify_ideal_on I D C₀ := by
        rw [residual_eq_inf_components]
        exact Finset.inf_le h_arg_4090
      exact hle W
    · rw [← h_loc_7703]
      exact h_le_8217 W
  · push Not at hx
    have hclosed : IsClosed (⋃ C ∈ (ideal_components D : Set (Set X)), C) := by
      refine Set.Finite.isClosed_biUnion (ideal_components D).finite_toSet ?_
      intro C hC
      exact ((h_loc_3839 C).mp (Finset.mem_coe.mp hC)).is_closed_of_scheme_subset
    refine ⟨⟨(⋃ C ∈ (ideal_components D : Set (Set X)), C)ᶜ, hclosed.isOpen_compl⟩,
      ?_, 0, ?_⟩
    · intro hmem
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨C, hC, hxC⟩ := hmem
      exact hx C (Finset.mem_coe.mp hC) hxC
    · intro W h_ne_zero_542
      rw [pow_zero, one_ideal_apply, Ideal.one_eq_top]
      have szp_100 : ∀ C ∈ (ideal_components D).toList,
          (modify_ideal_on I D C).ideal W = 1 := by
        intro C hC
        rw [Ideal.one_eq_top]
        refine modified_ideal_eq_top_off_set I D C W ?_
        intro y hy h_loc_14410
        have hyS : y ∈ (⋃ C' ∈ (ideal_components D : Set (Set X)), C') :=
          Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_toList.mp hC)) h_loc_14410
        exact absurd hyS (h_ne_zero_542 hy)
      have h_loc_9641 : (((ideal_components D).toList.map
          (fun C => modify_ideal_on I D C)).prod).ideal W = ⊤ := by
        rw [prod_ideal_on_affine, List.map_map, ← Ideal.one_eq_top]
        exact prod_map_eq_one (fun C => (modify_ideal_on I D C).ideal W)
          ((ideal_components D).toList) szp_100
      refine le_antisymm le_top ?_
      rw [← h_loc_9641]
      exact h_le_8217 W

private theorem exists_common_local_exponents
    [TopologicalSpace.NoetherianSpace ↥X] (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (x : X) :
    ∀ (n : ℕ) (g : Fin n → X.IdealSheafData), (∀ i, relative_divisor_condition p (g i)) →
      ∃ Ω : X.Opens, x ∈ Ω ∧ ∃ a : Fin n → ℕ, ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
        ((List.ofFn fun i => ideal_sheaf_residual I (g i)).prod).ideal W = (∏ i, g i ^ a i).ideal W := by
  intro n
  induction n with
  | zero =>
      intro g _
      refine ⟨⊤, trivial, Fin.elim0, ?_⟩
      intro W _
      simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
      intro g hg
      obtain ⟨Ω₁, h_arg_12981, a₀, h₁⟩ := residual_locally_eq_power p I (g 0) (hg 0) x
      obtain ⟨Ω₂, h_arg_1274, a', h₂⟩ := ih (fun i => g i.succ) (fun i => hg i.succ)
      refine ⟨Ω₁ ⊓ Ω₂, ⟨h_arg_12981, h_arg_1274⟩, Fin.cons a₀ a', ?_⟩
      intro W hW
      have e1 := h₁ W (le_trans hW inf_le_left)
      have e2 := h₂ W (le_trans hW inf_le_right)
      simp only [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
      rw [mul_ideal_sections, mul_ideal_sections, e1, e2]
      simp only [Fin.cons_zero, Fin.cons_succ]

theorem quasi_compact_smooth_boundary_condition [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (E : List X.IdealSheafData)
    (hE : ideal_sheaves_over_field p E) (I : X.IdealSheafData) (hI : is_admissible_center I) :
    ∃ M N : X.IdealSheafData, MonomialIdealFactorization E I M N := by
  classical
  have h_loc_24276 : ∀ i : Fin E.length, relative_divisor_condition p (E.get i) := by
    intro i
    refine ideal_property_of_mem_boundary p E hE _ ?_
    simp
  refine ⟨combine_ideal_sheaves E I, boundary_residual_ideal E I, ?_, ?_, ?_, ?_⟩
  · exact (combine_mul_residual_eq p E I hE).symm
  · intro z hz
    by_contra hcon
    have hnot : ∀ D ∈ E, z ∉ (D.support : Set X) := by
      intro D hD hmem
      refine hcon ?_
      rw [Set.mem_iUnion₂]
      exact ⟨D, hD, hmem⟩
    have htop : ideal_sheaf_stalk (combine_ideal_sheaves E I) z = ⊤ := by
      rw [combined_ideal_stalk, ← Ideal.one_eq_top]
      refine prod_map_eq_one (fun D => ideal_sheaf_stalk (ideal_sheaf_residual I D) z) E ?_
      intro D hD
      rw [residual_stalk_eq_top_off_support I D (hnot D hD), Ideal.one_eq_top]
    have hz' : z ∈ (combine_ideal_sheaves E I).support := hz
    exact (mem_support_iff_stalk_ne_top (combine_ideal_sheaves E I) z).mp hz' htop
  · intro x
    obtain ⟨Ω, h_mem_1366, a, ha⟩ :=
      exists_common_local_exponents p I x E.length E.get h_loc_24276
    refine ⟨Ω, h_mem_1366, a, ?_⟩
    have hlist : (List.ofFn fun i : Fin E.length => ideal_sheaf_residual I (E.get i))
        = E.map fun D => ideal_sheaf_residual I D := by
      refine List.ext_getElem (by simp) ?_
      intro i h1 h2
      simp
    have h_loc_24305 : (combine_ideal_sheaves E I).comap Ω.ι
        = (∏ i : Fin E.length, E.get i ^ a i).comap Ω.ι := by
      refine comap_open_eq_of_affine_eq _ _ Ω ?_
      intro W hW
      have hW' := ha W hW
      rw [hlist] at hW'
      rw [combine_eq_prod_residuals]
      exact hW'
    rw [h_loc_24305, comap_finset_product Ω E.length (fun i => E.get i ^ a i)]
    exact Finset.prod_congr rfl
      (fun i _ => Scheme.IdealSheafData.comap_pow (E.get i) Ω.ι (a i))
  · intro D hD C h_loc_18062 h_subset_78 h_le_3171 h_le_1955
    have hC : IsSupportComponent D C :=
      { isIrreducible := h_loc_18062
        maximal := fun C' h1 h2 h3 => Set.Subset.antisymm (h_le_3171 C' h1 h3 h2) h2
        subset_support := h_subset_78 }
    have hloc : relative_divisor_condition p D := ideal_property_of_mem_boundary p E hE D hD
    have h_irred_46 : ideal_sheaf_stalk D hC.isIrreducible.genericPoint
        = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
      irreducible_subset_coordinate_support p D hloc hC.isIrreducible hC.subset_support
        hC.maximal
    have h_irred_32 : ideal_sheaf_stalk (combine_ideal_sheaves E I) hC.isIrreducible.genericPoint
        = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
          ^ order_along I hC.isIrreducible := by
      rw [residual_stalk_on_component_1 p E I hE hD hC, h_irred_46]
    have hN : ideal_sheaf_stalk (boundary_residual_ideal E I) hC.isIrreducible.genericPoint
        ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
      (mem_support_iff_stalk_le_maximal_ideal _ _).mp (h_le_1955 hC.generic_point_mem_open_of_mem)
    have h_loc_9656 : ideal_sheaf_stalk I hC.isIrreducible.genericPoint
        = ideal_sheaf_stalk (combine_ideal_sheaves E I) hC.isIrreducible.genericPoint
          * ideal_sheaf_stalk (boundary_residual_ideal E I) hC.isIrreducible.genericPoint := by
      rw [← ideal_sheaf_stalk_mul, combine_mul_residual_eq p E I hE]
    have hle : ideal_sheaf_stalk I hC.isIrreducible.genericPoint
        ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
          ^ (order_along I hC.isIrreducible + 1) := by
      rw [h_loc_9656, h_irred_32, pow_succ]
      exact Ideal.mul_mono le_rfl hN
    have h2 : ((order_along I hC.isIrreducible + 1 : ℕ) : ℕ∞)
        ≤ ideal_order_at I hC.isIrreducible.genericPoint :=
      (stalk_le_maximal_ideal_pow I _ _).mpr hle
    rw [← order_along_eq_generic_order hC hI] at h2
    have h3 : order_along I hC.isIrreducible + 1
        ≤ order_along I hC.isIrreducible := by exact_mod_cast h2
    omega

end SchemeGeometry_7

end
