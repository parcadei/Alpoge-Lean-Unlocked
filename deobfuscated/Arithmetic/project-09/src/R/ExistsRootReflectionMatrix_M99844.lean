import Mathlib
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryIdealFactorization_M28420
import R.ExistsIndependentLinearProjections_M37445
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem comap_eq_to_hom_self_1 {X : Scheme.{u}} (h : X = X) (J : X.IdealSheafData) :
    J.comap (eqToHom h) = J := by
  simp

private theorem comap_eq_to_hom_trans {X Y Z : Scheme.{u}} (h1 : X = Y) (h2 : Y = Z)
    (J : Z.IdealSheafData) :
    (J.comap (eqToHom h2)).comap (eqToHom h1) = J.comap (eqToHom (h1.trans h2)) := by
  subst h1
  subst h2
  simp

private theorem map_comap_eq_to_hom_self {X : Scheme.{u}} (h : X = X) (L : List X.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom h)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ih, comap_eq_to_hom_self_1]

private theorem map_comap_eq_to_hom_trans {X Y Z : Scheme.{u}} (h1 : X = Y) (h2 : Y = Z)
    (L : List Z.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom h1)) (List.map (fun D => D.comap (eqToHom h2)) L)
      = List.map (fun D => D.comap (eqToHom (h1.trans h2))) L := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, ih, comap_eq_to_hom_trans]

private theorem eq_transport_hom {A B C : Scheme.{u}} (f : A ⟶ C) (g : B ⟶ C) (h : A = B)
    (hg : g = eqToHom h.symm ≫ f) : f = eqToHom h ≫ g := by
  subst h
  simp only [eqToHom_refl, Category.id_comp] at hg ⊢
  exact hg.symm

private theorem center_eq_comap_of_eq {X : Scheme.{u}} {d d' : SchemeTowerOver X} (hd : d = d')
    (i : ℕ) (hobj : d.obj i = d'.obj i) :
    d.center i = (d'.center i).comap (eqToHom hobj) := by
  subst hd
  exact (comap_eq_to_hom_self_1 hobj _).symm

private theorem stage_map_transport {X : Scheme.{u}} {d d' : SchemeTowerOver X} (hd : d = d')
    (i : ℕ) (h0 : d.obj i = d'.obj i) (h1 : d.obj (i + 1) = d'.obj (i + 1)) :
    d.map i ≫ eqToHom h0 = eqToHom h1 ≫ d'.map i := by
  subst hd
  simp

private theorem transport_square {A B A' B' A'' B'' : Scheme.{u}}
    (f : A ⟶ B) (M : A'' ⟶ B'') (N : A' ⟶ B')
    (c0 : B'' = B') (c1 : A'' = A') (a : A' = A) (b : B = B')
    (mul_vec_mem_kernel : B = B'') (hi1 : A = A'')
    (algebraic_of_unique_normalization : M ≫ eqToHom c0 = eqToHom c1 ≫ N)
    (L : N = eqToHom a ≫ f ≫ eqToHom b) :
    f ≫ eqToHom mul_vec_mem_kernel = eqToHom hi1 ≫ M := by
  subst b
  subst c0
  subst a
  subst c1
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at algebraic_of_unique_normalization L ⊢
  exact L.symm.trans algebraic_of_unique_normalization.symm

namespace IdealSheafTowerWithProjections

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

structure IdealSheafTowerPrefix (s t : IdealSheafTowerWithProjections p I m E) : Prop where
  length_le : s.length ≤ t.length
  obj_eq : ∀ i ≤ s.length, s.obj i = t.obj i
  proj_eq : ∀ (i : ℕ) (hi : i ≤ s.length), s.proj i = eqToHom (obj_eq i hi) ≫ t.proj i
  ideal_eq : ∀ (i : ℕ) (hi : i ≤ s.length),
    s.ideal i = (t.ideal i).comap (eqToHom (obj_eq i hi))
  aeval_normalized_coordinates : ∀ (i : ℕ) (hi : i ≤ s.length),
    s.boundary i = List.map (fun D => D.comap (eqToHom (obj_eq i hi))) (t.boundary i)
  center_eq : ∀ (i : ℕ) (hi : i < s.length),
    s.center i = (t.center i).comap (eqToHom (obj_eq i (Nat.le_of_lt hi)))
  map_eq : ∀ (i : ℕ) (hi : i < s.length),
    s.map i ≫ eqToHom (obj_eq i (Nat.le_of_lt hi)) =
      eqToHom (obj_eq (i + 1) (Nat.succ_le_of_lt hi)) ≫ t.map i

theorem IdealSheafTowerPrefix.exists_root_reflection_matrix (s : IdealSheafTowerWithProjections p I m E) : s.IdealSheafTowerPrefix s := by
  refine ⟨le_rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp
  · intro i hi
    exact (comap_eq_to_hom_self_1 _ _).symm
  · intro i hi
    exact (map_comap_eq_to_hom_self _ _).symm
  · intro i hi
    exact (comap_eq_to_hom_self_1 _ _).symm
  · intro i hi
    simp

theorem IdealSheafTowerPrefix.trans {s t r : IdealSheafTowerWithProjections p I m E} (h : s.IdealSheafTowerPrefix t)
    (h' : t.IdealSheafTowerPrefix r) : s.IdealSheafTowerPrefix r := by
  have hlen : s.length ≤ t.length := h.length_le
  have hobj : ∀ i ≤ s.length, s.obj i = r.obj i := fun i hi =>
    (h.obj_eq i hi).trans (h'.obj_eq i (hi.trans hlen))
  refine ⟨hlen.trans h'.length_le, hobj, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [h.proj_eq i hi, h'.proj_eq i (hi.trans hlen), ← Category.assoc, eqToHom_trans]
  · intro i hi
    rw [h.ideal_eq i hi, h'.ideal_eq i (hi.trans hlen), comap_eq_to_hom_trans]
  · intro i hi
    rw [h.aeval_normalized_coordinates i hi, h'.aeval_normalized_coordinates i (hi.trans hlen), map_comap_eq_to_hom_trans]
  · intro i hi
    rw [h.center_eq i hi, h'.center_eq i (lt_of_lt_of_le hi hlen), comap_eq_to_hom_trans]
  · intro i hi
    have hi' : i < t.length := lt_of_lt_of_le hi hlen
    rw [← eqToHom_trans (h.obj_eq i (Nat.le_of_lt hi)) (h'.obj_eq i (Nat.le_of_lt hi')),
      ← eqToHom_trans (h.obj_eq (i + 1) (Nat.succ_le_of_lt hi))
        (h'.obj_eq (i + 1) (Nat.succ_le_of_lt hi')),
      ← Category.assoc, h.map_eq i hi, Category.assoc, h'.map_eq i hi', ← Category.assoc]

theorem prefix_append_1 (s : IdealSheafTowerWithProjections p I m E)
    (t : IdealSheafTowerWithProjections (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IdealSheafLocusInvariance.{u}) : s.IdealSheafTowerPrefix (s.append_reindexed_tower_maps t hinv) := by
  have hobj : ∀ i ≤ s.length, s.obj i = (s.append_reindexed_tower_maps t hinv).obj i := fun i hi =>
    (s.append_tower_obj_of_le t hinv hi).symm
  have noe_100 : (s.append_reindexed_tower_maps t hinv).toSchemeTowerOver = s.initial_scheme_tower t := s.append_underlying_tower t hinv
  refine ⟨?_, hobj, ?_, ?_, ?_, ?_, ?_⟩
  · rw [IdealSheafTowerWithProjections.append_length]
    exact Nat.le_add_right _ _
  · intro i hi
    have key : (s.append_reindexed_tower_maps t hinv).proj i = eqToHom (hobj i hi).symm ≫ s.proj i := by
      rw [s.append_tower_proj t hinv i]
      exact s.extend_proj_of_le_length t hi
    exact eq_transport_hom (s.proj i) ((s.append_reindexed_tower_maps t hinv).proj i) (hobj i hi) key
  · intro i hi
    have key : (s.append_reindexed_tower_maps t hinv).ideal i = (s.ideal i).comap (eqToHom (hobj i hi).symm) := by
      rw [s.append_ideal_eq t hinv i]
      exact s.extend_ideal_of_le_length t hi
    rw [key, comap_eq_to_hom_trans, comap_eq_to_hom_self_1]
  · intro i hi
    have key : (s.append_reindexed_tower_maps t hinv).boundary i =
        List.map (fun D => D.comap (eqToHom (hobj i hi).symm)) (s.boundary i) := by
      rw [s.append_tower_boundary t hinv i]
      exact s.extend_boundary_of_le t hi
    rw [key, map_comap_eq_to_hom_trans, map_comap_eq_to_hom_self]
  · intro i hi
    rw [center_eq_comap_of_eq noe_100 i (congrArg (fun d => SchemeTowerOver.obj d i) noe_100),
      s.append_center_of_lt_length t hi, comap_eq_to_hom_trans, comap_eq_to_hom_trans, comap_eq_to_hom_self_1]
  · intro i hi
    have c0 : (s.append_reindexed_tower_maps t hinv).obj i = (s.initial_scheme_tower t).obj i :=
      congrArg (fun d => SchemeTowerOver.obj d i) noe_100
    have c1 : (s.append_reindexed_tower_maps t hinv).obj (i + 1) = (s.initial_scheme_tower t).obj (i + 1) :=
      congrArg (fun d => SchemeTowerOver.obj d (i + 1)) noe_100
    exact transport_square (s.map i) ((s.append_reindexed_tower_maps t hinv).map i) ((s.initial_scheme_tower t).map i)
      c0 c1 _ _ _ _ (stage_map_transport noe_100 i c0 c1) (s.append_map_of_lt t hi)

end IdealSheafTowerWithProjections

section Invariants

def terminal_ideal (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    (s.obj s.length).IdealSheafData :=
  boundary_adjusted_ideal (s.boundary s.length) (s.ideal s.length)

def ideal_sheaf_tower_length_1 (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) : ℕ :=
  ideal_sheaf_order (terminal_ideal T s)

def admissible_ideal_tower (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) : Prop :=
  T.mult ≤ ideal_sheaf_tower_length_1 T s ∧
    (order_at_least_locus (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)).Nonempty

theorem terminal_order_locus_nonempty (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    admissible_ideal_tower T s ↔
      T.mult ≤ ideal_sheaf_tower_length_1 T s ∧
        (order_at_least_locus (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)).Nonempty :=
  Iff.rfl

def ideal_tower_length (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) : ℕ :=
  ideal_order_on_set (terminal_ideal T s) (order_at_least_locus (s.ideal s.length) T.mult)

def ideal_tower_condition (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) : Prop :=
  1 ≤ ideal_tower_length T s

theorem tower_condition_iff_positive_length (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    ideal_tower_condition T s ↔ 1 ≤ ideal_tower_length T s :=
  Iff.rfl

def terminal_ideal_sheaf (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    (s.obj s.length).IdealSheafData :=
  terminal_ideal T s ^ T.mult ⊔ s.ideal s.length ^ ideal_tower_length T s

theorem tower_end_dim (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    (tower_end_with_ideal T s J μ).dim = scheme_complexity (s.obj s.length) :=
  rfl

end Invariants

section Call

def recursive_specialization_1 (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → S.UltrafilterSpecialization)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (tower_end_with_ideal T s J μ).dim ≤ T.dim) :
    IdealBoundarySequence (s.proj s.length ≫ T.structure_morphism_to_spec) J μ (s.boundary s.length) :=
  rc (tower_end_with_ideal T s J μ) hd

theorem tower_end_dimension_bound (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → S.UltrafilterSpecialization)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (tower_end_with_ideal T s J μ).dim ≤ T.dim) :
    extend_tower_with_ideals hinv T rc s J μ = append_boundary_sequence_1 hinv s J μ (recursive_specialization_1 T rc s J μ hd) := by
  unfold extend_tower_with_ideals recursive_specialization_1
  rw [dif_pos hd]

theorem tower_end_dimension_obstruction (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → S.UltrafilterSpecialization)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : ¬ (tower_end_with_ideal T s J μ).dim ≤ T.dim) :
    extend_tower_with_ideals hinv T rc s J μ = s := by
  unfold extend_tower_with_ideals
  rw [dif_neg hd]

theorem specialization_by_dimension_induction (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → S.UltrafilterSpecialization)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (tower_end_with_ideal T s J μ).dim ≤ T.dim)
    (hm : (IdealSheafTowerWithProjections.compatible_tower_of_centers (recursive_specialization_1 T rc s J μ hd)).toSchemeTowerOver.SchemeTowerIdealConditions
      (s.proj s.length ≫ T.structure_morphism_to_spec) (s.ideal s.length) T.mult (s.boundary s.length)) :
    extend_tower_with_ideals hinv T rc s J μ =
      s.append_reindexed_tower_maps
        ((IdealSheafTowerWithProjections.compatible_tower_of_centers (recursive_specialization_1 T rc s J μ hd)).toSchemeTowerOver.ideal_sheaf_tower_of_centers
          (s.proj s.length ≫ T.structure_morphism_to_spec) (s.ideal s.length) T.mult (s.boundary s.length) hm)
        hinv := by
  have hr : extend_ideal_tower_1 s J μ (recursive_specialization_1 T rc s J μ hd) =
      some ((IdealSheafTowerWithProjections.compatible_tower_of_centers (recursive_specialization_1 T rc s J μ hd)).toSchemeTowerOver.ideal_sheaf_tower_of_centers
        (s.proj s.length ≫ T.structure_morphism_to_spec) (s.ideal s.length) T.mult (s.boundary s.length) hm) := by
    unfold extend_ideal_tower_1
    exact dif_pos hm
  rw [tower_end_dimension_bound hinv T rc s J μ hd]
  unfold append_boundary_sequence_1
  rw [hr]

end Call

section FiniteGroupActions

variable (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
  (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → S.UltrafilterSpecialization)

def ideal_sheaf_tower_of_spec (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary :=
  extend_tower_with_ideals hinv T rc s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)

def specialized_ideal_tower (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary :=
  extend_tower_with_ideals hinv T rc s (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s)

theorem ideal_sheaf_tower_zero :
    ideal_sheaf_tower_1 hinv T rc 0 = ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary :=
  rfl

theorem ideal_tower_succ (f : ℕ) (h : admissible_ideal_tower T (ideal_sheaf_tower_1 hinv T rc f)) :
    ideal_sheaf_tower_1 hinv T rc (f + 1) = ideal_sheaf_tower_of_spec hinv T rc (ideal_sheaf_tower_1 hinv T rc f) := by
  rw [ideal_sheaf_tower_1]
  exact if_pos h

theorem tower_succ_eq_of_not_admissible (f : ℕ) (h : ¬ admissible_ideal_tower T (ideal_sheaf_tower_1 hinv T rc f)) :
    ideal_sheaf_tower_1 hinv T rc (f + 1) = ideal_sheaf_tower_1 hinv T rc f := by
  rw [ideal_sheaf_tower_1]
  exact if_neg h

theorem ideal_tower_eventually_constant (f : ℕ) (h : ¬ admissible_ideal_tower T (ideal_sheaf_tower_1 hinv T rc f)) :
    ∀ g, f ≤ g → ideal_sheaf_tower_1 hinv T rc g = ideal_sheaf_tower_1 hinv T rc f := by
  intro g hg
  induction g, hg using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hn' : ¬ admissible_ideal_tower T (ideal_sheaf_tower_1 hinv T rc n) := by
      rw [ih]
      exact h
    rw [tower_succ_eq_of_not_admissible hinv T rc n hn']
    exact ih

theorem tower_eventually_constant (F : ℕ)
    (h : ∃ f ≤ F, ¬ admissible_ideal_tower T (ideal_sheaf_tower_1 hinv T rc f)) :
    ∀ g, F ≤ g → ideal_sheaf_tower_1 hinv T rc g = ideal_sheaf_tower_1 hinv T rc F := by
  obtain ⟨f, h_inj_66, hf⟩ := h
  intro g hg
  have key := ideal_tower_eventually_constant hinv T rc f hf
  rw [key g (h_inj_66.trans hg), key F h_inj_66]

theorem ideal_tower_order_bound :
    ideal_tower_of_specialization hinv T rc =
      ideal_sheaf_tower_1 hinv T rc (ideal_sheaf_order (boundary_adjusted_ideal T.boundary T.ideal) + 1) :=
  rfl

theorem iterate_tower_zero (s₀ : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    iterate_ideal_sheaf_tower_1 hinv T rc s₀ 0 = s₀ :=
  rfl

theorem iterate_resolution_succ (s₀ : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (f : ℕ) (h : ideal_tower_condition T (iterate_ideal_sheaf_tower_1 hinv T rc s₀ f)) :
    iterate_ideal_sheaf_tower_1 hinv T rc s₀ (f + 1) =
      specialized_ideal_tower hinv T rc (iterate_ideal_sheaf_tower_1 hinv T rc s₀ f) := by
  rw [iterate_ideal_sheaf_tower_1]
  exact if_pos h

theorem iterate_tower_succ_eq
    (s₀ : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (f : ℕ) (h : ¬ ideal_tower_condition T (iterate_ideal_sheaf_tower_1 hinv T rc s₀ f)) :
    iterate_ideal_sheaf_tower_1 hinv T rc s₀ (f + 1) = iterate_ideal_sheaf_tower_1 hinv T rc s₀ f := by
  rw [iterate_ideal_sheaf_tower_1]
  exact if_neg h

theorem iterate_tower_stabilizes
    (s₀ : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (f : ℕ) (h : ¬ ideal_tower_condition T (iterate_ideal_sheaf_tower_1 hinv T rc s₀ f)) :
    ∀ g, f ≤ g → iterate_ideal_sheaf_tower_1 hinv T rc s₀ g = iterate_ideal_sheaf_tower_1 hinv T rc s₀ f := by
  intro g hg
  induction g, hg using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hn' : ¬ ideal_tower_condition T (iterate_ideal_sheaf_tower_1 hinv T rc s₀ n) := by
      rw [ih]
      exact h
    rw [iterate_tower_succ_eq hinv T rc s₀ n hn']
    exact ih

theorem iterated_tower_eventually_constant
    (s₀ : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) (F : ℕ)
    (h : ∃ f ≤ F, ¬ ideal_tower_condition T (iterate_ideal_sheaf_tower_1 hinv T rc s₀ f)) :
    ∀ g, F ≤ g → iterate_ideal_sheaf_tower_1 hinv T rc s₀ g = iterate_ideal_sheaf_tower_1 hinv T rc s₀ F := by
  obtain ⟨f, h_inj_66, hf⟩ := h
  intro g hg
  have key := iterate_tower_stabilizes hinv T rc s₀ f hf
  rw [key g (h_inj_66.trans hg), key F h_inj_66]

theorem specialization_tower_order_bound :
    tower_of_specialization hinv T rc =
      iterate_ideal_sheaf_tower_1 hinv T rc (ideal_tower_of_specialization hinv T rc)
        (ideal_tower_length T (ideal_tower_of_specialization hinv T rc) + 1) :=
  rfl

theorem tower_bound_eq :
    ultrafilter_specialization_tower hinv T rc =
      (tower_of_specialization hinv T rc).append_reindexed_tower_maps
        (IdealSheafTowerWithProjections.compatible_tower_of_centers
          (invariant_ideal_sheaf_locus hinv
            (tower_end_with_ideal T (tower_of_specialization hinv T rc)
              ((tower_of_specialization hinv T rc).ideal (tower_of_specialization hinv T rc).length) T.mult)))
        hinv :=
  rfl

theorem locus_invariance_tower_eq (h : (order_at_least_locus T.ideal T.mult).Nonempty) :
    specialization_of_locus_invariance hinv T rc = (ultrafilter_specialization_tower hinv T rc).boundary_tower_of_maximal := by
  unfold specialization_of_locus_invariance
  rw [if_neg h.ne_empty]

end FiniteGroupActions

end SchemeGeometry_7

end
