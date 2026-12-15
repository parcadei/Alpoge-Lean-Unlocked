import Mathlib
import R.ExistsCommonNumberField_M94334
import R.IdealSheafPullbackEqComap_M66304
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsRootReflectionMatrix_M99844
import R.ExistsIndependentLinearProjections_M37445
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SemilinearDegreeTransfer_M95436
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace IdealSheafTowerWithProjections

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def tower_from_last_stage (s : IdealSheafTowerWithProjections p I m E) (h : tower_admissible s) :
    IdealSheafTowerWithProjections (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) :=
  smooth_center_tower (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)
    (terminal_ideal_sheaf_2 s) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem last_stage_tower_length (s : IdealSheafTowerWithProjections p I m E) (h : tower_admissible s) :
    (tower_from_last_stage s h).length = 1 :=
  single_tower_length h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem restart_tower_obj_zero (s : IdealSheafTowerWithProjections p I m E) (h : tower_admissible s) :
    (tower_from_last_stage s h).obj 0 = s.obj s.length :=
  single_tower_obj_zero h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem last_stage_obj_succ (s : IdealSheafTowerWithProjections p I m E) (h : tower_admissible s) (i : ℕ) :
    (tower_from_last_stage s h).obj (i + 1) = exists_extended_bound_model (terminal_ideal_sheaf_2 s) :=
  single_tower_obj_succ h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 i

@[simp]
theorem last_stage_center_zero (s : IdealSheafTowerWithProjections p I m E) (h : tower_admissible s) :
    (tower_from_last_stage s h).center 0 = terminal_ideal_sheaf_2 s :=
  single_tower_center_zero h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem tower_from_last_stage_map_zero (s : IdealSheafTowerWithProjections p I m E) (h : tower_admissible s) :
    (tower_from_last_stage s h).map 0 = exists_extended_bound_model.proj (terminal_ideal_sheaf_2 s) :=
  single_tower_map_zero h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem last_stage_proj_one (s : IdealSheafTowerWithProjections p I m E) (h : tower_admissible s) :
    (tower_from_last_stage s h).proj 1 = exists_extended_bound_model.proj (terminal_ideal_sheaf_2 s) :=
  single_tower_proj_one h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem last_stage_ideal_one (s : IdealSheafTowerWithProjections p I m E) (h : tower_admissible s) :
    (tower_from_last_stage s h).ideal 1 =
      semilinear_degree_transfer ((s.ideal s.length).comap (exists_extended_bound_model.proj (terminal_ideal_sheaf_2 s)))
        ((terminal_ideal_sheaf_2 s).comap (exists_extended_bound_model.proj (terminal_ideal_sheaf_2 s))) m :=
  single_tower_ideal_one h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem last_stage_boundary_one (s : IdealSheafTowerWithProjections p I m E) (h : tower_admissible s) :
    (tower_from_last_stage s h).boundary 1 =
      List.map (transform_ideal_sheaf (exists_extended_bound_model.proj (terminal_ideal_sheaf_2 s)) (terminal_ideal_sheaf_2 s))
          (s.boundary s.length) ++
        [pullback_ideal_sheaf (exists_extended_bound_model.proj (terminal_ideal_sheaf_2 s)) (terminal_ideal_sheaf_2 s)] :=
  single_tower_boundary_one h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem tower_from_last_stage_iso_zero_hom (s : IdealSheafTowerWithProjections p I m E) (h : tower_admissible s) :
    (tower_from_last_stage s h).isoZero.hom = eqToHom (restart_tower_obj_zero s h) := by
  rfl

theorem last_stage_iso_zero_inv (s : IdealSheafTowerWithProjections p I m E) (h : tower_admissible s) :
    (tower_from_last_stage s h).isoZero.inv = eqToHom (restart_tower_obj_zero s h).symm :=
  rfl

theorem transform_tower_eq_append (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E)
    (h : tower_admissible s) :
    transform_ideal_sheaf_tower hinv s = s.append_reindexed_tower_maps (tower_from_last_stage s h) hinv := by
  unfold transform_ideal_sheaf_tower tower_from_last_stage
  rw [dif_pos h]

theorem transform_tower_length (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E)
    (h : tower_admissible s) :
    (transform_ideal_sheaf_tower hinv s).length = s.length + 1 := by
  rw [transform_tower_eq_append hinv s h, append_length, last_stage_tower_length]

theorem tower_invariance_iff_not_admissible (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E) (n : ℕ) :
    tower_locus_invariance hinv s n ↔ ¬ tower_admissible (iterate_ideal_sheaf_tower hinv s n) := by
  constructor
  · intro h exists_square_parameter_configuration
    have hl := transform_tower_length hinv (iterate_ideal_sheaf_tower hinv s n) exists_square_parameter_configuration
    have h' : (transform_ideal_sheaf_tower hinv (iterate_ideal_sheaf_tower hinv s n)).length
        = (iterate_ideal_sheaf_tower hinv s n).length := h
    rw [hl] at h'
    omega
  · intro h
    show (transform_ideal_sheaf_tower hinv (iterate_ideal_sheaf_tower hinv s n)).length
        = (iterate_ideal_sheaf_tower hinv s n).length
    unfold transform_ideal_sheaf_tower
    rw [dif_neg h]

theorem tower_obj_succ_length (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E)
    (h : tower_admissible s) :
    (transform_ideal_sheaf_tower hinv s).obj (s.length + 1) = exists_extended_bound_model (terminal_ideal_sheaf_2 s) := by
  have hlt : s.length < s.length + 1 := Nat.lt_succ_self s.length
  rw [transform_tower_eq_append hinv s h, append_tower_obj_of_gt s (tower_from_last_stage s h) hinv hlt]
  have he : s.length + 1 - s.length = 0 + 1 := by omega
  rw [he, last_stage_obj_succ s h 0]

theorem terminal_ideal_transform_comap (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E)
    (h : tower_admissible s) :
    (transform_ideal_sheaf_tower hinv s).ideal (s.length + 1) =
      (semilinear_degree_transfer ((s.ideal s.length).comap (exists_extended_bound_model.proj (terminal_ideal_sheaf_2 s)))
          ((terminal_ideal_sheaf_2 s).comap (exists_extended_bound_model.proj (terminal_ideal_sheaf_2 s))) m).comap
        (eqToHom (tower_obj_succ_length hinv s h)) := by
  have key : ∀ d : IdealSheafTowerWithProjections p I m E, d = s.append_reindexed_tower_maps (tower_from_last_stage s h) hinv →
      ∀ hobj : d.obj (s.length + 1) = exists_extended_bound_model (terminal_ideal_sheaf_2 s),
        d.ideal (s.length + 1) =
          (semilinear_degree_transfer ((s.ideal s.length).comap (exists_extended_bound_model.proj (terminal_ideal_sheaf_2 s)))
              ((terminal_ideal_sheaf_2 s).comap (exists_extended_bound_model.proj (terminal_ideal_sheaf_2 s))) m).comap (eqToHom hobj) := by
    rintro d rfl hobj
    rewrite [append_ideal_eq, append_ideal_succ, last_stage_ideal_one]
    rfl
  exact key (transform_ideal_sheaf_tower hinv s) (transform_tower_eq_append hinv s h)
    (tower_obj_succ_length hinv s h)

private theorem append_boundary_succ_1 (hinv : IdealSheafLocusInvariance.{u})
    (s : IdealSheafTowerWithProjections p I m E) (h : tower_admissible s) (d : IdealSheafTowerWithProjections p I m E)
    (hd : d = s.append_reindexed_tower_maps (tower_from_last_stage s h) hinv)
    (e : d.obj (s.length + 1) = exists_extended_bound_model (terminal_ideal_sheaf_2 s)) :
    d.boundary (s.length + 1) =
      List.map (fun D => D.comap (eqToHom e))
        (List.map (transform_ideal_sheaf (exists_extended_bound_model.proj (terminal_ideal_sheaf_2 s)) (terminal_ideal_sheaf_2 s))
            (s.boundary s.length) ++
          [pullback_ideal_sheaf (exists_extended_bound_model.proj (terminal_ideal_sheaf_2 s)) (terminal_ideal_sheaf_2 s)]) := by
  subst hd
  refine Eq.trans (append_tower_boundary s (tower_from_last_stage s h) hinv (s.length + 1)) ?_
  refine Eq.trans (append_boundary_succ s (tower_from_last_stage s h)) ?_
  exact congrArg
    (List.map (fun D : (exists_extended_bound_model (terminal_ideal_sheaf_2 s)).IdealSheafData => D.comap (eqToHom e)))
    (last_stage_boundary_one s h)

theorem terminal_ideal_pullback (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E)
    (h : tower_admissible s) :
    (transform_ideal_sheaf_tower hinv s).boundary (s.length + 1) =
      List.map (fun D => D.comap (eqToHom (tower_obj_succ_length hinv s h)))
        (List.map (transform_ideal_sheaf (exists_extended_bound_model.proj (terminal_ideal_sheaf_2 s)) (terminal_ideal_sheaf_2 s))
            (s.boundary s.length) ++
          [pullback_ideal_sheaf (exists_extended_bound_model.proj (terminal_ideal_sheaf_2 s)) (terminal_ideal_sheaf_2 s)]) :=
  append_boundary_succ_1 hinv s h (transform_ideal_sheaf_tower hinv s)
    (transform_tower_eq_append hinv s h) (tower_obj_succ_length hinv s h)

private theorem append_proj_eq_transport (s : IdealSheafTowerWithProjections p I m E)
    (t : IdealSheafTowerWithProjections (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (i j : ℕ) (hi : s.length < i) (hj : i - s.length = j)
    (hobj : (s.initial_scheme_tower t).obj i = t.obj j) :
    s.tower_projection t i = eqToHom hobj ≫ t.proj j ≫ s.proj s.length := by
  subst hj
  exact concat_proj_of_length_lt s t hi

theorem extended_projection_eq_comp (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E)
    (h : tower_admissible s) :
    (transform_ideal_sheaf_tower hinv s).proj (s.length + 1) =
      eqToHom (tower_obj_succ_length hinv s h) ≫ exists_extended_bound_model.proj (terminal_ideal_sheaf_2 s) ≫ s.proj s.length := by
  have key : ∀ d : IdealSheafTowerWithProjections p I m E, d = s.append_reindexed_tower_maps (tower_from_last_stage s h) hinv →
      ∀ hobj : d.obj (s.length + 1) = exists_extended_bound_model (terminal_ideal_sheaf_2 s),
        d.proj (s.length + 1) =
          eqToHom hobj ≫ exists_extended_bound_model.proj (terminal_ideal_sheaf_2 s) ≫ s.proj s.length := by
    rintro d rfl hobj
    rewrite [append_tower_proj,
      append_proj_eq_transport s (tower_from_last_stage s h) (s.length + 1) 1 (by omega) (by omega)
        (initial_tower_obj_succ_length s (tower_from_last_stage s h)),
      last_stage_proj_one]
    rfl
  exact key (transform_ideal_sheaf_tower hinv s) (transform_tower_eq_append hinv s h)
    (tower_obj_succ_length hinv s h)

end IdealSheafTowerWithProjections

section h_arg_8269

variable {k : Type u} [Field k] {X : Scheme.{u}}

def ideal_sheaf_invariant (hinv : IdealSheafLocusInvariance.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) : ℕ :=
  sInf {n : ℕ | IdealSheafTowerWithProjections.tower_locus_invariance hinv (ideal_sheaf_tower p I m E) n}

theorem tower_locus_invariance_iterate (hinv : IdealSheafLocusInvariance.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData)
    (hex : ∃ n : ℕ, IdealSheafTowerWithProjections.tower_locus_invariance hinv (ideal_sheaf_tower p I m E) n) :
    IdealSheafTowerWithProjections.tower_locus_invariance hinv (ideal_sheaf_tower p I m E) (ideal_sheaf_invariant hinv p I m E) := by
  exact Nat.sInf_mem hex

theorem iterate_tower_admissible (hinv : IdealSheafLocusInvariance.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (n : ℕ) (hn : n < ideal_sheaf_invariant hinv p I m E) :
    IdealSheafTowerWithProjections.tower_admissible
      (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n) := by
  have hn' : n < sInf {j : ℕ | IdealSheafTowerWithProjections.tower_locus_invariance hinv (ideal_sheaf_tower p I m E) j} := hn
  have h_loc_7090 : ¬ IdealSheafTowerWithProjections.tower_locus_invariance hinv (ideal_sheaf_tower p I m E) n := by
    intro hmem
    have hle : sInf {j : ℕ | IdealSheafTowerWithProjections.tower_locus_invariance hinv (ideal_sheaf_tower p I m E) j} ≤ n :=
      Nat.sInf_le hmem
    exact absurd hle (not_le.mpr hn')
  by_contra exists_square_parameter_configuration
  exact h_loc_7090
    ((IdealSheafTowerWithProjections.tower_invariance_iff_not_admissible hinv (ideal_sheaf_tower p I m E) n).mpr exists_square_parameter_configuration)

theorem iterate_of_admissible_prefix (hinv : IdealSheafLocusInvariance.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (n : ℕ)
    (h_loc_7090 : IdealSheafTowerWithProjections.tower_locus_invariance hinv (ideal_sheaf_tower p I m E) n)
    (exists_square_parameter_configuration : ∀ j < n, IdealSheafTowerWithProjections.tower_admissible
      (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) j)) :
    ideal_sheaf_invariant hinv p I m E = n := by
  have eva_108 : ∃ j : ℕ, IdealSheafTowerWithProjections.tower_locus_invariance hinv (ideal_sheaf_tower p I m E) j := ⟨n, h_loc_7090⟩
  have h1 : ideal_sheaf_invariant hinv p I m E ≤ n := Nat.sInf_le h_loc_7090
  refine le_antisymm h1 ?_
  by_contra hlt
  push Not at hlt
  have hmem : IdealSheafTowerWithProjections.tower_locus_invariance hinv (ideal_sheaf_tower p I m E)
      (ideal_sheaf_invariant hinv p I m E) := Nat.sInf_mem eva_108
  exact ((IdealSheafTowerWithProjections.tower_invariance_iff_not_admissible hinv _ _).mp hmem) (exists_square_parameter_configuration _ hlt)

theorem ideal_tower_eq_iterate (hinv : IdealSheafLocusInvariance.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) :
    invariant_ideal_tower hinv p I m E =
      IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E)
        (ideal_sheaf_invariant hinv p I m E) :=
  rfl

private theorem iterate_tower_length {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IdealSheafLocusInvariance.{u})
    (s : IdealSheafTowerWithProjections p I m E) (n : ℕ) :
    (∀ j < n, IdealSheafTowerWithProjections.tower_admissible (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s j)) →
      (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s n).length = s.length + n := by
  induction n with
  | zero =>
      intro _
      rw [IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower_zero, Nat.add_zero]
  | succ n ih =>
      intro exists_square_parameter_configuration
      have h2 : IdealSheafTowerWithProjections.tower_admissible (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s n) :=
        exists_square_parameter_configuration n (Nat.lt_succ_self n)
      have h1 := ih (fun j hj => exists_square_parameter_configuration j (Nat.lt_succ_of_lt hj))
      have e1 : (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s (n + 1)).length
          = (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s n).length + 1 := by
        rw [IdealSheafTowerWithProjections.iterate_tower_succ,
          IdealSheafTowerWithProjections.transform_tower_length hinv _ h2]
      omega

theorem invariant_tower_length (hinv : IdealSheafLocusInvariance.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) :
    (invariant_ideal_tower hinv p I m E).length = ideal_sheaf_invariant hinv p I m E := by
  have h := iterate_tower_length hinv (ideal_sheaf_tower p I m E)
    (ideal_sheaf_invariant hinv p I m E)
    (fun j hj => iterate_tower_admissible hinv p I m E j hj)
  rw [ideal_tower_eq_iterate, h, ideal_sheaf_tower_length, Nat.zero_add]

private theorem transform_tower_obj {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IdealSheafLocusInvariance.{u})
    (d : IdealSheafTowerWithProjections p I m E) (i : ℕ) (hi : i ≤ d.length) :
    (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv d).obj i = d.obj i := by
  by_cases h : IdealSheafTowerWithProjections.tower_admissible d
  · rw [IdealSheafTowerWithProjections.transform_tower_eq_append hinv d h]
    exact IdealSheafTowerWithProjections.append_tower_obj_of_le d (IdealSheafTowerWithProjections.tower_from_last_stage d h) hinv hi
  · have hs : IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv d = d := by
      unfold IdealSheafTowerWithProjections.transform_ideal_sheaf_tower
      rw [dif_neg h]
    rw [hs]

private theorem length_le_transform {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IdealSheafLocusInvariance.{u})
    (d : IdealSheafTowerWithProjections p I m E) :
    d.length ≤ (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv d).length := by
  by_cases h : IdealSheafTowerWithProjections.tower_admissible d
  · rw [IdealSheafTowerWithProjections.transform_tower_length hinv d h]
    omega
  · have hs : IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv d = d := by
      unfold IdealSheafTowerWithProjections.transform_ideal_sheaf_tower
      rw [dif_neg h]
    exact le_of_eq (by rw [hs])

private theorem iterate_tower_extends {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IdealSheafLocusInvariance.{u})
    (d : IdealSheafTowerWithProjections p I m E) (j : ℕ) :
    d.length ≤ (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv d j).length ∧
      ∀ i ≤ d.length, (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv d j).obj i = d.obj i := by
  induction j with
  | zero =>
      refine ⟨?_, ?_⟩
      · exact le_of_eq (by rw [IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower_zero])
      · intro i _
        rw [IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower_zero]
  | succ j ih =>
      refine ⟨?_, ?_⟩
      · refine le_trans ih.1 ?_
        rw [IdealSheafTowerWithProjections.iterate_tower_succ]
        exact length_le_transform hinv (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv d j)
      · intro i hi
        rw [IdealSheafTowerWithProjections.iterate_tower_succ,
          transform_tower_obj hinv (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv d j) i
            (le_trans hi ih.1)]
        exact ih.2 i hi

private theorem iterate_tower_add {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IdealSheafLocusInvariance.{u})
    (d : IdealSheafTowerWithProjections p I m E) (a b : ℕ) :
    IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv d (a + b) =
      IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv d a) b := by
  induction b with
  | zero => rw [Nat.add_zero, IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower_zero]
  | succ b ih =>
      rw [← Nat.add_assoc, IdealSheafTowerWithProjections.iterate_tower_succ,
        IdealSheafTowerWithProjections.iterate_tower_succ, ih]

theorem ideal_tower_object_eq_iterate (hinv : IdealSheafLocusInvariance.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n ≤ ideal_sheaf_invariant hinv p I m E) :
    (invariant_ideal_tower hinv p I m E).obj n =
      (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n).obj
        (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n).length := by
  have hlen : (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n).length = n := by
    have h := iterate_tower_length hinv (ideal_sheaf_tower p I m E) n
      (fun j hj => iterate_tower_admissible hinv p I m E j (lt_of_lt_of_le hj hn))
    rw [ideal_sheaf_tower_length, Nat.zero_add] at h
    exact h
  rw [hlen]
  have hsplit : ideal_sheaf_invariant hinv p I m E = n + (ideal_sheaf_invariant hinv p I m E - n) := by
    omega
  rw [ideal_tower_eq_iterate, hsplit, iterate_tower_add hinv (ideal_sheaf_tower p I m E) n
    (ideal_sheaf_invariant hinv p I m E - n)]
  exact (iterate_tower_extends hinv
    (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n)
    (ideal_sheaf_invariant hinv p I m E - n)).2 n (le_of_eq hlen.symm)

private theorem comap_eq_to_hom_symm {V W : Scheme.{u}} (h : V = W)
    (J : W.IdealSheafData) :
    (J.comap (eqToHom h)).comap (eqToHom h.symm) = J := by
  subst h
  simp

private theorem iterate_prefix_succ {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E) (j : ℕ) :
    (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s j).IdealSheafTowerPrefix
      (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s (j + 1)) := by
  by_cases h : IdealSheafTowerWithProjections.tower_admissible (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s j)
  · rw [IdealSheafTowerWithProjections.iterate_tower_succ,
      IdealSheafTowerWithProjections.transform_tower_eq_append hinv _ h]
    exact IdealSheafTowerWithProjections.prefix_append_1 _ _ hinv
  · have hs : IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s j)
        = IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s j := by
      unfold IdealSheafTowerWithProjections.transform_ideal_sheaf_tower
      rw [dif_neg h]
    rw [IdealSheafTowerWithProjections.iterate_tower_succ, hs]
    exact IdealSheafTowerWithProjections.IdealSheafTowerPrefix.exists_root_reflection_matrix _

private theorem iterate_tower_prefix {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E) {i j : ℕ} (hij : i ≤ j) :
    (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s i).IdealSheafTowerPrefix
      (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s j) := by
  induction j with
  | zero =>
      obtain rfl : i = 0 := Nat.le_zero.mp hij
      exact IdealSheafTowerWithProjections.IdealSheafTowerPrefix.exists_root_reflection_matrix _
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hij with h | h
      · subst h
        exact IdealSheafTowerWithProjections.IdealSheafTowerPrefix.exists_root_reflection_matrix _
      · exact (ih (Nat.lt_succ_iff.mp h)).trans (iterate_prefix_succ hinv s n)

private theorem prefix_terminal_ideal {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (A B : IdealSheafTowerWithProjections p I m E) (n : ℕ) (hlen : A.length = n)
    (hpre : A.IdealSheafTowerPrefix B) (hobj : B.obj n = A.obj A.length) :
    B.ideal n = (A.ideal A.length).comap (eqToHom hobj) := by
  subst hlen
  rw [hpre.ideal_eq A.length le_rfl]
  exact (comap_eq_to_hom_symm (hpre.obj_eq A.length le_rfl) (B.ideal A.length)).symm

theorem iterate_tower_ideal (hinv : IdealSheafLocusInvariance.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n ≤ ideal_sheaf_invariant hinv p I m E) :
    (invariant_ideal_tower hinv p I m E).ideal n =
      ((IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n).ideal
          (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n).length).comap
        (eqToHom (ideal_tower_object_eq_iterate hinv p I m E n hn)) := by
  have exists_square_parameter_configuration : ∀ j < n, IdealSheafTowerWithProjections.tower_admissible
      (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) j) :=
    fun j hj => iterate_tower_admissible hinv p I m E j (lt_of_lt_of_le hj hn)
  have hlen : (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n).length = n := by
    rw [iterate_tower_length hinv (ideal_sheaf_tower p I m E) n exists_square_parameter_configuration,
      ideal_sheaf_tower_length, Nat.zero_add]
  have hpre : (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n).IdealSheafTowerPrefix
      (invariant_ideal_tower hinv p I m E) := by
    rw [ideal_tower_eq_iterate]
    exact iterate_tower_prefix hinv (ideal_sheaf_tower p I m E) hn
  exact prefix_terminal_ideal
    (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n)
    (invariant_ideal_tower hinv p I m E) n hlen hpre (ideal_tower_object_eq_iterate hinv p I m E n hn)

private theorem comap_eq_to_hom_self_1 {Y : Scheme.{u}} (q : Y = Y) (Z : Y.IdealSheafData) :
    Z.comap (eqToHom q) = Z := by
  simp

private theorem map_comap_eq_to_hom_self {Y : Scheme.{u}} (q : Y = Y) (L : List Y.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom q)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ih, comap_eq_to_hom_self_1]

private theorem comap_eq_to_hom_trans_1 {A B C : Scheme.{u}} (hAB : A = B) (hBC : B = C) (hAC : A = C)
    (D : C.IdealSheafData) :
    (D.comap (eqToHom hBC)).comap (eqToHom hAB) = D.comap (eqToHom hAC) := by
  cases hAB
  cases hBC
  simp only [comap_eq_to_hom_self_1]

private theorem comap_list_eq_to_hom_trans {A B C : Scheme.{u}} (hAB : A = B) (hBC : B = C)
    (hAC : A = C) (L : List C.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap (eqToHom hAB))
        (List.map (fun D : C.IdealSheafData => D.comap (eqToHom hBC)) L)
      = List.map (fun D : C.IdealSheafData => D.comap (eqToHom hAC)) L := by
  induction L with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih, comap_eq_to_hom_trans_1 hAB hBC hAC]

private theorem transform_ideal_of_le (hinv : IdealSheafLocusInvariance.{u})
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : IdealSheafTowerWithProjections p I m E) (h : IdealSheafTowerWithProjections.tower_admissible s) (i : ℕ) (hi : i ≤ s.length)
    (ho : (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv s).obj i = s.obj i) :
    (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv s).boundary i =
      List.map (fun D => D.comap (eqToHom ho)) (s.boundary i) := by
  have key : ∀ d : IdealSheafTowerWithProjections p I m E,
      d = s.append_reindexed_tower_maps (IdealSheafTowerWithProjections.tower_from_last_stage s h) hinv →
      ∀ ho' : d.obj i = s.obj i,
        d.boundary i = List.map (fun D => D.comap (eqToHom ho')) (s.boundary i) := by
    rintro d rfl ho'
    refine Eq.trans
      (IdealSheafTowerWithProjections.append_tower_boundary s (IdealSheafTowerWithProjections.tower_from_last_stage s h) hinv i) ?_
    exact IdealSheafTowerWithProjections.extend_boundary_of_le s (IdealSheafTowerWithProjections.tower_from_last_stage s h) hi
  exact key (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv s)
    (IdealSheafTowerWithProjections.transform_tower_eq_append hinv s h) ho

private theorem iterate_admissible_prefix (hinv : IdealSheafLocusInvariance.{u})
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : IdealSheafTowerWithProjections p I m E) (i : ℕ) (hi : i ≤ s.length) (d : ℕ) :
    (∀ j < d, IdealSheafTowerWithProjections.tower_admissible (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s j)) →
      ∀ ho : (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s d).obj i = s.obj i,
        (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s d).boundary i =
          List.map (fun D => D.comap (eqToHom ho)) (s.boundary i) := by
  induction d with
  | zero =>
      intro _ ho
      exact (map_comap_eq_to_hom_self ho (s.boundary i)).symm
  | succ d ih =>
      intro exists_square_parameter_configuration ho
      have h2 : IdealSheafTowerWithProjections.tower_admissible (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s d) :=
        exists_square_parameter_configuration d (Nat.lt_succ_self d)
      have hlen : (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s d).length = s.length + d :=
        iterate_tower_length hinv s d (fun j hj => exists_square_parameter_configuration j (Nat.lt_succ_of_lt hj))
      have hi' : i ≤ (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s d).length := by omega
      have h_loc_24576 : (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv
            (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s d)).obj i
          = (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s d).obj i :=
        transform_tower_obj hinv (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s d) i hi'
      have h_loc_1733 : (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s d).obj i = s.obj i :=
        Eq.trans h_loc_24576.symm ho
      have h_loc_14307 := transform_ideal_of_le hinv
        (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv s d) h2 i hi' h_loc_24576
      have h_le_3601 := ih (fun j hj => exists_square_parameter_configuration j (Nat.lt_succ_of_lt hj)) h_loc_1733
      exact Eq.trans h_loc_14307
        (Eq.trans (congrArg (List.map (fun D => D.comap (eqToHom h_loc_24576))) h_le_3601)
          (comap_list_eq_to_hom_trans h_loc_24576 h_loc_1733 ho (s.boundary i)))

private theorem boundary_transport_of_length
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (d t : IdealSheafTowerWithProjections p I m E) (n L : ℕ) (hL : L = n)
    (hb : ∀ ho : d.obj n = t.obj n,
      d.boundary n = List.map (fun D => D.comap (eqToHom ho)) (t.boundary n))
    (H : d.obj n = t.obj L) :
    d.boundary n = List.map (fun D => D.comap (eqToHom H)) (t.boundary L) := by
  subst hL
  exact hb H

theorem tower_boundary_eq_map_comap (hinv : IdealSheafLocusInvariance.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n ≤ ideal_sheaf_invariant hinv p I m E) :
    (invariant_ideal_tower hinv p I m E).boundary n =
      List.map (fun D => D.comap (eqToHom (ideal_tower_object_eq_iterate hinv p I m E n hn)))
        ((IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n).boundary
          (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n).length) := by
  have h_lt_1179 : ∀ j < n, IdealSheafTowerWithProjections.tower_admissible
      (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) j) :=
    fun j hj => iterate_tower_admissible hinv p I m E j (lt_of_lt_of_le hj hn)
  have hlen : (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n).length = n := by
    rw [iterate_tower_length hinv (ideal_sheaf_tower p I m E) n h_lt_1179,
      ideal_sheaf_tower_length, Nat.zero_add]
  have h1 : n + (ideal_sheaf_invariant hinv p I m E - n) = ideal_sheaf_invariant hinv p I m E := by omega
  have hseq : invariant_ideal_tower hinv p I m E =
      IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv
        (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n)
        (ideal_sheaf_invariant hinv p I m E - n) := by
    have h2 : IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E)
        (n + (ideal_sheaf_invariant hinv p I m E - n))
        = IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv
            (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n)
            (ideal_sheaf_invariant hinv p I m E - n) :=
      iterate_tower_add hinv (ideal_sheaf_tower p I m E) n (ideal_sheaf_invariant hinv p I m E - n)
    rw [h1] at h2
    exact Eq.trans (ideal_tower_eq_iterate hinv p I m E) h2
  have h_lt_1060 : ∀ j < ideal_sheaf_invariant hinv p I m E - n, IdealSheafTowerWithProjections.tower_admissible
      (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv
        (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n) j) := by
    intro j hj
    have h3 : IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv
        (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n) j
        = IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) (n + j) :=
      (iterate_tower_add hinv (ideal_sheaf_tower p I m E) n j).symm
    rw [h3]
    exact iterate_tower_admissible hinv p I m E (n + j) (by omega)
  have key : ∀ d : IdealSheafTowerWithProjections p I m E,
      d = IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv
            (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n)
            (ideal_sheaf_invariant hinv p I m E - n) →
      ∀ ho : d.obj n = (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n).obj n,
        d.boundary n = List.map (fun D => D.comap (eqToHom ho))
          ((IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n).boundary n) := by
    rintro d rfl ho
    exact iterate_admissible_prefix hinv
      (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n) n (by omega)
      (ideal_sheaf_invariant hinv p I m E - n) h_lt_1060 ho
  exact boundary_transport_of_length (invariant_ideal_tower hinv p I m E)
    (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n) n
    (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n).length hlen
    (key (invariant_ideal_tower hinv p I m E) hseq) (ideal_tower_object_eq_iterate hinv p I m E n hn)

private theorem append_prefix_boundary {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (s : IdealSheafTowerWithProjections p I m E)
    (t : IdealSheafTowerWithProjections (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IdealSheafLocusInvariance.{u}) (i : ℕ) :
    (s.append_reindexed_tower_maps t hinv).center i = (s.initial_scheme_tower t).center i :=
  rfl

private theorem transform_boundary_of_le {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IdealSheafLocusInvariance.{u})
    (d : IdealSheafTowerWithProjections p I m E) (i : ℕ) (hi : i < d.length)
    (e : (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv d).obj i = d.obj i) :
    (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv d).center i = (d.center i).comap (eqToHom e) := by
  by_cases h : IdealSheafTowerWithProjections.tower_admissible d
  · have key : ∀ D : IdealSheafTowerWithProjections p I m E,
        D = d.append_reindexed_tower_maps (IdealSheafTowerWithProjections.tower_from_last_stage d h) hinv →
        ∀ lie_derivation_defects : D.obj i = d.obj i, D.center i = (d.center i).comap (eqToHom lie_derivation_defects) := by
      rintro D rfl lie_derivation_defects
      refine Eq.trans
        (append_prefix_boundary d (IdealSheafTowerWithProjections.tower_from_last_stage d h) hinv i) ?_
      exact IdealSheafTowerWithProjections.append_center_of_lt_length d (IdealSheafTowerWithProjections.tower_from_last_stage d h) hi
    exact key (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv d)
      (IdealSheafTowerWithProjections.transform_tower_eq_append hinv d h) e
  · have hs : IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv d = d := by
      unfold IdealSheafTowerWithProjections.transform_ideal_sheaf_tower
      rw [dif_neg h]
    have key : ∀ D : IdealSheafTowerWithProjections p I m E, D = d →
        ∀ lie_derivation_defects : D.obj i = d.obj i, D.center i = (d.center i).comap (eqToHom lie_derivation_defects) := by
      rintro D rfl lie_derivation_defects
      exact (comap_eq_to_hom_self_1 lie_derivation_defects _).symm
    exact key (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv d) hs e

private theorem iterate_boundary_of_le {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IdealSheafLocusInvariance.{u})
    (d : IdealSheafTowerWithProjections p I m E) (i : ℕ) (hi : i < d.length) (j : ℕ) :
    ∀ e : (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv d j).obj i = d.obj i,
      (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv d j).center i = (d.center i).comap (eqToHom e) := by
  induction j with
  | zero =>
      intro e
      exact (comap_eq_to_hom_self_1 e (d.center i)).symm
  | succ j ih =>
      intro e
      have e2 : (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv d j).obj i = d.obj i :=
        (iterate_tower_extends hinv d j).2 i (le_of_lt hi)
      have hij : i < (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv d j).length :=
        lt_of_lt_of_le hi (iterate_tower_extends hinv d j).1
      have e1 : (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv
            (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv d j)).obj i
          = (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv d j).obj i :=
        transform_tower_obj hinv (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv d j) i (le_of_lt hij)
      refine Eq.trans
        (transform_boundary_of_le hinv (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv d j) i hij e1) ?_
      rw [ih e2]
      exact comap_eq_to_hom_trans_1 e1 e2 e (d.center i)

private theorem transform_terminal_boundary {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IdealSheafLocusInvariance.{u})
    (d : IdealSheafTowerWithProjections p I m E) (h : IdealSheafTowerWithProjections.tower_admissible d) (i : ℕ) (hi : i = d.length)
    (e : (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv d).obj i = d.obj d.length) :
    (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv d).center i =
      (IdealSheafTowerWithProjections.terminal_ideal_sheaf_2 d).comap (eqToHom e) := by
  subst hi
  have key : ∀ D : IdealSheafTowerWithProjections p I m E,
      D = d.append_reindexed_tower_maps (IdealSheafTowerWithProjections.tower_from_last_stage d h) hinv →
      ∀ lie_derivation_defects : D.obj d.length = d.obj d.length,
        D.center d.length = (IdealSheafTowerWithProjections.terminal_ideal_sheaf_2 d).comap (eqToHom lie_derivation_defects) := by
    rintro D rfl lie_derivation_defects
    have hc : (d.initial_scheme_tower (IdealSheafTowerWithProjections.tower_from_last_stage d h)).obj d.length
        = d.obj d.length :=
      IdealSheafTowerWithProjections.extend_obj_of_le_length d (IdealSheafTowerWithProjections.tower_from_last_stage d h) (le_refl d.length)
    have spe_100 : (d.initial_scheme_tower (IdealSheafTowerWithProjections.tower_from_last_stage d h)).obj d.length
        = (IdealSheafTowerWithProjections.tower_from_last_stage d h).obj 0 :=
      hc.trans (IdealSheafTowerWithProjections.restart_tower_obj_zero d h).symm
    have s1 : (d.append_reindexed_tower_maps (IdealSheafTowerWithProjections.tower_from_last_stage d h) hinv).center d.length
        = (((IdealSheafTowerWithProjections.tower_from_last_stage d h).center 0).comap
            (IdealSheafTowerWithProjections.tower_from_last_stage d h).isoZero.inv).comap (eqToHom hc) :=
      IdealSheafTowerWithProjections.append_center_at_length_2 d (IdealSheafTowerWithProjections.tower_from_last_stage d h)
    have s2 : (((IdealSheafTowerWithProjections.tower_from_last_stage d h).center 0).comap
            (IdealSheafTowerWithProjections.tower_from_last_stage d h).isoZero.inv).comap (eqToHom hc)
        = (((IdealSheafTowerWithProjections.tower_from_last_stage d h).center 0).comap
            (eqToHom (IdealSheafTowerWithProjections.restart_tower_obj_zero d h).symm)).comap (eqToHom hc) := by
      rw [IdealSheafTowerWithProjections.last_stage_iso_zero_inv]
    have mul_vec_eq_zero_of_det_ne_zero : (((IdealSheafTowerWithProjections.tower_from_last_stage d h).center 0).comap
                 (eqToHom (IdealSheafTowerWithProjections.restart_tower_obj_zero d h).symm)).comap (eqToHom hc)
        = ((IdealSheafTowerWithProjections.tower_from_last_stage d h).center 0).comap (eqToHom spe_100) :=
      comap_eq_to_hom_trans_1 hc (IdealSheafTowerWithProjections.restart_tower_obj_zero d h).symm spe_100
        ((IdealSheafTowerWithProjections.tower_from_last_stage d h).center 0)
    have determinant_product_equations_of_pos : ((IdealSheafTowerWithProjections.tower_from_last_stage d h).center 0).comap (eqToHom spe_100)
        = (IdealSheafTowerWithProjections.terminal_ideal_sheaf_2 d).comap (eqToHom lie_derivation_defects) := by
      rw [IdealSheafTowerWithProjections.last_stage_center_zero]
      rfl
    exact s1.trans (s2.trans (mul_vec_eq_zero_of_det_ne_zero.trans determinant_product_equations_of_pos))
  exact key (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv d)
    (IdealSheafTowerWithProjections.transform_tower_eq_append hinv d h) e

private theorem admissible_tower_extension {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IdealSheafLocusInvariance.{u})
    (d : IdealSheafTowerWithProjections p I m E) (n : ℕ) (hlen : d.length = n)
    (h : IdealSheafTowerWithProjections.tower_admissible d) (r : ℕ) (D : IdealSheafTowerWithProjections p I m E)
    (hD : D = IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv d) r)
    (lie_derivation_defects : D.obj n = d.obj d.length) :
    D.center n = (IdealSheafTowerWithProjections.terminal_ideal_sheaf_2 d).comap (eqToHom lie_derivation_defects) := by
  subst hD
  have level_ne_one : (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv d).length = n + 1 := by
    rw [IdealSheafTowerWithProjections.transform_tower_length hinv d h, hlen]
  have hn1 : n < (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv d).length := by omega
  have e1 : (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv
        (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv d) r).obj n
      = (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv d).obj n :=
    (iterate_tower_extends hinv (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv d) r).2 n
      (le_of_lt hn1)
  have h_loc_17570 : (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv d).obj n = d.obj d.length :=
    (transform_tower_obj hinv d n (le_of_eq hlen.symm)).trans (congrArg d.obj hlen.symm)
  rw [iterate_boundary_of_le hinv (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv d) n hn1 r e1,
    transform_terminal_boundary hinv d h n hlen.symm h_loc_17570]
  exact comap_eq_to_hom_trans_1 e1 h_loc_17570 lie_derivation_defects (IdealSheafTowerWithProjections.terminal_ideal_sheaf_2 d)

theorem tower_center_eq_terminal_ideal (hinv : IdealSheafLocusInvariance.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n < ideal_sheaf_invariant hinv p I m E) :
    (invariant_ideal_tower hinv p I m E).center n =
      (IdealSheafTowerWithProjections.terminal_ideal_sheaf_2
          (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n)).comap
        (eqToHom (ideal_tower_object_eq_iterate hinv p I m E n (Nat.le_of_lt hn))) := by
  have hlen : (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n).length = n := by
    have h := iterate_tower_length hinv (ideal_sheaf_tower p I m E) n
      (fun j hj => iterate_tower_admissible hinv p I m E j (lt_trans hj hn))
    rw [ideal_sheaf_tower_length, Nat.zero_add] at h
    exact h
  have exists_square_parameter_configuration : IdealSheafTowerWithProjections.tower_admissible
      (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n) :=
    iterate_tower_admissible hinv p I m E n hn
  have hsplit : ideal_sheaf_invariant hinv p I m E
      = (n + 1) + (ideal_sheaf_invariant hinv p I m E - (n + 1)) := by
    omega
  have h1 : IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E)
        (ideal_sheaf_invariant hinv p I m E)
      = IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E)
          ((n + 1) + (ideal_sheaf_invariant hinv p I m E - (n + 1))) := by
    rw [← hsplit]
  have hseq : invariant_ideal_tower hinv p I m E =
      IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv
        (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv
          (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n))
        (ideal_sheaf_invariant hinv p I m E - (n + 1)) := by
    rw [ideal_tower_eq_iterate, h1,
      iterate_tower_add hinv (ideal_sheaf_tower p I m E) (n + 1)
        (ideal_sheaf_invariant hinv p I m E - (n + 1)),
      IdealSheafTowerWithProjections.iterate_tower_succ]
  exact admissible_tower_extension hinv
    (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv (ideal_sheaf_tower p I m E) n) n
    hlen exists_square_parameter_configuration (ideal_sheaf_invariant hinv p I m E - (n + 1)) (invariant_ideal_tower hinv p I m E) hseq
    (ideal_tower_object_eq_iterate hinv p I m E n (Nat.le_of_lt hn))

end h_arg_8269

namespace IdealSheafTowerWithProjections

section specialization_growth_condition_1

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def ideal_tower_invariant (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E) : ℕ :=
  sInf {n : ℕ | tower_locus_invariance hinv s n}

theorem tower_invariant_eq_sinf (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E) :
    ideal_tower_invariant hinv s = sInf {n : ℕ | tower_locus_invariance hinv s n} :=
  rfl

def advance_ideal_tower (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E) :
    IdealSheafTowerWithProjections p I m E :=
  iterate_ideal_sheaf_tower hinv s (ideal_tower_invariant hinv s)

theorem final_tower_eq_iterate (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E) :
    advance_ideal_tower hinv s = iterate_ideal_sheaf_tower hinv s (ideal_tower_invariant hinv s) :=
  rfl

theorem not_admissible_of_terminal_top (s : IdealSheafTowerWithProjections p I m E)
    (h : terminal_ideal_sheaf_2 s = ⊤) : ¬ tower_admissible s :=
  fun hs => hs.1 h

theorem invariant_zero_of_not_admissible (hinv : IdealSheafLocusInvariance.{u})
    (s : IdealSheafTowerWithProjections p I m E) (h : ¬ tower_admissible s) : ideal_tower_invariant hinv s = 0 := by
  have h0 : tower_locus_invariance hinv s 0 := (tower_invariance_iff_not_admissible hinv s 0).mpr h
  show sInf {n : ℕ | tower_locus_invariance hinv s n} = 0
  exact Nat.le_zero.mp (Nat.sInf_le h0)

theorem step_eq_self_of_not_admissible (hinv : IdealSheafLocusInvariance.{u})
    (s : IdealSheafTowerWithProjections p I m E) (h : ¬ tower_admissible s) : advance_ideal_tower hinv s = s := by
  have h0 : ideal_tower_invariant hinv s = 0 := invariant_zero_of_not_admissible hinv s h
  show iterate_ideal_sheaf_tower hinv s (ideal_tower_invariant hinv s) = s
  rw [h0, iterate_ideal_sheaf_tower_zero]

theorem tower_eq_self_of_terminal_top (hinv : IdealSheafLocusInvariance.{u})
    (s : IdealSheafTowerWithProjections p I m E) (h : terminal_ideal_sheaf_2 s = ⊤) : advance_ideal_tower hinv s = s :=
  step_eq_self_of_not_admissible hinv s (not_admissible_of_terminal_top s h)

private theorem iterate_transform_eq_succ (hinv : IdealSheafLocusInvariance.{u})
    (s : IdealSheafTowerWithProjections p I m E) (j : ℕ) :
    iterate_ideal_sheaf_tower hinv (transform_ideal_sheaf_tower hinv s) j = iterate_ideal_sheaf_tower hinv s (j + 1) := by
  induction j with
  | zero =>
      show transform_ideal_sheaf_tower hinv s = iterate_ideal_sheaf_tower hinv s (0 + 1)
      rw [iterate_tower_succ, iterate_ideal_sheaf_tower_zero]
  | succ j ih =>
      have h1 : iterate_ideal_sheaf_tower hinv (transform_ideal_sheaf_tower hinv s) (j + 1)
          = transform_ideal_sheaf_tower hinv (iterate_ideal_sheaf_tower hinv (transform_ideal_sheaf_tower hinv s) j) :=
        iterate_tower_succ hinv (transform_ideal_sheaf_tower hinv s) j
      have h2 : iterate_ideal_sheaf_tower hinv s (j + 1 + 1)
          = transform_ideal_sheaf_tower hinv (iterate_ideal_sheaf_tower hinv s (j + 1)) :=
        iterate_tower_succ hinv s (j + 1)
      rw [h1, h2, ih]

private theorem transform_locus_invariance_iff (hinv : IdealSheafLocusInvariance.{u})
    (s : IdealSheafTowerWithProjections p I m E) (j : ℕ) :
    tower_locus_invariance hinv (transform_ideal_sheaf_tower hinv s) j ↔ tower_locus_invariance hinv s (j + 1) := by
  have e1 : iterate_ideal_sheaf_tower hinv (transform_ideal_sheaf_tower hinv s) (j + 1)
      = iterate_ideal_sheaf_tower hinv s (j + 1 + 1) :=
    iterate_transform_eq_succ hinv s (j + 1)
  have e2 : iterate_ideal_sheaf_tower hinv (transform_ideal_sheaf_tower hinv s) j
      = iterate_ideal_sheaf_tower hinv s (j + 1) := iterate_transform_eq_succ hinv s j
  show (iterate_ideal_sheaf_tower hinv (transform_ideal_sheaf_tower hinv s) (j + 1)).length
      = (iterate_ideal_sheaf_tower hinv (transform_ideal_sheaf_tower hinv s) j).length ↔
    (iterate_ideal_sheaf_tower hinv s (j + 1 + 1)).length = (iterate_ideal_sheaf_tower hinv s (j + 1)).length
  rw [e1, e2]

theorem final_tower_transform (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E)
    (h : tower_admissible s) (hex : ∃ n : ℕ, tower_locus_invariance hinv s n) :
    advance_ideal_tower hinv s = advance_ideal_tower hinv (transform_ideal_sheaf_tower hinv s) := by
  have hmem : tower_locus_invariance hinv s (ideal_tower_invariant hinv s) := Nat.sInf_mem hex
  have eva_108 : ideal_tower_invariant hinv s ≠ 0 := by
    intro h0
    have h1 : ¬ tower_admissible (iterate_ideal_sheaf_tower hinv s (ideal_tower_invariant hinv s)) :=
      (tower_invariance_iff_not_admissible hinv s (ideal_tower_invariant hinv s)).mp hmem
    rw [h0] at h1
    exact h1 h
  have hN : ideal_tower_invariant hinv s = (ideal_tower_invariant hinv s - 1) + 1 := by omega
  have h_loc_11548 : tower_locus_invariance hinv s ((ideal_tower_invariant hinv s - 1) + 1) := by
    rw [← hN]
    exact hmem
  have h_loc_12910 : tower_locus_invariance hinv (transform_ideal_sheaf_tower hinv s) (ideal_tower_invariant hinv s - 1) :=
    (transform_locus_invariance_iff hinv s (ideal_tower_invariant hinv s - 1)).mpr h_loc_11548
  have h_le_3549 : ideal_tower_invariant hinv (transform_ideal_sheaf_tower hinv s) ≤ ideal_tower_invariant hinv s - 1 :=
    Nat.sInf_le h_loc_12910
  have h_exists_9 : ∃ j : ℕ, tower_locus_invariance hinv (transform_ideal_sheaf_tower hinv s) j :=
    ⟨ideal_tower_invariant hinv s - 1, h_loc_12910⟩
  have h_mem_378 : tower_locus_invariance hinv (transform_ideal_sheaf_tower hinv s) (ideal_tower_invariant hinv (transform_ideal_sheaf_tower hinv s)) :=
    Nat.sInf_mem h_exists_9
  have h_loc_5527 : tower_locus_invariance hinv s (ideal_tower_invariant hinv (transform_ideal_sheaf_tower hinv s) + 1) :=
    (transform_locus_invariance_iff hinv s (ideal_tower_invariant hinv (transform_ideal_sheaf_tower hinv s))).mp
      h_mem_378
  have h_loc_10168 : ideal_tower_invariant hinv s ≤ ideal_tower_invariant hinv (transform_ideal_sheaf_tower hinv s) + 1 :=
    Nat.sInf_le h_loc_5527
  have h_loc_5482 : ideal_tower_invariant hinv (transform_ideal_sheaf_tower hinv s) = ideal_tower_invariant hinv s - 1 := by omega
  show iterate_ideal_sheaf_tower hinv s (ideal_tower_invariant hinv s)
      = iterate_ideal_sheaf_tower hinv (transform_ideal_sheaf_tower hinv s) (ideal_tower_invariant hinv (transform_ideal_sheaf_tower hinv s))
  rw [h_loc_5482, iterate_transform_eq_succ hinv s (ideal_tower_invariant hinv s - 1), ← hN]

theorem final_tower_append_last (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E)
    (h : tower_admissible s) (hex : ∃ n : ℕ, tower_locus_invariance hinv s n) :
    advance_ideal_tower hinv s = advance_ideal_tower hinv (s.append_reindexed_tower_maps (tower_from_last_stage s h) hinv) := by
  rw [← transform_tower_eq_append hinv s h]
  exact final_tower_transform hinv s h hex

theorem tower_prefix_of_invariant (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E) :
    s.IdealSheafTowerPrefix (advance_ideal_tower hinv s) := by
  rw [final_tower_eq_iterate]
  have h := iterate_tower_prefix hinv s (Nat.zero_le (ideal_tower_invariant hinv s))
  rwa [iterate_ideal_sheaf_tower_zero] at h

end specialization_growth_condition_1

end IdealSheafTowerWithProjections

section h_arg_9840

variable {k : Type u} [Field k] {X : Scheme.{u}}

theorem ideal_invariant_eq_tower_invariant (hinv : IdealSheafLocusInvariance.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    ideal_sheaf_invariant hinv p I m E =
      IdealSheafTowerWithProjections.ideal_tower_invariant hinv (ideal_sheaf_tower p I m E) :=
  rfl

theorem initial_tower_step_eq (hinv : IdealSheafLocusInvariance.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    invariant_ideal_tower hinv p I m E =
      IdealSheafTowerWithProjections.advance_ideal_tower hinv (ideal_sheaf_tower p I m E) :=
  rfl

theorem canonical_tower_invariance (hinv : IdealSheafLocusInvariance.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (h : IdealSheafTowerWithProjections.tower_admissible (ideal_sheaf_tower p I m E))
    (hex : ∃ n : ℕ, IdealSheafTowerWithProjections.tower_locus_invariance hinv (ideal_sheaf_tower p I m E) n) :
    invariant_ideal_tower hinv p I m E =
      IdealSheafTowerWithProjections.advance_ideal_tower hinv
        ((ideal_sheaf_tower p I m E).append_reindexed_tower_maps
          (IdealSheafTowerWithProjections.tower_from_last_stage (ideal_sheaf_tower p I m E) h) hinv) := by
  rw [initial_tower_step_eq]
  exact IdealSheafTowerWithProjections.final_tower_append_last hinv (ideal_sheaf_tower p I m E) h hex

theorem final_tower_of_not_admissible (hinv : IdealSheafLocusInvariance.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (h : ¬ IdealSheafTowerWithProjections.tower_admissible (ideal_sheaf_tower p I m E)) :
    invariant_ideal_tower hinv p I m E = ideal_sheaf_tower p I m E := by
  rw [initial_tower_step_eq]
  exact IdealSheafTowerWithProjections.step_eq_self_of_not_admissible hinv (ideal_sheaf_tower p I m E) h

theorem canonical_tower_eq_self_of_terminal_top (hinv : IdealSheafLocusInvariance.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (h : IdealSheafTowerWithProjections.terminal_ideal_sheaf_2 (ideal_sheaf_tower p I m E) = ⊤) :
    invariant_ideal_tower hinv p I m E = ideal_sheaf_tower p I m E :=
  final_tower_of_not_admissible hinv p I m E
    (IdealSheafTowerWithProjections.not_admissible_of_terminal_top (ideal_sheaf_tower p I m E) h)

end h_arg_9840

end SchemeGeometry_7

end
