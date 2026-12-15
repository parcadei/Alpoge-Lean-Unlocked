import Mathlib
import R.ExistsCommonNumberField_M94334
import R.IdealSheafImageEqKernel_M61719
import R.IdealSheafPullbackEqComap_M66304
import R.IdealMapEqKernel_M80447
import R.StageStructureEq_M37177
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.TransitionSuccEqComp_M05136
import R.HomCongruenceOfTraceNondegenerate_M31313

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

def subscheme_iso_of_eq {V : Scheme.{u}} {I J : V.IdealSheafData} (h : I = J) :
    I.subscheme ≅ J.subscheme :=
  eqToIso (congrArg (fun K : V.IdealSheafData => K.subscheme) h)

@[reassoc (attr := simp)]
theorem subscheme_iso_hom_inclusion {V : Scheme.{u}} {I J : V.IdealSheafData} (h : I = J) :
    (subscheme_iso_of_eq h).hom ≫ J.subschemeι = I.subschemeι := by
  subst h
  simp [subscheme_iso_of_eq]

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]

structure AffineModelClosedImmersion (S S' : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) where
  scheme_map : S.base_scheme ⟶ S'.base_scheme
  is_closed_immersion_3 : AlgebraicGeometry.IsClosedImmersion scheme_map
  embedding_comp : S.emb ≫ scheme_map = S'.emb
  coeff_nat_abs_sum_eq_of_support_subset : S.sum_nat_abs_coeff_le = S'.sum_nat_abs_coeff_le
  matrix_period_point : ∀ i : ℕ, i ≤ S'.sum_nat_abs_coeff_le → (S.hom_congruence_of_trace_nondegenerate i ⟶ S'.hom_congruence_of_trace_nondegenerate i)
  stage_is_closed_immersion :
    ∀ (i : ℕ) (hi : i ≤ S'.sum_nat_abs_coeff_le), AlgebraicGeometry.IsClosedImmersion (matrix_period_point i hi)
  zero_stage_compatibility :
    matrix_period_point 0 (Nat.zero_le _) ≫ S'.blowup_sequence_1.isoZero.hom =
      S.blowup_sequence_1.isoZero.hom ≫ scheme_map
  successor_stage_compatibility :
    ∀ (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le),
      matrix_period_point (i + 1) hi ≫ S'.transition_morphism i = S.transition_morphism i ≫ matrix_period_point i hi.le
  stage_ideal_pullback :
    ∀ (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le),
      S'.stage_ideal_sheaf_2 i = ideal_sheaf_image_1 (matrix_period_point i hi.le) (S.stage_ideal_sheaf_2 i)
  successive_stage_condition :
    ∀ (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le),
      (matrix_period_point (i + 1) hi).ker =
        transform_ideal_sheaf (S'.transition_morphism i) (S'.stage_ideal_sheaf_2 i) (matrix_period_point i hi.le).ker

namespace AffineModelClosedImmersion

section Basic

variable {S S' : AffineSchemeModel k Y self_adjoint_lie_projection_reindex}

instance closed_immersion_scheme_map (P : AffineModelClosedImmersion S S') :
    AlgebraicGeometry.IsClosedImmersion P.scheme_map :=
  P.is_closed_immersion_3

instance closed_immersion_stage_map (P : AffineModelClosedImmersion S S') (i : ℕ) (hi : i ≤ S'.sum_nat_abs_coeff_le) :
    AlgebraicGeometry.IsClosedImmersion (P.matrix_period_point i hi) :=
  P.stage_is_closed_immersion i hi

theorem stage_bound_of_closed_immersion (P : AffineModelClosedImmersion S S') {i : ℕ} (hi : i ≤ S'.sum_nat_abs_coeff_le) : i ≤ S.sum_nat_abs_coeff_le :=
  hi.trans_eq P.coeff_nat_abs_sum_eq_of_support_subset.symm

end Basic

section h_arg_12441

variable (S S' : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (f : S.base_scheme ⟶ S'.base_scheme)
  [AlgebraicGeometry.IsClosedImmersion f]

private theorem stage_map_closed_immersion
    (h : blowup_sequences_compatible f S.blowup_sequence_1 S'.blowup_sequence_1) (i : ℕ) (hi : i ≤ S'.sum_nat_abs_coeff_le) :
    AlgebraicGeometry.IsClosedImmersion (h.2.choose i (hi.trans_eq h.1.symm)) :=
  h.2.choose_spec.1 i (hi.trans_eq h.1.symm)

private theorem stage_map_zero_commutes
    (h : blowup_sequences_compatible f S.blowup_sequence_1 S'.blowup_sequence_1) :
    h.2.choose 0 ((Nat.zero_le S'.sum_nat_abs_coeff_le).trans_eq h.1.symm) ≫ S'.blowup_sequence_1.isoZero.hom =
      S.blowup_sequence_1.isoZero.hom ≫ f := by
  exact h.2.choose_spec.2.1

private theorem stage_map_transition_commutes
    (h : blowup_sequences_compatible f S.blowup_sequence_1 S'.blowup_sequence_1) (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le) :
    h.2.choose (i + 1) (hi.trans_eq h.1.symm) ≫ S'.transition_morphism i =
      S.transition_morphism i ≫ h.2.choose i (hi.le.trans_eq h.1.symm) :=
  h.2.choose_spec.2.2.1 i (hi.trans_eq h.1.symm)

private theorem stage_ideal_eq_image
    (h : blowup_sequences_compatible f S.blowup_sequence_1 S'.blowup_sequence_1) (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le) :
    S'.stage_ideal_sheaf_2 i =
      ideal_sheaf_image_1 (h.2.choose i (hi.le.trans_eq h.1.symm)) (S.stage_ideal_sheaf_2 i) :=
  h.2.choose_spec.2.2.2.1 i (hi.trans_eq h.1.symm)

private theorem pullback_stage_ideal_le_kernel
    (h : blowup_sequences_compatible f S.blowup_sequence_1 S'.blowup_sequence_1) (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le) :
    (h.2.choose (i + 1) (hi.trans_eq h.1.symm)).ker =
      transform_ideal_sheaf (S'.transition_morphism i) (S'.stage_ideal_sheaf_2 i)
        (h.2.choose i (hi.le.trans_eq h.1.symm)).ker :=
  h.2.choose_spec.2.2.2.2 i (hi.trans_eq h.1.symm)

def closed_immersion_of_sequence (h_loc_6245 : S.emb ≫ f = S'.emb)
    (h : blowup_sequences_compatible f S.blowup_sequence_1 S'.blowup_sequence_1) : AffineModelClosedImmersion S S' where
  scheme_map := f
  is_closed_immersion_3 := inferInstance
  embedding_comp := h_loc_6245
  coeff_nat_abs_sum_eq_of_support_subset := h.1
  matrix_period_point := fun i hi => h.2.choose i (hi.trans_eq h.1.symm)
  stage_is_closed_immersion := fun i hi => stage_map_closed_immersion S S' f h i hi
  zero_stage_compatibility := stage_map_zero_commutes S S' f h
  successor_stage_compatibility := fun i hi => stage_map_transition_commutes S S' f h i hi
  stage_ideal_pullback := fun i hi => stage_ideal_eq_image S S' f h i hi
  successive_stage_condition := fun i hi => pullback_stage_ideal_le_kernel S S' f h i hi

theorem induced_sequence_map_base (h_loc_6245 : S.emb ≫ f = S'.emb)
    (h : blowup_sequences_compatible f S.blowup_sequence_1 S'.blowup_sequence_1) :
    (closed_immersion_of_sequence S S' f h_loc_6245 h).scheme_map = f := rfl

end h_arg_12441

section boundary_section_condition

variable {S S' : AffineSchemeModel k Y self_adjoint_lie_projection_reindex}

private theorem stage_ideal_map_eq {T T' : AffineSchemeModel k Y self_adjoint_lie_projection_reindex}
    (P : AffineModelClosedImmersion T T') (i : ℕ) :
    ∀ hi : i ≤ T'.sum_nat_abs_coeff_le, (T.stage_ideal_sheaf_3 i).map (P.matrix_period_point i hi) = T'.stage_ideal_sheaf_3 i := by
  induction i with
  | zero =>
    intro hi
    have key : T.blowup_sequence_1.isoZero.inv ≫ P.matrix_period_point 0 hi
        = P.scheme_map ≫ T'.blowup_sequence_1.isoZero.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← P.zero_stage_compatibility, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have hcomp : (T.emb ≫ T.blowup_sequence_1.isoZero.inv) ≫ P.matrix_period_point 0 hi
        = T'.emb ≫ T'.blowup_sequence_1.isoZero.inv := by
      rw [Category.assoc, key, ← Category.assoc, P.embedding_comp]
    rw [AffineSchemeModel.image_ideal_zero, AffineSchemeModel.image_ideal_zero, ← Scheme.Hom.ker_comp, hcomp]
  | succ n ih =>
    intro hi
    have hn : n < T'.sum_nat_abs_coeff_le := Nat.lt_of_succ_le hi
    have : AlgebraicGeometry.IsNoetherian (T.hom_congruence_of_trace_nondegenerate (n + 1)) :=
      T.stage_is_noetherian (n + 1) (P.stage_bound_of_closed_immersion hi)
    have : AlgebraicGeometry.IsNoetherian (T'.hom_congruence_of_trace_nondegenerate (n + 1)) :=
      T'.stage_is_noetherian (n + 1) hi
    have hsq : P.matrix_period_point (n + 1) hi ≫ T'.transition_morphism n = T.transition_morphism n ≫ P.matrix_period_point n hn.le :=
      P.successor_stage_compatibility n hn
    have h_exists_50 : (T.stage_ideal_sheaf_2 n).map (P.matrix_period_point n hn.le) = T'.stage_ideal_sheaf_2 n := by
      rw [ideal_map_eq_kernel, P.stage_ideal_pullback n hn, ideal_sheaf_image_eq_kernel]
    have exists_det_difference_representation : Scheme.Hom.ker (P.matrix_period_point (n + 1) hi)
        = transform_ideal_sheaf (T'.transition_morphism n) ((T.stage_ideal_sheaf_2 n).map (P.matrix_period_point n hn.le))
            (Scheme.Hom.ker (P.matrix_period_point n hn.le)) := by
      rw [h_exists_50]
      exact P.successive_stage_condition n hn
    have h_loc_3471 := closed_immersion_square_ideal_image (P.matrix_period_point n hn.le)
      (T.stage_ideal_sheaf_2 n) (T.stage_ideal_sheaf_3 n) (T.transition_morphism n) (T'.transition_morphism n)
      (P.matrix_period_point (n + 1) hi) hsq exists_det_difference_representation
    rw [AffineSchemeModel.stage_ideal_succ, AffineSchemeModel.stage_ideal_succ, h_loc_3471, ih hn.le, h_exists_50]

theorem exists_stage_iso_over_base (P : AffineModelClosedImmersion S S') (i : ℕ) (hi : i ≤ S'.sum_nat_abs_coeff_le) :
    ∃ e : S.indexed_scheme i ≅ S'.indexed_scheme i,
      e.hom ≫ S'.stage_morphism i = S.stage_morphism i ≫ P.matrix_period_point i hi := by
  have is_unit_of_matrix_base_change := stage_ideal_map_eq P i hi
  have hA : Scheme.Hom.ker (S.stage_morphism i) = S.stage_ideal_sheaf_3 i := by
    rw [S.stage_morphism_eq_subscheme_inclusion]
    exact Scheme.IdealSheafData.ker_subschemeι _
  have hA' : Scheme.Hom.ker (S'.stage_morphism i) = S'.stage_ideal_sheaf_3 i := by
    rw [S'.stage_morphism_eq_subscheme_inclusion]
    exact Scheme.IdealSheafData.ker_subschemeι _
  have : AlgebraicGeometry.IsClosedImmersion (S.stage_morphism i ≫ P.matrix_period_point i hi) := inferInstance
  have exists_det_difference_representation : Scheme.Hom.ker (S'.stage_morphism i) = Scheme.Hom.ker (S.stage_morphism i ≫ P.matrix_period_point i hi) := by
    rw [Scheme.Hom.ker_comp, hA, hA', is_unit_of_matrix_base_change]
  have := AlgebraicGeometry.IsClosedImmersion.isIso_lift (S'.stage_morphism i)
    (S.stage_morphism i ≫ P.matrix_period_point i hi) exists_det_difference_representation
  refine ⟨asIso (AlgebraicGeometry.IsClosedImmersion.lift (S'.stage_morphism i)
    (S.stage_morphism i ≫ P.matrix_period_point i hi) (le_of_eq exists_det_difference_representation)), ?_⟩
  rw [asIso_hom, AlgebraicGeometry.IsClosedImmersion.lift_fac]

def indexed_scheme_iso (P : AffineModelClosedImmersion S S') (i : ℕ) (hi : i ≤ S'.sum_nat_abs_coeff_le) :
    S.indexed_scheme i ≅ S'.indexed_scheme i :=
  (P.exists_stage_iso_over_base i hi).choose

@[reassoc (attr := simp)]
theorem stage_iso_naturality (P : AffineModelClosedImmersion S S') (i : ℕ) (hi : i ≤ S'.sum_nat_abs_coeff_le) :
    (P.indexed_scheme_iso i hi).hom ≫ S'.stage_morphism i = S.stage_morphism i ≫ P.matrix_period_point i hi :=
  (P.exists_stage_iso_over_base i hi).choose_spec

@[reassoc]
theorem stage_iso_transition (P : AffineModelClosedImmersion S S') (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le) :
    (P.indexed_scheme_iso (i + 1) hi).hom ≫ S'.stage_transition i =
      S.stage_transition i ≫ (P.indexed_scheme_iso i hi.le).hom := by
  have hmono : Mono (S'.stage_morphism i) := by
    rw [AffineSchemeModel.stage_morphism_eq_subscheme_inclusion]
    infer_instance
  rw [← cancel_mono (S'.stage_morphism i)]
  simp only [Category.assoc]
  rw [stage_iso_naturality P i hi.le, AffineSchemeModel.transition_comp_stage S' i, ← Category.assoc,
    stage_iso_naturality P (i + 1) hi, Category.assoc, P.successor_stage_compatibility i hi,
    ← Category.assoc, ← AffineSchemeModel.transition_comp_stage S i, Category.assoc]

theorem stage_iso_zero_commutes (P : AffineModelClosedImmersion S S') :
    (P.indexed_scheme_iso 0 (Nat.zero_le _)).hom ≫ S'.initial_scheme_iso_1.hom = S.initial_scheme_iso_1.hom := by
  have key : ((P.indexed_scheme_iso 0 (Nat.zero_le _)).hom ≫ S'.initial_scheme_iso_1.hom) ≫ S'.emb
      = S.initial_scheme_iso_1.hom ≫ S'.emb := by
    calc ((P.indexed_scheme_iso 0 (Nat.zero_le _)).hom ≫ S'.initial_scheme_iso_1.hom) ≫ S'.emb
        = (P.indexed_scheme_iso 0 (Nat.zero_le _)).hom ≫ (S'.initial_scheme_iso_1.hom ≫ S'.emb) := by
          rw [Category.assoc]
      _ = (P.indexed_scheme_iso 0 (Nat.zero_le _)).hom ≫ (S'.stage_morphism 0 ≫ S'.blowup_sequence_1.isoZero.hom) := by
          rw [S'.initial_iso_comp_emb]
      _ = ((P.indexed_scheme_iso 0 (Nat.zero_le _)).hom ≫ S'.stage_morphism 0) ≫ S'.blowup_sequence_1.isoZero.hom := by
          rw [Category.assoc]
      _ = (S.stage_morphism 0 ≫ P.matrix_period_point 0 (Nat.zero_le _)) ≫ S'.blowup_sequence_1.isoZero.hom := by
          rw [P.stage_iso_naturality 0 (Nat.zero_le _)]
      _ = S.stage_morphism 0 ≫ (P.matrix_period_point 0 (Nat.zero_le _) ≫ S'.blowup_sequence_1.isoZero.hom) := by
          rw [Category.assoc]
      _ = S.stage_morphism 0 ≫ (S.blowup_sequence_1.isoZero.hom ≫ P.scheme_map) := by
          rw [P.zero_stage_compatibility]
      _ = (S.stage_morphism 0 ≫ S.blowup_sequence_1.isoZero.hom) ≫ P.scheme_map := by
          rw [Category.assoc]
      _ = (S.initial_scheme_iso_1.hom ≫ S.emb) ≫ P.scheme_map := by
          rw [S.initial_iso_comp_emb]
      _ = S.initial_scheme_iso_1.hom ≫ (S.emb ≫ P.scheme_map) := by
          rw [Category.assoc]
      _ = S.initial_scheme_iso_1.hom ≫ S'.emb := by
          rw [P.embedding_comp]
  exact (cancel_mono S'.emb).mp key

private theorem range_subset_of_ker_le {U V W : Scheme.{u}} (f : U ⟶ W) (g : V ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (hle : Scheme.Hom.ker g ≤ Scheme.Hom.ker f) :
    Set.range ⇑f ⊆ Set.range ⇑g := by
  obtain ⟨e, he⟩ : ∃ e : U ⟶ V, e ≫ g = f :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift g f hle, by rw [IsClosedImmersion.lift_fac]⟩
  rintro y ⟨x, rfl⟩
  refine ⟨e.base x, ?_⟩
  have hx : ⇑(e ≫ g) x = ⇑f x := by rw [he]
  exact hx

private theorem support_ker_closed_immersion {U W : Scheme.{u}} (h : U ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion h] :
    ((Scheme.Hom.ker h).support : Set ↥W) = Set.range ⇑h := by
  have exists_det_difference_representation : Scheme.Hom.ker ((Scheme.Hom.ker h).subschemeι) = Scheme.Hom.ker h :=
    Scheme.IdealSheafData.ker_subschemeι _
  have h1 : Set.range ⇑((Scheme.Hom.ker h).subschemeι)
      = ((Scheme.Hom.ker h).support : Set ↥W) :=
    Scheme.IdealSheafData.range_subschemeι _
  rw [← h1]
  exact Set.Subset.antisymm (range_subset_of_ker_le _ h (le_of_eq exists_det_difference_representation.symm))
    (range_subset_of_ker_le h _ (le_of_eq exists_det_difference_representation))

theorem stage_support_preimage_1 (P : AffineModelClosedImmersion S S') (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le) :
    ((S'.stage_ideal_sheaf_2 i).support : Set ↥(S'.hom_congruence_of_trace_nondegenerate i)) =
      ⇑(P.matrix_period_point i hi.le) '' ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
  have blo_104 := P.stage_ideal_pullback i hi
  rw [ideal_sheaf_image_eq_kernel] at blo_104
  have hI : ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i))
      = Set.range ⇑((S.stage_ideal_sheaf_2 i).subschemeι) := by
    have h2 := support_ker_closed_immersion ((S.stage_ideal_sheaf_2 i).subschemeι)
    rwa [Scheme.IdealSheafData.ker_subschemeι] at h2
  have hcomp : ⇑((S.stage_ideal_sheaf_2 i).subschemeι ≫ P.matrix_period_point i hi.le)
      = ⇑(P.matrix_period_point i hi.le) ∘ ⇑((S.stage_ideal_sheaf_2 i).subschemeι) := rfl
  rw [blo_104, support_ker_closed_immersion, hI, hcomp, Set.range_comp]

end boundary_section_condition

end AffineModelClosedImmersion

end SchemeGeometry_7

end
