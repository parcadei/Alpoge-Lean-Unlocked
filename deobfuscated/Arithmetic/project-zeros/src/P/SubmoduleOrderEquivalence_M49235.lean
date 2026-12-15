module

public import P.ContDiffAtComplexLinearApply_M23373
import P.RatioMultiplierMono_M87874
import P.SubspaceBoundOfTrivialKernel_M18360

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Fin_101
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
omit [Algebra R S] in
private theorem arithmetic_action_map_1 {W : Type u} [AddCommGroup W] [Module R W] [Algebra R S]
    [Module S W] [IsScalarTower R S W] {ι κ : Type} [Fintype ι] (t : Matrix κ ι R) (x : ι → W) :
    arithmeticAction_1 W (t.map (algebraMap R S)) x = arithmeticAction_1 W t x := by
  ext k; simp [binary_map_apply_eq_sum, algebraMap_smul]

section Over
variable (M : Fin_101.{u} R) [Module S M.W] [IsScalarTower R S M.W] [SMulCommClass S R M.W]
  (h : ∀ s : S, M.toint_102.is_compatible_endomorphism (DistribSMul.toLinearMap R M.W s))

private def admissible_endomorphism (s : S) : M.toint_102.admissible_endomorphisms := ⟨DistribSMul.toLinearMap R M.W s, h s⟩
omit [Algebra R S] [IsScalarTower R S M.W] in
private theorem endomorphism_action_eq_arithmetic_action {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (x : ι → M.W) : int_102.endomorphism_matrix_action (t.map (admissible_endomorphism M h)) x = arithmeticAction_1 M.W t x := by
  ext k; simp [int_102.endomorphism_matrix_apply, binary_map_apply_eq_sum, admissible_endomorphism]
private theorem restrict_scalars_map_matrix {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (A : Submodule S (ι → M.W)) : (A.map (arithmeticAction_1 M.W t)).restrictScalars R =
      (A.restrictScalars R).map (int_102.endomorphism_matrix_action (t.map (admissible_endomorphism M h))) := by
  ext y; simp [Submodule.mem_map, endomorphism_action_eq_arithmetic_action]
private theorem intertwine_endomorphism_matrix_action {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (B : Submodule S (κ → M.W)) : (B.comap (arithmeticAction_1 M.W t)).restrictScalars R =
      (B.restrictScalars R).comap (int_102.endomorphism_matrix_action (t.map (admissible_endomorphism M h))) := by
  ext y; simp [endomorphism_action_eq_arithmetic_action]
include h in
theorem submodule_axioms_restrict_scalars : SubmoduleFamilyAxioms S M.W fun ι => {A | A.restrictScalars R ∈ M.D ι} where
  bot_mem ι _ := by simpa using M.bot_mem ι
  inf_mem hA hB := by
    simpa [Submodule.restrictScalars_inf] using M.inf_mem hA hB
  sup_mem hA hB := by
    simpa [Submodule.restrictScalars_sup] using M.sup_mem hA hB
  map_mem t A hA := show _ ∈ M.D _ from (restrict_scalars_map_matrix M h t A).symm ▸ int_102.map_matrix_action_mem _ ⟨_, hA⟩
  mem_comap_of_mem_fixed t B hB :=
    show _ ∈ M.D _ from (intertwine_endomorphism_matrix_action M h t B).symm ▸ int_102.comap_matrix_action_mem _ ⟨_, hB⟩

def congruence_model : int_102.{u} S := int_102.reindex_bounded_family M.W (fun ι => {A | A.restrictScalars R ∈ M.D ι}) (submodule_axioms_restrict_scalars M h)
def underlying_subspace {ι : Type} (A : (congruence_model M h).Sub ι) : M.Sub ι :=
  ⟨Submodule.restrictScalars R (show Submodule S (ι → M.W) from A.1), A.2⟩
private theorem underlying_subspace_sup {ι : Type} [Fintype ι] (A B : (congruence_model M h).Sub ι) :
    underlying_subspace M h (A ⊔ B) = underlying_subspace M h A ⊔ underlying_subspace M h B :=
  Subtype.ext (Submodule.restrictScalars_sup R (show Submodule S (ι → M.W) from A.1)
    (show Submodule S (ι → M.W) from B.1))
private theorem underlying_subspace_matrix_image {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (A : (congruence_model M h).Sub ι) :
    underlying_subspace M h (A.map t) = (underlying_subspace M h A).matrix_image_submodule (t.map (admissible_endomorphism M h)) :=
  Subtype.ext (restrict_scalars_map_matrix M h t A.1)
private theorem underlying_subspace_matrix_preimage {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (B : (congruence_model M h).Sub κ) :
    underlying_subspace M h (B.exi_108 t) = (underlying_subspace M h B).transform_submodule_1 (t.map (admissible_endomorphism M h)) :=
  Subtype.ext (intertwine_endomorphism_matrix_action M h t B.1)

theorem subobject_distance_axioms_1 : SubobjectDistanceAxioms (congruence_model M h) fun A B => M.rel (underlying_subspace M h A) (underlying_subspace M h B) where
  ree_100 hAB := M.ree_100 hAB
  rel_inf_right A B := M.rel_inf_right (underlying_subspace M h A) (underlying_subspace M h B)
  rel_add hCB hBA := M.rel_add hCB hBA
  rel_map t A B := by
    rw [underlying_subspace_sup, underlying_subspace_matrix_image, underlying_subspace_matrix_preimage]
    exact RelativeSubmoduleMeasure.relative_measure_image_sup M.toRelativeSubmoduleMeasure _ _ _

private def stable_subspace {ι : Type} (B : M.Sub ι) (hB : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1) :
    (congruence_model M h).Sub ι :=
  ⟨(⟨B.1.toAddSubmonoid, fun s {x} => hB s x⟩ : Submodule S (ι → M.W)), B.2⟩
private theorem subspace_of_vanishing_rel_error {ι : Type} [Fintype ι] {A : ℕ → (congruence_model M h).Sub ι}
    {B : M.Sub ι}
    (hB : Tendsto (fun n => M.rel (underlying_subspace M h (A n)) B + M.rel B (underlying_subspace M h (A n))) atTop
      (𝓝 0)) : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1 := by
  intro s x hx
  let f := admissible_endomorphism M h s
  refine (show B.transform_submodule f ≤ B from M.strict (nonpos_iff_eq_zero.1
    (ge_of_tendsto' hB fun n => ?_))) (int_102.Sub.mem_transform_submodule_iff.2 ⟨x, hx, rfl⟩)
  have hA : (underlying_subspace M h (A n)).transform_submodule f ≤ underlying_subspace M h (A n) := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := int_102.Sub.mem_transform_submodule_iff.1 hy
    exact (A n).1.smul_mem s hz
  have h1 : M.rel (B.transform_submodule f) ((underlying_subspace M h (A n)).transform_submodule f) ≤ M.rel B (underlying_subspace M h (A n)) := by
    rw [← RelativeSubmoduleMeasure.rel_sup_right_1 M.toRelativeSubmoduleMeasure, RelativeSubmoduleMeasure.relative_measure_map_sup M.toRelativeSubmoduleMeasure]
    exact RelativeSubmoduleMeasure.rel_antitone_right_1 M.toRelativeSubmoduleMeasure _ ((int_102.Sub.transform_submodule_galois_connection f).le_u_l _)
  exact (RelativeSubmoduleMeasure.rel_triangle_1 M.toRelativeSubmoduleMeasure _ ((underlying_subspace M h (A n)).transform_submodule f) _).trans
    ((add_le_add h1 (RelativeSubmoduleMeasure.rel_monotone_left M.toRelativeSubmoduleMeasure hA _)).trans_eq (add_comm _ _))

theorem restricted_relative_measure_strict_complete :
    StrictCompleteRelativeMeasure (RelativeSubmoduleMeasure.reindex_bounded_family (congruence_model M h) (fun A B => M.rel (underlying_subspace M h A) (underlying_subspace M h B))
      (subobject_distance_axioms_1 M h)) where
  strict hAB := M.strict hAB
  complete :=
    { up := fun A hA hfin =>
        let ⟨B, hB0, hBt⟩ := M.complete.up (fun n => underlying_subspace M h (A n))
          hA hfin
        ⟨stable_subspace M h B (subspace_of_vanishing_rel_error M h (A := A) (by simpa [hB0] using hBt)),
          hB0, hBt⟩
      down := fun A hA hfin =>
        let ⟨B, hB0, hBt⟩ := M.complete.down (fun n => underlying_subspace M h (A n))
          hA hfin
        ⟨stable_subspace M h B (subspace_of_vanishing_rel_error M h (A := A) (by simpa [hB0] using hBt)),
          hB0, hBt⟩ }
  fin := M.fin

def extended_rank_measure : Fin_101.{u} S := Fin_101.reindex_bounded_family (RelativeSubmoduleMeasure.reindex_bounded_family (congruence_model M h)
  (fun A B => M.rel (underlying_subspace M h A) (underlying_subspace M h B)) (subobject_distance_axioms_1 M h)) (restricted_relative_measure_strict_complete M h)
end Over

structure Sub_100 (M : Fin_101.{u} R) (N : Fin_101.{u} S) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o N.Sub ι
  app_preserves_bound : ∀ ι [Fintype ι] A, eta_100 (app ι A) = eta_100 A
  map_polynomial_action : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap R S))
  matrix_identity_2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.exi_108 t) = (app κ B).exi_108 (t.map (algebraMap R S))
private theorem unit_scalar_action {W : Type u} [AddCommGroup W] [Module R W] (q : R) (x : Unit → W) :
    arithmeticAction_1 W (Matrix.of fun _ _ : Unit => q) x = q • x := by
  ext; simp [binary_map_apply_eq_sum]

section Fractions
variable (M : Fin_101.{u} R) [Module S M.W] [IsScalarTower R S M.W] {s : S} {r q : R}
  (hq : IsUnit (algebraMap R S q)) (e : s * algebraMap R S q = algebraMap R S r)
include hq e
omit [Module S M.W] [IsScalarTower R S M.W] in
private theorem eq_smul_iff_clear_denominator {V : Type u} [AddCommGroup V] [Module R V] [Module S V]
    [IsScalarTower R S V] {x y : V} : y = s • x ↔ q • y = r • x := by
  rw [← algebraMap_smul S q y, ← algebraMap_smul S r x, ← e, mul_comm, mul_smul]
  exact (hq.smul_left_cancel).symm
private theorem scalar_endomorphism_compatible : M.toint_102.is_compatible_endomorphism (DistribSMul.toLinearMap R M.W s) := by
  refine ⟨(⊥ : Submodule R (Unit → M.W)).comap
    (arithmeticAction_1 M.W (Matrix.of fun _ (i : Unit ⊕ Unit) => Sum.elim (fun _ => -r) (fun _ => q) i)),
    M.mem_comap_of_mem_fixed _ (M.bot_mem Unit), fun x => ?_⟩
  rw [DistribSMul.toLinearMap_apply, eq_smul_iff_clear_denominator hq e, Submodule.mem_comap,
    Submodule.mem_bot, funext_iff]
  simp [binary_map_apply_eq_sum, neg_add_eq_zero]
  exact eq_comm
private theorem smul_mem_subspace {ι : Type} [Fintype ι] (A : M.Sub ι) {x} (hx : x ∈ A.1) :
    s • x ∈ A.1 := by
  classical
  have hinj : ∀ w : M.W, q • w = 0 → w = 0 := fun w hw =>
    hq.smul_left_cancel.1 (by rw [algebraMap_smul, hw, smul_zero])
  have hk : int_102.Sub.exi_108 (M := M.toint_102) (q • 1 : Matrix ι ι R) ⊥ = ⊥ :=
    eq_bot_iff.2 fun y (hy : arithmeticAction_1 M.W (q • 1 : Matrix ι ι R) y = 0) => by
      rw [matrix_action_smul, one_matrix_action] at hy; exact funext fun i => hinj _ (congrFun hy i)
  have hle : A.map (q • 1 : Matrix ι ι R) ≤ A := by
    rintro _ ⟨z, hz, rfl⟩
    rw [matrix_action_smul, one_matrix_action]
    exact A.1.smul_mem q hz
  have hr : r • x ∈ (A.map (q • 1 : Matrix ι ι R)).1 :=
    by rw [eq_of_le_of_rank_ge hle (subspace_bound_of_trivial_kernel hk A).ge]; exact A.1.smul_mem r hx
  obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.1 hr
  rw [matrix_action_smul, one_matrix_action] at hzx
  exact ((funext fun i => (eq_smul_iff_clear_denominator hq e).2 (congrFun hzx i)) : z = s • x) ▸ hz
end Fractions
private theorem exists_scalar_extension_order_equiv (M : Fin_101.{u} R) [Module S M.W] [IsScalarTower R S M.W]
    (hf : ∀ s : S, ∃ r q : R, IsUnit (algebraMap R S q) ∧ s * algebraMap R S q = algebraMap R S r) :
    ∃ N : Fin_101.{u} S, Nonempty (Sub_100 M N) := by
  have hd : ∀ s : S, M.toint_102.is_compatible_endomorphism (DistribSMul.toLinearMap R M.W s) := fun s =>
    let ⟨_, _, hq, e⟩ := hf s; scalar_endomorphism_compatible M hq e
  have hs : ∀ {ι : Type} [Fintype ι] (A : M.Sub ι), ∀ s : S, ∀ x ∈ A.1, s • x ∈ A.1 :=
    fun A s _ hx => let ⟨_, _, hq, e⟩ := hf s; smul_mem_subspace M hq e A hx
  let e : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o (extended_rank_measure M hd).Sub ι := fun ι _ =>
      { toFun := fun A => stable_subspace M hd A (hs A)
        invFun := underlying_subspace M hd
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
  refine ⟨extended_rank_measure M hd, ⟨⟨e, fun _ _ _ => rfl,
    fun t A => Subtype.ext (Submodule.ext fun (y : _ → M.W) => ?_),
    fun t B => Subtype.ext (Submodule.ext fun (y : _ → M.W) => ?_)⟩⟩⟩
  · show y ∈ A.1.map (arithmeticAction_1 M.W t) ↔ ∃ z ∈ A.1, arithmeticAction_1 M.W (t.map (algebraMap R S)) z = y
    simp only [Submodule.mem_map, arithmetic_action_map_1]
  · show arithmeticAction_1 M.W t y ∈ B.1 ↔ arithmeticAction_1 M.W (t.map (algebraMap R S)) y ∈ B.1
    rw [arithmetic_action_map_1]
private theorem bijective_scalar_endomorphism {M : Fin_101.{u} R} {q : R}
    (h : int_102.Sub.exi_108 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    Function.Bijective (algebraMap R (Module.End R M.W) q) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a (ha : q • a = 0) => ?_, fun w => ?_⟩
  · have hx : (fun _ => a : Unit → M.W) ∈
        (int_102.Sub.exi_108 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit)).1 :=
      (Submodule.mem_bot R).2 ((unit_scalar_action q _).trans (funext fun _ => ha))
    rw [h] at hx
    exact congrFun ((Submodule.mem_bot R).1 hx) ()
  have hw : (fun _ => w : Unit → M.W) ∈
      ((⊤ : M.Sub Unit).map (Matrix.of fun _ _ : Unit => q)).1 := by
    rw [eq_of_le_of_rank_ge le_top (subspace_bound_of_trivial_kernel h _).ge]; exact Submodule.mem_top
  obtain ⟨y, -, hy⟩ := Submodule.mem_map.1 hw
  exact ⟨y (), by simpa [unit_scalar_action] using congrFun hy ()⟩

private theorem exists_scalar_extension_measure (M : Fin_101.{u} R) (P : Submonoid R) [IsLocalization P S]
    (h : ∀ q ∈ P, int_102.Sub.exi_108 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : Fin_101.{u} S, Nonempty (Sub_100 M N) := by
  let C := Subring.center (Module.End R M.W)
  let g : R →+* C := (algebraMap R (Module.End R M.W)).codRestrict C
    fun r => Subring.mem_center_iff.2 fun f => (Algebra.commutes r f).symm
  have hu : ∀ q : P, IsUnit (g q) := fun q => by
    have hb : IsUnit (algebraMap R (Module.End R M.W) q) :=
      (Module.End.isUnit_iff _).2 (bijective_scalar_endomorphism (h q q.2))
    exact IsUnit.of_mul_eq_one (a := g q) ⟨↑hb.unit⁻¹,
      Set.units_inv_mem_center (a := hb.unit) (by rw [hb.unit_spec]; exact (g q).2)⟩
      (Subtype.ext hb.mul_val_inv)
  let φ : S →+* Module.End R M.W := C.subtype.comp (IsLocalization.lift (M := P) (S := S) hu)
  let _ : Module S M.W := Module.compHom M.W φ
  have _ : IsScalarTower R S M.W := ⟨fun r s w => by
    show φ (r • s) w = r • φ s w
    simp [φ, g, Algebra.smul_def]⟩
  refine exists_scalar_extension_order_equiv M fun s => ?_
  obtain ⟨⟨r, q⟩, rfl⟩ := IsLocalization.mk'_surjective P s
  exact ⟨r, q, IsLocalization.map_units S q, IsLocalization.mk'_spec S r q⟩

private theorem exists_quotient_order_equiv (M : Fin_101.{u} R) (q : R)
    (hs : Function.Surjective (algebraMap R S))
    (hk : ∀ r, algebraMap R S r = 0 → q ∣ r)
    (h : int_102.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : Fin_101.{u} S, Nonempty (Sub_100 M N) := by
  have tan_101 : ∀ w : M.W, q • w = 0 := fun w => by
    have hw : (fun _ => q • w) ∈ (int_102.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit)).1 :=
      ⟨fun _ => w, trivial, unit_scalar_action q _⟩
    rw [h] at hw
    exact congrFun ((Submodule.mem_bot R).1 hw) ()
  let g : R →+* Module.End R M.W := algebraMap R _
  have exists_det_difference_representation : RingHom.ker (algebraMap R S) ≤ RingHom.ker g := fun r hr => by
    obtain ⟨c, rfl⟩ := hk r (RingHom.mem_ker.1 hr)
    refine RingHom.mem_ker.2 (LinearMap.ext fun w => ?_)
    simp [g, tan_101]
  let φ := (algebraMap R S).liftOfSurjective hs ⟨g, exists_det_difference_representation⟩
  let _ : Module S M.W := Module.compHom M.W φ
  have _ : IsScalarTower R S M.W := ⟨fun r s w => by
    show φ (r • s) w = r • φ s w
    simp [φ, g, Algebra.smul_def, RingHom.liftOfSurjective, RingHom.liftOfRightInverse_comp_apply]⟩
  refine exists_scalar_extension_order_equiv M fun s => ?_
  obtain ⟨r, rfl⟩ := hs s
  exact ⟨r, 1, by simp, by simp⟩

theorem exists_rational_measure (M : Fin_101.{u} ℤ)
    (h : ∀ n : ℤ, n ≠ 0 → int_102.Sub.exi_108 (Matrix.of fun _ _ : Unit => n) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : Fin_101.{u} ℚ, Nonempty (Sub_100 M N) :=
  exists_scalar_extension_measure M (nonZeroDivisors ℤ) fun q hq => h q (nonZeroDivisors.ne_zero hq)

theorem exists_residue_ring_measure (M : Fin_101.{u} ℤ) (n : ℕ)
    (h : int_102.Sub.map (Matrix.of fun _ _ : Unit => (n : ℤ)) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : Fin_101.{u} (ZMod n), Nonempty (Sub_100 M N) :=
  exists_quotient_order_equiv M (n : ℤ)
    (ZMod.ringHom_surjective _)
    (fun r hr => (ZMod.intCast_zmod_eq_zero_iff_dvd r n).1 (by simpa using hr)) h
end Fin_101

end Ari_102
