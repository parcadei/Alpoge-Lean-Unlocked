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
section Over
variable (M : Fin_101.{u} R) [Module S M.W] [IsScalarTower R S M.W] [SMulCommClass S R M.W]
  (h : ∀ s : S, M.toint_102.is_compatible_endomorphism (DistribSMul.toLinearMap R M.W s))
private def admissible_endomorphism (s : S) : M.toint_102.admissible_endomorphisms := ⟨DistribSMul.toLinearMap R M.W s, h s⟩
omit [Algebra R S] [IsScalarTower R S M.W] in
private theorem endomorphism_action_eq_arithmetic_action {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (x : ι → M.W) :
    int_102.endomorphism_matrix_action (t.map (admissible_endomorphism M h)) x = arithmeticAction_1 M.W t x := funext fun k => int_102.endomorphism_matrix_apply _ x k
private theorem restrict_scalars_map_matrix {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (A : Submodule S (ι → M.W)) :
    (A.map (arithmeticAction_1 M.W t)).restrictScalars R = (A.restrictScalars R).map (int_102.endomorphism_matrix_action (t.map (admissible_endomorphism M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_map, endomorphism_action_eq_arithmetic_action]
omit [SMulCommClass S R M.W] in
private theorem restrict_scalars_sup_1 {ι : Type} (A B : Submodule S (ι → M.W)) :
    (A ⊔ B).restrictScalars R = A.restrictScalars R ⊔ B.restrictScalars R := Submodule.restrictScalars_sup R A B
private theorem intertwine_endomorphism_matrix_action {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (B : Submodule S (κ → M.W)) :
    (B.comap (arithmeticAction_1 M.W t)).restrictScalars R = (B.restrictScalars R).comap (int_102.endomorphism_matrix_action (t.map (admissible_endomorphism M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, endomorphism_action_eq_arithmetic_action]
include h in
theorem submodule_axioms_restrict_scalars : SubmoduleFamilyAxioms S M.W fun ι => {A | A.restrictScalars R ∈ M.D ι} where
  bot_mem ι _ := M.bot_mem ι
  inf_mem hA hB := M.inf_mem hA hB
  sup_mem hA hB := by
    rw [Set.mem_ofPred_eq, Submodule.restrictScalars_sup]
    exact M.sup_mem hA hB
  map_mem t A hA := by
    rw [Set.mem_ofPred_eq, restrict_scalars_map_matrix M h]
    exact int_102.map_matrix_action_mem _ ⟨_, hA⟩
  mem_comap_of_mem_fixed t B hB := by
    rw [Set.mem_ofPred_eq, intertwine_endomorphism_matrix_action M h]
    exact int_102.comap_matrix_action_mem _ ⟨_, hB⟩
def congruence_model : int_102.{u} S := int_102.reindex_bounded_family M.W (fun ι => {A | A.restrictScalars R ∈ M.D ι}) (submodule_axioms_restrict_scalars M h)
def underlying_subspace {ι : Type} (A : (congruence_model M h).Sub ι) : M.Sub ι := 
  ⟨Submodule.restrictScalars R (show Submodule S (ι → M.W) from A.1), A.2⟩
theorem subobject_distance_axioms_1 : SubobjectDistanceAxioms (congruence_model M h) fun A B => M.rel (underlying_subspace M h A) (underlying_subspace M h B) where
  ree_100 hAB := M.ree_100 hAB
  rel_inf_right A B := M.rel_inf_right (underlying_subspace M h A) (underlying_subspace M h B)
  rel_add hCB hBA := M.rel_add hCB hBA
  rel_map t A B := by
    have e : underlying_subspace M h (A.map t ⊔ B) = (underlying_subspace M h A).matrix_image_submodule (t.map (admissible_endomorphism M h)) ⊔ underlying_subspace M h B :=
      Subtype.ext ((restrict_scalars_sup_1 (S := S) M _ _).trans (congrArg (· ⊔ (underlying_subspace M h B).1) (restrict_scalars_map_matrix M h t A.1)))
    have e' : underlying_subspace M h (B.exi_108 t) = (underlying_subspace M h B).transform_submodule_1 (t.map (admissible_endomorphism M h)) :=
      Subtype.ext (intertwine_endomorphism_matrix_action M h t B.1)
    rw [e, e', M.toRelativeSubmoduleMeasure.relative_measure_image_sup]
private def stable_subspace {ι : Type} (B : M.Sub ι) (hB : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1) : (congruence_model M h).Sub ι :=
  ⟨(⟨B.1.toAddSubmonoid, fun s {x} => hB s x⟩ : Submodule S (ι → M.W)), B.2⟩
private theorem transform_stable_of_rel_tendsto_zero {ι : Type} [Fintype ι] (f : M.toint_102.admissible_endomorphisms) {A : ℕ → M.Sub ι} {B : M.Sub ι}
    (hA : ∀ n, (A n).transform_submodule f ≤ A n) (hB : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) :
    B.transform_submodule f ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun n => (M.rel_triangle_1 _ (A n) B).trans ?_))
  rw [add_comm, ← M.toRelativeSubmoduleMeasure.rel_sup_right_1 (B.transform_submodule f), M.toRelativeSubmoduleMeasure.relative_measure_map_sup]
  exact add_le_add le_rfl (M.toRelativeSubmoduleMeasure.rel_antitone_right_1 B ((int_102.Sub.transform_submodule_galois_connection f).le_u (hA n)))
theorem restricted_relative_measure_strict_complete :
    StrictCompleteRelativeMeasure (RelativeSubmoduleMeasure.reindex_bounded_family (congruence_model M h) (fun A B => M.rel (underlying_subspace M h A) (underlying_subspace M h B)) (subobject_distance_axioms_1 M h)) where
  strict e := M.strict e
  complete := RelativeSubmoduleMeasure.monotone_chain_complete_of_tendsto_zero fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.exists_ultralimit_functional (fun n => underlying_subspace M h (A n)) hA
    refine ⟨stable_subspace M h B fun s x hx => transform_stable_of_rel_tendsto_zero M (admissible_endomorphism M h s) (fun n => ?_) hB ⟨x, hx, rfl⟩, hB⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (A n).1.smul_mem s hy
  fin := M.fin
def extended_rank_measure : Fin_101.{u} S := Fin_101.reindex_bounded_family (RelativeSubmoduleMeasure.reindex_bounded_family (congruence_model M h) (fun A B => M.rel (underlying_subspace M h A) (underlying_subspace M h B))
  (subobject_distance_axioms_1 M h)) (restricted_relative_measure_strict_complete M h)
end Over

structure Sub_100 (M : Fin_101.{u} R) (N : Fin_101.{u} S) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o N.Sub ι
  app_preserves_bound : ∀ ι [Fintype ι] A, eta_100 (app ι A) = eta_100 A
  map_polynomial_action : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap R S))
  matrix_identity_2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.exi_108 t) = (app κ B).exi_108 (t.map (algebraMap R S))
section Fractions
variable (M : Fin_101.{u} R) [Module S M.W] [IsScalarTower R S M.W] {s : S} {r q : R} (hq : IsUnit (algebraMap R S q))
  (e : s * algebraMap R S q = algebraMap R S r)
include hq e
omit [Module S M.W] [IsScalarTower R S M.W] in
private theorem eq_smul_iff_clear_denominator {V : Type u} [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    {x y : V} : y = s • x ↔ q • y = r • x := by
  rw [← algebraMap_smul S q, ← algebraMap_smul S r, ← e, mul_comm, mul_smul, hq.smul_left_cancel]
private theorem scalar_endomorphism_compatible : M.toint_102.is_compatible_endomorphism (DistribSMul.toLinearMap R M.W s) := by
  refine ⟨_, (int_102.Sub.exi_108 (Matrix.of fun _ : Unit => Sum.elim (fun _ : Unit => -r) fun _ : Unit => q)
    (⊥ : M.Sub Unit)).2, fun x => ?_⟩
  rw [int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_bot_of_empty_variables, DistribSMul.toLinearMap_apply, eq_smul_iff_clear_denominator hq e]
  simp [funext_iff, binary_map_apply_eq_sum, neg_add_eq_zero, @eq_comm _ (r • _)]
private theorem smul_mem_subspace {ι : Type} [Fintype ι] (A : M.Sub ι) {x} (hx : x ∈ A.1) : s • x ∈ A.1 := by
  classical
  have ker : int_102.Sub.exi_108 (M := M.toint_102) (q • (1 : Matrix ι ι R)) ⊥ = ⊥ := bot_unique fun y hy => by
    have := int_102.Sub.mem_bot_of_empty_variables.1 (int_102.Sub.mem_matrix_preimage_iff.1 hy)
    rw [matrix_action_smul, one_matrix_action, ← algebraMap_smul S q, ← smul_zero (algebraMap R S q), hq.smul_left_cancel] at this
    exact int_102.Sub.mem_bot_of_empty_variables.2 this
  have exists_theta_mem_mul_with_smul_identity : A.map (q • (1 : Matrix ι ι R)) = A :=
    eq_of_le_of_rank_ge ((int_102.Sub.map_smul_le q 1 A).trans (int_102.Sub.map_one_1 A).le) (subspace_bound_of_trivial_kernel ker A).ge
  obtain ⟨a, ha, complex_linear_part_basis⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 (exists_theta_mem_mul_with_smul_identity.ge (A.1.smul_mem r hx))
  rw [matrix_action_smul, one_matrix_action, ← eq_smul_iff_clear_denominator hq e] at complex_linear_part_basis
  exact complex_linear_part_basis ▸ ha
end Fractions
private theorem exists_scalar_extension_order_equiv (M : Fin_101.{u} R) [Module S M.W] [IsScalarTower R S M.W]
    (hf : ∀ s : S, ∃ r q : R, IsUnit (algebraMap R S q) ∧ s * algebraMap R S q = algebraMap R S r) :
    ∃ N : Fin_101.{u} S, Nonempty (Sub_100 M N) := by
  choose r q hq e using hf
  have h : ∀ s : S, M.toint_102.is_compatible_endomorphism (DistribSMul.toLinearMap R M.W s) := fun s => scalar_endomorphism_compatible M (hq s) (e s)
  have h_loc_3122 : ∀ {ι κ : Type} [Fintype ι] (t : Matrix κ ι R) (x : ι → M.W),
      arithmeticAction_1 M.W (t.map (algebraMap R S)) x = arithmeticAction_1 M.W t x := fun t x => funext fun k => by simp [binary_map_apply_eq_sum]
  refine ⟨extended_rank_measure M h, ⟨⟨fun ι _ =>
    { toFun A := stable_subspace M h A fun s _ => smul_mem_subspace M (hq s) (e s) A
      invFun := underlying_subspace M h
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }, fun _ _ _ => rfl,
    fun t A => int_102.Sub.ext fun y => ?_, fun t A => int_102.Sub.ext fun x => ?_⟩⟩⟩
  · exact exists_congr fun x => and_congr_right' (by rw [← h_loc_3122 t x]; rfl)
  · exact iff_of_eq (congrArg (· ∈ A.1) (h_loc_3122 t x).symm)
private theorem exists_scalar_extension_measure (M : Fin_101.{u} R) (P : Submonoid R) [IsLocalization P S]
    (h : ∀ q ∈ P, int_102.Sub.exi_108 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : Fin_101.{u} S, Nonempty (Sub_100 M N) := by
  have upper_half_plane_action_of_period_eq : ∀ (q : R) (x : Unit → M.W), arithmeticAction_1 M.W (Matrix.of fun _ _ : Unit => q) x = fun _ => q • x () :=
    fun q x => funext fun _ => by simp [binary_map_apply_eq_sum]
  have unit : ∀ q : P, IsUnit (algebraMap R (Module.End R M.W) q) := fun q => by
    refine (Module.End.isUnit_iff _).2 ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun w => ?_⟩
    · refine congrFun (int_102.Sub.mem_bot_of_empty_variables.1 ((h q q.2).le (int_102.Sub.mem_matrix_preimage_iff.2 (int_102.Sub.mem_bot_of_empty_variables.2 ?_) :
        (fun _ : Unit => w) ∈ _))) ()
      rw [upper_half_plane_action_of_period_eq]
      exact funext fun _ => hw
    · have exists_theta_mem_mul_with_smul_identity := eq_of_le_of_rank_ge le_top (subspace_bound_of_trivial_kernel (h q q.2) ⊤).ge
      obtain ⟨x, -, ex⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 (exists_theta_mem_mul_with_smul_identity.ge (int_102.Sub.subfield_condition_top fun _ => w))
      rw [upper_half_plane_action_of_period_eq] at ex
      exact ⟨x (), congrFun ex ()⟩
  have : IsLocalizedModule P (LinearMap.id : M.W →ₗ[R] M.W) :=
    ⟨unit, fun y => ⟨(y, 1), one_smul _ y⟩, fun e => ⟨1, congrArg _ e⟩⟩
  let _ : Module S M.W := IsLocalizedModule.module P LinearMap.id
  have : IsScalarTower R S M.W := IsLocalizedModule.isScalarTower_module P LinearMap.id
  refine exists_scalar_extension_order_equiv M fun s => ?_
  obtain ⟨x, e⟩ := IsLocalization.surj P s
  exact ⟨x.1, x.2, IsLocalization.map_units S x.2, e⟩
private theorem exists_quotient_order_equiv (M : Fin_101.{u} R) (q : R) (hs : Function.Surjective (algebraMap R S))
    (hk : ∀ r, algebraMap R S r = 0 → q ∣ r)
    (h : int_102.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : Fin_101.{u} S, Nonempty (Sub_100 M N) := by
  have kill : ∀ w : M.W, q • w = 0 := fun w => by
    simpa [binary_map_apply_eq_sum] using congrFun (int_102.Sub.mem_bot_of_empty_variables.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()
  have ker : RingHom.ker (algebraMap R S) ≤ RingHom.ker (algebraMap R (Module.End R M.W)) := fun r hr => by
    obtain ⟨c, rfl⟩ := hk r hr
    exact LinearMap.ext fun w => (mul_smul q c w).trans (kill _)
  let ψ : S →+* Module.End R M.W := (algebraMap R S).liftOfSurjective hs ⟨_, ker⟩
  have hψ : ∀ r, ψ (algebraMap R S r) = algebraMap R _ r := (algebraMap R S).liftOfSurjective_comp_apply hs ⟨_, ker⟩
  let _ : Module S M.W := Module.compHom M.W ψ
  have : IsScalarTower R S M.W := ⟨fun r s w => by
    change ψ (r • s) w = r • ψ s w
    rw [Algebra.smul_def, map_mul, hψ]
    rfl⟩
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
  exists_quotient_order_equiv M n (ZMod.ringHom_surjective _) (fun r hr => (ZMod.intCast_zmod_eq_zero_iff_dvd r n).1 hr) h
end Fin_101

end Ari_102
