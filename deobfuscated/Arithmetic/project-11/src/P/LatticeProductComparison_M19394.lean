module

public import P.ExistsBoundAfterMatrixMap_M80787
import P.ExistsUniformTraceBound_M06216
import P.ExistsFieldExtensionOfIntegral_M63154

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace int_102
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
def is_compatible_endomorphism (M : int_102.{u} R) (f : M.W →ₗ[R] M.W) : Prop :=
  ∃ Γ ∈ M.D (Unit ⊕ Unit), ∀ x, x ∈ Γ ↔ x (.inr ()) = f (x (.inl ()))
private theorem compatible_iff_exists_chart {f : M.W →ₗ[R] M.W} : M.is_compatible_endomorphism f ↔ ∃ Γ, MatrixSubspace_1.AnalyticSolutionChart Γ f :=
  ⟨fun ⟨Γ, hΓ, h⟩ => ⟨⟨Γ, hΓ⟩, h⟩, fun ⟨Γ, h⟩ => ⟨Γ.1, Γ.2, h⟩⟩
theorem is_compatible_endomorphism.mul {f g : Module.End R M.W} (hf : M.is_compatible_endomorphism f) (hg : M.is_compatible_endomorphism g) : M.is_compatible_endomorphism (f * g) := by
  obtain ⟨Γ, hΓ⟩ := compatible_iff_exists_chart.1 hf
  obtain ⟨Δ, hΔ⟩ := compatible_iff_exists_chart.1 hg
  exact compatible_iff_exists_chart.2 ⟨_, hΓ.mul hΔ⟩
theorem is_compatible_endomorphism.add {f g : Module.End R M.W} (hf : M.is_compatible_endomorphism f) (hg : M.is_compatible_endomorphism g) : M.is_compatible_endomorphism (f + g) := by
  obtain ⟨Γ, hΓ⟩ := compatible_iff_exists_chart.1 hf
  obtain ⟨Δ, hΔ⟩ := compatible_iff_exists_chart.1 hg
  exact compatible_iff_exists_chart.2 ⟨_, hΓ.add hΔ⟩
theorem compatible_algebra_map (r : R) : M.is_compatible_endomorphism (algebraMap R (Module.End R M.W) r) :=
  compatible_iff_exists_chart.2 ⟨_, MatrixSubspace_1.analytic_solution_chart_scalar r⟩
def admissible_endomorphisms (M : int_102.{u} R) : Subalgebra R (Module.End R M.W) where
  carrier := {f | M.is_compatible_endomorphism f}
  mul_mem' := is_compatible_endomorphism.mul
  add_mem' := is_compatible_endomorphism.add
  algebraMap_mem' := compatible_algebra_map
theorem map_mem_admissible (f : M.admissible_endomorphisms) (A : M.Sub ι) : A.1.map (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := compatible_iff_exists_chart.1 f.2
  exact MatrixSubspace_1.map_subobject_carrier hΓ.mem_graph_iff_2 A ▸ Subtype.prop _
def Sub.transform_submodule (f : M.admissible_endomorphisms) (A : M.Sub ι) : M.Sub ι := ⟨A.1.map (LinearMap.compLeft f.1 ι), map_mem_admissible f A⟩
theorem comap_mem_admissible (f : M.admissible_endomorphisms) (A : M.Sub ι) : A.1.comap (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := compatible_iff_exists_chart.1 f.2
  exact MatrixSubspace_1.comap_subobject_carrier hΓ.mem_graph_iff_2 A ▸ Subtype.prop _
def Sub.transform_submodule_2 (f : M.admissible_endomorphisms) (A : M.Sub ι) : M.Sub ι := ⟨A.1.comap (LinearMap.compLeft f.1 ι), comap_mem_admissible f A⟩
theorem Sub.mem_transform_submodule_iff {f : M.admissible_endomorphisms} {A : M.Sub ι} {y} :
    y ∈ (A.transform_submodule f).1 ↔ ∃ x ∈ A.1, (fun i => f.1 (x i)) = y := Iff.rfl
theorem Sub.mem_transform_iff {f : M.admissible_endomorphisms} {A : M.Sub ι} {x} :
    x ∈ (A.transform_submodule_2 f).1 ↔ (fun i => f.1 (x i)) ∈ A.1 := Iff.rfl
theorem Sub.transform_submodule_galois_connection (f : M.admissible_endomorphisms) : GaloisConnection (Sub.transform_submodule (ι := ι) f) (Sub.transform_submodule_2 f) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem Sub.transform_submodule_mul (f g : M.admissible_endomorphisms) (A : M.Sub ι) : A.transform_submodule (f * g) = (A.transform_submodule g).transform_submodule f :=
  Sub.ext fun _ => ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e'⟩, e⟩ => ⟨x, hx, by subst e' e; rfl⟩⟩
theorem Sub.transform_submodule_one (A : M.Sub ι) : A.transform_submodule 1 = A :=
  Sub.ext fun x => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
theorem Sub.transform_zero (A : M.Sub ι) : A.transform_submodule 0 = ⊥ := bot_unique fun _ ⟨_, _, e⟩ => e.symm
theorem Sub.transform_add_le_sup (f g : M.admissible_endomorphisms) (A : M.Sub ι) : A.transform_submodule (f + g) ≤ A.transform_submodule f ⊔ A.transform_submodule g := by
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
theorem Sub.transform_submodule_map (f : M.admissible_endomorphisms) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).transform_submodule f = (A.transform_submodule f).map t := Subtype.ext <| by
  change (A.1.map _).map _ = (A.1.map _).map _
  rw [← Submodule.map_comp, ← MatrixSubspace_1.matrix_action_comp_left, Submodule.map_comp]
theorem Sub.transform_submodule_pow (f : M.admissible_endomorphisms) (U : M.Sub Unit) : (U.pow ι).transform_submodule f = (U.transform_submodule f).pow ι := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact Sub.aeval_mem_submodule_pow.2 fun i => ⟨_, Sub.aeval_mem_submodule_pow.1 hx i, rfl⟩
  · choose x hx e using Sub.aeval_mem_submodule_pow.1 hy
    exact ⟨fun i => x i (), Sub.aeval_mem_submodule_pow.2 hx, funext fun i => congrFun (e i) ()⟩
def endomorphism_matrix_action (t : Matrix κ ι M.admissible_endomorphisms) : (ι → M.W) →ₗ[R] (κ → M.W) :=
  LinearMap.pi fun k => ∑ i, (t k i).1 ∘ₗ LinearMap.proj i
theorem endomorphism_matrix_apply (t : Matrix κ ι M.admissible_endomorphisms) (x : ι → M.W) (k : κ) : endomorphism_matrix_action t x k = ∑ i, (t k i).1 (x i) := by
  simp [endomorphism_matrix_action]
theorem exists_graph_submodule (t : Matrix κ ι M.admissible_endomorphisms) :
    ∃ Γ ∈ M.D (ι ⊕ κ), ∀ x, x ∈ Γ ↔ (fun k => x (.inr k)) = endomorphism_matrix_action t fun i => x (.inl i) := by
  choose Γ hΓ using fun k i => compatible_iff_exists_chart.1 (t k i).2
  refine ⟨_, (MatrixSubspace_1.matrix_graph_subobject Γ).2, fun x => (MatrixSubspace_1.mem_graph_iff_3 hΓ x).trans ?_⟩
  simp only [funext_iff, endomorphism_matrix_apply]
theorem map_matrix_action_mem (t : Matrix κ ι M.admissible_endomorphisms) (A : M.Sub ι) : A.1.map (endomorphism_matrix_action t) ∈ M.D κ := by
  obtain ⟨Γ, hΓ, mem⟩ := exists_graph_submodule t
  exact MatrixSubspace_1.map_subobject_carrier (G := ⟨Γ, hΓ⟩) mem A ▸ Subtype.prop _
theorem comap_matrix_action_mem (t : Matrix κ ι M.admissible_endomorphisms) (B : M.Sub κ) : B.1.comap (endomorphism_matrix_action t) ∈ M.D ι := by
  obtain ⟨Γ, hΓ, mem⟩ := exists_graph_submodule t
  exact MatrixSubspace_1.comap_subobject_carrier (G := ⟨Γ, hΓ⟩) mem B ▸ Subtype.prop _
def Sub.matrix_image_submodule (t : Matrix κ ι M.admissible_endomorphisms) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (endomorphism_matrix_action t), map_matrix_action_mem t A⟩
def Sub.transform_submodule_1 (t : Matrix κ ι M.admissible_endomorphisms) (B : M.Sub κ) : M.Sub ι := ⟨B.1.comap (endomorphism_matrix_action t), comap_matrix_action_mem t B⟩
def lattice_product_comparison (f : M.admissible_endomorphisms) : M.Sub (Unit ⊕ Unit) := ⟨f.2.choose, f.2.choose_spec.1⟩
theorem mem_block_constraint_iff {f : M.admissible_endomorphisms} {x} : x ∈ (lattice_product_comparison f).1 ↔ x (.inr ()) = f.1 (x (.inl ())) := f.2.choose_spec.2 x
theorem exists_complementary_projection {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ e : M.admissible_endomorphisms, e * e = e ∧ Sub.transform_submodule e ⊤ = A ∧ Sub.transform_submodule (1 - e) ⊤ = B := by
  obtain ⟨Γ, e, hΓ, he⟩ := MatrixSubspace_1.linear_dependence_of_projection h
  have fix : ∀ w, (fun _ => w) ∈ A.1 → w = e w := fun w hw => (he w w).2 ⟨hw, by rw [sub_self]; exact B.1.zero_mem⟩
  have kill : ∀ w, (fun _ => w) ∈ B.1 → 0 = e w := fun w hw => (he w 0).2 ⟨A.1.zero_mem, by rwa [sub_zero]⟩
  refine ⟨⟨e, compatible_iff_exists_chart.2 ⟨Γ, hΓ⟩⟩, Subtype.ext (LinearMap.ext fun w => (fix _ ((he w _).1 rfl).1).symm),
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => (fix _ hy).symm⟩⟩,
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => sub_eq_self.2 (kill _ hy).symm⟩⟩⟩
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).1
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).2
private theorem idempotent_apply_apply {e : M.admissible_endomorphisms} (he : e * e = e) (w : M.W) : e.1 (e.1 w) = e.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val he) w
theorem ide_100 {e e' : M.admissible_endomorphisms} (he : e * e = e) (lie_bracket_eq_zero_of_ne : e' * e' = e')
    (h₁ : Sub.transform_submodule e (⊤ : M.Sub Unit) = Sub.transform_submodule e' ⊤)
    (h₂ : Sub.transform_submodule (1 - e) (⊤ : M.Sub Unit) = Sub.transform_submodule (1 - e') ⊤) : e = e' := by
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  obtain ⟨a, -, ha⟩ := h₁.le (Sub.mem_transform_submodule_iff.2 ⟨fun _ => w, trivial, rfl⟩)
  obtain ⟨b, -, hb⟩ := h₂.le (Sub.mem_transform_submodule_iff.2 ⟨fun _ => w, trivial, rfl⟩)
  have ha : e'.1 (a ()) = e.1 w := congrFun ha ()
  have hb : b () - e'.1 (b ()) = w - e.1 w := congrFun hb ()
  have fix : e'.1 (e.1 w) = e.1 w := by rw [← ha, idempotent_apply_apply lie_bracket_eq_zero_of_ne]
  have kill : e'.1 (w - e.1 w) = 0 := by rw [← hb, map_sub, idempotent_apply_apply lie_bracket_eq_zero_of_ne, sub_self]
  rw [map_sub, fix, sub_eq_zero] at kill
  exact kill.symm
theorem invariant_iff_inf_sup_complement {e : M.admissible_endomorphisms} (he : e * e = e) (S : M.Sub ι) :
    S.transform_submodule e ≤ S ↔ S = S ⊓ Sub.transform_submodule e ⊤ ⊔ S ⊓ Sub.transform_submodule (1 - e) ⊤ := by
  constructor
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    have hex : (fun i => e.1 (x i)) ∈ S.1 := h ⟨x, hx, rfl⟩
    exact Submodule.mem_sup.2 ⟨_, ⟨hex, x, trivial, rfl⟩, _, ⟨S.1.sub_mem hx hex, x, trivial, rfl⟩,
      add_sub_cancel _ x⟩
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h.le hx)
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [idempotent_apply_apply he]) hy
private theorem Sub.transform_eq_inverse_transform (f : M.admissible_endomorphismsˣ) (A : M.Sub ι) : A.transform_submodule f.1 = A.transform_submodule_2 f⁻¹.1 := by
  refine le_antisymm ((Sub.transform_submodule_galois_connection _ _ _).1 ?_) fun x hx => ⟨_, hx, funext fun i => ?_⟩
  · rw [← Sub.transform_submodule_mul, Units.inv_mul, Sub.transform_submodule_one]
  · exact LinearMap.congr_fun (congrArg Subtype.val f.mul_inv) (x i)
private theorem Sub.transform_matrix_map_comm (f : M.admissible_endomorphisms) (t : Matrix κ ι R) (B : M.Sub κ) :
    (B.exi_108 t).transform_submodule_2 f = (B.transform_submodule_2 f).exi_108 t := Subtype.ext <| by
  change (B.1.comap _).comap _ = (B.1.comap _).comap _
  rw [← Submodule.comap_comp, MatrixSubspace_1.matrix_action_comp_left, Submodule.comap_comp]
theorem exists_measure_preserving_transform (f : M.admissible_endomorphismsˣ) : ∃ φ : M.Hom M, ∀ ι [Fintype ι] A, φ.app ι A = A.transform_submodule f.1 := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨Sub.transform_submodule f.1, fun _ _ => (Sub.transform_submodule_galois_connection _).l_sup⟩, fun A B => ?_⟩, ?_,
    (Sub.transform_submodule_galois_connection _).l_bot⟩, fun t A => Sub.transform_submodule_map _ t A, fun t B => ?_⟩, fun _ _ _ => rfl⟩
  · simp only [Sub.transform_eq_inverse_transform]
    exact (Sub.transform_submodule_galois_connection _).u_inf
  · exact (Sub.transform_eq_inverse_transform f ⊤).trans (Sub.transform_submodule_galois_connection _).u_top
  · change (B.exi_108 t).transform_submodule f.1 = (B.transform_submodule f.1).exi_108 t
    simp only [Sub.transform_eq_inverse_transform, Sub.transform_matrix_map_comm]
private theorem admissible_endomorphism_chart (f : M.admissible_endomorphisms) : MatrixSubspace_1.AnalyticSolutionChart (lattice_product_comparison f) f.1 := fun _ => mem_block_constraint_iff
private theorem transform_submodule_eq_matrix_action (f : M.admissible_endomorphisms) (A : M.Sub ι) : A.transform_submodule f = MatrixSubspace_1.relation_image (MatrixSubspace_1.diagonal_relation ι (lattice_product_comparison f)) A :=
  Subtype.ext (MatrixSubspace_1.map_subobject_carrier (admissible_endomorphism_chart f).mem_graph_iff_2 A).symm
private theorem transform_submodule_eq_matrix_pullback (f : M.admissible_endomorphisms) (A : M.Sub ι) :
    A.transform_submodule_2 f = MatrixSubspace_1.relation_preimage (MatrixSubspace_1.diagonal_relation ι (lattice_product_comparison f)) A :=
  Subtype.ext (MatrixSubspace_1.comap_subobject_carrier (admissible_endomorphism_chart f).mem_graph_iff_2 A).symm
theorem Hom.exists_compatible_endomorphism_map {N : int_102.{u} R} (φ : M.Hom N) : ∃ ψ : M.admissible_endomorphisms →ₐ[R] N.admissible_endomorphisms,
    (∀ f, φ.app _ (lattice_product_comparison f) = lattice_product_comparison (ψ f)) ∧
    (∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.transform_submodule f) = (φ.app ι A).transform_submodule (ψ f)) ∧
    ∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.transform_submodule_2 f) = (φ.app ι A).transform_submodule_2 (ψ f) := by
  choose g hg using fun f : M.admissible_endomorphisms => (admissible_endomorphism_chart f).cont_diff_at_complex_linear_apply φ
  let ψ : M.admissible_endomorphisms → N.admissible_endomorphisms := fun f => ⟨g f, compatible_iff_exists_chart.2 ⟨_, hg f⟩⟩
  have spec : ∀ {f : M.admissible_endomorphisms} {f' : N.admissible_endomorphisms} {Γ}, MatrixSubspace_1.AnalyticSolutionChart Γ f.1 → MatrixSubspace_1.AnalyticSolutionChart (φ.app _ Γ) f'.1 → ψ f = f' :=
    fun hΓ h => Subtype.ext ((hg _).log_height_algebra_map ((admissible_endomorphism_chart _).analytic_solution_chart_unique hΓ ▸ h))
  have scalar : ∀ r, ψ (algebraMap R _ r) = algebraMap R _ r := fun r =>
    spec (MatrixSubspace_1.analytic_solution_chart_scalar r) (MatrixSubspace_1.hom_map_scalar φ r ▸ MatrixSubspace_1.analytic_solution_chart_scalar r)
  have h_loc_14129 : ∀ f, φ.app _ (lattice_product_comparison f) = lattice_product_comparison (ψ f) := fun f => (hg f).analytic_solution_chart_unique (admissible_endomorphism_chart (ψ f))
  refine ⟨{ toFun := ψ
            map_one' := by simpa using scalar 1
            map_zero' := by simpa using scalar 0
            map_mul' f f' := spec ((admissible_endomorphism_chart f).mul (admissible_endomorphism_chart f'))
              (MatrixSubspace_1.hom_map_graph_sum φ _ _ ▸ (hg f).mul (hg f'))
            map_add' f f' := spec ((admissible_endomorphism_chart f).add (admissible_endomorphism_chart f'))
              (MatrixSubspace_1.hom_map_graph_product φ _ _ ▸ (hg f).add (hg f'))
            commutes' := scalar }, h_loc_14129, fun f ι _ A => ?_, fun f ι _ A => ?_⟩
  · rw [transform_submodule_eq_matrix_action, transform_submodule_eq_matrix_action, MatrixSubspace_1.hom_map_direct_image, MatrixSubspace_1.map_indexed_relation, h_loc_14129]
    rfl
  · rw [transform_submodule_eq_matrix_pullback, transform_submodule_eq_matrix_pullback, MatrixSubspace_1.hom_map_inverse_image, MatrixSubspace_1.map_indexed_relation, h_loc_14129]
    rfl
end int_102

end Ari_102
