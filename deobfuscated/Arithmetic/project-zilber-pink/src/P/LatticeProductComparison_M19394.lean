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
theorem is_compatible_endomorphism.mul {f g : Module.End R M.W} (hf : M.is_compatible_endomorphism f) (hg : M.is_compatible_endomorphism g) : M.is_compatible_endomorphism (f * g) :=
  (compatible_iff_exists_chart.1 hf).elim fun _ hΓ => (compatible_iff_exists_chart.1 hg).elim fun _ hΔ => compatible_iff_exists_chart.2 ⟨_, hΓ.mul hΔ⟩
theorem is_compatible_endomorphism.add {f g : Module.End R M.W} (hf : M.is_compatible_endomorphism f) (hg : M.is_compatible_endomorphism g) : M.is_compatible_endomorphism (f + g) :=
  (compatible_iff_exists_chart.1 hf).elim fun _ hΓ => (compatible_iff_exists_chart.1 hg).elim fun _ hΔ => compatible_iff_exists_chart.2 ⟨_, hΓ.add hΔ⟩
theorem compatible_algebra_map (r : R) : M.is_compatible_endomorphism (algebraMap R (Module.End R M.W) r) :=
  compatible_iff_exists_chart.2 ⟨_, MatrixSubspace_1.analytic_solution_chart_scalar (M := M) r⟩
def admissible_endomorphisms (M : int_102.{u} R) : Subalgebra R (Module.End R M.W) where
  carrier := {f | M.is_compatible_endomorphism f}
  mul_mem' := is_compatible_endomorphism.mul
  add_mem' := is_compatible_endomorphism.add
  algebraMap_mem' := compatible_algebra_map
def lattice_product_comparison (f : M.admissible_endomorphisms) : M.Sub (Unit ⊕ Unit) := ⟨f.2.choose, f.2.choose_spec.1⟩
theorem mem_block_constraint_iff {f : M.admissible_endomorphisms} {x} : x ∈ (lattice_product_comparison f).1 ↔ x (.inr ()) = f.1 (x (.inl ())) :=
  f.2.choose_spec.2 x
private theorem admissible_endomorphism_chart (f : M.admissible_endomorphisms) : MatrixSubspace_1.AnalyticSolutionChart (lattice_product_comparison f) f.1 :=
  fun _ => mem_block_constraint_iff
theorem map_mem_admissible (f : M.admissible_endomorphisms) (A : M.Sub ι) : A.1.map (LinearMap.compLeft f.1 ι) ∈ M.D ι :=
  MatrixSubspace_1.map_subobject_carrier (admissible_endomorphism_chart f).mem_graph_iff_2 A ▸ (MatrixSubspace_1.relation_image _ A).2
def Sub.transform_submodule (f : M.admissible_endomorphisms) (A : M.Sub ι) : M.Sub ι :=
  ⟨A.1.map (LinearMap.compLeft f.1 ι), map_mem_admissible f A⟩
theorem comap_mem_admissible (f : M.admissible_endomorphisms) (A : M.Sub ι) :
    A.1.comap (LinearMap.compLeft f.1 ι) ∈ M.D ι :=
  MatrixSubspace_1.comap_subobject_carrier (admissible_endomorphism_chart f).mem_graph_iff_2 A ▸ (MatrixSubspace_1.relation_preimage _ A).2
def Sub.transform_submodule_2 (f : M.admissible_endomorphisms) (A : M.Sub ι) : M.Sub ι :=
  ⟨A.1.comap (LinearMap.compLeft f.1 ι), comap_mem_admissible f A⟩
theorem Sub.mem_transform_submodule_iff {f : M.admissible_endomorphisms} {A : M.Sub ι} {y} :
    y ∈ (A.transform_submodule f).1 ↔ ∃ x ∈ A.1, (fun i => f.1 (x i)) = y := Iff.rfl
theorem Sub.mem_transform_iff {f : M.admissible_endomorphisms} {A : M.Sub ι} {x} :
    x ∈ (A.transform_submodule_2 f).1 ↔ (fun i => f.1 (x i)) ∈ A.1 := Iff.rfl
theorem Sub.transform_submodule_galois_connection (f : M.admissible_endomorphisms) : GaloisConnection (Sub.transform_submodule (ι := ι) f) (Sub.transform_submodule_2 f) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem Sub.transform_submodule_mul (f g : M.admissible_endomorphisms) (A : M.Sub ι) :
    A.transform_submodule (f * g) = (A.transform_submodule g).transform_submodule f :=
  Subtype.ext (Submodule.map_comp (LinearMap.compLeft g.1 ι) (LinearMap.compLeft f.1 ι) A.1)
theorem Sub.transform_submodule_one (A : M.Sub ι) : A.transform_submodule 1 = A :=
  Subtype.ext (Submodule.map_id A.1)
theorem Sub.transform_zero (A : M.Sub ι) : A.transform_submodule 0 = ⊥ :=
  Subtype.ext (Submodule.map_zero A.1)
theorem Sub.transform_add_le_sup (f g : M.admissible_endomorphisms) (A : M.Sub ι) :
    A.transform_submodule (f + g) ≤ A.transform_submodule f ⊔ A.transform_submodule g := by
  rw [Sub.le_iff_pointwise, Sub.val_sup_1]
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.add_mem_sup (s := LinearMap.compLeft f.1 ι x) (t := LinearMap.compLeft g.1 ι x)
    ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩
private theorem arithmetic_map (f : M.admissible_endomorphisms) (t : Matrix κ ι R) (x : ι → M.W) :
    arithmeticAction_1 M.W t (fun i => f.1 (x i)) = fun k => f.1 (arithmeticAction_1 M.W t x k) := by
  funext k
  simp only [binary_map_apply_eq_sum, map_sum, map_smul]
theorem Sub.transform_submodule_map (f : M.admissible_endomorphisms) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).transform_submodule f = (A.transform_submodule f).map t := by
  refine Subtype.ext ?_
  simp only [Sub.transform_submodule, Sub.map, ← Submodule.map_comp]
  exact congrArg (Submodule.map · A.1) (LinearMap.ext fun x => (arithmetic_map f t x).symm)
theorem Sub.transform_submodule_pow (f : M.admissible_endomorphisms) (U : M.Sub Unit) :
    (U.pow ι).transform_submodule f = (U.transform_submodule f).pow ι := by
  ext y
  simp only [Sub.mem_transform_submodule_iff, Sub.aeval_mem_submodule_pow]
  refine ⟨fun ⟨x, hx, h⟩ i => ⟨fun _ => x i, hx i, by subst h; rfl⟩, fun h => ?_⟩
  choose u hu e using h
  exact ⟨fun i => u i (), hu, funext fun i => congrFun (e i) ()⟩
def endomorphism_matrix_action (t : Matrix κ ι M.admissible_endomorphisms) : (ι → M.W) →ₗ[R] (κ → M.W) :=
  LinearMap.pi fun k => ∑ i, (t k i).1 ∘ₗ LinearMap.proj i
theorem endomorphism_matrix_apply (t : Matrix κ ι M.admissible_endomorphisms) (x : ι → M.W) (k : κ) :
    endomorphism_matrix_action t x k = ∑ i, (t k i).1 (x i) := by
  simp [endomorphism_matrix_action, LinearMap.sum_apply]
theorem exists_graph_submodule (t : Matrix κ ι M.admissible_endomorphisms) :
    ∃ Γ ∈ M.D (ι ⊕ κ), ∀ x, x ∈ Γ ↔ (fun k => x (.inr k)) = endomorphism_matrix_action t fun i => x (.inl i) :=
  ⟨_, (MatrixSubspace_1.matrix_graph_subobject fun k i => lattice_product_comparison (t k i)).2, fun x => by
    simp only [MatrixSubspace_1.mem_graph_iff_3 fun k i => admissible_endomorphism_chart (t k i), funext_iff, endomorphism_matrix_apply]⟩
theorem map_matrix_action_mem (t : Matrix κ ι M.admissible_endomorphisms) (A : M.Sub ι) : A.1.map (endomorphism_matrix_action t) ∈ M.D κ := by
  obtain ⟨Γ, hΓ, h⟩ := exists_graph_submodule t
  exact MatrixSubspace_1.map_subobject_carrier (G := ⟨Γ, hΓ⟩) h A ▸ (MatrixSubspace_1.relation_image _ A).2
theorem comap_matrix_action_mem (t : Matrix κ ι M.admissible_endomorphisms) (B : M.Sub κ) :
    B.1.comap (endomorphism_matrix_action t) ∈ M.D ι := by
  obtain ⟨Γ, hΓ, h⟩ := exists_graph_submodule t
  exact MatrixSubspace_1.comap_subobject_carrier (G := ⟨Γ, hΓ⟩) h B ▸ (MatrixSubspace_1.relation_preimage _ B).2
def Sub.matrix_image_submodule (t : Matrix κ ι M.admissible_endomorphisms) (A : M.Sub ι) : M.Sub κ :=
  ⟨A.1.map (endomorphism_matrix_action t), map_matrix_action_mem t A⟩
def Sub.transform_submodule_1 (t : Matrix κ ι M.admissible_endomorphisms) (B : M.Sub κ) : M.Sub ι :=
  ⟨B.1.comap (endomorphism_matrix_action t), comap_matrix_action_mem t B⟩
theorem exists_complementary_projection {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ e : M.admissible_endomorphisms, e * e = e ∧ Sub.transform_submodule e ⊤ = A ∧ Sub.transform_submodule (1 - e) ⊤ = B := by
  obtain ⟨Γ, e, hΓ, he⟩ := MatrixSubspace_1.linear_dependence_of_projection h
  have hA : ∀ w, (fun _ : Unit => e w) ∈ A.1 := fun w => ((he w _).1 rfl).1
  have automorphism_fixes : ∀ a, (fun _ : Unit => a) ∈ A.1 → e a = a := fun a ha =>
    ((he a a).2 ⟨ha, by rw [sub_self]; exact B.1.zero_mem⟩).symm
  refine ⟨⟨e, compatible_iff_exists_chart.2 ⟨Γ, hΓ⟩⟩, Subtype.ext (LinearMap.ext fun w => automorphism_fixes _ (hA w)), ?_, ?_⟩
  · ext x
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ hA (y ()), fun hx => ⟨x, by simp, funext fun i => automorphism_fixes _ hx⟩⟩
  · ext x
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ ((he (y ()) _).1 rfl).2, fun hx => ⟨x, by simp, funext fun i =>
      sub_eq_self.2 ((he _ 0).2 ⟨A.1.zero_mem, by rw [sub_zero]; exact hx⟩).symm⟩⟩
private theorem idempotent_apply_apply {e : M.admissible_endomorphisms} (he : e * e = e) (w : M.W) : e.1 (e.1 w) = e.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val he) w
private theorem dual_pairing_dimension_bound {g : M.admissible_endomorphisms} {w : M.W} :
    (fun _ : Unit => w) ∈ (Sub.transform_submodule g (⊤ : M.Sub Unit)).1 ↔ ∃ u, g.1 u = w :=
  ⟨fun ⟨x, _, hx⟩ => ⟨x (), congrFun hx ()⟩,
    fun ⟨u, hu⟩ => ⟨fun _ => u, by simp, funext fun _ => hu⟩⟩
theorem ide_100 {e e' : M.admissible_endomorphisms} (he : e * e = e) (lie_bracket_eq_zero_of_ne : e' * e' = e')
    (h₁ : Sub.transform_submodule e (⊤ : M.Sub Unit) = Sub.transform_submodule e' ⊤)
    (h₂ : Sub.transform_submodule (1 - e) (⊤ : M.Sub Unit) = Sub.transform_submodule (1 - e') ⊤) : e = e' := by
  have k : ∀ {g g' : M.admissible_endomorphisms}, g' * g' = g' → Sub.transform_submodule g (⊤ : M.Sub Unit) = Sub.transform_submodule g' ⊤ →
      g' * g = g := fun {g g'} hg' h => Subtype.ext <| LinearMap.ext fun w => by
    obtain ⟨u, hu⟩ := dual_pairing_dimension_bound.1 (h ▸ (dual_pairing_dimension_bound (g := g)).2 ⟨w, rfl⟩)
    show g'.1 (g.1 w) = g.1 w
    rw [← hu, idempotent_apply_apply hg']
  have h₃ := k (IsIdempotentElem.one_sub lie_bracket_eq_zero_of_ne) h₂
  simpa [mul_sub, sub_mul, k lie_bracket_eq_zero_of_ne h₁] using h₃.symm
theorem invariant_iff_inf_sup_complement {e : M.admissible_endomorphisms} (he : e * e = e) (S : M.Sub ι) :
    S.transform_submodule e ≤ S ↔ S = S ⊓ Sub.transform_submodule e ⊤ ⊔ S ⊓ Sub.transform_submodule (1 - e) ⊤ := by
  refine ⟨fun hS => ?_, fun hS => Sub.le_iff_pointwise.2 ?_⟩
  · refine le_antisymm (Sub.le_iff_pointwise.2 fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    have hex : LinearMap.compLeft e.1 ι x ∈ S.1 := Sub.le_iff_pointwise.1 hS ⟨x, hx, rfl⟩
    rw [Sub.val_sup_1, show x = LinearMap.compLeft e.1 ι x + (x - LinearMap.compLeft e.1 ι x) by abel]
    exact Submodule.add_mem_sup ⟨hex, x, by simp, rfl⟩ ⟨S.1.sub_mem hx hex, x, by simp, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hS, Sub.val_sup_1] at hx
    obtain ⟨_, ⟨haS, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    refine (congrArg (· ∈ S.1) (funext fun i => ?_ : _ = LinearMap.compLeft e.1 ι y)).mpr haS
    simp [idempotent_apply_apply he]
private theorem Sub.transform_eq_inverse_transform (f : M.admissible_endomorphismsˣ) (A : M.Sub ι) :
    A.transform_submodule f.1 = A.transform_submodule_2 f⁻¹.1 := by
  refine le_antisymm ((Sub.transform_submodule_galois_connection _).le_iff_le.1 ?_) ?_
  · rw [← Sub.transform_submodule_mul, Units.inv_mul, Sub.transform_submodule_one]
  · have h := (Sub.transform_submodule_galois_connection f.1).monotone_l ((Sub.transform_submodule_galois_connection (f⁻¹).1).l_u_le A)
    rwa [← Sub.transform_submodule_mul, Units.mul_inv, Sub.transform_submodule_one] at h
theorem exists_measure_preserving_transform (f : M.admissible_endomorphismsˣ) :
    ∃ φ : M.Hom M, ∀ ι [Fintype ι] A, φ.app ι A = A.transform_submodule f.1 :=
  ⟨{ app := fun ι _ =>
      { toFun := fun A => A.transform_submodule f.1
        map_sup' := fun A B => (Sub.transform_submodule_galois_connection f.1).l_sup
        map_inf' := fun A B => by simpa only [Sub.transform_eq_inverse_transform] using (Sub.transform_submodule_galois_connection (f⁻¹).1).u_inf
        map_top' := by simpa only [Sub.transform_eq_inverse_transform] using (Sub.transform_submodule_galois_connection (f⁻¹).1).u_top
        map_bot' := (Sub.transform_submodule_galois_connection f.1).l_bot }
     map_polynomial_action := fun t A => Sub.transform_submodule_map f.1 t A
     matrix_identity_2 := fun t B => by
       show (B.exi_108 t).transform_submodule f.1 = (B.transform_submodule f.1).exi_108 t
       ext x
       simp only [Sub.transform_eq_inverse_transform, Sub.mem_transform_iff, Sub.mem_matrix_preimage_iff, arithmetic_map] },
    fun _ _ _ => rfl⟩
private theorem transform_submodule_eq_matrix_action (f : M.admissible_endomorphisms) (A : M.Sub ι) :
    A.transform_submodule f = MatrixSubspace_1.relation_image (MatrixSubspace_1.diagonal_relation ι (lattice_product_comparison f)) A :=
  Subtype.ext (MatrixSubspace_1.map_subobject_carrier (admissible_endomorphism_chart f).mem_graph_iff_2 A).symm
private theorem transform_submodule_eq_matrix_pullback (f : M.admissible_endomorphisms) (A : M.Sub ι) :
    A.transform_submodule_2 f = MatrixSubspace_1.relation_preimage (MatrixSubspace_1.diagonal_relation ι (lattice_product_comparison f)) A :=
  Subtype.ext (MatrixSubspace_1.comap_subobject_carrier (admissible_endomorphism_chart f).mem_graph_iff_2 A).symm
theorem Hom.exists_compatible_endomorphism_map {N : int_102.{u} R} (φ : M.Hom N) : ∃ ψ : M.admissible_endomorphisms →ₐ[R] N.admissible_endomorphisms,
    (∀ f, φ.app _ (lattice_product_comparison f) = lattice_product_comparison (ψ f)) ∧
    (∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.transform_submodule f) = (φ.app ι A).transform_submodule (ψ f)) ∧
    ∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.transform_submodule_2 f) = (φ.app ι A).transform_submodule_2 (ψ f) := by
  have ex : ∀ f : M.admissible_endomorphisms, ∃ g : N.admissible_endomorphisms, MatrixSubspace_1.AnalyticSolutionChart (φ.app _ (lattice_product_comparison f)) g.1 :=
    fun f => let ⟨g, hg⟩ := (admissible_endomorphism_chart f).cont_diff_at_complex_linear_apply φ; ⟨⟨g, compatible_iff_exists_chart.2 ⟨_, hg⟩⟩, hg⟩
  choose ψ hψ using ex
  have key : ∀ f g {Γ}, MatrixSubspace_1.AnalyticSolutionChart Γ (f : M.admissible_endomorphisms).1 →
      MatrixSubspace_1.AnalyticSolutionChart (φ.app _ Γ) (g : N.admissible_endomorphisms).1 → ψ f = g := fun f g _ h hg =>
    Subtype.ext ((hψ f).log_height_algebra_map ((admissible_endomorphism_chart f).analytic_solution_chart_unique h ▸ hg))
  have hcomm : ∀ r, ψ (algebraMap R M.admissible_endomorphisms r) = algebraMap R N.admissible_endomorphisms r := fun r =>
    key _ _ (MatrixSubspace_1.analytic_solution_chart_scalar r)
      (MatrixSubspace_1.hom_map_scalar φ r ▸ MatrixSubspace_1.analytic_solution_chart_scalar r)
  have hg : ∀ f, φ.app _ (lattice_product_comparison f) = lattice_product_comparison (ψ f) := fun f => (hψ f).analytic_solution_chart_unique (admissible_endomorphism_chart (ψ f))
  refine ⟨{ toFun := ψ
            map_one' := by simpa using hcomm 1
            map_mul' f g := key _ _ ((admissible_endomorphism_chart f).mul (admissible_endomorphism_chart g))
              (MatrixSubspace_1.hom_map_graph_sum φ _ _ ▸ (hψ f).mul (hψ g))
            map_zero' := by simpa using hcomm 0
            map_add' f g := key _ _ ((admissible_endomorphism_chart f).add (admissible_endomorphism_chart g))
              (MatrixSubspace_1.hom_map_graph_product φ _ _ ▸ (hψ f).add (hψ g))
            commutes' := hcomm }, hg, fun f ι _ A => ?_, fun f ι _ A => ?_⟩ <;>
  simp only [transform_submodule_eq_matrix_action, transform_submodule_eq_matrix_pullback, MatrixSubspace_1.hom_map_direct_image, MatrixSubspace_1.hom_map_inverse_image,
    MatrixSubspace_1.map_indexed_relation, hg] <;> rfl
end int_102

end Ari_102
