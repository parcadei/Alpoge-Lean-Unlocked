module

public import P.ExistsBoundAfterMatrixMap_M80787
import P.ExistsFieldExtensionOfIntegral_M63154

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace int_102
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section colored_interpolation_condition
variable {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]

private def exists_independent_test_columns (ι : Type) (P : ∀ i, Submodule R (ι → V i)) : Submodule R (ι → ∀ i, V i) :=
  ⨅ i, (P i).comap ((LinearMap.proj i : (∀ i, V i) →ₗ[R] V i).compLeft ι)

private theorem arithmetic_action_membership_criterion {ι : Type} {P : ∀ i, Submodule R (ι → V i)} {x : ι → ∀ i, V i} :
    x ∈ exists_independent_test_columns ι P ↔ ∀ i, (fun k => x k i) ∈ P i := Submodule.mem_iInf _

private theorem coordinate_subobject_inf {ι : Type} (P Q : ∀ i, Submodule R (ι → V i)) :
    exists_independent_test_columns ι P ⊓ exists_independent_test_columns ι Q = exists_independent_test_columns ι fun i => P i ⊓ Q i := by
  ext x
  simp only [Submodule.mem_inf, arithmetic_action_membership_criterion, forall_and]

private theorem coordinate_subobject_sup {ι : Type} (P Q : ∀ i, Submodule R (ι → V i)) :
    exists_independent_test_columns ι P ⊔ exists_independent_test_columns ι Q = exists_independent_test_columns ι fun i => P i ⊔ Q i := by
  refine le_antisymm (sup_le (iInf_mono fun i => Submodule.comap_mono le_sup_left)
    (iInf_mono fun i => Submodule.comap_mono le_sup_right)) fun x hx => ?_
  choose y hy z hz hyz using fun i => Submodule.mem_sup.1 (arithmetic_action_membership_criterion.1 hx i)
  exact Submodule.mem_sup.2 ⟨fun k i => y i k, arithmetic_action_membership_criterion.2 hy, fun k i => z i k, arithmetic_action_membership_criterion.2 hz,
    funext fun k => funext fun i => congrFun (hyz i) k⟩

private theorem map_product_action {ι κ : Type} [Fintype ι] (t : Matrix κ ι R)
    (P : ∀ i, Submodule R (ι → V i)) :
    (exists_independent_test_columns ι P).map (arithmeticAction_1 (∀ i, V i) t) = exists_independent_test_columns κ fun i => (P i).map (arithmeticAction_1 (V i) t) := by
  ext x
  simp only [Submodule.mem_map, arithmetic_action_membership_criterion]
  refine ⟨fun ⟨y, hy, e⟩ i => e ▸ ⟨_, hy i, (MatrixSubspace_1.arithmetic_action_pi_apply t y i).symm⟩, fun h => ?_⟩
  choose y hy hyx using h
  exact ⟨fun k i => y i k, hy, funext₂ fun k i =>
    (congrFun (MatrixSubspace_1.arithmetic_action_pi_apply t (fun k i => y i k) i) k).trans (congrFun (hyx i) k)⟩

private theorem comap_product_action {ι κ : Type} [Fintype ι] (t : Matrix κ ι R)
    (P : ∀ i, Submodule R (κ → V i)) :
    (exists_independent_test_columns κ P).comap (arithmeticAction_1 (∀ i, V i) t) = exists_independent_test_columns ι fun i => (P i).comap (arithmeticAction_1 (V i) t) := by
  ext x
  simp only [Submodule.mem_comap, arithmetic_action_membership_criterion]
  exact forall_congr' fun i => by rw [MatrixSubspace_1.arithmetic_action_pi_apply]
end colored_interpolation_condition

theorem product_submodule_family_axioms {I : Type} (M : I → int_102.{u} R) : SubmoduleFamilyAxioms R (∀ i, (M i).W)
    fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1} := by
  have key : ∀ {ι : Type} {A : Submodule R (ι → ∀ i, (M i).W)},
      (∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1) ↔
        ∃ S : ∀ i, (M i).Sub ι, A = exists_independent_test_columns ι fun i => (S i).1 := fun {ι A} =>
    exists_congr fun S => ⟨fun h => Submodule.ext fun x => (h x).trans arithmetic_action_membership_criterion.symm,
      fun h x => h ▸ arithmetic_action_membership_criterion⟩
  refine ⟨fun ι _ => key.2 ⟨fun _ => ⊥, ?_⟩, fun hA hB => ?_, fun hA hB => ?_, fun t _ hA => ?_,
    fun t _ hB => ?_⟩
  · ext x
    simp [arithmetic_action_membership_criterion, funext_iff, forall_comm (α := ι)]
  · obtain ⟨⟨S, rfl⟩, ⟨T, rfl⟩⟩ := And.intro (key.1 hA) (key.1 hB)
    exact key.2 ⟨S ⊓ T, coordinate_subobject_inf _ _⟩
  · obtain ⟨⟨S, rfl⟩, ⟨T, rfl⟩⟩ := And.intro (key.1 hA) (key.1 hB)
    exact key.2 ⟨S ⊔ T, coordinate_subobject_sup _ _⟩
  · obtain ⟨S, rfl⟩ := key.1 hA
    exact key.2 ⟨fun i => (S i).map t, map_product_action t _⟩
  · obtain ⟨S, rfl⟩ := key.1 hB
    exact key.2 ⟨fun i => (S i).exi_108 t, comap_product_action t _⟩
def wei_100 {I : Type} (M : I → int_102.{u} R) : int_102.{u} R := reindex_bounded_family (∀ i, (M i).W)
  (fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1}) (product_submodule_family_axioms M)
def quotient_submodule_lifts (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Set (ι × κ → M.W) :=
  {x | ∃ h : ∀ i, (fun k => x (i, k)) ∈ A.1, (fun i => Submodule.Quotient.mk ⟨_, h i⟩) ∈ S}
omit [Fintype κ] in
private theorem quotient_submodule_extension (A B : M.Sub κ) {ι : Type}
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) {x : ι × κ → M.W} :
    x ∈ quotient_submodule_lifts A B S ↔ x ∈ MatrixSubspace_1.exists_field_extension_of_integral (MatrixSubspace_1.uncurry_submodule_linear_map A.1 ι)
      ((B.1.comap A.1.subtype).mkQ.compLeft ι) S := by
  refine ⟨fun ⟨h, hs⟩ => ⟨fun i => ⟨_, h i⟩, hs, rfl⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨fun i => (y i).2, hy⟩
omit [Fintype κ] in
theorem add_mem_quotient_preimage (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    {x y} (hx : x ∈ quotient_submodule_lifts A B S) (hy : y ∈ quotient_submodule_lifts A B S) : x + y ∈ quotient_submodule_lifts A B S :=
  (quotient_submodule_extension A B S).2 (add_mem ((quotient_submodule_extension A B S).1 hx) ((quotient_submodule_extension A B S).1 hy))
omit [Fintype κ] in
theorem zero_mem_quotient_preimage (A B : M.Sub κ) {ι : Type}
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    0 ∈ quotient_submodule_lifts A B S := (quotient_submodule_extension A B S).2 (zero_mem _)
omit [Fintype κ] in
theorem smul_mem_quotient_preimage (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    (c : R) {x} (hx : x ∈ quotient_submodule_lifts A B S) : c • x ∈ quotient_submodule_lifts A B S :=
  (quotient_submodule_extension A B S).2 (Submodule.smul_mem _ c ((quotient_submodule_extension A B S).1 hx))
def lift_quotient_submodule (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Submodule R (ι × κ → M.W) where
  carrier := quotient_submodule_lifts A B S
  add_mem' := add_mem_quotient_preimage A B S
  zero_mem' := zero_mem_quotient_preimage A B S
  smul_mem' := smul_mem_quotient_preimage A B S
def Sub.exists_complementary_rank_minor (ι : Type) [Fintype ι] (A : M.Sub κ) : M.Sub (ι × κ) :=
  (Sub.wei_100 fun _ : ι => A).exi_108 (complexity_select_option R Prod.swap)
theorem Sub.mem_swapped_product_iff {A : M.Sub κ} {x} : x ∈ (A.exists_complementary_rank_minor ι).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  by simp only [Sub.exists_complementary_rank_minor, Sub.mem_selection_preimage_iff, Sub.mem_weighted_product_iff, Function.comp_apply, Prod.swap_prod_mk]
section h_arg_14550
variable (A B : M.Sub κ) {ι ι' : Type}
omit [Fintype κ] in
private theorem lift_quotient_eq_comap (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    lift_quotient_submodule A B S = MatrixSubspace_1.exists_field_extension_of_integral (MatrixSubspace_1.uncurry_submodule_linear_map A.1 ι)
      ((B.1.comap A.1.subtype).mkQ.compLeft ι) S :=
  SetLike.ext fun _ => quotient_submodule_extension A B S
omit [Fintype κ] in
private theorem surjective_quotient_comp_left (ι : Type) :
    Function.Surjective ((B.1.comap A.1.subtype).mkQ.compLeft ι) :=
  MatrixSubspace_1.surjective_comp_left (Submodule.mkQ_surjective _)
omit [Fintype κ] in
private theorem lift_quotient_submodule_le_iff_1 {S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    lift_quotient_submodule A B S ≤ lift_quotient_submodule A B T ↔ S ≤ T := by
  rw [lift_quotient_eq_comap, lift_quotient_eq_comap]
  exact MatrixSubspace_1.valuation_algebra_map_le_one_of_mem (MatrixSubspace_1.coordinate_submodule_map_injective _) (surjective_quotient_comp_left A B ι)
omit [Fintype κ] in
private theorem lift_quotient_submodule_inf (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    lift_quotient_submodule A B (S ⊓ T) = lift_quotient_submodule A B S ⊓ lift_quotient_submodule A B T := by
  simp only [lift_quotient_eq_comap]
  exact MatrixSubspace_1.map_inf_of_injective (MatrixSubspace_1.coordinate_submodule_map_injective _) S T
omit [Fintype κ] in
private theorem lift_quotient_submodule_sup (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    lift_quotient_submodule A B (S ⊔ T) = lift_quotient_submodule A B S ⊔ lift_quotient_submodule A B T := by
  simp only [lift_quotient_eq_comap]
  exact MatrixSubspace_1.transfer_sup_1 (surjective_quotient_comp_left A B ι) S T
private theorem lift_quotient_submodule_bound [Fintype ι] :
    lift_quotient_submodule A B (ι := ι) ⊤ = (A.exists_complementary_rank_minor ι).1 :=
  SetLike.ext fun _ => (Sub.mem_swapped_product_iff.trans ⟨fun h => ⟨h, Submodule.mem_top⟩, fun ⟨h, _⟩ => h⟩).symm
private theorem lift_quotient_submodule_of_le [Fintype ι] (hBA : B ≤ A) :
    lift_quotient_submodule A B (ι := ι) ⊥ = (B.exists_complementary_rank_minor ι).1 :=
  SetLike.ext fun _ => (Sub.mem_swapped_product_iff.trans ⟨fun h => ⟨fun i => Sub.le_iff_pointwise.1 hBA (h i),
    by simpa [funext_iff] using h⟩,
    fun ⟨_, hs⟩ i => by simpa using congrFun ((Submodule.mem_bot R).1 hs) i⟩).symm
open Classical in
private theorem lift_quotient_submodule_map [Fintype ι] (t : Matrix ι' ι R)
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    lift_quotient_submodule A B (S.map (arithmeticAction_1 _ t)) =
      (lift_quotient_submodule A B S).map (arithmeticAction_1 M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊔
        lift_quotient_submodule A B ⊥ := by
  simp only [lift_quotient_eq_comap]
  exact MatrixSubspace_1.map_submodule_eq_sup_of_surjective (surjective_quotient_comp_left A B ι) (MatrixSubspace_1.matrix_action_comp_left _ t)
    (MatrixSubspace_1.arithmetic_action_intertwines A.1 t) S
open Classical in
private theorem lift_quotient_submodule_comap [Fintype ι] (t : Matrix ι' ι R)
    (S : Submodule R (ι' → A.1 ⧸ B.1.comap A.1.subtype)) :
    lift_quotient_submodule A B (S.comap (arithmeticAction_1 _ t)) =
      (lift_quotient_submodule A B S).comap (arithmeticAction_1 M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊓
        lift_quotient_submodule A B ⊤ := by
  simp only [lift_quotient_eq_comap]
  exact MatrixSubspace_1.comap_inf_eq (MatrixSubspace_1.coordinate_submodule_map_injective _) (MatrixSubspace_1.matrix_action_comp_left _ t)
    (MatrixSubspace_1.arithmetic_action_intertwines A.1 t) S
omit [Fintype κ] in
private theorem exists_lift_inf_sup (X : Submodule R (ι × κ → M.W)) :
    ∃ S, lift_quotient_submodule A B S = X ⊓ lift_quotient_submodule A B ⊤ ⊔ lift_quotient_submodule A B ⊥ := by
  refine ⟨(X.comap (MatrixSubspace_1.uncurry_submodule_linear_map A.1 ι)).map ((B.1.comap A.1.subtype).mkQ.compLeft ι), ?_⟩
  simp only [lift_quotient_eq_comap]
  exact MatrixSubspace_1.lift_map_comap_eq_inf_sup X
end h_arg_14550
theorem quotient_submodule_family_axioms (A B : M.Sub κ) (hBA : B ≤ A) : SubmoduleFamilyAxioms R (A.1 ⧸ B.1.comap A.1.subtype)
    fun ι => {S | lift_quotient_submodule A B S ∈ M.D (ι × κ)} := by
  have hbot : ∀ (ι : Type) [Fintype ι],
      lift_quotient_submodule A B (⊥ : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) ∈ M.D (ι × κ) :=
    fun ι _ => lift_quotient_submodule_of_le A B (ι := ι) hBA ▸ (B.exists_complementary_rank_minor ι).2
  refine ⟨hbot, fun hS hT => ?_, fun hS hT => ?_, fun _ _ hS => ?_, fun _ _ hS => ?_⟩
  · simpa only [Set.mem_ofPred_eq, lift_quotient_submodule_inf] using M.inf_mem hS hT
  · simpa only [Set.mem_ofPred_eq, lift_quotient_submodule_sup] using M.sup_mem hS hT
  · simpa only [Set.mem_ofPred_eq, lift_quotient_submodule_map] using M.sup_mem (M.map_mem _ hS) (hbot _)
  · simpa only [Set.mem_ofPred_eq, lift_quotient_submodule_comap, lift_quotient_submodule_bound A B] using
      M.inf_mem (M.mem_comap_of_mem_fixed _ hS) (A.exists_complementary_rank_minor _).2
def sq_le_sum_norm_pow_sq (A B : M.Sub κ) (hBA : B ≤ A) : int_102.{u} R :=
  reindex_bounded_family (A.1 ⧸ B.1.comap A.1.subtype) (fun ι => {S | lift_quotient_submodule A B S ∈ M.D (ι × κ)}) (quotient_submodule_family_axioms A B hBA)
def product_subobject_1 {I : Type} {M : I → int_102.{u} R} {ι : Type} (S : ∀ i, (M i).Sub ι) : (wei_100 M).Sub ι :=
  ⟨(⨅ i, (S i).1.comap ((LinearMap.proj i : (∀ i, (M i).W) →ₗ[R] (M i).W).compLeft ι) :
    Submodule R (ι → ∀ i, (M i).W)), S, fun _ => Submodule.mem_iInf _⟩
section h_arg_4231
variable {I : Type} {N : I → int_102.{u} R}
omit [Fintype ι] in
theorem mem_pi_submodule_iff {S : ∀ i, (N i).Sub ι} {x} :
    x ∈ (product_subobject_1 S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := arithmetic_action_membership_criterion
omit [Fintype ι] in
private theorem exists_product_membership_witness (i : I) (x : ι → (N i).W) :
    ∃ y : ι → ∀ i, (N i).W, ∀ S : ∀ i, (N i).Sub ι, y ∈ (product_subobject_1 S).1 ↔ x ∈ (S i).1 := by
  classical
  refine ⟨fun k => Pi.single i (x k), fun S => mem_pi_submodule_iff.trans ⟨fun h => by simpa using h i,
    fun h j => ?_⟩⟩
  rcases eq_or_ne j i with rfl | hj <;> simp [*]
  exact zero_mem _
def weighted_product_component (A : (wei_100 N).Sub ι) (i : I) : (N i).Sub ι := A.2.choose i
omit [Fintype ι] in
theorem recover_submodule (A : (wei_100 N).Sub ι) : product_subobject_1 (weighted_product_component A) = A :=
  Sub.ext fun x => mem_pi_submodule_iff.trans (A.2.choose_spec x).symm
omit [Fintype ι] in
theorem product_submodule_bijective : Function.Bijective (product_subobject_1 : (∀ i, (N i).Sub ι) → (wei_100 N).Sub ι) :=
  ⟨fun S T h => funext fun i => Sub.ext fun x =>
    (exists_product_membership_witness i x).elim fun _ hy => by rw [← hy S, ← hy T, h],
    fun A => ⟨_, recover_submodule A⟩⟩
theorem product_subobject_le_iff {S T : ∀ i, (N i).Sub ι} : product_subobject_1 S ≤ product_subobject_1 T ↔ S ≤ T :=
  ⟨fun h i => Sub.le_iff_pointwise.2 fun x hx =>
    (exists_product_membership_witness i x).elim fun _ hy => (hy T).1 (Sub.le_iff_pointwise.1 h ((hy S).2 hx)),
    fun h => Sub.le_iff_pointwise.2 fun _ hy => mem_pi_submodule_iff.2 fun i => Sub.le_iff_pointwise.1 (h i) (mem_pi_submodule_iff.1 hy i)⟩
private def coordinate_submodule_map_1 : (∀ i, (N i).Sub ι) ≃o (wei_100 N).Sub ι :=
  ⟨Equiv.ofBijective product_subobject_1 product_submodule_bijective, product_subobject_le_iff⟩
theorem product_subobject_inf_1 (S T : ∀ i, (N i).Sub ι) : product_subobject_1 (S ⊓ T) = product_subobject_1 S ⊓ product_subobject_1 T :=
  coordinate_submodule_map_1.map_inf S T
theorem product_subobject_sup (S T : ∀ i, (N i).Sub ι) : product_subobject_1 (S ⊔ T) = product_subobject_1 S ⊔ product_subobject_1 T :=
  coordinate_submodule_map_1.map_sup S T
theorem product_subobject_top_1 : product_subobject_1 (⊤ : ∀ i, (N i).Sub ι) = ⊤ := coordinate_submodule_map_1.map_top
theorem product_subobject_bot_1 : product_subobject_1 (⊥ : ∀ i, (N i).Sub ι) = ⊥ := coordinate_submodule_map_1.map_bot
theorem product_subobject_commutes_with_map (t : Matrix κ ι R) (S : ∀ i, (N i).Sub ι) :
    product_subobject_1 (fun i => (S i).map t) = (product_subobject_1 S).map t :=
  Subtype.ext (map_product_action t fun i => (S i).1).symm
theorem product_subobject_matrix_map (t : Matrix κ ι R) (S : ∀ i, (N i).Sub κ) :
    product_subobject_1 (fun i => (S i).exi_108 t) = (product_subobject_1 S).exi_108 t :=
  Subtype.ext (comap_product_action t fun i => (S i).1).symm
omit [Fintype ι] in
theorem components_of_assembled_submodule (S : ∀ i, (N i).Sub ι) : weighted_product_component (product_subobject_1 S) = S :=
  product_submodule_bijective.1 (recover_submodule _)
def Hom.product_hom (φ : ∀ i, M.Hom (N i)) : M.Hom (wei_100 N) where
  app ι _ :=
    { toFun A := product_subobject_1 fun i => (φ i).app ι A
      map_sup' A B := (congrArg product_subobject_1 (funext fun _ => map_sup _ A B)).trans (product_subobject_sup _ _)
      map_inf' A B := (congrArg product_subobject_1 (funext fun _ => map_inf _ A B)).trans (product_subobject_inf_1 _ _)
      map_top' := (congrArg product_subobject_1 (funext fun _ => map_top _)).trans product_subobject_top_1
      map_bot' := (congrArg product_subobject_1 (funext fun _ => map_bot _)).trans product_subobject_bot_1 }
  map_polynomial_action t A := (congrArg product_subobject_1 (funext fun i => (φ i).map_polynomial_action t A)).trans (product_subobject_commutes_with_map t _)
  matrix_identity_2 t A := (congrArg product_subobject_1 (funext fun i => (φ i).matrix_identity_2 t A)).trans (product_subobject_matrix_map t _)
theorem Hom.product_hom_app (φ : ∀ i, M.Hom (N i)) (A : M.Sub ι) :
    (Hom.product_hom φ).app ι A = product_subobject_1 fun i => (φ i).app ι A := rfl
omit [Fintype ι] in
private theorem coordinate_submodule_of_product {A : (wei_100 N).Sub ι} {S : ∀ i, (N i).Sub ι} (h : product_subobject_1 S = A) :
    weighted_product_component A = S := h ▸ components_of_assembled_submodule S
private def coordinate_lattice_hom (i : I) (ι : Type) [Fintype ι] :
    BoundedLatticeHom ((wei_100 N).Sub ι) ((N i).Sub ι) where
  toFun A := weighted_product_component A i
  map_sup' A B := congrFun (coordinate_submodule_of_product (S := weighted_product_component A ⊔ weighted_product_component B)
    (by rw [product_subobject_sup, recover_submodule, recover_submodule])) i
  map_inf' A B := congrFun (coordinate_submodule_of_product (S := weighted_product_component A ⊓ weighted_product_component B)
    (by rw [product_subobject_inf_1, recover_submodule, recover_submodule])) i
  map_top' := congrFun (coordinate_submodule_of_product (S := ⊤) product_subobject_top_1) i
  map_bot' := congrFun (coordinate_submodule_of_product (S := ⊥) product_subobject_bot_1) i
theorem exists_product_projection (i : I) :
    ∃ φ : (wei_100 N).Hom (N i), ∀ ι [Fintype ι] S, φ.app ι (product_subobject_1 S) = S i :=
  ⟨⟨fun ι _ => coordinate_lattice_hom i ι,
    fun t A => congrFun (coordinate_submodule_of_product (S := fun i => (weighted_product_component A i).map t)
      (by rw [product_subobject_commutes_with_map, recover_submodule])) i,
    fun t B => congrFun (coordinate_submodule_of_product (S := fun i => (weighted_product_component B i).exi_108 t)
      (by rw [product_subobject_matrix_map, recover_submodule])) i⟩, fun _ _ S => congrFun (components_of_assembled_submodule S) i⟩
end h_arg_4231
section IteratedIdealBounds
variable {A B : M.Sub κ} {hBA : B ≤ A}
def product_index_submodule (S : (sq_le_sum_norm_pow_sq A B hBA).Sub ι) : M.Sub (ι × κ) := ⟨lift_quotient_submodule A B S.1, S.2⟩
theorem subobject_map_le_iff {S T : (sq_le_sum_norm_pow_sq A B hBA).Sub ι} : product_index_submodule S ≤ product_index_submodule T ↔ S ≤ T :=
  Sub.le_iff_pointwise.trans ((lift_quotient_submodule_le_iff_1 A B).trans Sub.le_iff_pointwise.symm)
theorem product_index_inf (S T : (sq_le_sum_norm_pow_sq A B hBA).Sub ι) : product_index_submodule (S ⊓ T) = product_index_submodule S ⊓ product_index_submodule T :=
  Subtype.ext (lift_quotient_submodule_inf A B S.1 T.1)
theorem product_index_sup (S T : (sq_le_sum_norm_pow_sq A B hBA).Sub ι) : product_index_submodule (S ⊔ T) = product_index_submodule S ⊔ product_index_submodule T :=
  Subtype.ext (lift_quotient_submodule_sup A B S.1 T.1)
theorem subspace_minor_left : product_index_submodule (⊤ : (sq_le_sum_norm_pow_sq A B hBA).Sub ι) = A.exists_complementary_rank_minor ι := Subtype.ext (lift_quotient_submodule_bound A B)
theorem subspace_minor_right : product_index_submodule (⊥ : (sq_le_sum_norm_pow_sq A B hBA).Sub ι) = B.exists_complementary_rank_minor ι := Subtype.ext (lift_quotient_submodule_of_le A B hBA)
open Classical in
theorem product_index_map {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (sq_le_sum_norm_pow_sq A B hBA).Sub ι) :
    product_index_submodule (S.map t) =
      (product_index_submodule S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.exists_complementary_rank_minor ι' :=
  Subtype.ext ((lift_quotient_submodule_map A B t S.1).trans (congrArg (_ ⊔ ·) (lift_quotient_submodule_of_le A B hBA)))
open Classical in
theorem product_index_preimage {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (sq_le_sum_norm_pow_sq A B hBA).Sub ι') :
    product_index_submodule (S.exi_108 t) =
      (product_index_submodule S).exi_108 (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.exists_complementary_rank_minor ι :=
  Subtype.ext ((lift_quotient_submodule_comap A B t S.1).trans (congrArg (_ ⊓ ·) (lift_quotient_submodule_bound A B)))
theorem index_submodule_eq_inf_sup (hBA : B ≤ A) (X : M.Sub (ι × κ)) :
    ∃ S : (sq_le_sum_norm_pow_sq A B hBA).Sub ι, product_index_submodule S = X ⊓ A.exists_complementary_rank_minor ι ⊔ B.exists_complementary_rank_minor ι := by
  obtain ⟨S, hS⟩ := exists_lift_inf_sup A B X.1
  rw [lift_quotient_submodule_bound A B, lift_quotient_submodule_of_le A B hBA] at hS
  exact ⟨⟨S, show lift_quotient_submodule A B S ∈ M.D (ι × κ) by rw [hS]; exact (X ⊓ A.exists_complementary_rank_minor ι ⊔ B.exists_complementary_rank_minor ι).2⟩,
    Subtype.ext hS⟩
def induced_submodule_of_product (hBA : B ≤ A) (X : M.Sub (ι × κ)) : (sq_le_sum_norm_pow_sq A B hBA).Sub ι := (index_submodule_eq_inf_sup hBA X).choose
theorem complementary_projection_eq_inf_sup (X : M.Sub (ι × κ)) : product_index_submodule (induced_submodule_of_product hBA X) = X ⊓ A.exists_complementary_rank_minor ι ⊔ B.exists_complementary_rank_minor ι :=
  (index_submodule_eq_inf_sup hBA X).choose_spec
private theorem product_index_submodule_injective : Function.Injective (product_index_submodule : (sq_le_sum_norm_pow_sq A B hBA).Sub ι → _) :=
  fun _ _ h => le_antisymm (subobject_map_le_iff.1 h.le) (subobject_map_le_iff.1 h.ge)
theorem induced_submodule_mono {X Y : M.Sub (ι × κ)} (h : X ≤ Y) : induced_submodule_of_product hBA X ≤ induced_submodule_of_product hBA Y :=
  subobject_map_le_iff.1 (by simpa only [complementary_projection_eq_inf_sup] using sup_le_sup_right (inf_le_inf_right _ h) _)
private theorem Hom.map_complementary_rank_minor {N : int_102.{u} R} (φ : M.Hom N) (A : M.Sub κ) :
    φ.app _ (A.exists_complementary_rank_minor ι) = (φ.app κ A).exists_complementary_rank_minor ι := by
  simp only [Sub.exists_complementary_rank_minor, Hom.matrix_identity_2, Hom.app_weighted_product]
private theorem map_product_submodule_identity {N : int_102.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ}
    (hA : φ.app κ A = A') (hB : φ.app κ B = B') (h' : B' ≤ A') (S : (sq_le_sum_norm_pow_sq A B hBA).Sub ι) :
    product_index_submodule (induced_submodule_of_product h' (φ.app _ (product_index_submodule S))) = φ.app _ (product_index_submodule S) := by
  subst hA hB
  rw [complementary_projection_eq_inf_sup, ← Hom.map_complementary_rank_minor, ← Hom.map_complementary_rank_minor, ← subspace_minor_left (hBA := hBA),
    ← subspace_minor_right (hBA := hBA), inf_eq_left.2 (φ.mono (subobject_map_le_iff.2 le_top)),
    sup_eq_left.2 (φ.mono (subobject_map_le_iff.2 bot_le))]
private def induced_quotient_lattice_hom {N : int_102.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') (ι : Type) [Fintype ι] :
    BoundedLatticeHom ((sq_le_sum_norm_pow_sq A B hBA).Sub ι) ((sq_le_sum_norm_pow_sq A' B' h').Sub ι) where
  toFun S := induced_submodule_of_product h' (φ.app _ (product_index_submodule S))
  map_sup' S T := product_index_submodule_injective (by simp only [↓map_product_submodule_identity φ hA hB h', product_index_sup,
    Hom.app_sup])
  map_inf' S T := product_index_submodule_injective (by simp only [↓map_product_submodule_identity φ hA hB h', product_index_inf,
    Hom.app_inf])
  map_top' := product_index_submodule_injective (by simp only [↓map_product_submodule_identity φ hA hB h', subspace_minor_left,
    Hom.map_complementary_rank_minor, hA])
  map_bot' := product_index_submodule_injective (by simp only [↓map_product_submodule_identity φ hA hB h', subspace_minor_right,
    Hom.map_complementary_rank_minor, hB])
private theorem map_product_index_submodule {N : int_102.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') (S : (sq_le_sum_norm_pow_sq A B hBA).Sub ι) :
    product_index_submodule (induced_quotient_lattice_hom φ hA hB h' ι S) = φ.app _ (product_index_submodule S) := map_product_submodule_identity φ hA hB h' S
private def induced_measure_morphism {N : int_102.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') : (sq_le_sum_norm_pow_sq A B hBA).Hom (sq_le_sum_norm_pow_sq A' B' h') where
  app ι _ := induced_quotient_lattice_hom φ hA hB h' ι
  map_polynomial_action t S := product_index_submodule_injective (by
    simp only [map_product_index_submodule, product_index_map, Hom.app_sup, Hom.map_polynomial_action, Hom.map_complementary_rank_minor, hB])
  matrix_identity_2 t S := product_index_submodule_injective (by
    simp only [map_product_index_submodule, product_index_preimage, Hom.app_inf, Hom.matrix_identity_2, Hom.map_complementary_rank_minor, hA])
theorem Hom.exists_lift_product_submodule {N : int_102.{u} R} (φ : M.Hom N) (hBA : B ≤ A) {A' B' : N.Sub κ}
    (hA : φ.app κ A = A') (hB : φ.app κ B = B') (h' : B' ≤ A') :
    ∃ ψ : (sq_le_sum_norm_pow_sq A B hBA).Hom (sq_le_sum_norm_pow_sq A' B' h'),
      ∀ ι [Fintype ι] S, product_index_submodule (ψ.app ι S) = φ.app _ (product_index_submodule S) :=
  ⟨induced_measure_morphism φ hA hB h', fun _ _ S => map_product_submodule_identity φ hA hB h' S⟩
theorem AdmissibleSubobjectAction.exists_lift_product_submodule {G : Type} [Group G] (a : AdmissibleSubobjectAction G M) (hBA : B ≤ A)
    (hA : ∀ g, (a.hom g).app κ A = A)
    (hB : ∀ g, (a.hom g).app κ B = B) : ∃ b : AdmissibleSubobjectAction G (sq_le_sum_norm_pow_sq A B hBA),
      ∀ g ι [Fintype ι] S, product_index_submodule ((b.hom g).app ι S) = (a.hom g).app _ (product_index_submodule S) :=
  ⟨⟨fun g => induced_measure_morphism (a.hom g) (hA g) (hB g) hBA,
    fun ι _ S => product_index_submodule_injective ((map_product_submodule_identity _ (hA 1) (hB 1) hBA S).trans (by rw [a.one])),
    fun g h ι _ S => product_index_submodule_injective (by simp only [induced_measure_morphism, map_product_index_submodule, a.mul])⟩,
    fun g _ _ S => map_product_submodule_identity (a.hom g) (hA g) (hB g) hBA S⟩
end IteratedIdealBounds
theorem Hom.exists_product_hom {I : Type} {N N' : I → int_102.{u} R} (φ : ∀ i, (N i).Hom (N' i)) :
    ∃ Φ : (wei_100 N).Hom (wei_100 N'),
      ∀ ι [Fintype ι] S, Φ.app ι (product_subobject_1 S) = product_subobject_1 fun i => (φ i).app ι (S i) := by
  choose p hp using fun i => exists_product_projection (N := N) i
  exact ⟨Hom.product_hom fun i => (φ i).comp (p i), fun ι _ S => by
    simp only [Hom.product_hom_app, Hom.hom_comp_app, hp]⟩
end int_102

end Ari_102
