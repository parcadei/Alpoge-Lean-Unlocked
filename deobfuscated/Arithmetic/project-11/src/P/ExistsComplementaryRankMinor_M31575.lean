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
theorem product_submodule_family_axioms {I : Type} (M : I → int_102.{u} R) : SubmoduleFamilyAxioms R (∀ i, (M i).W)
    fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1} where
  bot_mem ι _ := ⟨fun _ => ⊥, fun x => ⟨fun hx i => funext fun k => congrFun (congrFun hx k) i,
    fun hx => funext fun k => funext fun i => congrFun (hx i) k⟩⟩
  inf_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    exact ⟨fun i => S i ⊓ T i, fun x => (and_congr (hS x) (hT x)).trans forall_and.symm⟩
  sup_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨fun i => S i ⊔ T i, fun x => Submodule.mem_sup.trans ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, z, hz, rfl⟩ i
      exact Submodule.add_mem_sup ((hS y).1 hy i) ((hT z).1 hz i)
    · choose y hy z hz e using fun i => Submodule.mem_sup.1 (hx i)
      exact ⟨fun k i => y i k, (hS _).2 hy, fun k i => z i k, (hT _).2 hz,
        funext fun k => funext fun i => congrFun (e i) k⟩
  map_mem := by
    rintro ι κ _ _ t A ⟨S, hS⟩
    refine ⟨fun i => (S i).map t, fun x => ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨_, (hS y).1 hy i, (MatrixSubspace_1.arithmetic_action_pi_apply t y i).symm⟩
    · choose y hy e using hx
      exact ⟨fun k i => y i k, (hS _).2 hy,
        funext fun k => funext fun i => congrFun ((MatrixSubspace_1.arithmetic_action_pi_apply t (fun k i => y i k) i).trans (e i)) k⟩
  mem_comap_of_mem_fixed := by
    rintro ι κ _ _ t B ⟨S, hS⟩
    refine ⟨fun i => (S i).exi_108 t, fun x => (hS _).trans (forall_congr' fun i => ?_)⟩
    rw [MatrixSubspace_1.arithmetic_action_pi_apply, Sub.mem_matrix_preimage_iff]
def wei_100 {I : Type} (M : I → int_102.{u} R) : int_102.{u} R := reindex_bounded_family (∀ i, (M i).W)
  (fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1}) (product_submodule_family_axioms M)
def quotient_submodule_lifts (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) : Set (ι × κ → M.W) :=
  {x | ∃ h : ∀ i, (fun k => x (i, k)) ∈ A.1, (fun i => Submodule.Quotient.mk ⟨_, h i⟩) ∈ S}
omit [Fintype κ] in
theorem add_mem_quotient_preimage (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    {x y} (hx : x ∈ quotient_submodule_lifts A B S) (hy : y ∈ quotient_submodule_lifts A B S) : x + y ∈ quotient_submodule_lifts A B S := by
  obtain ⟨h, hx⟩ := hx
  obtain ⟨h', hy⟩ := hy
  exact ⟨fun i => A.1.add_mem (h i) (h' i), S.add_mem hx hy⟩
omit [Fintype κ] in
theorem zero_mem_quotient_preimage (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    0 ∈ quotient_submodule_lifts A B S := ⟨fun _ => A.1.zero_mem, S.zero_mem⟩
omit [Fintype κ] in
theorem smul_mem_quotient_preimage (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    (c : R) {x} (hx : x ∈ quotient_submodule_lifts A B S) : c • x ∈ quotient_submodule_lifts A B S := by
  obtain ⟨h, hx⟩ := hx
  exact ⟨fun i => A.1.smul_mem c (h i), S.smul_mem c hx⟩
def lift_quotient_submodule (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Submodule R (ι × κ → M.W) where
  carrier := quotient_submodule_lifts A B S
  add_mem' := add_mem_quotient_preimage A B S
  zero_mem' := zero_mem_quotient_preimage A B S
  smul_mem' := smul_mem_quotient_preimage A B S
section h_arg_14550
variable (A B : M.Sub κ) {ι ι' : Type}
omit [Fintype κ] in
private theorem lift_quotient_eq_comap (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    lift_quotient_submodule A B S = MatrixSubspace_1.exists_field_extension_of_integral (MatrixSubspace_1.uncurry_submodule_linear_map A.1 ι) ((B.1.comap A.1.subtype).mkQ.compLeft ι) S :=
  Submodule.ext fun _ => ⟨fun ⟨h, hx⟩ => ⟨fun i => ⟨_, h i⟩, hx, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ ⟨fun i => (y i).2, hy⟩⟩
omit [Fintype κ] in
private theorem surjective_quotient_comp_left (ι : Type) : Function.Surjective ((B.1.comap A.1.subtype).mkQ.compLeft ι) :=
  MatrixSubspace_1.surjective_comp_left (Submodule.mkQ_surjective _)
omit [Fintype κ] in
private theorem lift_quotient_submodule_le_iff_1 {S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    lift_quotient_submodule A B S ≤ lift_quotient_submodule A B T ↔ S ≤ T := by
  rw [lift_quotient_eq_comap, lift_quotient_eq_comap, MatrixSubspace_1.valuation_algebra_map_le_one_of_mem (MatrixSubspace_1.coordinate_submodule_map_injective _) (surjective_quotient_comp_left A B ι)]
omit [Fintype κ] in
private theorem lift_quotient_submodule_inf (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    lift_quotient_submodule A B (S ⊓ T) = lift_quotient_submodule A B S ⊓ lift_quotient_submodule A B T := by
  rw [lift_quotient_eq_comap, lift_quotient_eq_comap, lift_quotient_eq_comap, MatrixSubspace_1.map_inf_of_injective (MatrixSubspace_1.coordinate_submodule_map_injective _)]
omit [Fintype κ] in
private theorem lift_quotient_submodule_sup (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    lift_quotient_submodule A B (S ⊔ T) = lift_quotient_submodule A B S ⊔ lift_quotient_submodule A B T := by
  simp only [lift_quotient_eq_comap, MatrixSubspace_1.transfer_sup_1 (surjective_quotient_comp_left A B ι)]
omit [Fintype κ] in
private theorem mem_lift_quotient_top_iff {x : ι × κ → M.W} : x ∈ lift_quotient_submodule A B ⊤ ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
omit [Fintype κ] in
private theorem mem_lift_bottom_iff_rows_mem (hBA : B.1 ≤ A.1) {x : ι × κ → M.W} :
    x ∈ lift_quotient_submodule A B ⊥ ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 :=
  ⟨fun ⟨_, hx⟩ i => (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun hx i),
    fun h => ⟨fun i => hBA (h i), funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (h i)⟩⟩
private theorem mem_swapped_product_iff [Fintype ι] {x : ι × κ → M.W} :
    x ∈ ((Sub.wei_100 fun _ : ι => A).exi_108 (complexity_select_option R Prod.swap)).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.mem_selection_preimage_iff.trans Sub.mem_weighted_product_iff
private theorem lift_quotient_submodule_bound [Fintype ι] :
    lift_quotient_submodule A B (ι := ι) ⊤ = ((Sub.wei_100 fun _ : ι => A).exi_108 (complexity_select_option R Prod.swap)).1 :=
  Submodule.ext fun _ => (mem_lift_quotient_top_iff A B).trans (mem_swapped_product_iff A).symm
private theorem lift_quotient_submodule_of_le [Fintype ι] (hBA : B ≤ A) :
    lift_quotient_submodule A B (ι := ι) ⊥ = ((Sub.wei_100 fun _ : ι => B).exi_108 (complexity_select_option R Prod.swap)).1 :=
  Submodule.ext fun _ => (mem_lift_bottom_iff_rows_mem A B hBA).trans (mem_swapped_product_iff B).symm
open Classical in
private theorem lift_quotient_submodule_map [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    lift_quotient_submodule A B (S.map (arithmeticAction_1 _ t)) =
      (lift_quotient_submodule A B S).map (arithmeticAction_1 M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊔ lift_quotient_submodule A B ⊥ := by
  simp only [lift_quotient_eq_comap]
  exact MatrixSubspace_1.map_submodule_eq_sup_of_surjective (surjective_quotient_comp_left A B ι) (MatrixSubspace_1.matrix_action_comp_left _ t) (MatrixSubspace_1.arithmetic_action_intertwines _ t) S
open Classical in
private theorem lift_quotient_submodule_comap [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι' → A.1 ⧸ B.1.comap A.1.subtype)) :
    lift_quotient_submodule A B (S.comap (arithmeticAction_1 _ t)) =
      (lift_quotient_submodule A B S).comap (arithmeticAction_1 M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊓ lift_quotient_submodule A B ⊤ := by
  simp only [lift_quotient_eq_comap]
  exact MatrixSubspace_1.comap_inf_eq (MatrixSubspace_1.coordinate_submodule_map_injective _) (MatrixSubspace_1.matrix_action_comp_left _ t) (MatrixSubspace_1.arithmetic_action_intertwines _ t) S
omit [Fintype κ] in
private theorem exists_lift_inf_sup (X : Submodule R (ι × κ → M.W)) :
    ∃ S, lift_quotient_submodule A B S = X ⊓ lift_quotient_submodule A B ⊤ ⊔ lift_quotient_submodule A B ⊥ := by
  simp only [lift_quotient_eq_comap]
  exact ⟨_, MatrixSubspace_1.lift_map_comap_eq_inf_sup X⟩
end h_arg_14550
theorem quotient_submodule_family_axioms (A B : M.Sub κ) (hBA : B ≤ A) : SubmoduleFamilyAxioms R (A.1 ⧸ B.1.comap A.1.subtype)
    fun ι => {S | lift_quotient_submodule A B S ∈ M.D (ι × κ)} := by
  have top : ∀ ι [Fintype ι], lift_quotient_submodule A B ⊤ ∈ M.D (ι × κ) := fun ι _ => by
    rw [lift_quotient_submodule_bound]
    exact Subtype.prop _
  have bot : ∀ ι [Fintype ι], lift_quotient_submodule A B ⊥ ∈ M.D (ι × κ) := fun ι _ => by
    rw [lift_quotient_submodule_of_le A B hBA]
    exact Subtype.prop _
  refine ⟨bot, fun hS hT => ?_, fun hS hT => ?_, fun t _ hS => ?_, fun t _ hS => ?_⟩ <;> rw [Set.mem_ofPred_eq]
  · exact lift_quotient_submodule_inf A B _ _ ▸ M.inf_mem hS hT
  · exact lift_quotient_submodule_sup A B _ _ ▸ M.sup_mem hS hT
  · exact lift_quotient_submodule_map A B t _ ▸ M.sup_mem (M.map_mem _ hS) (bot _)
  · exact lift_quotient_submodule_comap A B t _ ▸ M.inf_mem (M.mem_comap_of_mem_fixed _ hS) (top _)
def sq_le_sum_norm_pow_sq (A B : M.Sub κ) (hBA : B ≤ A) : int_102.{u} R :=
  reindex_bounded_family (A.1 ⧸ B.1.comap A.1.subtype) (fun ι => {S | lift_quotient_submodule A B S ∈ M.D (ι × κ)}) (quotient_submodule_family_axioms A B hBA)
def product_subobject_1 {I : Type} {M : I → int_102.{u} R} {ι : Type} (S : ∀ i, (M i).Sub ι) : (wei_100 M).Sub ι :=
  ⟨(⨅ i, (S i).1.comap ((LinearMap.proj i : (∀ i, (M i).W) →ₗ[R] (M i).W).compLeft ι) :
    Submodule R (ι → ∀ i, (M i).W)), S, fun _ => Submodule.mem_iInf _⟩
section h_arg_4231
variable {I : Type} {N : I → int_102.{u} R}
omit [Fintype ι] in
theorem mem_pi_submodule_iff {S : ∀ i, (N i).Sub ι} {x} : x ∈ (product_subobject_1 S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf (M := ι → ∀ i, (N i).W) _
omit [Fintype ι] in
private theorem exists_product_membership_witness (i : I) (x : ι → (N i).W) :
    ∃ y : ι → ∀ i, (N i).W, ∀ S : ∀ i, (N i).Sub ι, y ∈ (product_subobject_1 S).1 ↔ x ∈ (S i).1 := by
  classical
  refine ⟨fun k => Pi.single i (x k), fun S => mem_pi_submodule_iff.trans ⟨fun h => by simpa using h i, fun h j => ?_⟩⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa using h
  · simp only [Pi.single_eq_of_ne hj]
    exact (S j).1.zero_mem
omit [Fintype ι] in
theorem product_submodule_bijective : Function.Bijective (product_subobject_1 : (∀ i, (N i).Sub ι) → (wei_100 N).Sub ι) := by
  refine ⟨fun S T e => funext fun i => Sub.ext fun x => ?_,
    fun ⟨A, S, hS⟩ => ⟨S, Sub.ext fun x => mem_pi_submodule_iff.trans (hS x).symm⟩⟩
  obtain ⟨y, hy⟩ := exists_product_membership_witness i x
  rw [← hy, ← hy, e]
theorem product_subobject_le_iff {S T : ∀ i, (N i).Sub ι} : product_subobject_1 S ≤ product_subobject_1 T ↔ S ≤ T := by
  refine ⟨fun h i x hx => ?_, fun h x hx => mem_pi_submodule_iff.2 fun i => h i (mem_pi_submodule_iff.1 hx i)⟩
  obtain ⟨y, hy⟩ := exists_product_membership_witness i x
  exact (hy T).1 (h ((hy S).2 hx))
private def coordinate_submodule_map_1 : (∀ i, (N i).Sub ι) ≃o (wei_100 N).Sub ι := ⟨Equiv.ofBijective product_subobject_1 product_submodule_bijective, product_subobject_le_iff⟩
theorem product_subobject_inf_1 (S T : ∀ i, (N i).Sub ι) : product_subobject_1 (S ⊓ T) = product_subobject_1 S ⊓ product_subobject_1 T := coordinate_submodule_map_1.map_inf S T
theorem product_subobject_sup (S T : ∀ i, (N i).Sub ι) : product_subobject_1 (S ⊔ T) = product_subobject_1 S ⊔ product_subobject_1 T := coordinate_submodule_map_1.map_sup S T
theorem product_subobject_top_1 : product_subobject_1 (⊤ : ∀ i, (N i).Sub ι) = ⊤ := coordinate_submodule_map_1.map_top
theorem product_subobject_bot_1 : product_subobject_1 (⊥ : ∀ i, (N i).Sub ι) = ⊥ := coordinate_submodule_map_1.map_bot
theorem product_subobject_commutes_with_map (t : Matrix κ ι R) (S : ∀ i, (N i).Sub ι) : product_subobject_1 (fun i => (S i).map t) = (product_subobject_1 S).map t := by
  refine Sub.ext fun x => mem_pi_submodule_iff.trans ⟨fun hx => ?_, ?_⟩
  · choose y hy e using hx
    exact ⟨fun k i => y i k, mem_pi_submodule_iff.2 hy,
      funext fun k => funext fun i => congrFun ((MatrixSubspace_1.arithmetic_action_pi_apply t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, mem_pi_submodule_iff.1 hy i, (MatrixSubspace_1.arithmetic_action_pi_apply t y i).symm⟩
theorem product_subobject_matrix_map (t : Matrix κ ι R) (S : ∀ i, (N i).Sub κ) :
    product_subobject_1 (fun i => (S i).exi_108 t) = (product_subobject_1 S).exi_108 t :=
  Sub.ext fun x => mem_pi_submodule_iff.trans <| (forall_congr' fun i =>
    iff_of_eq (congrArg (· ∈ (S i).1) (MatrixSubspace_1.arithmetic_action_pi_apply t x i).symm)).trans (Sub.mem_matrix_preimage_iff.trans mem_pi_submodule_iff).symm
def weighted_product_component (A : (wei_100 N).Sub ι) (i : I) : (N i).Sub ι := A.2.choose i
omit [Fintype ι] in
theorem recover_submodule (A : (wei_100 N).Sub ι) : product_subobject_1 (weighted_product_component A) = A :=
  Sub.ext fun x => mem_pi_submodule_iff.trans (A.2.choose_spec x).symm
omit [Fintype ι] in
theorem components_of_assembled_submodule (S : ∀ i, (N i).Sub ι) : weighted_product_component (product_subobject_1 S) = S := product_submodule_bijective.1 (recover_submodule _)
def Hom.product_hom (φ : ∀ i, M.Hom (N i)) : M.Hom (wei_100 N) where
  app ι _ :=
    { toFun A := product_subobject_1 fun i => (φ i).app ι A
      map_sup' A B := by rw [← product_subobject_sup]; congr; funext i; exact (φ i).app_sup A B
      map_inf' A B := by rw [← product_subobject_inf_1]; congr; funext i; exact (φ i).app_inf A B
      map_top' := by rw [← product_subobject_top_1]; congr; funext i; exact (φ i).app_top
      map_bot' := by rw [← product_subobject_bot_1]; congr; funext i; exact (φ i).app_bot }
  map_polynomial_action t A := (congrArg product_subobject_1 (funext fun i => (φ i).map_polynomial_action t A)).trans (product_subobject_commutes_with_map t _)
  matrix_identity_2 t A := (congrArg product_subobject_1 (funext fun i => (φ i).matrix_identity_2 t A)).trans (product_subobject_matrix_map t _)
theorem Hom.product_hom_app (φ : ∀ i, M.Hom (N i)) (A : M.Sub ι) : (Hom.product_hom φ).app ι A = product_subobject_1 fun i => (φ i).app ι A := rfl
theorem exists_product_projection (i : I) : ∃ φ : (wei_100 N).Hom (N i), ∀ ι [Fintype ι] S, φ.app ι (product_subobject_1 S) = S i := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => weighted_product_component A i, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => congrFun (components_of_assembled_submodule S) i⟩
  · rw [← recover_submodule A, ← recover_submodule B, ← product_subobject_sup]
    simp only [components_of_assembled_submodule, Pi.sup_apply]
  · rw [← recover_submodule A, ← recover_submodule B, ← product_subobject_inf_1]
    simp only [components_of_assembled_submodule, Pi.inf_apply]
  · rw [← product_subobject_top_1]
    exact congrFun (components_of_assembled_submodule _) i
  · rw [← product_subobject_bot_1]
    exact congrFun (components_of_assembled_submodule _) i
  · change weighted_product_component (A.map t) i = (weighted_product_component A i).map t
    rw [← recover_submodule A, ← product_subobject_commutes_with_map, components_of_assembled_submodule, components_of_assembled_submodule]
  · change weighted_product_component (A.exi_108 t) i = (weighted_product_component A i).exi_108 t
    rw [← recover_submodule A, ← product_subobject_matrix_map, components_of_assembled_submodule, components_of_assembled_submodule]
end h_arg_4231
section IteratedIdealBounds
variable {A B : M.Sub κ} {hBA : B ≤ A}
def product_index_submodule (S : (sq_le_sum_norm_pow_sq A B hBA).Sub ι) : M.Sub (ι × κ) := ⟨lift_quotient_submodule A B S.1, S.2⟩
def Sub.exists_complementary_rank_minor (ι : Type) [Fintype ι] (A : M.Sub κ) : M.Sub (ι × κ) := (Sub.wei_100 fun _ : ι => A).exi_108 (complexity_select_option R Prod.swap)
theorem Sub.mem_swapped_product_iff {A : M.Sub κ} {x} : x ∈ (A.exists_complementary_rank_minor ι).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.mem_selection_preimage_iff.trans Sub.mem_weighted_product_iff
theorem subobject_map_le_iff {S T : (sq_le_sum_norm_pow_sq A B hBA).Sub ι} : product_index_submodule S ≤ product_index_submodule T ↔ S ≤ T := lift_quotient_submodule_le_iff_1 A B
theorem product_index_inf (S T : (sq_le_sum_norm_pow_sq A B hBA).Sub ι) : product_index_submodule (S ⊓ T) = product_index_submodule S ⊓ product_index_submodule T :=
  Subtype.ext (lift_quotient_submodule_inf A B S.1 T.1)
theorem product_index_sup (S T : (sq_le_sum_norm_pow_sq A B hBA).Sub ι) : product_index_submodule (S ⊔ T) = product_index_submodule S ⊔ product_index_submodule T :=
  Subtype.ext (lift_quotient_submodule_sup A B S.1 T.1)
theorem subspace_minor_left : product_index_submodule (⊤ : (sq_le_sum_norm_pow_sq A B hBA).Sub ι) = A.exists_complementary_rank_minor ι := Subtype.ext (lift_quotient_submodule_bound A B)
theorem subspace_minor_right : product_index_submodule (⊥ : (sq_le_sum_norm_pow_sq A B hBA).Sub ι) = B.exists_complementary_rank_minor ι := Subtype.ext (lift_quotient_submodule_of_le A B hBA)
open Classical in
theorem product_index_map {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (sq_le_sum_norm_pow_sq A B hBA).Sub ι) :
    product_index_submodule (S.map t) = (product_index_submodule S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.exists_complementary_rank_minor ι' :=
  Subtype.ext ((lift_quotient_submodule_map A B t S.1).trans (congrArg _ (lift_quotient_submodule_of_le A B hBA)))
open Classical in
theorem product_index_preimage {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (sq_le_sum_norm_pow_sq A B hBA).Sub ι') :
    product_index_submodule (S.exi_108 t) = (product_index_submodule S).exi_108 (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.exists_complementary_rank_minor ι :=
  Subtype.ext ((lift_quotient_submodule_comap A B t S.1).trans (congrArg _ (lift_quotient_submodule_bound A B)))
theorem index_submodule_eq_inf_sup (hBA : B ≤ A) (X : M.Sub (ι × κ)) :
    ∃ S : (sq_le_sum_norm_pow_sq A B hBA).Sub ι, product_index_submodule S = X ⊓ A.exists_complementary_rank_minor ι ⊔ B.exists_complementary_rank_minor ι := by
  obtain ⟨S, hS⟩ := exists_lift_inf_sup A B X.1
  rw [lift_quotient_submodule_bound, lift_quotient_submodule_of_le A B hBA] at hS
  have mem : lift_quotient_submodule A B S ∈ M.D (ι × κ) := Set.mem_of_eq_of_mem hS (X ⊓ A.exists_complementary_rank_minor ι ⊔ B.exists_complementary_rank_minor ι).2
  exact ⟨⟨S, mem⟩, Subtype.ext hS⟩
def induced_submodule_of_product (hBA : B ≤ A) (X : M.Sub (ι × κ)) : (sq_le_sum_norm_pow_sq A B hBA).Sub ι := (index_submodule_eq_inf_sup hBA X).choose
theorem complementary_projection_eq_inf_sup (X : M.Sub (ι × κ)) : product_index_submodule (induced_submodule_of_product hBA X) = X ⊓ A.exists_complementary_rank_minor ι ⊔ B.exists_complementary_rank_minor ι :=
  (index_submodule_eq_inf_sup hBA X).choose_spec
private theorem product_index_submodule_injective : Function.Injective (product_index_submodule : (sq_le_sum_norm_pow_sq A B hBA).Sub ι → _) :=
  fun _ _ e => le_antisymm (subobject_map_le_iff.1 e.le) (subobject_map_le_iff.1 e.ge)
private theorem product_index_induced_eq_self {X : M.Sub (ι × κ)} (hB : B.exists_complementary_rank_minor ι ≤ X) (hA : X ≤ A.exists_complementary_rank_minor ι) :
    product_index_submodule (induced_submodule_of_product hBA X) = X := by rw [complementary_projection_eq_inf_sup, inf_eq_left.2 hA, sup_eq_left.2 hB]
private theorem rank_minor_le_product_submodule (S : (sq_le_sum_norm_pow_sq A B hBA).Sub ι) : B.exists_complementary_rank_minor ι ≤ product_index_submodule S :=
  subspace_minor_right.ge.trans (subobject_map_le_iff.2 bot_le)
private theorem product_submodule_le_complement (S : (sq_le_sum_norm_pow_sq A B hBA).Sub ι) : product_index_submodule S ≤ A.exists_complementary_rank_minor ι :=
  (subobject_map_le_iff.2 le_top).trans subspace_minor_left.le
theorem induced_submodule_mono {X Y : M.Sub (ι × κ)} (h : X ≤ Y) : induced_submodule_of_product hBA X ≤ induced_submodule_of_product hBA Y :=
  subobject_map_le_iff.1 (by rw [complementary_projection_eq_inf_sup, complementary_projection_eq_inf_sup]; exact sup_le_sup_right (inf_le_inf_right _ h) _)
private theorem Hom.map_complementary_rank_minor {N : int_102.{u} R} (φ : M.Hom N) (A : M.Sub κ) :
    φ.app _ (A.exists_complementary_rank_minor ι) = (φ.app κ A).exists_complementary_rank_minor ι := by rw [Sub.exists_complementary_rank_minor, φ.matrix_identity_2, φ.app_weighted_product, Sub.exists_complementary_rank_minor]
theorem Hom.exists_lift_product_submodule {N : int_102.{u} R} (φ : M.Hom N) (hBA : B ≤ A) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') : ∃ ψ : (sq_le_sum_norm_pow_sq A B hBA).Hom (sq_le_sum_norm_pow_sq A' B' h'),
      ∀ ι [Fintype ι] S, product_index_submodule (ψ.app ι S) = φ.app _ (product_index_submodule S) := by
  subst hA hB
  have trace : ∀ ι [Fintype ι] (S : (sq_le_sum_norm_pow_sq A B hBA).Sub ι), ∃ T : (sq_le_sum_norm_pow_sq _ _ h').Sub ι, product_index_submodule T = φ.app _ (product_index_submodule S) :=
    fun ι _ S => ⟨_, product_index_induced_eq_self ((φ.map_complementary_rank_minor B).ge.trans (φ.mono (rank_minor_le_product_submodule S)))
      ((φ.mono (product_submodule_le_complement S)).trans (φ.map_complementary_rank_minor A).le)⟩
  choose ψ lift using trace
  refine ⟨⟨fun ι _ => ⟨⟨⟨ψ ι, fun S T => product_index_submodule_injective ?_⟩,
    fun S T => product_index_submodule_injective ?_⟩, product_index_submodule_injective ?_, product_index_submodule_injective ?_⟩,
    fun t S => product_index_submodule_injective ?_, fun t S => product_index_submodule_injective ?_⟩, lift⟩
  · simp only [lift, product_index_sup, app_sup]
  · simp only [lift, product_index_inf, app_inf]
  · simp only [lift, subspace_minor_left, map_complementary_rank_minor]
  · simp only [lift, subspace_minor_right, map_complementary_rank_minor]
  · refine (lift _ _).trans ?_
    rw [product_index_map, product_index_map, app_sup, φ.map_polynomial_action, map_complementary_rank_minor]
    exact congrArg (fun X => Sub.map _ X ⊔ _) (lift _ S).symm
  · refine (lift _ _).trans ?_
    rw [product_index_preimage, product_index_preimage, app_inf, φ.matrix_identity_2, map_complementary_rank_minor]
    exact congrArg (fun X => Sub.exi_108 _ X ⊓ _) (lift _ S).symm
theorem AdmissibleSubobjectAction.exists_lift_product_submodule {G : Type} [Group G] (a : AdmissibleSubobjectAction G M) (hBA : B ≤ A) (hA : ∀ g, (a.hom g).app κ A = A)
    (hB : ∀ g, (a.hom g).app κ B = B) : ∃ b : AdmissibleSubobjectAction G (sq_le_sum_norm_pow_sq A B hBA),
      ∀ g ι [Fintype ι] S, product_index_submodule ((b.hom g).app ι S) = (a.hom g).app _ (product_index_submodule S) := by
  choose ψ hψ using fun g => (a.hom g).exists_lift_product_submodule hBA (hA g) (hB g) hBA
  refine ⟨⟨ψ, fun ι _ S => product_index_submodule_injective ?_, fun g h ι _ S => product_index_submodule_injective ?_⟩, hψ⟩
  · rw [hψ, a.one]
  · rw [hψ, hψ, hψ, a.mul]
end IteratedIdealBounds
theorem Hom.exists_product_hom {I : Type} {N N' : I → int_102.{u} R} (φ : ∀ i, (N i).Hom (N' i)) :
    ∃ Φ : (wei_100 N).Hom (wei_100 N'), ∀ ι [Fintype ι] S, Φ.app ι (product_subobject_1 S) = product_subobject_1 fun i => (φ i).app ι (S i) := by
  choose π hπ using fun i => exists_product_projection (N := N) i
  exact ⟨Hom.product_hom fun i => (φ i).comp (π i), fun ι _ S => by simp only [Hom.product_hom_app, Hom.hom_comp_app, hπ]⟩
end int_102

end Ari_102
