module

public import P.IdentityMatrixConstructionsEq_M58584

@[expose] public section

open Matrix Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.MatrixFamily
open int_102 int_102.Sub

section prod
variable {I : Type} {M : I → int_102.{0} ℚ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def product_subobject (S : ∀ i, (M i).Sub ι) : (int_102.wei_100 M).Sub ι :=
  ⟨Submodule.comap (LinearMap.pi fun i => LinearMap.pi fun k =>
      (LinearMap.proj i : (∀ i, (M i).W) →ₗ[ℚ] (M i).W) ∘ₗ LinearMap.proj k) (Submodule.pi Set.univ fun i => (S i).1),
    S, fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩⟩

omit [Fintype ι] in
theorem mem_pi_subobject_iff (S : ∀ i, (M i).Sub ι) (x : ι → ∀ i, (M i).W) :
    x ∈ (product_subobject S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := ⟨fun h i => h i trivial, fun h i _ => h i⟩

omit [Fintype κ] in
theorem arithmetic_action_pi (t : Matrix κ ι ℚ) (x : ι → ∀ i, (M i).W) (i : I) :
    (fun k => arithmeticAction_1 (∀ i, (M i).W) t x k i) = arithmeticAction_1 (M i).W t fun k => x k i := by
  funext k
  simp [binary_map_apply_eq_sum]

theorem product_subobject_bot : product_subobject (fun i => (⊥ : (M i).Sub ι)) = ⊥ :=
  le_bot_iff.1 fun x hx => mem_bot_of_empty_variables.2 (funext₂ fun k i => congrFun (mem_bot_of_empty_variables.1 ((mem_pi_subobject_iff _ x).1 hx i)) k)

theorem product_subobject_top : product_subobject (fun i => (⊤ : (M i).Sub ι)) = ⊤ :=
  top_le_iff.1 fun x _ => (mem_pi_subobject_iff _ x).2 fun _ => subfield_condition_top _

theorem product_subobject_inf (S T : ∀ i, (M i).Sub ι) : product_subobject (fun i => S i ⊓ T i) = product_subobject S ⊓ product_subobject T :=
  ext_apply_of_mem fun x => (mem_pi_subobject_iff _ x).trans <|
    forall_and.trans (and_congr (mem_pi_subobject_iff S x).symm (mem_pi_subobject_iff T x).symm)

theorem product_subobject_sup_1 (S T : ∀ i, (M i).Sub ι) : product_subobject (fun i => S i ⊔ T i) = product_subobject S ⊔ product_subobject T := by
  refine ext_apply_of_mem fun x => (mem_pi_subobject_iff _ x).trans (Iff.trans ⟨fun h => ?_, ?_⟩ mem_adjoin_inv_iff_mul_pow_mem.symm)
  · choose y hy z hz e using fun i => mem_adjoin_inv_iff_mul_pow_mem.1 (h i)
    exact ⟨fun k i => y i k, (mem_pi_subobject_iff _ _).2 hy, fun k i => z i k, (mem_pi_subobject_iff _ _).2 hz,
      funext₂ fun k i => congrFun (e i) k⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact mem_adjoin_inv_iff_mul_pow_mem.2 ⟨_, (mem_pi_subobject_iff _ _).1 hy i, _, (mem_pi_subobject_iff _ _).1 hz i, rfl⟩

theorem product_subobject_map (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub ι) :
    product_subobject (fun i => (S i).map t) = (product_subobject S).map t := by
  refine ext_apply_of_mem fun x => (mem_pi_subobject_iff _ x).trans ⟨fun h => ?_, ?_⟩
  · choose y hy e using fun i => variable_pow_eq_sum_iff_map.1 (h i)
    exact ⟨fun k i => y i k, (mem_pi_subobject_iff _ _).2 hy,
      funext₂ fun k i => congrFun ((arithmetic_action_pi t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, (mem_pi_subobject_iff _ _).1 hy i, (arithmetic_action_pi t y i).symm⟩

theorem product_subobject_matrix_bound (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub κ) :
    product_subobject (fun i => (S i).exi_108 t) = (product_subobject S).exi_108 t :=
  ext_apply_of_mem fun x => (mem_pi_subobject_iff _ x).trans <| Iff.trans
    (forall_congr' fun i => by rw [arithmetic_action_pi t x i]; exact mem_matrix_preimage_iff) (mem_pi_subobject_iff S (arithmeticAction_1 _ t x)).symm

theorem product_independent_test_columns (q : Matrix μ ι ℚ) (U : ι → ∀ i, (M i).Sub Unit) :
    product_subobject (fun i => exists_independent_test_columns q fun j => U j i) = exists_independent_test_columns q fun j => product_subobject (U j) := by
  classical
  unfold exists_independent_test_columns
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => exact product_subobject_bot
  | insert j s _ ih =>
    simp only [Finset.sup_insert]
    rw [product_subobject_sup_1, ih]
    exact congrArg (· ⊔ _) (product_subobject_map _ _)

theorem product_complementary_rank_minor (p : Matrix κ μ ℚ) (K : κ → ∀ i, (M i).Sub Unit) :
    product_subobject (fun i => exists_complementary_rank_minor p fun j => K j i) = exists_complementary_rank_minor p fun j => product_subobject (K j) := by
  classical
  unfold exists_complementary_rank_minor
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact product_subobject_top
  | insert j s _ ih =>
    simp only [Finset.inf_insert]
    rw [product_subobject_inf, ih]
    exact congrArg (· ⊓ _) (product_subobject_matrix_bound _ _)
end prod

variable {C R : Type} [Preorder C] [Preorder R] (r : FilteredMatrixGauge C R)

theorem ultrafilter_monotone_lift {I : Type} (𝒰 : Ultrafilter I) (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (M : I → RelativeSubmoduleMeasure.{0} ℚ) (U : C → ∀ i, (M i).toint_102.Sub Unit) (K : R → ∀ i, (M i).toint_102.Sub Unit)
    (hU : ∀ a a', a ≤ a' → ∀ᶠ i in (𝒰 : Filter I), U a i ≤ U a' i)
    (hK : ∀ b b', b ≤ b' → ∀ᶠ i in (𝒰 : Filter I), K b i ≤ K b' i)
    (hN : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
      (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), ∀ᶠ i in (𝒰 : Filter I),
        (M i).rel (exists_independent_test_columns q fun j => U (a j) i) (exists_complementary_rank_minor p fun k => K (b k) i) = r.N b a (p * q)) :
    Nonempty (MonotoneSubspacePair r) := by
  obtain ⟨N, φ, -, hφ⟩ := Fin_101.exists_complete_ultraproduct 𝒰 M hc
  have key : ∀ (ι : Type) [Fintype ι] (S T : ∀ i, (M i).toint_102.Sub ι) (c : ℝ≥0∞),
      (∀ᶠ i in (𝒰 : Filter I), (M i).rel (S i) (T i) = c) →
        N.rel (φ.app ι (product_subobject S)) (φ.app ι (product_subobject T)) = c := fun ι _ S T c h =>
    tendsto_nhds_unique (hφ ι S T _ _ (mem_pi_subobject_iff S) (mem_pi_subobject_iff T))
      (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))
  refine ⟨⟨N, fun a => φ.app Unit (product_subobject (U a)), fun b => φ.app Unit (product_subobject (K b)),
    fun a a' h => N.strict (key _ _ _ _ ((hU a a' h).mono fun i => (M i).ree_100)),
    fun b b' h => N.strict (key _ _ _ _ ((hK b b' h).mono fun i => (M i).ree_100)), fun a b p q => ?_⟩⟩
  have := key _ _ _ _ (hN a b p q)
  rwa [product_independent_test_columns, product_complementary_rank_minor, map_independent_test_columns, map_complementary_rank_minor] at this

def exists_adjoin_lift (s : Finset C) : s →o C := ⟨Subtype.val, fun _ _ h => h⟩

theorem nonempty_monotone_subspace_pair_2 (h : ∀ (s : Finset C) (t : Finset R), Nonempty (MonotoneSubspacePair (r.pull (exists_adjoin_lift s) (exists_adjoin_lift t)))) :
    Nonempty (MonotoneSubspacePair r) := by
  classical
  let I := Finset C × Finset R × ℕ
  let 𝒰 : Ultrafilter I := Ultrafilter.of atTop
  have h𝒰 : ∀ i₀ : I, ∀ᶠ i in (𝒰 : Filter I), i₀ ≤ i := fun i₀ => Ultrafilter.of_le atTop (eventually_ge_atTop i₀)
  have hC : ∀ a : C, ∀ᶠ i in (𝒰 : Filter I), a ∈ i.1 := fun a =>
    (h𝒰 ({a}, ∅, 0)).mono fun i hi => hi.1 (Finset.mem_singleton_self a)
  have hR : ∀ b : R, ∀ᶠ i in (𝒰 : Filter I), b ∈ i.2.1 := fun b =>
    (h𝒰 (∅, {b}, 0)).mono fun i hi => hi.2.1 (Finset.mem_singleton_self b)
  let ρ : ∀ i : I, MonotoneSubspacePair (r.pull (exists_adjoin_lift i.1) (exists_adjoin_lift i.2.1)) := fun i => (h i.1 i.2.1).some
  refine ultrafilter_monotone_lift r 𝒰 ⟨fun n => {i | n ≤ i.2.2}, fun n => ?_, ?_⟩ (fun i => (ρ i).M.toRelativeSubmoduleMeasure)
    (fun a i => if h : a ∈ i.1 then (ρ i).U ⟨a, h⟩ else ⊥) (fun b i => if h : b ∈ i.2.1 then (ρ i).K ⟨b, h⟩ else ⊤)
    (fun a a' e => ?_) (fun b b' e => ?_) fun a b p q => ?_
  · exact (h𝒰 (∅, ∅, n)).mono fun i hi => hi.2.2
  · exact Set.eq_empty_of_forall_notMem fun i hi => Nat.not_succ_le_self _ (Set.mem_iInter.1 hi (i.2.2 + 1))
  · filter_upwards [hC a, hC a'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).representation_identity e
  · filter_upwards [hR b, hR b'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).norm_eq_1 e
  · filter_upwards [eventually_all.2 fun j => hC (a j), eventually_all.2 fun k => hR (b k)] with i h h'
    simp only [h, h', dite_eq_left]
    exact (ρ i).rel_eq (fun j => ⟨a j, h j⟩) (fun k => ⟨b k, h' k⟩) p q

end Ari_102.FiniteConfigurations.MatrixFamily
