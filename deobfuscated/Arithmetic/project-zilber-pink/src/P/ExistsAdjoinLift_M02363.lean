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
      (LinearMap.proj i : (∀ i, (M i).W) →ₗ[ℚ] (M i).W) ∘ₗ LinearMap.proj k)
      (Submodule.pi Set.univ fun i => (S i).1),
    S, fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩⟩

omit [Fintype ι] in
theorem mem_pi_subobject_iff (S : ∀ i, (M i).Sub ι) (x : ι → ∀ i, (M i).W) :
    x ∈ (product_subobject S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

omit [Fintype κ] in
theorem arithmetic_action_pi (t : Matrix κ ι ℚ) (x : ι → ∀ i, (M i).W) (i : I) :
    (fun k => arithmeticAction_1 (∀ i, (M i).W) t x k i) = arithmeticAction_1 (M i).W t fun k => x k i := by
  funext k; simp [arithmeticAction_1, Finset.sum_apply]

theorem product_subobject_bot : product_subobject (fun i => (⊥ : (M i).Sub ι)) = ⊥ :=
  ext_apply_of_mem fun x => (mem_pi_subobject_iff _ x).trans <| by
    simp [funext_iff, forall_comm (α := I)]
    exact ⟨fun h k => funext (h k), fun h k i => congrFun (h k) i⟩

theorem product_subobject_top : product_subobject (fun i => (⊤ : (M i).Sub ι)) = ⊤ :=
  ext_apply_of_mem fun x => (mem_pi_subobject_iff _ x).trans (by simp)

theorem product_subobject_inf (S T : ∀ i, (M i).Sub ι) :
    product_subobject (fun i => S i ⊓ T i) = product_subobject S ⊓ product_subobject T :=
  ext_apply_of_mem fun x => (mem_pi_subobject_iff _ x).trans <| by
    simp [forall_and]; exact (and_congr (mem_pi_subobject_iff S x) (mem_pi_subobject_iff T x)).symm

theorem product_subobject_sup_1 (S T : ∀ i, (M i).Sub ι) :
    product_subobject (fun i => S i ⊔ T i) = product_subobject S ⊔ product_subobject T := by
  refine ext_apply_of_mem fun x => (mem_pi_subobject_iff _ x).trans ?_
  simp only [val_sup_1, Submodule.mem_sup]
  constructor
  · intro h; choose y hy z hz e using h
    exact ⟨fun k i => y i k, (mem_pi_subobject_iff S _).2 hy, fun k i => z i k, (mem_pi_subobject_iff T _).2 hz,
      funext fun k => funext fun i => congrFun (e i) k⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact ⟨_, (mem_pi_subobject_iff S y).1 hy i, _, (mem_pi_subobject_iff T z).1 hz i, rfl⟩

theorem product_subobject_map (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub ι) :
    product_subobject (fun i => (S i).map t) = (product_subobject S).map t := by
  refine ext_apply_of_mem fun x => (mem_pi_subobject_iff _ x).trans ?_
  simp only [coe_map_eq_map_arithmetic_action, Submodule.mem_map]
  constructor
  · intro h; choose y hy e using h
    refine ⟨fun k i => y i k, (mem_pi_subobject_iff S _).2 hy, funext fun k => funext fun i => ?_⟩
    exact (congrFun (arithmetic_action_pi t (fun k i => y i k) i) k).trans (congrFun (e i) k)
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, (mem_pi_subobject_iff S y).1 hy i, (arithmetic_action_pi t y i).symm⟩

theorem product_subobject_matrix_bound (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub κ) :
    product_subobject (fun i => (S i).exi_108 t) = (product_subobject S).exi_108 t :=
  ext_apply_of_mem fun x => (mem_pi_subobject_iff _ x).trans <| Iff.symm <| (mem_pi_subobject_iff S _).trans <|
    forall_congr' fun i => by
      rw [show (fun k => arithmeticAction_1 (int_102.wei_100 M).W t x k i) = _ from arithmetic_action_pi t x i]; rfl

private theorem product_subobject_finset_sup {J : Type} (s : Finset J) (F : J → ∀ i, (M i).Sub ι) :
    product_subobject (fun i => s.sup fun j => F j i) = s.sup fun j => product_subobject (F j) := by
  induction s using Finset.cons_induction with
  | empty => exact product_subobject_bot
  | cons a s _ ih => simp only [Finset.sup_cons]; rw [product_subobject_sup_1, ih]

private theorem product_subobject_finset_inf {J : Type} (s : Finset J) (F : J → ∀ i, (M i).Sub ι) :
    product_subobject (fun i => s.inf fun j => F j i) = s.inf fun j => product_subobject (F j) := by
  induction s using Finset.cons_induction with
  | empty => exact product_subobject_top
  | cons a s _ ih => simp only [Finset.inf_cons]; rw [product_subobject_inf, ih]

theorem product_independent_test_columns (q : Matrix μ ι ℚ) (U : ι → ∀ i, (M i).Sub Unit) :
    product_subobject (fun i => exists_independent_test_columns q fun j => U j i) = exists_independent_test_columns q fun j => product_subobject (U j) :=
  (product_subobject_finset_sup _ _).trans (congrArg _ (funext fun _ => product_subobject_map _ _))

theorem product_complementary_rank_minor (p : Matrix κ μ ℚ) (K : κ → ∀ i, (M i).Sub Unit) :
    product_subobject (fun i => exists_complementary_rank_minor p fun j => K j i) = exists_complementary_rank_minor p fun j => product_subobject (K j) :=
  (product_subobject_finset_inf _ _).trans (congrArg _ (funext fun _ => product_subobject_matrix_bound _ _))
end prod

variable {C R : Type} [Preorder C] [Preorder R] (r : FilteredMatrixGauge C R)

theorem ultrafilter_monotone_lift {I : Type} (𝒰 : Ultrafilter I)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (M : I → RelativeSubmoduleMeasure.{0} ℚ) (U : C → ∀ i, (M i).toint_102.Sub Unit) (K : R → ∀ i, (M i).toint_102.Sub Unit)
    (hU : ∀ a a', a ≤ a' → ∀ᶠ i in (𝒰 : Filter I), U a i ≤ U a' i)
    (hK : ∀ b b', b ≤ b' → ∀ᶠ i in (𝒰 : Filter I), K b i ≤ K b' i)
    (hN : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
      (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), ∀ᶠ i in (𝒰 : Filter I),
        (M i).rel (exists_independent_test_columns q fun j => U (a j) i) (exists_complementary_rank_minor p fun k => K (b k) i) = r.N b a (p * q)) :
    Nonempty (MonotoneSubspacePair r) := by
  obtain ⟨N, φ, -, hφ⟩ := Fin_101.exists_complete_ultraproduct 𝒰 M hc
  have lim {ι : Type} [Fintype ι] (S T : ∀ i, (M i).toint_102.Sub ι) (v : ℝ≥0∞)
      (h : ∀ᶠ i in (𝒰 : Filter I), (M i).rel (S i) (T i) = v) :
      N.rel (φ.app ι (product_subobject S)) (φ.app ι (product_subobject T)) = v :=
    tendsto_nhds_unique (hφ ι S T _ _ (mem_pi_subobject_iff S) (mem_pi_subobject_iff T))
      (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))
  refine ⟨⟨N, fun a => φ.app Unit (product_subobject (U a)), fun b => φ.app Unit (product_subobject (K b)),
    fun a a' e => N.strict (lim _ _ 0 ((hU a a' e).mono fun _ => (M _).ree_100)),
    fun b b' e => N.strict (lim _ _ 0 ((hK b b' e).mono fun _ => (M _).ree_100)),
    fun a b p q => ?_⟩⟩
  exact (congrArg₂ N.rel (by rw [product_independent_test_columns, map_independent_test_columns]; rfl)
    (by rw [product_complementary_rank_minor, map_complementary_rank_minor]; rfl)).trans (lim _ _ _ (hN a b p q))

def exists_adjoin_lift (s : Finset C) : s →o C := ⟨Subtype.val, fun _ _ h => h⟩

theorem nonempty_monotone_subspace_pair_2
    (h : ∀ (s : Finset C) (t : Finset R), Nonempty (MonotoneSubspacePair (r.pull (exists_adjoin_lift s) (exists_adjoin_lift t)))) :
    Nonempty (MonotoneSubspacePair r) := by
  classical
  let ρ := fun i : Finset C × Finset R × ℕ => (h i.1 i.2.1).some
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset C × Finset R × ℕ))
  have ev (x : Finset C × Finset R × ℕ) : ∀ᶠ i in (𝒰 : Filter _), x ≤ i :=
    Ultrafilter.of_le _ (eventually_ge_atTop x)
  refine ultrafilter_monotone_lift r 𝒰 ⟨fun n => {i | n ≤ i.2.2}, fun n => (ev (∅, ∅, n)).mono
      fun _ e => e.2.2, Set.eq_empty_of_forall_notMem fun i hi => by
        simpa using Set.mem_iInter.1 hi (i.2.2 + 1)⟩ (fun i => (ρ i).M.toRelativeSubmoduleMeasure)
    (fun a i => if ha : a ∈ i.1 then (ρ i).U ⟨a, ha⟩ else ⊥)
    (fun b i => if hb : b ∈ i.2.1 then (ρ i).K ⟨b, hb⟩ else ⊤) (fun a a' e => ?_) (fun b b' e => ?_)
    fun a b p q => ?_
  · filter_upwards [ev ({a, a'}, ∅, 0)] with i hi
    simp only [hi.1 (by simp : a ∈ _), hi.1 (by simp : a' ∈ _), ↓reduceDIte]
    exact (ρ i).representation_identity e
  · filter_upwards [ev (∅, {b, b'}, 0)] with i hi
    simp only [hi.2.1 (by simp : b ∈ _), hi.2.1 (by simp : b' ∈ _), ↓reduceDIte]
    exact (ρ i).norm_eq_1 e
  · filter_upwards [ev (Finset.univ.image a, Finset.univ.image b, 0)] with i hi
    have ha j : a j ∈ i.1 := hi.1 (by simp)
    have hb k : b k ∈ i.2.1 := hi.2.1 (by simp)
    simp only [ha, hb, ↓reduceDIte]
    exact (ρ i).rel_eq (fun j => ⟨a j, ha j⟩) (fun k => ⟨b k, hb k⟩) p q

end Ari_102.FiniteConfigurations.MatrixFamily
