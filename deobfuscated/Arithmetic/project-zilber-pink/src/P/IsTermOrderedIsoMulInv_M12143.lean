import P.DifferentialGeneratingSystem_M06210
import P.ExistsBoundedRationalWitness_M26497

set_option autoImplicit false
namespace PolynomialMethods.J
open finite_scale_index
variable {m m' i i' : ℕ} {F G : Sc} {X : Sc → Prop} {S : DerivationEmbeddingInvariance}
theorem is_hypersurface_presentation_snd (G : Sc) : mem_succ_of_bounded_iteration^[0] G = G := rfl
theorem ist_101 (G : Sc) : mem_succ_of_bounded_iteration^[1] G = mem_succ_of_bounded_iteration G := by rw [Function.iterate_one]
theorem ite_101 (G : Sc) : mem_succ_of_bounded_iteration^[2] G = mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration G) := by rw [Function.iterate_succ_apply', ist_101]
theorem ite_102 (G : Sc) : mem_succ_of_bounded_iteration^[3] G = mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration G)) := by rw [Function.iterate_succ_apply', ite_101]
theorem fou_104 (G : Sc) : mem_succ_of_bounded_iteration^[4] G = mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration G))) := by rw [Function.iterate_succ_apply', ite_102]
theorem DifferentialGeneratingSystem.optional_place_transition (k : ℕ) (T : Sc → Sc) (e : ∀ G, T G = mem_succ_of_bounded_iteration^[k] G) (h : ∀ F, GradedFractionGenerators F → B m ≤ F → X (T (mem_succ_of_bounded_iteration^[i] F))) : DifferentialGeneratingSystem m (k + i) X :=
  .is_term_fintype_sum k fun F g l => e _ ▸ h F g l
theorem DifferentialGeneratingSystem.valuation_of_directional_difference (h : DifferentialGeneratingSystem m i X) (g : GradedFractionGenerators F) (l : B m' ≤ F) (i' k : ℕ) (T : Sc → Sc) (e : ∀ G, T G = mem_succ_of_bounded_iteration^[k] G) (a : m ≤ m' := by decide)
    (b : i ≤ k + i' := by decide) : X (T (mem_succ_of_bounded_iteration^[i'] F)) := by
  rw [e, ← Function.iterate_add_apply]; exact h.at g l _ a b
theorem DifferentialGeneratingSystem.subadditive_iteration_bound (M : MonotoneSubadditiveFunctional X) (k j : ℕ) (T : Sc → Sc) (e : ∀ G, T G = mem_succ_of_bounded_iteration^[k] (PolynomialMethods.derivation_finset_prod (mem_succ_of_bounded_iteration^[j] G)))
    (h : ∀ F, GradedFractionGenerators F → B m ≤ F → X (T (mem_succ_of_bounded_iteration^[i] F))) (a : 6 ≤ m := by decide) (b : j + i ≤ 999 := by decide) : DifferentialGeneratingSystem (m + 1) k X :=
  .derivation_finset_prod M k (fun g => by rw [Function.iterate_add_apply, ← e]; exact h _ g le_rfl) a b
theorem DifferentialGeneratingSystem.admissible_polynomial_family_estimate (h : ∀ F G, GradedFractionGenerators F → B m ≤ F → (∀ R, PolynomialMethods.derivation_finset_prod (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration^[i] F)) R ≤ G R) → X G) (a : 6 ≤ m := by decide)
    (b : i + 1 ≤ 999 := by decide) : DifferentialGeneratingSystem (m + 1) 0 X := fun G _ l =>
  h _ G (graded_fraction_generators_of_six_le a) le_rfl (by have := (iterated_derivation_product_bound a b).B.trans l; rwa [Function.iterate_succ_apply'] at this)
theorem use {P : Prop} (m : ℕ) (h : ∀ F, F = B m → GradedFractionGenerators F → B m ≤ F → P) (a : 6 ≤ m := by decide) : P := h _ rfl (graded_fraction_generators_of_six_le a) le_rfl

theorem exists_uniform_power_bound_1 {K : Type} [CommRing K] {a b : ℕ} {z : K} (h : is_dependent_over_set a z) (l : a ≤ b) : is_dependent_over_set b z :=
  let ⟨P, p, d, c, e⟩ := h; ⟨P, p, d.trans l, fun i => (c i).trans (by exact_mod_cast l), e⟩
theorem expression_bound_mono_1 {K α : Type} [Field K] {T : EvenAutomorphicFunctionConditions K} [WeightedAutomorphyFactor K α] {a b : ℕ} {P : T.W → α → Prop} (h : expression_bound_condition T a P) (l : a ≤ b) : expression_bound_condition T b P :=
  fun w x w' x' e => h w x w' x' fun P Q p q => e P Q ⟨p.1.trans l, fun μ => exists_uniform_power_bound_1 (p.2 μ) l⟩ ⟨q.1.trans l, fun μ => exists_uniform_power_bound_1 (q.2 μ) l⟩
theorem linearized_chart_bound {D : IsHypersurfacePresentation} {a b : ℕ} (h : HeightGrowthBounds D a) (l : a ≤ b) : HeightGrowthBounds D b :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (by exact_mod_cast l)⟩, fun j => exists_uniform_power_bound_1 (h.2.2 j) l⟩
theorem explicit_inequalities_mono (h : ExplicitInequalities_1 F S) (l : ∀ R, ContainsSpecialLinear_1 R → F R ≤ G R) : ExplicitInequalities_1 G S :=
  ⟨fun D M R s v => let n := h.nm D M R s v; let e := l R s.1
    ⟨n.r.trans e, n.bs.imp fun _ k => ⟨k.1.trans e, k.2⟩, n.one, exists_uniform_power_bound_1 n.ζ e, n.sc⟩,
   fun D D' α z M M' R s s' v v' a b c => expression_bound_mono_1 (h.transfer_invariant_valuation_predicate D D' α z M M' R s s' v v' a b c) (l R s.1)⟩

def finite_encoding_bound (S : DerivationEmbeddingInvariance) : Prop := ExplicitInequalities_1 fixed_subfield S ∧ ∀ D, UnitRatioConditions (S.C D)
theorem lifted_constraint_subspace (h : DifferentialGeneratingSystem m i intermediate_field_valuation_extension_condition_2) (a : 6 ≤ m ∧ m ≤ 11 := by decide) (b : i ≤ 999 := by decide) : intermediate_field_valuation_extension_condition_2 fixed_subfield :=
  (h _ (graded_fraction_generators_of_six_le a.1) le_rfl).imp fun _ n => explicit_inequalities_mono n fun R r => (fin a.1 b R r).trans (ack_mono_left R (by omega))
theorem uniform_bound_of_galois_measure (n : finite_encoding_bound S) : DifferentialGeneratingSystem 13 0 fun F => ExplicitInequalities_1 F S := fun _ _ l => explicit_inequalities_mono n.1 fun R _ => (ack_le_bound 13 R).trans (l R)
theorem coeff_eq_zero_of_independent_powers : DifferentialGeneratingSystem 13 0 FixedFieldGeneratorBounds := fun _ g l => ⟨g, fun R => (ack_le_bound 13 R).trans (l R)⟩
theorem linear_independence_field_intersection (e : F = B m) (i : ℕ) (a : 6 ≤ m ∧ m ≤ 16 := by decide) (b : i ≤ 999 := by decide) (R : ℕ) (r : ContainsSpecialLinear_1 R) :
    mem_succ_of_bounded_iteration^[i] F R ≤ ack 18 R := e ▸ (fin a.1 b R r).trans (ack_mono_left R (by omega))
end PolynomialMethods.J
