module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M84116
public import P.TendstoOfFlatValuationTransfer_M69398

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteEnumeration_16
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' Z'' W'' V'' : Type} {X : V → Type} {X' : V' → Type} {X'' : V'' → Type}

def flat_bound_of_surjective_tests (a : ∀ v, X v) (b : ∀ v, X' v) : ∀ p, transformed_pair_mem X X' p
  | .inl v => a v
  | .inr v => b v

@[simp] theorem sum_family_inl (a : ∀ v, X v) (b : ∀ v, X' v) (v : V) : flat_bound_of_surjective_tests a b (.inl v) = a v := rfl
@[simp] theorem sum_family_inr (a : ∀ v, X v) (b : ∀ v, X' v) (v : V') : flat_bound_of_surjective_tests a b (.inr v) = b v := rfl

def prod_pi_equiv_pi_sum (X : V → Type) (X' : V' → Type) : (∀ v, X v) × (∀ v, X' v) ≃ ∀ p, transformed_pair_mem X X' p where
  toFun a := flat_bound_of_surjective_tests a.1 a.2
  invFun x := (fun v => x (.inl v), fun v => x (.inr v))
  left_inv _ := rfl
  right_inv x := by funext p; cases p <;> rfl

theorem sum_transformed_pairs {R : Type} [AddCommMonoid R] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] (H : (∀ p, transformed_pair_mem X X' p) → R) :
    ∑ x, H x = ∑ a, ∑ b, H (flat_bound_of_surjective_tests a b) := by
  rw [← (prod_pi_equiv_pi_sum X X').sum_comp, Fintype.sum_prod_type]; rfl

def sum_bilinear_columns_mul_transpose (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (x : ∀ p, transformed_pair_mem X X' p) : ℚ :=
  S (fun v => x (.inl v)) * T fun v => x (.inr v)

def siegel_family_prod (S : Inv_100 B Z W V X) (T : Inv_100 B Z' W' V' X') : Inv_100 B (Z × Z') (W × W') (V ⊕ V')
    (transformed_pair_mem X X') :=
  fun z w => sum_bilinear_columns_mul_transpose (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

theorem family_ne_zero_iff {T : Inv_100 B Z W V X} : T ≠ 0 ↔ ∃ z w x, T z w x ≠ 0 := by
  simp only [ne_eq, funext_iff, Pi.zero_apply, not_forall]

theorem bilinear_columns_product_ne_zero {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    sum_bilinear_columns_mul_transpose S T ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hS
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨flat_bound_of_surjective_tests a b, mul_ne_zero ha hb⟩

theorem siegel_family_prod_ne_zero {S : Inv_100 B Z W V X} {T : Inv_100 B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) :
    siegel_family_prod S T ≠ 0 := by
  obtain ⟨z, w, x, h⟩ := family_ne_zero_iff.1 hS
  obtain ⟨z', w', x', h'⟩ := family_ne_zero_iff.1 hT
  exact family_ne_zero_iff.2 ⟨fun b => (z b, z' b), fun b => (w b, w' b), flat_bound_of_surjective_tests x x', mul_ne_zero h h'⟩

theorem siegel_family_ne_zero_iff {T : (∀ v, X v) → ℚ} : Inv_100.siegel_family_of_rat_function B T ≠ 0 ↔ T ≠ 0 := by
  exact ⟨fun h h0 => h (by subst h0; rfl),
    fun h h0 => h (congrFun (congrFun h0 fun _ => ()) fun _ => ())⟩

theorem siegel_family_of_rat_zero : Inv_100.siegel_family_of_rat_function B (0 : (∀ v, X v) → ℚ) = 0 := rfl

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype Z'] [Fintype Z'']

def reindex_weighted_family (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : Inv_100 B Z W V X) :
    Inv_100 B Z'' W' V X := fun z' w' x => open Classical in
  ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
    (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

omit [Fintype Z''] in
theorem reindex_is_generator_step (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : Inv_100 B Z W V X) :
    (reindex_weighted_family f κ c T).SiegelGeneratorStep T := by
  exact ⟨f, κ, c, fun _ _ _ => rfl⟩

omit [Fintype Z''] in
theorem generator_step_iff {S : Inv_100 B Z'' W' V X} {T : Inv_100 B Z W V X} : S.SiegelGeneratorStep T ↔ ∃ f κ c, S =
    reindex_weighted_family f κ c T := by
  refine ⟨fun ⟨f, κ, c, h⟩ => ⟨f, κ, c, funext₃ h⟩, ?_⟩
  rintro ⟨f, κ, c, rfl⟩
  exact reindex_is_generator_step f κ c T

omit [Fintype Z''] in
theorem reindex_weighted_family_comp (f' : B → Z' → Z'') (κ' : B → Z' → W'' → W') (c' : B → Z' → W'' → ℚ)
    (f : B → Z → Z')
    (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : Inv_100 B Z W V X) :
    reindex_weighted_family f' κ' c' (reindex_weighted_family f κ c T) = reindex_weighted_family (fun b z => f' b (f b z))
      (fun b z w => κ b z (κ' b (f b z) w))
      (fun b z w => c' b (f b z) w * c b z (κ' b (f b z) w)) T := by
  funext h_loc_21597 w'' x
  have e (p : Prop) [Decidable p] (g : (B → Z) → ℚ) :
      (if p then ∑ z, g z else 0) = ∑ z, if p then g z else 0 := by
    split_ifs <;> simp
  simp only [reindex_weighted_family, mul_sum, mul_ite, mul_zero, e]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_eq_single fun b => f b (z b)]
  · simp [prod_mul_distrib, mul_assoc]
  · simp only [ite_eq_right_iff]
    exact fun z' hz _ h => absurd (funext h).symm hz

omit [Fintype Z''] in
theorem reindex_weighted_family_equiv_apply (e : B → Z'' ≃ Z) (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : Inv_100 B Z W V X) (z w x) :
    reindex_weighted_family (fun b => (e b).symm) κ c T z w x =
      (∏ b, c b (e b (z b)) (w b)) * T (fun b => e b (z b)) (fun b => κ b (e b (z b)) (w b)) x := by
  simp only [reindex_weighted_family]
  rw [Fintype.sum_eq_single fun b => e b (z b)]
  · simp
  · exact fun z₀ h => if_neg fun H => h (funext fun b => (e b).symm_apply_eq.1 (H b))

omit [Fintype Z''] in
theorem reindex_weighted_family_add (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (S T : Inv_100 B Z W V X) :
    reindex_weighted_family f κ c (S + T) = reindex_weighted_family f κ c S + reindex_weighted_family f κ c T := by
  funext z' w' x
  simp only [reindex_weighted_family, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by split_ifs <;> ring

omit [Fintype Z''] in
theorem reindex_weighted_family_zero (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) :
    reindex_weighted_family f κ c (0 : Inv_100 B Z W V X) = 0 := by
  funext z w x
  simp [reindex_weighted_family]

theorem reindex_weighted_family_unit (f : B → Z → Unit) (κ : B → Z → Unit → W) (c : B → Z → Unit → ℚ)
    (T : Inv_100 B Z W V X) :
    reindex_weighted_family f κ c T = Inv_100.siegel_family_of_rat_function B (T.differential_family_estimate (fun b z => κ b z ()) fun b z => c b z ()) := by
  funext z' w' x
  simp only [reindex_weighted_family, Inv_100.siegel_family_of_rat_function, Inv_100.differential_family_estimate]
  exact sum_congr rfl fun z _ => if_pos fun _ => trivial

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V'] [DecidableEq V']
    [∀ v, Fintype (X' v)]

def induced_homology_map (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : Inv_100 B Z W V X) : Inv_100 B Z W V'' X'' := fun z w =>
    kernel_apply_1 K (T z w)

omit [Fintype Z''] in
theorem reindex_induced_homology_map (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : Inv_100 B Z W V X) :
    reindex_weighted_family f κ c (induced_homology_map K T) = induced_homology_map K (reindex_weighted_family f κ c T) := by
  funext z' w' a
  simp only [reindex_weighted_family, induced_homology_map, kernel_apply_1, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by split_ifs <;> simp [mul_left_comm]

def labelled_configuration_relation (S : Inv_100 B Z'' W' V'' X'') (y' : V'' → P) (T : Inv_100 B Z W V X) (y : V → P) : Prop :=
  S = 0 ∨ ∃ (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ),
    Loc y' y K ∧ S = induced_homology_map K (reindex_weighted_family f κ c T)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem induced_homology_zero (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) : induced_homology_map K (0 : Inv_100 B Z W V X) = 0 := by
  funext z w
  exact kernel_apply_zero K

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem induced_homology_map_add (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (S T : Inv_100 B Z W V X) :
    induced_homology_map K (S + T) = induced_homology_map K S + induced_homology_map K T := by
  funext z w
  exact kernel_apply_add K _ _

omit [Fintype Z''] in
theorem product_reindex_weighted_family {U : Inv_100 B Z' W'' V'' X''} (f : B → Z → Z'') (κ : B → Z → W' → W)
    (c : B → Z → W' → ℚ)
    (T : Inv_100 B Z W V X) : siegel_family_prod U (reindex_weighted_family f κ c T) = reindex_weighted_family (fun b z => (z.1, f b z.2))
      (fun b z w => (w.1, κ b z.2 w.2)) (fun b z w => c b z.2 w.2) (siegel_family_prod U T) := by
  funext adjoint_conjugate_bracket_coordinates ww x
  simp only [siegel_family_prod, sum_bilinear_columns_mul_transpose, reindex_weighted_family, mul_sum, mul_ite, mul_zero]
  rw [← (Equiv.arrowProdEquivProdArrow B (fun _ => Z') fun _ => Z).symm.sum_comp,
    Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_eq_single fun b => (adjoint_conjugate_bracket_coordinates b).1]
  · congr 1
    · exact propext ⟨fun H b => Prod.ext rfl (H b), fun H b => congrArg Prod.snd (H b)⟩
    · exact mul_left_comm _ _ _
  · exact fun z₁ h => if_neg fun H => h (funext fun b => congrArg Prod.fst (H b))

open Classical in
theorem transformed_pair_diagonal_kernel (U : (∀ v, X' v) → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : (∀ v, X v) → ℚ) :
    sum_bilinear_columns_mul_transpose U (kernel_apply_1 K T) = kernel_apply_1 (fun (a : ∀ p, transformed_pair_mem X' X'' p) (b : ∀ p, transformed_pair_mem X' X p) =>
      (if (fun v => b (.inl v)) = fun v => a (.inl v) then 1 else 0) * K
        (fun v => a (.inr v)) fun v => b (.inr v))
      (sum_bilinear_columns_mul_transpose U T) := by
  funext a
  simp only [sum_bilinear_columns_mul_transpose, kernel_apply_1, mul_sum]
  rw [sum_transformed_pairs, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_eq_single fun v => a (.inl v)]
  · simp only [sum_family_inl, sum_family_inr, eq_self_iff_true, if_true, one_mul]
    ring
  · exact fun a' h => mul_eq_zero_of_left (mul_eq_zero_of_left
      (if_neg fun H => h (funext fun v => congrFun H v)) _) _

namespace labelled_configuration_relation
variable {S : Inv_100 B Z'' W'' V'' X''} {T : Inv_100 B Z W V X} {U : Inv_100 B Z' W' V' X'} {y'' : V'' → P}
    {y : V → P}
  {y' : V' → P}
omit [Fintype Z'']

theorem exists_bounded_local_ideal_expansion : labelled_configuration_relation (0 : Inv_100 B Z'' W'' V'' X'') y'' T y := by
  exact Or.inl rfl

theorem local_factor_congruence (h : labelled_configuration_relation S y'' T y) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  rcases h with h | ⟨f, κ, c, K, -, rfl⟩
  exacts [h0 h, h0 (by rw [reindex_weighted_family_zero, induced_homology_zero])]

theorem trans (h : labelled_configuration_relation S y'' T y) (h' : labelled_configuration_relation T y U y') : labelled_configuration_relation S y'' U y' := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact exists_bounded_local_ideal_expansion
  obtain rfl | hT := eq_or_ne T 0
  · exact Or.inl (by rw [reindex_weighted_family_zero, induced_homology_zero])
  obtain ⟨-, -, x₀, -⟩ := family_ne_zero_iff.1 hT
  rcases h' with rfl | ⟨f', κ', c', K', hK', rfl⟩
  · exact absurd rfl hT
  exact Or.inr ⟨_, _, _, _, hK.comp hK' x₀, by
    rw [reindex_induced_homology_map, reindex_weighted_family_comp]; exact funext₂ fun z w => kernel_apply_comp K K' _⟩

theorem labelled_relation_of_coordinates (e : B → Z'' ≃ Z) (κ : B → Z → W'' → W) (c : B → Z → W'' → ℚ) {K} (hK : Loc y'' y K)
    (h : ∀ z w x, S z w x = (∏ b, c b (e b (z b)) (w b)) *
      kernel_apply_1 K (T (fun b => e b (z b)) fun b => κ b (e b (z b)) (w b)) x) : labelled_configuration_relation S y'' T y := by
  refine Or.inr ⟨fun b => (e b).symm, κ, c, K, hK, funext₃ fun z w x => ?_⟩
  simp only [h, induced_homology_map, kernel_apply_1, reindex_weighted_family_equiv_apply, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem square_corner_bounds_reindex (e : Z'' ≃ Z) (κ : W'' → W) {g : (∀ v, X'' v) → ∀ v, X v} (hg : SignExponentEncoding y'' y g)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : labelled_configuration_relation S y'' T y := by
  exact labelled_relation_of_coordinates (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) (Loc.subst hg) fun z w x => by
    simp [h, kernel_apply_1]

theorem configuration_relation_of_loc {K : (∀ v, X'' v) → (∀ v, X v) → ℚ} (hK : Loc y'' y K) : labelled_configuration_relation (induced_homology_map K T) y'' T y :=
    by
  exact labelled_relation_of_coordinates (fun _ => Equiv.refl Z) (fun _ _ => id) (fun _ _ _ => 1) hK fun z w x => by
    simp [induced_homology_map]

theorem relation_of_same_cycle {S : Inv_100 B Z'' W'' V X} (h : S.SiegelGeneratorStep T) : labelled_configuration_relation S y T y := by
  obtain ⟨f, κ, c, rfl⟩ := generator_step_iff.1 h
  refine Or.inr ⟨f, κ, c, _, Loc.subst (g := id) fun v a a' H => H v rfl, funext₃ fun z w x => ?_⟩
  simp [induced_homology_map, kernel_apply_1]

theorem labelled_relation_of_based_comparison {Y : V → Type} {S : Inv_100 B Z W V Y} (h : S.BasedComparisonFamily T) : labelled_configuration_relation S y T y := by
  obtain ⟨L, hL⟩ := h
  exact labelled_relation_of_coordinates (fun _ => Equiv.refl Z) (fun _ _ => id) (fun _ _ _ => 1) (Loc.finite_permutation_filtration_bound y L)
    fun z w x => by simp [hL, kernel_apply_1, Ari_102.map_sum_bilinear_columns]

theorem siegel_rational_family_comparison {Y : V → Type} {S : (∀ v, Y v) → ℚ} {T : (∀ v, X v) → ℚ} (h : Ari_102.BasedComparisonFamily S T) :
    labelled_configuration_relation (Inv_100.siegel_family_of_rat_function B S) y (Inv_100.siegel_family_of_rat_function B T) y := by
  exact labelled_relation_of_based_comparison (h.imp fun A hA _ _ => hA)

theorem differential_family_estimate (u : B → Z → W) (θ : B → Z → ℚ) : labelled_configuration_relation (Inv_100.siegel_family_of_rat_function B (T.differential_family_estimate u θ)) y T y := by
  have := relation_of_same_cycle (y := y) (reindex_is_generator_step (fun _ _ => ()) (fun b z (_ : Unit) => u b z)
    (fun b z (_ : Unit) => θ b z) T)
  rwa [reindex_weighted_family_unit] at this

theorem labelled_relation_split_add {T' : Inv_100 B Z W V X} (h : labelled_configuration_relation S y'' (T + T') y) :
    ∃ R R', S = R + R' ∧ labelled_configuration_relation R y'' T y ∧ labelled_configuration_relation R' y'' T' y := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact ⟨0, 0, (add_zero 0).symm, exists_bounded_local_ideal_expansion, exists_bounded_local_ideal_expansion⟩
  exact ⟨_, _, by rw [reindex_weighted_family_add, induced_homology_map_add], Or.inr ⟨f, κ, c, K, hK, rfl⟩,
    Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩

theorem sum_map_products_factor {ι : Type} (s : Finset ι) {T : ι → Inv_100 B Z W V X}
    (h : labelled_configuration_relation S y'' (∑ i ∈ s, T i) y) :
    ∃ R : ι → Inv_100 B Z'' W'' V'' X'', S = ∑ i ∈ s, R i ∧ ∀ i, labelled_configuration_relation (R i) y'' (T i) y := by
  classical
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact ⟨0, by simp, fun _ => exists_bounded_local_ideal_expansion⟩
  refine ⟨fun i => induced_homology_map K (reindex_weighted_family f κ c (T i)), ?_, fun i => Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, reindex_weighted_family_zero, induced_homology_zero]
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, reindex_weighted_family_add, induced_homology_map_add, ih]

theorem configuration_relation_product (h : labelled_configuration_relation S y'' T y) : labelled_configuration_relation (siegel_family_prod U S) (Sum.elim y' y'') (siegel_family_prod U T)
    (Sum.elim y' y) := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact Or.inl (by funext z w x; simp [siegel_family_prod, sum_bilinear_columns_mul_transpose])
  rw [show siegel_family_prod U (induced_homology_map K (reindex_weighted_family f κ c T)) = induced_homology_map _ (siegel_family_prod U (reindex_weighted_family f κ c T)) from
    funext₂ fun z w => transformed_pair_diagonal_kernel _ K _, product_reindex_weighted_family]
  exact Or.inr ⟨_, _, _, _, ((Loc.subst (g := id) fun v a a' H => H v rfl).locality_of_sign_encoding
    (fun v a a' H => H (.inl v) rfl) (fun v a a' H => H (.inl v) rfl)).mul
    (hK.locality_of_sign_encoding (fun v a a' H => H (.inr v) rfl) fun v a a' H => H (.inr v) rfl), rfl⟩

theorem siegel_family_prod_comm : labelled_configuration_relation (siegel_family_prod T U) (Sum.elim y y') (siegel_family_prod U T) (Sum.elim y' y) := by
  exact square_corner_bounds_reindex (Equiv.prodComm _ _) Prod.swap
    (g := fun x => flat_bound_of_surjective_tests (fun v => x (.inr v)) fun v => x (.inl v))
    (by rintro (v | v) a a' H; exacts [H (.inr v) rfl, H (.inl v) rfl]) fun _ _ _ => mul_comm _ _

theorem configuration_relation_prod_right [Fintype W'] (h : labelled_configuration_relation S y'' T y) [Fintype Z''] [Fintype V''] [DecidableEq V'']
    [∀ v, Fintype (X'' v)] : labelled_configuration_relation (siegel_family_prod S U) (Sum.elim y'' y') (siegel_family_prod T U) (Sum.elim y y') := by
  exact labelled_configuration_relation.trans siegel_family_prod_comm (labelled_configuration_relation.trans (configuration_relation_product h) siegel_family_prod_comm)

end labelled_configuration_relation

end Ari_102.FiniteConfigurations.FiniteEnumeration_16
