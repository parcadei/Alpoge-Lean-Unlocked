module
public import P.PrincipalPartBasisAndMembership_M57117
public import P.RelNeTopOfGenericFiberwise_M88228

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

structure SubobjectOrderEmbedding (T : Closed_1) (ω : Module.Basis D ℤ O) (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (f : ℕ) where
  T' : Closed_1
  J : ∀ (κ : Type) [Fintype κ], T'.Sub κ ↪o T.Sub (κ × D)
  product_submodule_compat : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)),
    S ∈ Set.range (J κ) ↔ indexed_submodule_condition T ω S
  rel_map_eq_smul : ∀ {κ : Type} [Fintype κ] (A B : T'.Sub κ), T.rel (J κ A) (J κ B) = (f : ℝ≥0∞) * T'.rel A B
  eval_pow_eq : ∀ (κ : Type) [Fintype κ], J κ (T'.o.pow κ) = u κ
  map_int_symplectic_form_1 : ∀ {κ : Type} [Fintype κ] (S : T'.Sub κ), S ∈ T'.C κ ↔ J κ S ∈ T.C (κ × D) ∧
    Tendsto (fun φ : ℝ => T.rel (J κ S) (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (u κ))) atTop (𝓝 0)
  pow_prime_mem : ∀ (r : ℝ) {κ : Type} [Fintype κ], ∀ S ∈ T'.C κ, J κ (T'.exists_uniform_valuation_bound_of_is_algebraic r S) = T.exists_uniform_valuation_bound_of_is_algebraic r (J κ S)
  map_symplectic_matrix_1 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ),
    J κ' (S.map t) = block_matrix_image T ω (toPol_101 t) (J κ S)
  integer_matrix_action_2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ'),
    J κ (S.exi_108 t) = subspace_pullback T ω (toPol_101 t) (J κ' S)

namespace SubobjectOrderEmbedding
variable {T : Closed_1} {ω : Module.Basis D ℤ O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ}
  (matrix_algebra_property : SubobjectOrderEmbedding T ω u f)

open Classical in
def exi_104 {κ : Type} [Fintype κ] (S : T.Sub (κ × D)) : matrix_algebra_property.T'.Sub κ :=
  if h : ∃ A, matrix_algebra_property.J κ A = S then h.choose else ⊥

theorem exists_inverse_symmetry {κ : Type} [Fintype κ] {S : T.Sub (κ × D)} (h : ∃ A, matrix_algebra_property.J κ A = S) : matrix_algebra_property.J κ (matrix_algebra_property.exi_104 S) = S := by
  simp only [exi_104, h, ↓reduceDIte]
  exact h.choose_spec

theorem indexed_submodule_image {κ : Type} [Fintype κ] [DecidableEq κ] (A : matrix_algebra_property.T'.Sub κ) : indexed_submodule_condition T ω (matrix_algebra_property.J κ A) :=
  (matrix_algebra_property.product_submodule_compat _).1 ⟨A, rfl⟩

theorem indexed_submodule_sup_1 {κ : Type} [Fintype κ] [DecidableEq κ] {S S' : T.Sub (κ × D)} (h : indexed_submodule_condition T ω S)
    (h' : indexed_submodule_condition T ω S') : indexed_submodule_condition T ω (S ⊔ S') := fun c => by
  have h1 := h c
  have h2 := h' c
  simp only [scalar_subobject_transform, block_matrix_image] at h1 h2 ⊢
  rw [int_102.Sub.subspace_correspondence_map_sup]
  exact sup_le_sup h1 h2

theorem indexed_submodule_inf_1 {κ : Type} [Fintype κ] [DecidableEq κ] {S S' : T.Sub (κ × D)} (h : indexed_submodule_condition T ω S)
    (h' : indexed_submodule_condition T ω S') : indexed_submodule_condition T ω (S ⊓ S') := fun c => by
  have h1 := h c
  have h2 := h' c
  simp only [scalar_subobject_transform, block_matrix_image] at h1 h2 ⊢
  exact le_inf ((int_102.Sub.map_monomial_1 _ inf_le_left).trans h1) ((int_102.Sub.map_monomial_1 _ inf_le_right).trans h2)

theorem matrix_subspace_map_sup {κ : Type} [Fintype κ] (A B : matrix_algebra_property.T'.Sub κ) : matrix_algebra_property.J κ (A ⊔ B) = matrix_algebra_property.J κ A ⊔ matrix_algebra_property.J κ B := by
  classical
  obtain ⟨W, hW⟩ := (matrix_algebra_property.product_submodule_compat (matrix_algebra_property.J κ A ⊔ matrix_algebra_property.J κ B)).2 (indexed_submodule_sup_1 (matrix_algebra_property.indexed_submodule_image A) (matrix_algebra_property.indexed_submodule_image B))
  have hA : A ≤ W := (matrix_algebra_property.J κ).le_iff_le.1 (by rw [hW]; exact le_sup_left)
  have hB : B ≤ W := (matrix_algebra_property.J κ).le_iff_le.1 (by rw [hW]; exact le_sup_right)
  refine le_antisymm ?_ (sup_le ((matrix_algebra_property.J κ).monotone le_sup_left) ((matrix_algebra_property.J κ).monotone le_sup_right))
  rw [← hW]
  exact (matrix_algebra_property.J κ).monotone (sup_le hA hB)

theorem matrix_operator_inf {κ : Type} [Fintype κ] (A B : matrix_algebra_property.T'.Sub κ) : matrix_algebra_property.J κ (A ⊓ B) = matrix_algebra_property.J κ A ⊓ matrix_algebra_property.J κ B := by
  classical
  obtain ⟨W, hW⟩ := (matrix_algebra_property.product_submodule_compat (matrix_algebra_property.J κ A ⊓ matrix_algebra_property.J κ B)).2 (indexed_submodule_inf_1 (matrix_algebra_property.indexed_submodule_image A) (matrix_algebra_property.indexed_submodule_image B))
  have hA : W ≤ A := (matrix_algebra_property.J κ).le_iff_le.1 (by rw [hW]; exact inf_le_left)
  have hB : W ≤ B := (matrix_algebra_property.J κ).le_iff_le.1 (by rw [hW]; exact inf_le_right)
  refine le_antisymm (le_inf ((matrix_algebra_property.J κ).monotone inf_le_left) ((matrix_algebra_property.J κ).monotone inf_le_right)) ?_
  rw [← hW]
  exact (matrix_algebra_property.J κ).monotone (le_inf hA hB)

variable {P : Nat.Primes} {ε : ℕ → O} {Γ : Type} [Group Γ]

theorem app_inverse_cancel (hT : T.matrix_measure_condition P) (hε : adic_sequence_condition P ε) (hu : subobject_family_compatible T ω ε u) (a : T.AdmissibleSubobjectAction Γ) (g : Γ)
    {κ : Type} [Fintype κ] {S : matrix_algebra_property.T'.Sub κ} (hS : S ∈ matrix_algebra_property.T'.C κ) :
    matrix_algebra_property.J κ (matrix_algebra_property.exi_104 (a.app g (matrix_algebra_property.J κ S))) = a.app g (matrix_algebra_property.J κ S) ∧ matrix_algebra_property.exi_104 (a.app g (matrix_algebra_property.J κ S)) ∈ matrix_algebra_property.T'.C κ := by
  classical
  obtain ⟨hC, hlim⟩ := (matrix_algebra_property.map_int_symplectic_form_1 S).1 hS
  have hst : indexed_submodule_condition T ω (a.app g (matrix_algebra_property.J κ S)) := fun c => by
    have h1 := matrix_algebra_property.indexed_submodule_image S c
    simp only [scalar_subobject_transform, block_matrix_image] at h1 ⊢
    have hm : (matrix_algebra_property.J κ S).map (derivation_frame_base_change ω (c • (1 : Matrix κ κ O))) ∈ T.C (κ × D) := T.matrix_mem_1 _ _ hC
    rw [← a.map g _ _ hC]
    exact (a.valuation_le_iff_inv_mul_mem_comap g hm hC).2 h1
  have blo_104 : matrix_algebra_property.J κ (matrix_algebra_property.exi_104 (a.app g (matrix_algebra_property.J κ S))) = a.app g (matrix_algebra_property.J κ S) := matrix_algebra_property.exists_inverse_symmetry ((matrix_algebra_property.product_submodule_compat _).2 hst)
  refine ⟨blo_104, (matrix_algebra_property.map_int_symplectic_form_1 _).2 ⟨?_, ?_⟩⟩
  · rw [blo_104]
    exact a.mem g _ hC
  · rw [blo_104]
    have h_mem_1282 : u κ ∈ T.C (κ × D) := (hu κ).1
    have h_loc_24996 : (fun φ : ℝ => T.rel (a.app g (matrix_algebra_property.J κ S)) (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (u κ))) =
        fun φ : ℝ => T.rel (matrix_algebra_property.J κ S) (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (u κ)) := by
      funext φ
      have h1 : a.app g (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (u κ)) = T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (u κ) := by
        rw [a.exists_uniform_valuation_bound_of_is_algebraic g (-φ) _ h_mem_1282, action_fixes_admissible T ω hT hε hu a g]
      calc T.rel (a.app g (matrix_algebra_property.J κ S)) (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (u κ))
          = T.rel (a.app g (matrix_algebra_property.J κ S)) (a.app g (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (u κ))) := by rw [h1]
        _ = T.rel (matrix_algebra_property.J κ S) (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (u κ)) := a.rel g _ hC _ (T.iterate_mem_ratio_closure (-φ) _ h_mem_1282)
    rw [h_loc_24996]
    exact hlim

open Classical in
def group_action_on_submodule (a : T.AdmissibleSubobjectAction Γ) (g : Γ) {κ : Type} [Fintype κ] (S : matrix_algebra_property.T'.Sub κ) : matrix_algebra_property.T'.Sub κ :=
  if S ∈ matrix_algebra_property.T'.C κ then matrix_algebra_property.exi_104 (a.app g (matrix_algebra_property.J κ S)) else S

theorem app_inverse_apply (a : T.AdmissibleSubobjectAction Γ) (g : Γ) {κ : Type} [Fintype κ] {S : matrix_algebra_property.T'.Sub κ} (hS : S ∈ matrix_algebra_property.T'.C κ) :
    matrix_algebra_property.group_action_on_submodule a g S = matrix_algebra_property.exi_104 (a.app g (matrix_algebra_property.J κ S)) := by
  unfold group_action_on_submodule
  split_ifs
  rfl

theorem matrix_transform_eq_self_of_not_mem (a : T.AdmissibleSubobjectAction Γ) (g : Γ) {κ : Type} [Fintype κ] {S : matrix_algebra_property.T'.Sub κ}
    (hS : S ∉ matrix_algebra_property.T'.C κ) : matrix_algebra_property.group_action_on_submodule a g S = S := by
  unfold group_action_on_submodule
  split_ifs
  rfl

variable (hT : T.matrix_measure_condition P) (hε : adic_sequence_condition P ε) (hu : subobject_family_compatible T ω ε u) (a : T.AdmissibleSubobjectAction Γ)
include hT hε hu

theorem equivariant_image (g : Γ) {κ : Type} [Fintype κ] {S : matrix_algebra_property.T'.Sub κ} (hS : S ∈ matrix_algebra_property.T'.C κ) :
    matrix_algebra_property.J κ (matrix_algebra_property.group_action_on_submodule a g S) = a.app g (matrix_algebra_property.J κ S) := by
  rw [matrix_algebra_property.app_inverse_apply a g hS]
  exact (matrix_algebra_property.app_inverse_cancel hT hε hu a g hS).1

theorem transform_mem_family (g : Γ) {κ : Type} [Fintype κ] {S : matrix_algebra_property.T'.Sub κ} (hS : S ∈ matrix_algebra_property.T'.C κ) :
    matrix_algebra_property.group_action_on_submodule a g S ∈ matrix_algebra_property.T'.C κ := by
  rw [matrix_algebra_property.app_inverse_apply a g hS]
  exact (matrix_algebra_property.app_inverse_cancel hT hε hu a g hS).2

theorem app_sup_subspaces (g : Γ) {κ : Type} [Fintype κ] {S S' : matrix_algebra_property.T'.Sub κ} (hS : S ∈ matrix_algebra_property.T'.C κ)
    (hS' : S' ∈ matrix_algebra_property.T'.C κ) : matrix_algebra_property.group_action_on_submodule a g (S ⊔ S') = matrix_algebra_property.group_action_on_submodule a g S ⊔ matrix_algebra_property.group_action_on_submodule a g S' := by
  apply (matrix_algebra_property.J κ).injective
  rw [matrix_algebra_property.equivariant_image hT hε hu a g (Sublattice.sup_mem hS hS'), matrix_algebra_property.matrix_subspace_map_sup, matrix_algebra_property.matrix_subspace_map_sup,
    matrix_algebra_property.equivariant_image hT hε hu a g hS, matrix_algebra_property.equivariant_image hT hε hu a g hS']
  exact a.sup g _ ((matrix_algebra_property.map_int_symplectic_form_1 S).1 hS).1 _ ((matrix_algebra_property.map_int_symplectic_form_1 S').1 hS').1

theorem transform_map_1 (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : matrix_algebra_property.T'.Sub ι}
    (hS : S ∈ matrix_algebra_property.T'.C ι) : matrix_algebra_property.group_action_on_submodule a g (S.map t) = (matrix_algebra_property.group_action_on_submodule a g S).map t := by
  apply (matrix_algebra_property.J κ).injective
  rw [matrix_algebra_property.equivariant_image hT hε hu a g (matrix_algebra_property.T'.matrix_mem_1 t S hS), matrix_algebra_property.map_symplectic_matrix_1, matrix_algebra_property.map_symplectic_matrix_1, matrix_algebra_property.equivariant_image hT hε hu a g hS]
  simp only [block_matrix_image]
  exact a.map g _ _ ((matrix_algebra_property.map_int_symplectic_form_1 S).1 hS).1

theorem matrix_transform_inf_map (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : matrix_algebra_property.T'.Sub ι}
    (hS : S ∈ matrix_algebra_property.T'.C ι) {B : matrix_algebra_property.T'.Sub κ} (hB : B ∈ matrix_algebra_property.T'.C κ) :
    matrix_algebra_property.group_action_on_submodule a g (S ⊓ B.exi_108 t) = matrix_algebra_property.group_action_on_submodule a g S ⊓ (matrix_algebra_property.group_action_on_submodule a g B).exi_108 t := by
  apply (matrix_algebra_property.J ι).injective
  rw [matrix_algebra_property.equivariant_image hT hε hu a g (matrix_algebra_property.T'.subspace_correspondence_inf_matrix t S hS B hB), matrix_algebra_property.matrix_operator_inf, matrix_algebra_property.matrix_operator_inf, matrix_algebra_property.integer_matrix_action_2, matrix_algebra_property.integer_matrix_action_2,
    matrix_algebra_property.equivariant_image hT hε hu a g hS, matrix_algebra_property.equivariant_image hT hε hu a g hB]
  simp only [subspace_pullback]
  exact a.subspace_correspondence_inf_matrix g _ _ ((matrix_algebra_property.map_int_symplectic_form_1 S).1 hS).1 _ ((matrix_algebra_property.map_int_symplectic_form_1 B).1 hB).1

theorem matrix_transform_preserves_bound (g : Γ) (r : ℝ) {κ : Type} [Fintype κ] {S : matrix_algebra_property.T'.Sub κ} (hS : S ∈ matrix_algebra_property.T'.C κ) :
    matrix_algebra_property.group_action_on_submodule a g (matrix_algebra_property.T'.exists_uniform_valuation_bound_of_is_algebraic r S) = matrix_algebra_property.T'.exists_uniform_valuation_bound_of_is_algebraic r (matrix_algebra_property.group_action_on_submodule a g S) := by
  apply (matrix_algebra_property.J κ).injective
  rw [matrix_algebra_property.equivariant_image hT hε hu a g (matrix_algebra_property.T'.iterate_mem_ratio_closure r S hS), matrix_algebra_property.pow_prime_mem r S hS,
    matrix_algebra_property.pow_prime_mem r _ (matrix_algebra_property.transform_mem_family hT hε hu a g hS), matrix_algebra_property.equivariant_image hT hε hu a g hS]
  exact a.exists_uniform_valuation_bound_of_is_algebraic g r _ ((matrix_algebra_property.map_int_symplectic_form_1 S).1 hS).1

theorem rel_matrix_transform (g : Γ) {κ : Type} [Fintype κ] {S S' : matrix_algebra_property.T'.Sub κ} (hS : S ∈ matrix_algebra_property.T'.C κ)
    (hS' : S' ∈ matrix_algebra_property.T'.C κ) : matrix_algebra_property.T'.rel (matrix_algebra_property.group_action_on_submodule a g S) (matrix_algebra_property.group_action_on_submodule a g S') = matrix_algebra_property.T'.rel S S' := by
  have key : (f : ℝ≥0∞) * matrix_algebra_property.T'.rel (matrix_algebra_property.group_action_on_submodule a g S) (matrix_algebra_property.group_action_on_submodule a g S') = (f : ℝ≥0∞) * matrix_algebra_property.T'.rel S S' := by
    rw [← matrix_algebra_property.rel_map_eq_smul, ← matrix_algebra_property.rel_map_eq_smul, matrix_algebra_property.equivariant_image hT hε hu a g hS, matrix_algebra_property.equivariant_image hT hε hu a g hS']
    exact a.rel g _ ((matrix_algebra_property.map_int_symplectic_form_1 S).1 hS).1 _ ((matrix_algebra_property.map_int_symplectic_form_1 S').1 hS').1
  rcases Nat.eq_zero_or_pos f with hf | hf
  · subst hf
    have hsub : ∀ A B : matrix_algebra_property.T'.Sub κ, A = B := fun A B => by
      apply (matrix_algebra_property.J κ).injective
      apply le_antisymm
      · exact T.strict (by rw [matrix_algebra_property.rel_map_eq_smul]; simp)
      · exact T.strict (by rw [matrix_algebra_property.rel_map_eq_smul]; simp)
    rw [hsub (matrix_algebra_property.group_action_on_submodule a g S) S, hsub (matrix_algebra_property.group_action_on_submodule a g S') S']
  · have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
    have htop : (f : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top f
    have := congrArg (fun z => (f : ℝ≥0∞)⁻¹ * z) key
    simpa [← mul_assoc, ENNReal.inv_mul_cancel h0 htop] using this

def arithmeticAction_1 : matrix_algebra_property.T'.AdmissibleSubobjectAction Γ where
  app g := matrix_algebra_property.group_action_on_submodule a g
  mem := by
    intro g ι _ S hS
    exact matrix_algebra_property.transform_mem_family hT hε hu a g hS
  one := by
    intro ι _ S hS
    apply (matrix_algebra_property.J ι).injective
    rw [matrix_algebra_property.equivariant_image hT hε hu a 1 hS]
    exact a.one _ ((matrix_algebra_property.map_int_symplectic_form_1 S).1 hS).1
  mul := by
    intro g h ι _ S hS
    apply (matrix_algebra_property.J ι).injective
    rw [matrix_algebra_property.equivariant_image hT hε hu a (g * h) hS, matrix_algebra_property.equivariant_image hT hε hu a g (matrix_algebra_property.transform_mem_family hT hε hu a h hS),
      matrix_algebra_property.equivariant_image hT hε hu a h hS]
    exact a.mul g h _ ((matrix_algebra_property.map_int_symplectic_form_1 S).1 hS).1
  rel := by
    intro g ι _ S hS S' hS'
    exact matrix_algebra_property.rel_matrix_transform hT hε hu a g hS hS'
  o := by
    intro g ι _
    by_cases h : matrix_algebra_property.T'.o.pow ι ∈ matrix_algebra_property.T'.C ι
    · apply (matrix_algebra_property.J ι).injective
      rw [matrix_algebra_property.equivariant_image hT hε hu a g h, matrix_algebra_property.eval_pow_eq]
      classical
      exact action_fixes_admissible T ω hT hε hu a g
    · exact matrix_algebra_property.matrix_transform_eq_self_of_not_mem a g h
  sup := by
    intro g ι _ S hS S' hS'
    exact matrix_algebra_property.app_sup_subspaces hT hε hu a g hS hS'
  map := by
    intro g ι κ _ _ t S hS
    exact matrix_algebra_property.transform_map_1 hT hε hu a g t hS
  subspace_correspondence_inf_matrix := by
    intro g ι κ _ _ t S hS B hB
    exact matrix_algebra_property.matrix_transform_inf_map hT hε hu a g t hS hB
  sum_index_submodule := by
    intro g ι κ _ _ S hS B hB
    classical
    have h1 : S.map (Matrix.fromRows (1 : Matrix ι ι ℤ) (0 : Matrix κ ι ℤ)) ∈ matrix_algebra_property.T'.C (ι ⊕ κ) :=
      matrix_algebra_property.T'.matrix_mem_1 _ S hS
    have h2 : B.map (Matrix.fromRows (0 : Matrix ι κ ℤ) (1 : Matrix κ κ ℤ)) ∈ matrix_algebra_property.T'.C (ι ⊕ κ) :=
      matrix_algebra_property.T'.matrix_mem_1 _ B hB
    rw [weighted_tuple_condition.sum_index_submodule_eq_sup, weighted_tuple_condition.sum_index_submodule_eq_sup, matrix_algebra_property.app_sup_subspaces hT hε hu a g h1 h2, matrix_algebra_property.transform_map_1 hT hε hu a g _ hS,
      matrix_algebra_property.transform_map_1 hT hε hu a g _ hB]
  exists_uniform_valuation_bound_of_is_algebraic := by
    intro g r ι _ S hS
    exact matrix_algebra_property.matrix_transform_preserves_bound hT hε hu a g r hS

end SubobjectOrderEmbedding

theorem subobject_order_embedding_bound {T : Closed_1} {ω : Module.Basis D ℤ O} {P : Nat.Primes} (hT : T.matrix_measure_condition P)
    {ε : ℕ → O} (hε : adic_sequence_condition P ε) {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : subobject_family_compatible T ω ε u) {f : ℕ} (matrix_algebra_property : SubobjectOrderEmbedding T ω u f) {Γ : Type} [Group Γ] (a : T.AdmissibleSubobjectAction Γ) :
    ∃ a' : matrix_algebra_property.T'.AdmissibleSubobjectAction Γ, ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ matrix_algebra_property.T'.C κ, matrix_algebra_property.J κ (a'.app g S) = a.app g (matrix_algebra_property.J κ S) :=
  ⟨matrix_algebra_property.arithmeticAction_1 hT hε hu a, fun g _ _ _ hS => matrix_algebra_property.equivariant_image hT hε hu a g hS⟩

end com_125.Field
