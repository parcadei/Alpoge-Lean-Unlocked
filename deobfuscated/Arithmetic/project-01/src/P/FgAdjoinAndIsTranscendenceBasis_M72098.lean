module

public import P.ExistsBoundAfterMatrixMap_M80787

@[expose] public section

noncomputable section
namespace Ari_102.MatrixSubmodules
open int_102 Function Set
universe u v
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {M : int_102.{u} R} {X : Type v} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem exists_computable_degree_bound {t : Set X} (ht : t.Finite) : ∃ (n : ℕ) (w : Fin n → X), Injective w ∧ range w = t := by
  obtain ⟨n, w, hw⟩ := ht.fin_embedding
  exact ⟨n, w, w.injective, hw⟩

theorem exists_upper_triangular_factor {α β : Type} {x : α → X} {w : β → X} (h : range x ⊆ range w) : ∃ f : α → β, x = w ∘ f := by
  choose f hf using fun i => h (mem_range_self i)
  exact ⟨f, funext fun i => (hf i).symm⟩

theorem exists_common_number_field_extension (x : ι → X) (y : κ → X) :
    ∃ (n : ℕ) (w : Fin n → X) (f : ι → Fin n) (g : κ → Fin n), Injective w ∧ x = w ∘ f ∧ y = w ∘ g := by
  obtain ⟨n, w, hw, e⟩ := exists_computable_degree_bound ((finite_range x).union (finite_range y))
  obtain ⟨f, hf⟩ := exists_upper_triangular_factor (x := x) (w := w) (e ▸ subset_union_left)
  obtain ⟨g, hg⟩ := exists_upper_triangular_factor (x := y) (w := w) (e ▸ subset_union_right)
  exact ⟨n, w, f, g, hw, hf, hg⟩

theorem map_comap_selection_eq {f : ι → κ} (hf : Injective f) (S : M.Sub ι) : (S.exi_108 (complexity_select_option R f)).map (complexity_select_option R f) = S := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.mem_map_reindex_iff.1 h
    exact Sub.mem_selection_preimage_iff.1 hx
  · have e : extend f y 0 ∘ f = y := extend_comp hf y 0
    exact Sub.mem_map_reindex_iff.2 ⟨_, Sub.mem_selection_preimage_iff.2 (e.symm ▸ h), e⟩

theorem matrix_map_complexity_bound (f : ι → κ) (T : M.Sub (ι ⊕ μ)) :
    (T.exi_108 (complexity_select_option R (Sum.map f id))).map (complexity_select_option R Sum.inl) = (T.map (complexity_select_option R Sum.inl)).exi_108 (complexity_select_option R f) := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.mem_map_reindex_iff.1 h
    exact Sub.mem_selection_preimage_iff.2 (Sub.mem_map_reindex_iff.2 ⟨_, Sub.mem_selection_preimage_iff.1 hx, rfl⟩)
  · obtain ⟨x, hx, e⟩ := Sub.mem_map_reindex_iff.1 (Sub.mem_selection_preimage_iff.1 h)
    refine Sub.mem_map_reindex_iff.2 ⟨Sum.elim y (x ∘ Sum.inr), Sub.mem_selection_preimage_iff.2 ?_, rfl⟩
    convert hx using 1
    funext k
    cases k with
    | inl i => exact (congrFun e i).symm
    | inr j => rfl

theorem le_inf_inf (c : M.SubmodulePreorder) {S T S' T' : M.Sub ι} (h : c.le S T) (h' : c.le S' T') : c.le (S ⊓ S') (T ⊓ T') := by
  refine c.trans (c.inf S' h) ?_
  rw [inf_comm T S', inf_comm T T']
  exact c.inf T h'

def pull {α : Type} (x : α → X) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (LinearMap.funLeft R M.W x)

theorem mem_pull_iff {α : Type} {x : α → X} {S : M.Sub α} {ω : X → M.W} : ω ∈ pull x S ↔ ω ∘ x ∈ S.1 := Iff.rfl

theorem pull_comp_algebra_map (z : κ → X) (f : ι → κ) (S : M.Sub ι) : pull (z ∘ f) S = pull z (S.exi_108 (complexity_select_option R f)) :=
  Submodule.ext fun _ => by rw [mem_pull_iff, mem_pull_iff, Sub.mem_selection_preimage_iff]; rfl

theorem pull_inf (x : ι → X) (S T : M.Sub ι) : pull x (S ⊓ T) = pull x S ⊓ pull x T := rfl

theorem pull_reflects_order_of_injective {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : pull z S ≤ pull z T) : S ≤ T := by
  intro y hy
  have e : extend z y 0 ∘ z = y := extend_comp hz y 0
  have := mem_pull_iff.1 (h (mem_pull_iff.2 (e.symm ▸ hy)))
  rwa [e] at this

def power_series_evaluation_condition (M : int_102.{u} R) (s : Set X) (A : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S : M.Sub ι), range x ⊆ s ∧ A = pull x S

theorem evaluation_pull_of_range_subset {s : Set X} {x : ι → X} (h : range x ⊆ s) (S : M.Sub ι) : power_series_evaluation_condition M s (pull x S) :=
  ⟨ι, inferInstance, x, S, h, rfl⟩

theorem power_series_evaluation_condition.mono {s t : Set X} {A} (h : power_series_evaluation_condition M s A) (hst : s ⊆ t) : power_series_evaluation_condition M t A := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := h
  exact evaluation_pull_of_range_subset (hx.trans hst) S

theorem power_series_evaluation_conditions (s : Set X) : power_series_evaluation_condition M s ⊤ := ⟨Empty, inferInstance, Empty.elim, ⊤, fun _ ⟨e, _⟩ => e.elim, rfl⟩

theorem power_series_evaluation_condition.log_quadratic_bound {s : Set X} {A B} (hA : power_series_evaluation_condition M s A) (hB : power_series_evaluation_condition M s B) : power_series_evaluation_condition M s (A ⊓ B) := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := hA
  obtain ⟨κ, _, y, T, hy, rfl⟩ := hB
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim x y, S.sum_index_submodule T, by simp [hx, hy], rfl⟩

theorem evaluation_condition_inf {J : Type*} {s : Set X} (G : Finset J) {A : J → Submodule R (X → M.W)}
    (h : ∀ j ∈ G, power_series_evaluation_condition M s (A j)) : power_series_evaluation_condition M s (G.inf A) :=
  Finset.inf_induction (power_series_evaluation_conditions s) (fun _ a _ b => a.log_quadratic_bound b) h

def Le (c : M.SubmodulePreorder) (A B : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S T : M.Sub ι), A ≤ pull x S ∧ c.le S T ∧ pull x T ≤ B

variable {c : M.SubmodulePreorder} {A B C : Submodule R (X → M.W)}

theorem le_pull_of_coordinate_bounds (x : ι → X) {S T : M.Sub ι} (h : c.le S T) : Le c (pull x S) (pull x T) :=
  ⟨ι, _, x, S, T, le_rfl, h, le_rfl⟩

theorem Le.mul_pow_pow_le_of_slope (h : Le c B C) (hAB : A ≤ B) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, hAB.trans h₁, h₂, h₃⟩

theorem Le.weighted_monomial_bound (h : Le c A B) (hBC : B ≤ C) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, h₁, h₂, h₃.trans hBC⟩

theorem power_series_evaluation_condition.le_self_of_power_series_evaluation {s : Set X} (h : power_series_evaluation_condition M s A) : Le c A A := by
  obtain ⟨ι, _, x, S, -, rfl⟩ := h
  exact le_pull_of_coordinate_bounds x (c.of_le le_rfl)

theorem le_top_1 : Le c A ⊤ := (power_series_evaluation_conditions univ).le_self_of_power_series_evaluation.mul_pow_pow_le_of_slope le_top

theorem Le.trans (h : Le c A B) (h' : Le c B C) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := exists_common_number_field_extension x y
  simp only [pull_comp_algebra_map] at h₁ h₃ h₁' h₃'
  have mid := c.of_le (pull_reflects_order_of_injective hw (h₃.trans h₁'))
  exact ⟨_, _, w, _, _, h₁, c.trans (c.comap _ h₂) (c.trans mid (c.comap _ h₂')), h₃'⟩

theorem Le.log_quadratic_bound (h : Le c A B) (h' : Le c A C) : Le c A (B ⊓ C) := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, -, rfl, rfl⟩ := exists_common_number_field_extension x y
  simp only [pull_comp_algebra_map] at h₁ h₃ h₁' h₃'
  exact ((le_pull_of_coordinate_bounds w (le_inf_inf c (c.comap _ h₂) (c.comap _ h₂'))).mul_pow_pow_le_of_slope (le_inf h₁ h₁')).weighted_monomial_bound
    (inf_le_inf h₃ h₃')

theorem Le.congr {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : Le c (pull z S) (pull z T)) : c.le S T := by
  obtain ⟨κ, _, y, S', T', h₁, h₂, h₃⟩ := h
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := exists_common_number_field_extension z y
  simp only [pull_comp_algebra_map] at h₁ h₃
  have h := c.trans (c.of_le (pull_reflects_order_of_injective hw h₁)) (c.trans (c.comap _ h₂) (c.of_le (pull_reflects_order_of_injective hw h₃)))
  simpa only [map_comap_selection_eq hz.of_comp] using c.map (complexity_select_option R f) h

theorem Le.elim {s : Set X} (hC : power_series_evaluation_condition M s C) (hA : power_series_evaluation_condition M s A) {x : ι → X} (hx : range x ⊆ s) {y : μ → X}
    (hy : Injective y) (uniform_points_of_torsion_orbit_sum : ∀ j, y j ∉ s) {T : M.Sub (ι ⊕ μ)} (h : Le c (C ⊓ pull (Sum.elim x y) T) A) :
    Le c (C ⊓ pull x (T.map (complexity_select_option R Sum.inl))) A := by
  obtain ⟨α, _, a, C', ha, rfl⟩ := hC
  obtain ⟨β, _, b, A', hb, rfl⟩ := hA
  obtain ⟨n, w, hw, e⟩ := exists_computable_degree_bound (((finite_range a).union (finite_range b)).union (finite_range x))
  have hws : range w ⊆ s := e ▸ union_subset (union_subset ha hb) hx
  obtain ⟨fa, rfl⟩ := exists_upper_triangular_factor (x := a) (w := w) (e ▸ subset_union_left.trans subset_union_left)
  obtain ⟨fb, rfl⟩ := exists_upper_triangular_factor (x := b) (w := w) (e ▸ subset_union_right.trans subset_union_left)
  obtain ⟨f, rfl⟩ := exists_upper_triangular_factor (x := x) (w := w) (e ▸ subset_union_right)
  have hwy : Injective (Sum.elim w y) := hw.sumElim hy fun i j h => uniform_points_of_torsion_orbit_sum j (hws ⟨i, h⟩)
  have e₁ : ∀ S : M.Sub (Fin n), pull w S = pull (Sum.elim w y) (S.exi_108 (complexity_select_option R Sum.inl)) := fun S =>
    pull_comp_algebra_map (Sum.elim w y) Sum.inl S
  have e₂ : Sum.elim (w ∘ f) y = Sum.elim w y ∘ Sum.map f id := by rw [Sum.elim_comp_map]; rfl
  rw [e₂] at h
  simp only [pull_comp_algebra_map] at h ⊢
  rw [e₁, e₁, ← pull_inf] at h
  have h' := c.map (complexity_select_option R Sum.inl) (h.congr hwy)
  rw [map_comap_selection_eq Sum.inl_injective, inf_comm, Sub.map_inf_comap, matrix_map_complexity_bound, inf_comm] at h'
  exact le_pull_of_coordinate_bounds w h'

def ev (M : int_102.{u} R) {α : Type} (v : α → X →₀ R) : (X → M.W) →ₗ[R] (α → M.W) where
  toFun ω i := Finsupp.linearCombination R ω (v i)
  map_add' ω ω' := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]
  map_smul' r ω := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, smul_comm r]

theorem ev_apply_eq_ev_proj {α : Type} (v : α → X →₀ R) (ω : X → M.W) (i : α) :
    ev M v ω i = Finsupp.linearCombination R ω (v i) := rfl

def lift_change_index (R : Type) [CommRing R] {α : Type} (x : α → X) : α → X →₀ R := fun i => Finsupp.single (x i) 1

theorem eval_lift_change_index {α : Type} (x : α → X) (ω : X → M.W) : ev M (lift_change_index R x) ω = ω ∘ x := by
  funext i; simp [ev_apply_eq_ev_proj, lift_change_index]

theorem eval_arithmetic_action (t : Matrix κ ι R) (v : ι → X →₀ R) (ω : X → M.W) :
    ev M (arithmeticAction_1 (X →₀ R) t v) ω = arithmeticAction_1 M.W t (ev M v ω) := by
  funext k; simp [ev_apply_eq_ev_proj, binary_map_apply_eq_sum]

theorem ev_add {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v + v') ω = ev M v ω + ev M v' ω := by
  funext i; simp [ev_apply_eq_ev_proj]

theorem eval_aeval_sum_option {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v - v') ω = ev M v ω - ev M v' ω := by
  funext i; simp [ev_apply_eq_ev_proj]

theorem ev_algebra_map_mul {α : Type} (r : R) (v : α → X →₀ R) (ω : X → M.W) : ev M (r • v) ω = r • ev M v ω := by
  funext i; simp [ev_apply_eq_ev_proj]

theorem finite_place_approximation {α : Type} (ω : X → M.W) : ev M (0 : α → X →₀ R) ω = 0 := by
  funext i; simp [ev_apply_eq_ev_proj]

theorem projective_matrix_descent (v : ι → X →₀ R) :
    ∃ (n : ℕ) (x : Fin n → X) (V : Matrix ι (Fin n) R), v = arithmeticAction_1 (X →₀ R) V (lift_change_index R x) := by
  classical
  obtain ⟨n, x, hx, e⟩ := exists_computable_degree_bound (finite_iUnion fun i => (v i).support.finite_toSet)
  refine ⟨n, x, Matrix.of fun i k => v i (x k), funext fun i => Finsupp.ext fun a => ?_⟩
  simp only [binary_map_apply_eq_sum, lift_change_index, Matrix.of_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases ha : a ∈ range x
  · obtain ⟨k, rfl⟩ := ha
    simp [hx.eq_iff]
  · have h0 : v i a = 0 := by
      by_contra h
      exact ha (e ▸ mem_iUnion.2 ⟨i, Finsupp.mem_support_iff.2 h⟩)
    have : ∀ k, x k ≠ a := fun k h => ha ⟨k, h⟩
    simp [h0, this]

def fg_adjoin_and_is_transcendence_basis {α : Type} (v : α → X →₀ R) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (ev M v)

theorem power_series_sub_mem {α : Type} {v : α → X →₀ R} {S : M.Sub α} {ω : X → M.W} : ω ∈ fg_adjoin_and_is_transcendence_basis v S ↔ ev M v ω ∈ S.1 := Iff.rfl

theorem change_index_eq_pull {α : Type} (x : α → X) (S : M.Sub α) : fg_adjoin_and_is_transcendence_basis (lift_change_index R x) S = pull x S :=
  Submodule.ext fun ω => by rw [power_series_sub_mem, eval_lift_change_index, mem_pull_iff]

theorem adjoin_matrix_image (t : Matrix κ ι R) (v : ι → X →₀ R) (S : M.Sub κ) :
    fg_adjoin_and_is_transcendence_basis (arithmeticAction_1 (X →₀ R) t v) S = fg_adjoin_and_is_transcendence_basis v (S.exi_108 t) :=
  Submodule.ext fun ω => by rw [power_series_sub_mem, eval_arithmetic_action, power_series_sub_mem, Sub.mem_matrix_preimage_iff]

theorem le_valuation_sub_of_perturbations (v : ι → X →₀ R) {S T : M.Sub ι} (h : c.le S T) : Le c (fg_adjoin_and_is_transcendence_basis v S) (fg_adjoin_and_is_transcendence_basis v T) := by
  obtain ⟨n, x, V, rfl⟩ := projective_matrix_descent v
  rw [adjoin_matrix_image, adjoin_matrix_image, change_index_eq_pull, change_index_eq_pull]
  exact le_pull_of_coordinate_bounds x (c.comap V h)

end Ari_102.MatrixSubmodules
