module

public import P.ExistsBoundAfterMatrixMap_M80787

@[expose] public section

noncomputable section
namespace Ari_102.MatrixSubmodules
open int_102 Function Set
universe u v

variable {R : Type} [CommRing R] {M : int_102.{u} R} {X : Type v} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

theorem exists_computable_degree_bound {t : Set X} (ht : t.Finite) :
    ∃ (n : ℕ) (w : Fin n → X), Injective w ∧ range w = t := by
  obtain ⟨n, f, hf⟩ := ht.fin_embedding
  exact ⟨n, f, f.injective, hf⟩

theorem exists_upper_triangular_factor {α β : Type} {x : α → X} {w : β → X} (h : range x ⊆ range w) :
    ∃ f : α → β, x = w ∘ f := by
  exact ⟨fun a => (h ⟨a, rfl⟩).choose, funext fun a => (h ⟨a, rfl⟩).choose_spec.symm⟩

theorem exists_common_number_field_extension (x : ι → X) (y : κ → X) :
    ∃ (n : ℕ) (w : Fin n → X) (f : ι → Fin n) (g : κ → Fin n),
      Injective w ∧ x = w ∘ f ∧ y = w ∘ g := by
  obtain ⟨n, w, hw, hr⟩ := exists_computable_degree_bound ((finite_range x).union (finite_range y))
  obtain ⟨f, hf⟩ := exists_upper_triangular_factor (x := x) (w := w) (hr ▸ subset_union_left)
  obtain ⟨g, hg⟩ := exists_upper_triangular_factor (x := y) (w := w) (hr ▸ subset_union_right)
  exact ⟨n, w, f, g, hw, hf, hg⟩

theorem map_comap_selection_eq {f : ι → κ} (hf : Injective f) (S : M.Sub ι) :
    (S.exi_108 (complexity_select_option R f)).map (complexity_select_option R f) = S := by
  ext z
  rw [Sub.mem_map_reindex_iff]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ Sub.mem_selection_preimage_iff.1 hx,
    fun hz => ⟨extend f z 0, Sub.mem_selection_preimage_iff.2 (by rwa [extend_comp hf]), extend_comp hf z 0⟩⟩

private theorem selection_matrix_inl_bound {ν : Type} [Fintype ν] (f : ι → κ) {g : μ → ν} (hg : Injective g)
    (T : M.Sub (ι ⊕ μ)) :
    (T.exi_108 (complexity_select_option R (Sum.map f g))).map (complexity_select_option R Sum.inl) =
      (T.map (complexity_select_option R Sum.inl)).exi_108 (complexity_select_option R f) := by
  ext y
  simp only [Sub.mem_map_reindex_iff, Sub.mem_selection_preimage_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, rfl⟩
  · rintro ⟨x, hx, hxy⟩
    refine ⟨Sum.elim y (extend g (x ∘ Sum.inr) 0), ?_, rfl⟩
    rwa [Sum.elim_comp_map, extend_comp hg, ← hxy, Sum.elim_comp_inl_inr]

theorem matrix_map_complexity_bound (f : ι → κ) (T : M.Sub (ι ⊕ μ)) :
    (T.exi_108 (complexity_select_option R (Sum.map f id))).map (complexity_select_option R Sum.inl) =
      (T.map (complexity_select_option R Sum.inl)).exi_108 (complexity_select_option R f) :=
  selection_matrix_inl_bound f injective_id T

theorem le_inf_inf (c : M.SubmodulePreorder) {S T S' T' : M.Sub ι} (h : c.le S T) (h' : c.le S' T') :
    c.le (S ⊓ S') (T ⊓ T') := by
  refine c.trans (c.inf S' h) ?_
  rw [inf_comm T, inf_comm T]
  exact c.inf T h'

def pull {α : Type} (x : α → X) (S : M.Sub α) : Submodule R (X → M.W) :=
  S.1.comap (LinearMap.funLeft R M.W x)

theorem mem_pull_iff {α : Type} {x : α → X} {S : M.Sub α} {ω : X → M.W} : ω ∈ pull x S ↔ ω ∘ x ∈ S.1 :=
  Iff.rfl

theorem pull_comp_algebra_map (z : κ → X) (f : ι → κ) (S : M.Sub ι) :
    pull (z ∘ f) S = pull z (S.exi_108 (complexity_select_option R f)) :=
  Submodule.ext fun ω => (Sub.mem_selection_preimage_iff (x := ω ∘ z)).symm

theorem pull_inf (x : ι → X) (S T : M.Sub ι) : pull x (S ⊓ T) = pull x S ⊓ pull x T := rfl

private theorem pull_top {α : Type} [Fintype α] (x : α → X) : pull x (⊤ : M.Sub α) = ⊤ :=
  Submodule.comap_top _

theorem pull_reflects_order_of_injective {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : pull z S ≤ pull z T) :
    S ≤ T := by
  rw [Sub.le_iff_pointwise]
  intro x hx
  have hm := h (x := extend z x 0) (by rwa [mem_pull_iff, extend_comp hz])
  rwa [mem_pull_iff, extend_comp hz] at hm

def power_series_evaluation_condition (M : int_102.{u} R) (s : Set X) (A : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S : M.Sub ι), range x ⊆ s ∧ A = pull x S

theorem evaluation_pull_of_range_subset {s : Set X} {x : ι → X} (h : range x ⊆ s) (S : M.Sub ι) : power_series_evaluation_condition M s (pull x S) :=
  ⟨ι, inferInstance, x, S, h, rfl⟩

theorem power_series_evaluation_condition.mono {s t : Set X} {A} (h : power_series_evaluation_condition M s A) (hst : s ⊆ t) : power_series_evaluation_condition M t A := by
  obtain ⟨ι', _, x, S, hx, rfl⟩ := h
  exact ⟨ι', inferInstance, x, S, hx.trans hst, rfl⟩

theorem power_series_evaluation_conditions (s : Set X) : power_series_evaluation_condition M s ⊤ := by
  exact ⟨Empty, inferInstance, Empty.elim, ⊤, fun _ ⟨i, _⟩ => i.elim, (pull_top _).symm⟩

theorem power_series_evaluation_condition.log_quadratic_bound {s : Set X} {A B} (hA : power_series_evaluation_condition M s A) (hB : power_series_evaluation_condition M s B) : power_series_evaluation_condition M s (A ⊓ B) := by
  obtain ⟨ι', _, x, S, hx, rfl⟩ := hA
  obtain ⟨κ', _, y, T, hy, rfl⟩ := hB
  refine ⟨ι' ⊕ κ', inferInstance, Sum.elim x y,
    S.exi_108 (complexity_select_option R Sum.inl) ⊓ T.exi_108 (complexity_select_option R Sum.inr), Sum.elim_range x y ▸ union_subset hx hy,
    by rw [pull_inf, ← pull_comp_algebra_map, ← pull_comp_algebra_map]; rfl⟩

theorem evaluation_condition_inf {J : Type*} {s : Set X} (G : Finset J) {A : J → Submodule R (X → M.W)}
    (h : ∀ j ∈ G, power_series_evaluation_condition M s (A j)) : power_series_evaluation_condition M s (G.inf A) := by
  exact Finset.inf_induction (p := power_series_evaluation_condition M s) (power_series_evaluation_conditions s) (fun _ ha _ hb => ha.log_quadratic_bound hb) h

def Le (c : M.SubmodulePreorder) (A B : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S T : M.Sub ι), A ≤ pull x S ∧ c.le S T ∧ pull x T ≤ B

variable {c : M.SubmodulePreorder} {A B C : Submodule R (X → M.W)}

theorem le_pull_of_coordinate_bounds (x : ι → X) {S T : M.Sub ι} (h : c.le S T) : Le c (pull x S) (pull x T) :=
  ⟨ι, inferInstance, x, S, T, le_rfl, h, le_rfl⟩

theorem Le.mul_pow_pow_le_of_slope (h : Le c B C) (hAB : A ≤ B) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  exact ⟨ι', inferInstance, x, S, T, hAB.trans h1, h2, h3⟩

theorem Le.weighted_monomial_bound (h : Le c A B) (hBC : B ≤ C) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  exact ⟨ι', inferInstance, x, S, T, h1, h2, h3.trans hBC⟩

theorem power_series_evaluation_condition.le_self_of_power_series_evaluation {s : Set X} (h : power_series_evaluation_condition M s A) : Le c A A := by
  obtain ⟨ι', _, x, S, _, rfl⟩ := h
  exact le_pull_of_coordinate_bounds x (c.of_le le_rfl)

theorem le_top_1 : Le c A ⊤ :=
  ⟨Empty, inferInstance, Empty.elim, ⊤, ⊤, by rw [pull_top]; exact le_top, c.of_le le_rfl, le_top⟩

theorem Le.trans (h : Le c A B) (h' : Le c B C) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  obtain ⟨κ', _, y, S', T', h4, h5, abv_100⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := exists_common_number_field_extension x y
  rw [pull_comp_algebra_map] at h1 h3 h4 abv_100
  refine ⟨Fin n, inferInstance, w, S.exi_108 (complexity_select_option R f), T'.exi_108 (complexity_select_option R g), h1, ?_, abv_100⟩
  exact c.trans (c.comap _ h2) (c.trans (c.of_le (pull_reflects_order_of_injective hw (h3.trans h4))) (c.comap _ h5))

theorem Le.log_quadratic_bound (h : Le c A B) (h' : Le c A C) : Le c A (B ⊓ C) := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  obtain ⟨κ', _, y, S', T', h4, h5, abv_100⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := exists_common_number_field_extension x y
  rw [pull_comp_algebra_map] at h1 h3 h4 abv_100
  refine ⟨Fin n, inferInstance, w, S.exi_108 (complexity_select_option R f) ⊓ S'.exi_108 (complexity_select_option R g),
    T.exi_108 (complexity_select_option R f) ⊓ T'.exi_108 (complexity_select_option R g), ?_, le_inf_inf c (c.comap _ h2) (c.comap _ h5), ?_⟩
  · rw [pull_inf]
    exact le_inf h1 h4
  · rw [pull_inf]
    exact inf_le_inf h3 abv_100

theorem Le.congr {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : Le c (pull z S) (pull z T)) :
    c.le S T := by
  obtain ⟨κ', _, x, S', T', h1, h2, h3⟩ := h
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := exists_common_number_field_extension z x
  have hf : Injective f := hz.of_comp
  rw [pull_comp_algebra_map, pull_comp_algebra_map] at h1 h3
  simpa only [map_comap_selection_eq hf] using c.map (complexity_select_option R f) <|
    c.trans (c.of_le (pull_reflects_order_of_injective hw h1)) (c.trans (c.comap _ h2) (c.of_le (pull_reflects_order_of_injective hw h3)))

theorem Le.elim {s : Set X} (hC : power_series_evaluation_condition M s C) (hA : power_series_evaluation_condition M s A) {x : ι → X} (hx : range x ⊆ s)
    {y : μ → X} (hy : Injective y) (uniform_points_of_torsion_orbit_sum : ∀ j, y j ∉ s) {T : M.Sub (ι ⊕ μ)}
    (h : Le c (C ⊓ pull (Sum.elim x y) T) A) :
    Le c (C ⊓ pull x (T.map (complexity_select_option R Sum.inl))) A := by
  obtain ⟨α, _, a, P, ha, rfl⟩ := hC
  obtain ⟨β, _, b, Q, hb, rfl⟩ := hA
  obtain ⟨κ', _, u, S', T', h1, h2, h3⟩ := h
  have tfin := (((((finite_range a).union (finite_range b)).union (finite_range x)).union
    (finite_range u)).union (finite_range y))
  obtain ⟨k, d, hd, hdr⟩ := exists_computable_degree_bound (tfin.inter_of_left s)
  obtain ⟨m, e, he, torsion_points_modular_matrix_property⟩ := exists_computable_degree_bound (tfin.sdiff (t := s))
  have hz : Injective (Sum.elim d e) :=
    hd.sumElim he fun i j hij => (torsion_points_modular_matrix_property.le ⟨j, rfl⟩).2 (hij ▸ (hdr.le ⟨i, rfl⟩).2)
  obtain ⟨fa, rfl⟩ := exists_upper_triangular_factor (w := d) (hdr ▸ subset_inter (fun _ h => by simp_all) ha)
  obtain ⟨fb, rfl⟩ := exists_upper_triangular_factor (w := d) (hdr ▸ subset_inter (fun _ h => by simp_all) hb)
  obtain ⟨fx, rfl⟩ := exists_upper_triangular_factor (w := d) (hdr ▸ subset_inter (fun _ h => by simp_all) hx)
  obtain ⟨gy, rfl⟩ := exists_upper_triangular_factor (x := y) (w := e) (by
    rw [torsion_points_modular_matrix_property]
    rintro _ ⟨j, rfl⟩
    exact ⟨subset_union_right ⟨j, rfl⟩, uniform_points_of_torsion_orbit_sum j⟩)
  obtain ⟨hu, rfl⟩ := exists_upper_triangular_factor (x := u) (w := Sum.elim d e) (by
    rw [Sum.elim_range, hdr, torsion_points_modular_matrix_property, inter_union_sdiff]
    exact subset_union_right.trans subset_union_left)
  have hg : Injective gy := hy.of_comp
  rw [← Sum.elim_comp_map] at h1
  have h_loc_21736 : pull (Sum.elim d e ∘ (Sum.inl ∘ fa)) P ⊓ pull (Sum.elim d e ∘ Sum.map fx gy) T ≤
      pull (Sum.elim d e ∘ hu) S' := h1
  have h_loc_24669 : pull (Sum.elim d e ∘ hu) T' ≤ pull (Sum.elim d e ∘ (Sum.inl ∘ fb)) Q := h3
  rw [pull_comp_algebra_map, pull_comp_algebra_map, pull_comp_algebra_map, ← pull_inf] at h_loc_21736
  rw [pull_comp_algebra_map, pull_comp_algebra_map] at h_loc_24669
  rw [← selection_matrix_mul_1, ← Sub.matrix_pullback_comp] at h_loc_21736 h_loc_24669
  have key := c.map (complexity_select_option R Sum.inl) (c.trans (c.of_le (pull_reflects_order_of_injective hz h_loc_21736))
    (c.trans (c.comap (complexity_select_option R hu) h2) (c.of_le (pull_reflects_order_of_injective hz h_loc_24669))))
  rw [map_comap_selection_eq Sum.inl_injective, inf_comm, Sub.map_inf_comap,
    selection_matrix_inl_bound fx hg] at key
  refine ⟨Fin k, inferInstance, d, (T.map (complexity_select_option R Sum.inl)).exi_108 (complexity_select_option R fx) ⊓ P.exi_108 (complexity_select_option R fa),
    Q.exi_108 (complexity_select_option R fb), ?_, key, ?_⟩
  · rw [pull_inf, ← pull_comp_algebra_map, ← pull_comp_algebra_map, inf_comm]
  · rw [← pull_comp_algebra_map]

def ev (M : int_102.{u} R) {α : Type} (v : α → X →₀ R) : (X → M.W) →ₗ[R] (α → M.W) where
  toFun ω i := Finsupp.linearCombination R ω (v i)
  map_add' ω ω' := funext fun i => by simp [Finsupp.linearCombination_apply, Finsupp.sum_add]
  map_smul' r ω := funext fun i => by
    simp [Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_smul, mul_comm]

theorem ev_apply_eq_ev_proj {α : Type} (v : α → X →₀ R) (ω : X → M.W) (i : α) :
    ev M v ω i = Finsupp.linearCombination R ω (v i) := rfl

def lift_change_index (R : Type) [CommRing R] {α : Type} (x : α → X) : α → X →₀ R :=
  fun i => Finsupp.single (x i) 1

theorem eval_lift_change_index {α : Type} (x : α → X) (ω : X → M.W) : ev M (lift_change_index R x) ω = ω ∘ x :=
  funext fun i => by simp [ev_apply_eq_ev_proj, lift_change_index]

theorem eval_arithmetic_action (t : Matrix κ ι R) (v : ι → X →₀ R) (ω : X → M.W) :
    ev M (arithmeticAction_1 (X →₀ R) t v) ω = arithmeticAction_1 M.W t (ev M v ω) :=
  funext fun k => by simp [ev_apply_eq_ev_proj, binary_map_apply_eq_sum, map_sum, map_smul]

theorem ev_add {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) :
    ev M (v + v') ω = ev M v ω + ev M v' ω :=
  funext fun i => by simp [ev_apply_eq_ev_proj]

theorem eval_aeval_sum_option {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) :
    ev M (v - v') ω = ev M v ω - ev M v' ω :=
  funext fun i => by simp [ev_apply_eq_ev_proj]

theorem ev_algebra_map_mul {α : Type} (r : R) (v : α → X →₀ R) (ω : X → M.W) :
    ev M (r • v) ω = r • ev M v ω :=
  funext fun i => by simp [ev_apply_eq_ev_proj]

theorem finite_place_approximation {α : Type} (ω : X → M.W) : ev M (0 : α → X →₀ R) ω = 0 :=
  funext fun i => by simp [ev_apply_eq_ev_proj]

theorem projective_matrix_descent (v : ι → X →₀ R) :
    ∃ (n : ℕ) (x : Fin n → X) (V : Matrix ι (Fin n) R), v = arithmeticAction_1 (X →₀ R) V (lift_change_index R x) := by
  classical
  obtain ⟨n, w, hw, hr⟩ := exists_computable_degree_bound (t := ⋃ i, ((v i).support : Set X))
    (finite_iUnion fun i => (v i).support.finite_toSet)
  refine ⟨n, w, Matrix.of fun i j => v i (w j), funext fun i => ?_⟩
  conv_lhs => rw [← (v i).sum_single]
  rw [binary_map_apply_eq_sum, Finsupp.sum_of_support_subset (v i) (s := Finset.univ.map ⟨w, hw⟩) ?_ _ (by simp),
    Finset.sum_map]
  · simp [lift_change_index]
  · intro a ha
    have : a ∈ range w := hr ▸ mem_iUnion.2 ⟨i, ha⟩
    simpa using this

def fg_adjoin_and_is_transcendence_basis {α : Type} (v : α → X →₀ R) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (ev M v)

theorem power_series_sub_mem {α : Type} {v : α → X →₀ R} {S : M.Sub α} {ω : X → M.W} :
    ω ∈ fg_adjoin_and_is_transcendence_basis v S ↔ ev M v ω ∈ S.1 := Iff.rfl

theorem change_index_eq_pull {α : Type} (x : α → X) (S : M.Sub α) : fg_adjoin_and_is_transcendence_basis (lift_change_index R x) S = pull x S :=
  Submodule.ext fun ω => by rw [power_series_sub_mem, mem_pull_iff, eval_lift_change_index]

theorem adjoin_matrix_image (t : Matrix κ ι R) (v : ι → X →₀ R) (S : M.Sub κ) :
    fg_adjoin_and_is_transcendence_basis (arithmeticAction_1 (X →₀ R) t v) S = fg_adjoin_and_is_transcendence_basis v (S.exi_108 t) :=
  Submodule.ext fun ω => by rw [power_series_sub_mem, power_series_sub_mem, eval_arithmetic_action, Sub.mem_matrix_preimage_iff]

theorem le_valuation_sub_of_perturbations (v : ι → X →₀ R) {S T : M.Sub ι} (h : c.le S T) : Le c (fg_adjoin_and_is_transcendence_basis v S) (fg_adjoin_and_is_transcendence_basis v T) := by
  obtain ⟨n, x, V, rfl⟩ := projective_matrix_descent v
  rw [adjoin_matrix_image, adjoin_matrix_image, change_index_eq_pull, change_index_eq_pull]
  exact le_pull_of_coordinate_bounds x (c.comap V h)

end Ari_102.MatrixSubmodules
