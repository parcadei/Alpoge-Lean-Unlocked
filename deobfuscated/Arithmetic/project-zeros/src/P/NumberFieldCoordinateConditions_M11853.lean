module

public import P.FgAdjoinAndIsTranscendenceBasis_M72098

@[expose] public section

noncomputable section
namespace Ari_102.MatrixSubmodules
open int_102 Function Set
universe u

variable {R : Type} [CommRing R]

inductive RelationTerm (M : int_102.{u} R) : Type u
  | exists_bounded_degree_coefficients (n m : ℕ) (T : M.Sub (Fin n ⊕ Fin m)) (x : Fin n → RelationTerm M) (j : Fin m) : RelationTerm M

structure FiniteRelationPresentation (M : int_102.{u} R) : Type u where
  n : ℕ
  m : ℕ
  T : M.Sub (Fin n ⊕ Fin m)
  x : Fin n → RelationTerm M

variable {M : int_102.{u} R}

def RelationTerm.depth : RelationTerm M → ℕ
  | .exists_bounded_degree_coefficients _ _ _ x _ => (Finset.univ.sup fun i => (x i).depth) + 1

def RelationTerm.relation_presentation : RelationTerm M → FiniteRelationPresentation M
  | .exists_bounded_degree_coefficients n m T x _ => ⟨n, m, T, x⟩

namespace FiniteRelationPresentation
variable (g : FiniteRelationPresentation M)

def exists_bounded_degree_coefficients (j : Fin g.m) : RelationTerm M := .exists_bounded_degree_coefficients g.n g.m g.T g.x j

def depth : ℕ := Finset.univ.sup fun i => (g.x i).depth

private theorem child_depth_add_one (v : RelationTerm M) : v.relation_presentation.depth + 1 = v.depth := by
  cases v; rfl

def gram_form_eq_quadratic_of_sum : Submodule R (RelationTerm M → M.W) := pull (Sum.elim g.x g.exists_bounded_degree_coefficients) g.T

def pre : Submodule R (RelationTerm M → M.W) := pull g.x (g.T.map (complexity_select_option R Sum.inl))

@[simp] theorem coefficient_family_parent (j : Fin g.m) : (g.exists_bounded_degree_coefficients j).relation_presentation = g := rfl

theorem coefficient_map_injective : Injective g.exists_bounded_degree_coefficients := by
  intro a b hab
  simpa [exists_bounded_degree_coefficients] using hab

theorem coordinate_depth_lt (i : Fin g.n) : (g.x i).relation_presentation.depth < g.depth :=
  (child_depth_add_one (g.x i)).trans_le (Finset.le_sup (f := fun i => (g.x i).depth) (Finset.mem_univ i))

def omit_coordinate : Set (RelationTerm M) := {a | a.relation_presentation ≠ g}

variable {g} {h : FiniteRelationPresentation M}

theorem range_subset_omit_coordinate (hd : h.depth ≤ g.depth) : range h.x ⊆ g.omit_coordinate := by
  rintro _ ⟨i, rfl⟩ (e : _ = g)
  exact (hd.trans_lt (e ▸ coordinate_depth_lt h i)).false

theorem omitted_coordinate_evaluation (hd : h.depth ≤ g.depth) (eva_108 : h ≠ g) : power_series_evaluation_condition M g.omit_coordinate h.gram_form_eq_quadratic_of_sum :=
  evaluation_pull_of_range_subset (by rintro _ ⟨i | j, rfl⟩; exacts [range_subset_omit_coordinate hd ⟨i, rfl⟩, eva_108]) _

end FiniteRelationPresentation

variable (c : M.SubmodulePreorder)

def conj (G : Finset (FiniteRelationPresentation M)) : Submodule R (RelationTerm M → M.W) := G.inf FiniteRelationPresentation.gram_form_eq_quadratic_of_sum

theorem conj_antitone {G H : Finset (FiniteRelationPresentation M)} (h : G ⊆ H) : conj H ≤ conj G :=
  Finset.inf_mono h

def Num_100 (G : Finset (FiniteRelationPresentation M)) : Prop :=
  ∀ g ∈ G, Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre

variable {c} {G H : Finset (FiniteRelationPresentation M)} {A B : Submodule R (RelationTerm M → M.W)}

theorem Num_100.homogeneous_ideal_linear_specialization [DecidableEq (FiniteRelationPresentation M)] (hG : Num_100 c G) (hH : Num_100 c H) :
    Num_100 c (G ∪ H) := fun g hg => (Finset.mem_union.1 hg).elim
  (fun hg => (hG g hg).mul_pow_pow_le_of_slope
    (conj_antitone (Finset.filter_subset_filter _ Finset.subset_union_left)))
  fun hg => (hH g hg).mul_pow_pow_le_of_slope
    (conj_antitone (Finset.filter_subset_filter _ Finset.subset_union_right))

theorem Num_100.insert_least_update [DecidableEq (FiniteRelationPresentation M)] (hG : Num_100 c G) {g : FiniteRelationPresentation M}
    (hg : Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre) : Num_100 c (insert g G) := by
  intro k hk
  have hs := conj_antitone (Finset.filter_subset_filter (·.depth < k.depth) (Finset.subset_insert g G))
  rcases Finset.mem_insert.1 hk with rfl | hk
  exacts [hg.mul_pow_pow_le_of_slope hs, (hG k hk).mul_pow_pow_le_of_slope hs]

theorem Num_100.prime_power_window_of_initial_subset (hG : Num_100 c G) (hHG : H ⊆ G)
    (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth) : Num_100 c H := by
  intro g hg
  refine (hG g (hHG hg)).mul_pow_pow_le_of_slope (conj_antitone fun k hk => ?_)
  obtain ⟨hk, hlt⟩ := Finset.mem_filter.1 hk
  exact Finset.mem_filter.2 ⟨by_contra fun h_loc_3057 => not_le.2 hlt (hd k hk h_loc_3057 g hg), hlt⟩

theorem Num_100.conjugate_erase_le [DecidableEq (FiniteRelationPresentation M)] (hG : Num_100 c G) {g : FiniteRelationPresentation M} (hg : g ∈ G)
    (hd : ∀ h ∈ G, h.depth ≤ g.depth) (hA : power_series_evaluation_condition M g.omit_coordinate A) (h : Le c (conj G) A) :
    Le c (conj (G.erase g)) A := by
  have hC : power_series_evaluation_condition M g.omit_coordinate (conj (G.erase g)) :=
    evaluation_condition_inf _ fun k hk => FiniteRelationPresentation.omitted_coordinate_evaluation (hd k (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk)
  have he := Le.elim hC hA (FiniteRelationPresentation.range_subset_omit_coordinate le_rfl) g.coefficient_map_injective
    (fun j (hj : (g.exists_bounded_degree_coefficients j).relation_presentation ≠ g) => hj rfl) (h.mul_pow_pow_le_of_slope (by
      rw [inf_comm, conj, conj, ← Finset.inf_insert, Finset.insert_erase hg]) :
        Le c (conj (G.erase g) ⊓ g.gram_form_eq_quadratic_of_sum) A)
  have hpre : Le c (conj (G.erase g)) g.pre := (hG g hg).mul_pow_pow_le_of_slope (conj_antitone fun k hk =>
    let ⟨hk, hlt⟩ := Finset.mem_filter.1 hk; Finset.mem_erase.2 ⟨ne_of_apply_ne _ hlt.ne, hk⟩)
  exact (hC.le_self_of_power_series_evaluation.log_quadratic_bound hpre).trans he

theorem Num_100.le_of_prime_power_window_subset (hG : Num_100 c G) (hHG : H ⊆ G)
    (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth)
    (hA : ∀ g ∈ G, g ∉ H → power_series_evaluation_condition M g.omit_coordinate A) (h : Le c (conj G) A) : Le c (conj H) A := by
  classical
  induction hn : (G \ H).card generalizing G with
  | zero =>
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hn
    exact h.mul_pow_pow_le_of_slope (conj_antitone hn)
  | succ n ih =>
    obtain ⟨g, h_mem_12, hmax⟩ :=
      Finset.exists_max_image (G \ H) FiniteRelationPresentation.depth (Finset.card_pos.1 (by omega))
    obtain ⟨h_le_7478, h_loc_10879⟩ := Finset.mem_sdiff.1 h_mem_12
    have con_105 : ∀ k ∈ G, k.depth ≤ g.depth := fun k hk =>
      if h_loc_3057 : k ∈ H then hd g h_le_7478 h_loc_10879 k h_loc_3057 else hmax k (Finset.mem_sdiff.2 ⟨hk, h_loc_3057⟩)
    have hE : Num_100 c (G.erase g) := hG.prime_power_window_of_initial_subset (Finset.erase_subset _ _) fun k hk hk' l hl => by
      obtain rfl : k = g := by_contra fun e => hk' (Finset.mem_erase_of_ne_of_mem e hk)
      exact con_105 l (Finset.mem_of_mem_erase hl)
    refine ih hE (Finset.subset_erase.2 ⟨hHG, h_loc_10879⟩) (fun k hk => hd k (Finset.mem_of_mem_erase hk))
      (fun k hk => hA k (Finset.mem_of_mem_erase hk))
      (hG.conjugate_erase_le h_le_7478 con_105 (hA g h_le_7478 h_loc_10879) h) ?_
    simp [Finset.erase_sdiff_comm, Finset.card_erase_of_mem h_mem_12, hn]

def PolynomialTraceRealization (c : M.SubmodulePreorder) (A : Submodule R (RelationTerm M → M.W)) : Prop :=
  ∃ G, Num_100 c G ∧ Le c (conj G) A

theorem trace_realization_top : PolynomialTraceRealization c ⊤ :=
  ⟨∅, fun g hg => by simp at hg, le_top_1⟩

theorem PolynomialTraceRealization.polynomial_trace_of_bound (h : PolynomialTraceRealization c A) (hAB : Le c A B) : PolynomialTraceRealization c B :=
  h.imp fun _ ⟨hG, hle⟩ => ⟨hG, hle.trans hAB⟩

theorem PolynomialTraceRealization.mono (h : PolynomialTraceRealization c A) (hAB : A ≤ B) : PolynomialTraceRealization c B :=
  h.imp fun _ ⟨hG, hle⟩ => ⟨hG, hle.weighted_monomial_bound hAB⟩

theorem PolynomialTraceRealization.log_quadratic_bound (hA : PolynomialTraceRealization c A) (hB : PolynomialTraceRealization c B) : PolynomialTraceRealization c (A ⊓ B) := by
  classical
  obtain ⟨G, hG, h_mem_251⟩ := hA
  obtain ⟨H, hH, h_le_2196⟩ := hB
  exact ⟨G ∪ H, hG.homogeneous_ideal_linear_specialization hH, (h_mem_251.mul_pow_pow_le_of_slope (conj_antitone Finset.subset_union_left)).log_quadratic_bound
    (h_le_2196.mul_pow_pow_le_of_slope (conj_antitone Finset.subset_union_right))⟩

theorem conjugate_le_gram {g : FiniteRelationPresentation M} (hg : g ∈ G) : Le c (conj G) g.gram_form_eq_quadratic_of_sum :=
  (power_series_evaluation_condition.le_self_of_power_series_evaluation (evaluation_pull_of_range_subset (s := range (Sum.elim g.x g.exists_bounded_degree_coefficients)) subset_rfl g.T)).mul_pow_pow_le_of_slope
    (Finset.inf_le hg)

theorem PolynomialTraceRealization.gram_form_eq_quadratic_of_sum {g : FiniteRelationPresentation M} (h : PolynomialTraceRealization c g.pre) : PolynomialTraceRealization c g.gram_form_eq_quadratic_of_sum := by
  classical
  obtain ⟨G, hG, hle⟩ := h
  set F := G.filter fun k => k.depth < g.depth
  have has_independent_restrictions : ∀ k ∈ G, k ∉ F → g.depth ≤ k.depth := fun k hk h_loc_3057 =>
    not_lt.1 fun e => h_loc_3057 (Finset.mem_filter.2 ⟨hk, e⟩)
  have hd : ∀ k ∈ G, k ∉ F → ∀ l ∈ F, l.depth ≤ k.depth := fun k hk h_loc_3057 l hl =>
    (Finset.mem_filter.1 hl).2.le.trans (has_independent_restrictions k hk h_loc_3057)
  refine ⟨insert g F, (hG.prime_power_window_of_initial_subset (Finset.filter_subset _ _) hd).insert_least_update ?_,
    conjugate_le_gram (Finset.mem_insert_self _ _)⟩
  simpa only [F, Finset.filter_filter, and_self, FiniteRelationPresentation.pre] using
    hG.le_of_prime_power_window_subset (Finset.filter_subset _ _) hd
      (fun k hk h_loc_3057 => evaluation_pull_of_range_subset (FiniteRelationPresentation.range_subset_omit_coordinate (has_independent_restrictions k hk h_loc_3057)) _) hle

theorem PolynomialTraceRealization.exists_reciprocal_polynomial {g : FiniteRelationPresentation M} (hg : g.n = 0) (hA : power_series_evaluation_condition M (range g.exists_bounded_degree_coefficients) A) (h : PolynomialTraceRealization c A) :
    Le c g.gram_form_eq_quadratic_of_sum A := by
  classical
  obtain ⟨G, hG, hle⟩ := h
  have h0 : g.depth = 0 :=
    Nat.le_zero.1 (Finset.sup_le fun i _ => (Fin.cast hg i).elim0)
  have hpre : g.pre = ⊤ := eq_top_iff.2 fun ω _ => by
    rw [FiniteRelationPresentation.pre, mem_pull_iff, show ω ∘ g.x = 0 from funext fun i => (Fin.cast hg i).elim0]
    exact Submodule.zero_mem _
  have := (hG.insert_least_update (hpre ▸ le_top_1)).le_of_prime_power_window_subset
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
    (fun _ _ _ l hl => Finset.mem_singleton.1 hl ▸ h0 ▸ Nat.zero_le _)
    (fun k _ hk => hA.mono (by rintro _ ⟨j, rfl⟩ e; exact hk (Finset.mem_singleton.2 e.symm)))
    (hle.mul_pow_pow_le_of_slope (conj_antitone (Finset.subset_insert _ _)))
  rwa [conj, Finset.inf_singleton] at this

end Ari_102.MatrixSubmodules
