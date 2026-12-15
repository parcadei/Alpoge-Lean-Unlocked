module

public import P.FgAdjoinAndIsTranscendenceBasis_M72098

@[expose] public section

noncomputable section
namespace Ari_102.MatrixSubmodules
open int_102 Function Set
universe u
set_option linter.unusedSectionVars false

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

def gram_form_eq_quadratic_of_sum : Submodule R (RelationTerm M → M.W) := pull (Sum.elim g.x g.exists_bounded_degree_coefficients) g.T

def pre : Submodule R (RelationTerm M → M.W) := pull g.x (g.T.map (complexity_select_option R Sum.inl))

@[simp] theorem coefficient_family_parent (j : Fin g.m) : (g.exists_bounded_degree_coefficients j).relation_presentation = g := rfl

theorem coefficient_map_injective : Injective g.exists_bounded_degree_coefficients := fun _ _ h => by simpa [exists_bounded_degree_coefficients] using h

theorem coordinate_depth_lt (i : Fin g.n) : (g.x i).relation_presentation.depth < g.depth := by
  have h : (g.x i).depth = (g.x i).relation_presentation.depth + 1 := by cases g.x i; rfl
  exact Nat.lt_of_add_one_le (h ▸ Finset.le_sup (f := fun i => (g.x i).depth) (Finset.mem_univ i))

def omit_coordinate : Set (RelationTerm M) := {a | a.relation_presentation ≠ g}

variable {g} {h : FiniteRelationPresentation M}

theorem range_subset_omit_coordinate (hd : h.depth ≤ g.depth) : range h.x ⊆ g.omit_coordinate := by
  rintro _ ⟨i, rfl⟩ e
  exact absurd (e ▸ h.coordinate_depth_lt i) (not_lt.2 hd)

theorem omitted_coordinate_evaluation (hd : h.depth ≤ g.depth) (eva_108 : h ≠ g) : power_series_evaluation_condition M g.omit_coordinate h.gram_form_eq_quadratic_of_sum :=
  evaluation_pull_of_range_subset (by rw [Sum.range_eq]; exact union_subset (range_subset_omit_coordinate hd) (range_subset_iff.2 fun _ => eva_108)) _

end FiniteRelationPresentation

variable (c : M.SubmodulePreorder)

def conj (G : Finset (FiniteRelationPresentation M)) : Submodule R (RelationTerm M → M.W) := G.inf FiniteRelationPresentation.gram_form_eq_quadratic_of_sum

theorem conj_antitone {G H : Finset (FiniteRelationPresentation M)} (h : G ⊆ H) : conj H ≤ conj G := Finset.inf_mono h

def Num_100 (G : Finset (FiniteRelationPresentation M)) : Prop := ∀ g ∈ G, Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre

variable {c} {G H : Finset (FiniteRelationPresentation M)} {A B : Submodule R (RelationTerm M → M.W)}

theorem Num_100.homogeneous_ideal_linear_specialization [DecidableEq (FiniteRelationPresentation M)] (hG : Num_100 c G) (hH : Num_100 c H) : Num_100 c (G ∪ H) := by
  intro g hg
  rcases Finset.mem_union.1 hg with h | h
  · exact (hG g h).mul_pow_pow_le_of_slope (conj_antitone (Finset.filter_subset_filter _ Finset.subset_union_left))
  · exact (hH g h).mul_pow_pow_le_of_slope (conj_antitone (Finset.filter_subset_filter _ Finset.subset_union_right))

theorem Num_100.insert_least_update [DecidableEq (FiniteRelationPresentation M)] (hG : Num_100 c G) {g : FiniteRelationPresentation M}
    (hg : Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre) : Num_100 c (insert g G) := by
  intro h hh
  refine Le.mul_pow_pow_le_of_slope ?_ (conj_antitone (Finset.filter_subset_filter _ (Finset.subset_insert g G)))
  rcases Finset.mem_insert.1 hh with rfl | hh
  · exact hg
  · exact hG h hh

theorem Num_100.prime_power_window_of_initial_subset (hG : Num_100 c G) (hHG : H ⊆ G) (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth) : Num_100 c H := by
  refine fun h hh => (hG h (hHG hh)).mul_pow_pow_le_of_slope (conj_antitone fun g hg => ?_)
  obtain ⟨hg, hlt⟩ := Finset.mem_filter.1 hg
  exact Finset.mem_filter.2 ⟨by_contra fun hn => absurd hlt (not_lt.2 (hd g hg hn h hh)), hlt⟩

theorem Num_100.conjugate_erase_le [DecidableEq (FiniteRelationPresentation M)] (hG : Num_100 c G) {g : FiniteRelationPresentation M} (hg : g ∈ G)
    (hd : ∀ h ∈ G, h.depth ≤ g.depth) (hA : power_series_evaluation_condition M g.omit_coordinate A) (h : Le c (conj G) A) : Le c (conj (G.erase g)) A := by
  have hC : power_series_evaluation_condition M g.omit_coordinate (conj (G.erase g)) := evaluation_condition_inf _ fun h hh =>
    FiniteRelationPresentation.omitted_coordinate_evaluation (hd h (Finset.mem_of_mem_erase hh)) (Finset.ne_of_mem_erase hh)
  have e : conj G = conj (G.erase g) ⊓ g.gram_form_eq_quadratic_of_sum := by
    rw [inf_comm, conj, conj, ← Finset.inf_insert, Finset.insert_erase hg]
  have hpre : Le c (conj (G.erase g)) g.pre := (hG g hg).mul_pow_pow_le_of_slope <| conj_antitone fun h hh => by
    obtain ⟨hh, hlt⟩ := Finset.mem_filter.1 hh
    exact Finset.mem_erase.2 ⟨fun e => absurd (e ▸ hlt) (lt_irrefl _), hh⟩
  have key := Le.elim hC hA (FiniteRelationPresentation.range_subset_omit_coordinate le_rfl) g.coefficient_map_injective (fun j h => h rfl) (e ▸ h)
  exact (hC.le_self_of_power_series_evaluation.log_quadratic_bound hpre).trans key

theorem Num_100.le_of_prime_power_window_subset (hG : Num_100 c G) (hHG : H ⊆ G) (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth)
    (hA : ∀ g ∈ G, g ∉ H → power_series_evaluation_condition M g.omit_coordinate A) (h : Le c (conj G) A) : Le c (conj H) A := by
  classical
  induction G using Finset.strongInduction with
  | H G ih =>
    rcases (G \ H).eq_empty_or_nonempty with e | eva_108
    · exact h.mul_pow_pow_le_of_slope (conj_antitone (Finset.sdiff_eq_empty_iff_subset.1 e))
    · obtain ⟨g, hg, hmax⟩ := (G \ H).exists_max_image FiniteRelationPresentation.depth eva_108
      obtain ⟨hg, h_loc_10879⟩ := Finset.mem_sdiff.1 hg
      have h_loc_2442 : ∀ k ∈ G, k.depth ≤ g.depth := fun k hk => by
        by_cases h_loc_3057 : k ∈ H
        · exact hd g hg h_loc_10879 k h_loc_3057
        · exact hmax k (Finset.mem_sdiff.2 ⟨hk, h_loc_3057⟩)
      have hsub := Finset.erase_subset g G
      have hlo_168 : Num_100 c (G.erase g) := hG.prime_power_window_of_initial_subset hsub fun k hk hn l hl => by
        obtain rfl : k = g := by_contra fun eva_108 => hn (Finset.mem_erase.2 ⟨eva_108, hk⟩)
        exact h_loc_2442 l (hsub hl)
      exact ih _ (Finset.erase_ssubset hg) hlo_168 (Finset.subset_erase.2 ⟨hHG, h_loc_10879⟩)
        (fun k hk => hd k (hsub hk)) (fun k hk => hA k (hsub hk)) (hG.conjugate_erase_le hg h_loc_2442 (hA g hg h_loc_10879) h)

def PolynomialTraceRealization (c : M.SubmodulePreorder) (A : Submodule R (RelationTerm M → M.W)) : Prop := ∃ G, Num_100 c G ∧ Le c (conj G) A

theorem trace_realization_top : PolynomialTraceRealization c ⊤ := ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), le_top_1⟩

theorem PolynomialTraceRealization.polynomial_trace_of_bound (h : PolynomialTraceRealization c A) (hAB : Le c A B) : PolynomialTraceRealization c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.trans hAB⟩

theorem PolynomialTraceRealization.mono (h : PolynomialTraceRealization c A) (hAB : A ≤ B) : PolynomialTraceRealization c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.weighted_monomial_bound hAB⟩

theorem PolynomialTraceRealization.log_quadratic_bound (hA : PolynomialTraceRealization c A) (hB : PolynomialTraceRealization c B) : PolynomialTraceRealization c (A ⊓ B) := by
  classical
  obtain ⟨G, hG, hA⟩ := hA
  obtain ⟨H, hH, hB⟩ := hB
  exact ⟨G ∪ H, hG.homogeneous_ideal_linear_specialization hH, (hA.mul_pow_pow_le_of_slope (conj_antitone Finset.subset_union_left)).log_quadratic_bound
    (hB.mul_pow_pow_le_of_slope (conj_antitone Finset.subset_union_right))⟩

theorem conjugate_le_gram {g : FiniteRelationPresentation M} (hg : g ∈ G) : Le c (conj G) g.gram_form_eq_quadratic_of_sum :=
  (evaluation_pull_of_range_subset (subset_univ _) g.T).le_self_of_power_series_evaluation.mul_pow_pow_le_of_slope (Finset.inf_le hg)

theorem PolynomialTraceRealization.gram_form_eq_quadratic_of_sum {g : FiniteRelationPresentation M} (h : PolynomialTraceRealization c g.pre) : PolynomialTraceRealization c g.gram_form_eq_quadratic_of_sum := by
  classical
  obtain ⟨G, hG, h⟩ := h
  refine ⟨insert g G, hG.insert_least_update (hG.le_of_prime_power_window_subset (Finset.filter_subset _ _) ?_ ?_ h),
    conjugate_le_gram (Finset.mem_insert_self g G)⟩
  · intro k hk hn l hl
    have h_lt_130 : ¬k.depth < g.depth := fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩)
    exact (Finset.mem_filter.1 hl).2.le.trans (not_lt.1 h_lt_130)
  · intro k hk hn
    exact evaluation_pull_of_range_subset (FiniteRelationPresentation.range_subset_omit_coordinate (not_lt.1 fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩))) _

theorem PolynomialTraceRealization.exists_reciprocal_polynomial {g : FiniteRelationPresentation M} (hg : g.n = 0) (hA : power_series_evaluation_condition M (range g.exists_bounded_degree_coefficients) A) (h : PolynomialTraceRealization c A) : Le c g.gram_form_eq_quadratic_of_sum A := by
  classical
  have : IsEmpty (Fin g.n) := hg ▸ Fin.isEmpty'
  have hd : g.depth = 0 := by simp [FiniteRelationPresentation.depth]
  have hpre : g.pre = ⊤ := top_unique fun ω _ => by
    rw [FiniteRelationPresentation.pre, mem_pull_iff, Subsingleton.elim (ω ∘ g.x) 0]
    exact zero_mem _
  obtain ⟨G, hG, h⟩ := h
  have hG' : Num_100 c (insert g G) := hG.insert_least_update (hpre ▸ le_top_1)
  have key := hG'.le_of_prime_power_window_subset (H := {g}) (by simp) (by simp [hd]) ?_ (h.mul_pow_pow_le_of_slope (conj_antitone (G.subset_insert g)))
  · simpa [conj] using key
  · intro k _ hk
    exact hA.mono (range_subset_iff.2 fun j e => hk (Finset.mem_singleton.2 e.symm))

end Ari_102.MatrixSubmodules
